/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Basic
public import TauCeti.Algebra.Module.GradedModule.DirectSum
public import TauCeti.Algebra.Module.GradedModule.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.DirectSum
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The total module of morphisms of a graded linear quiver

The **total module** of a graded linear quiver is the external direct sum
`⨁ (X, Y), Hom(X, Y)` of all of its hom modules, graded degreewise.  Operations on composable
strings of morphisms are conveniently encoded as multilinear operations on the total module
which respect the decomposition into hom modules: a string `aₙ, …, a₁` with
`aᵢ : Xᵢ₋₁ ⟶ Xᵢ` is sent to a morphism `X₀ ⟶ Xₙ`, and a string that is not composable is sent
to zero.  This is the predicate `TauCeti.GradedLinearQuiver.IsPathCompatible` along the identity
of objects.  Along a map of objects `φ : C → C'`, the same predicate describes operations from the
total module of `C` to that of `C'` sending a composable string to a morphism `φ X₀ ⟶ φ Xₙ`, such
as the components of an `A∞` functor with object map `φ`.  It lets the
structure on a many-object quiver be stated as structure on a single graded module, the
many-object analogue of an algebra over the product of copies of the ground ring indexed by the
objects.

The total module, its grading, the inclusion and projection maps, and their Koszul-twist
compatibilities work over any ring. The multilinear operations use commutative scalars.

The inclusion and projection of a single hom module are `homInclusion` and `homProjection`.
They are `DirectSum.lof` and `DirectSum.component`; `homInclusion` is defined with classical
decidable equality on objects, so that no decidability assumption on the objects enters the
statements that use it.

## Main definitions

* `TauCeti.GradedLinearQuiver.TotalHom`: the direct sum of all hom modules.
* `TauCeti.GradedLinearQuiver.totalGrading`: its degreewise grading.
* `TauCeti.GradedLinearQuiver.homInclusion` and `TauCeti.GradedLinearQuiver.homProjection`: the
  inclusion and projection of the hom module of a pair of objects.
* `TauCeti.GradedLinearQuiver.IsPathCompatible`: a multilinear operation between total modules
  sending composable strings to the hom module between the images of their endpoints along a map
  of objects, and other strings to zero.

## Main results

* `TauCeti.GradedLinearQuiver.mem_totalGrading_piece_iff`: an element of the total module has
  degree `n` exactly when each of its components has.
* `TauCeti.GradedLinearQuiver.totalHom_induction`,
  `TauCeti.GradedLinearQuiver.totalHom_induction_homProjection` and
  `TauCeti.GradedLinearQuiver.totalGrading_piece_induction`: induction on the total module, on the
  components of a single element, and on the elements of a given degree, from the hom modules.
* `TauCeti.GradedLinearQuiver.totalHom_linearMap_ext`: linear maps out of the total module agree
  when they agree on every hom module.
* `TauCeti.GradedLinearQuiver.homInclusion_homProjection_of_mem_range`: an element of the image
  of a hom module is recovered from its component there.
* `TauCeti.GradedLinearQuiver.multilinearMap_apply_mem_of_mem_totalGrading_piece`: on elements of
  given degrees, a multilinear map out of the total module takes values in a submodule when it
  does so on morphisms of those degrees, each in a single hom module.
* `TauCeti.GradedLinearQuiver.multilinearMap_apply_mem`: a multilinear map of positive arity out
  of the total module takes values in a submodule when it does so on composable strings and
  vanishes on the other strings.
* `TauCeti.GradedLinearQuiver.IsPathCompatible.ext`: a path-compatible operation of positive arity
  is determined by its values on composable strings.
* `TauCeti.GradedLinearQuiver.isPathCompatible_of_homogeneous`: path compatibility can be tested
  on homogeneous morphisms.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Section 7.1.
-/

public section

open scoped DirectSum

namespace TauCeti.GradedLinearQuiver

universe u u' v v' w

section Ring

variable (R : Type w) [Ring R] (C : Type u) [GradedLinearQuiver.{u, v, w} R C]

/-- The **total module of morphisms** of a graded linear quiver: the external direct sum of the
hom modules of all ordered pairs of objects. -/
abbrev TotalHom : Type (max u v) :=
  ⨁ p : C × C, homModule (R := R) p.1 p.2

/-- The grading of the total module of morphisms: an element has degree `n` when each of its
components has degree `n`. -/
noncomputable def totalGrading : InternalGrading R (TotalHom R C) ℤ :=
  InternalGrading.directSum fun p : C × C ↦ grading (R := R) p.1 p.2

variable {R C}

/-- The inclusion of the morphisms `X ⟶ Y` into the total module of morphisms. -/
noncomputable def homInclusion (X Y : C) : homModule (R := R) X Y →ₗ[R] TotalHom R C :=
  letI := Classical.decEq C
  DirectSum.lof R (C × C) (fun p ↦ homModule (R := R) p.1 p.2) (X, Y)

/-- The projection of the total module of morphisms onto the morphisms `X ⟶ Y`. -/
noncomputable def homProjection (X Y : C) : TotalHom R C →ₗ[R] homModule (R := R) X Y :=
  DirectSum.component R (C × C) (fun p ↦ homModule (R := R) p.1 p.2) (X, Y)

/-- The inclusion of a hom module is the direct-sum inclusion of its summand, for any decidable
equality on the objects. -/
theorem homInclusion_eq_lof [DecidableEq C] (X Y : C) :
    homInclusion (R := R) X Y =
      DirectSum.lof R (C × C) (fun p ↦ homModule (R := R) p.1 p.2) (X, Y) := by
  rw [homInclusion]
  congr
  exact Subsingleton.elim _ _

/-- Projecting an included morphism back to its own hom module recovers it. -/
@[simp]
theorem homProjection_homInclusion (X Y : C) (f : homModule (R := R) X Y) :
    homProjection X Y (homInclusion X Y f) = f := by
  classical
  rw [homInclusion_eq_lof, homProjection, DirectSum.component.lof_self]

/-- Projecting an included morphism to the hom module of another pair of objects gives zero. -/
@[simp]
theorem homProjection_homInclusion_of_ne {X Y X' Y' : C} (h : (X, Y) ≠ (X', Y'))
    (f : homModule (R := R) X Y) :
    homProjection X' Y' (homInclusion X Y f) = 0 := by
  classical
  simp [homInclusion_eq_lof, homProjection, DirectSum.component.of, h]

/-- The inclusion of a hom module into the total module is injective. -/
theorem homInclusion_injective (X Y : C) :
    Function.Injective (homInclusion (R := R) X Y) :=
  Function.LeftInverse.injective (homProjection_homInclusion X Y)

/-- The projection onto the morphisms `X ⟶ Y` evaluates an element of the direct sum at
`(X, Y)`. -/
theorem homProjection_apply (X Y : C) (x : TotalHom R C) : homProjection X Y x = x (X, Y) :=
  (rfl)

/-- Two elements of the total module of morphisms are equal when all of their components are. -/
theorem totalHom_ext {x y : TotalHom R C}
    (h : ∀ X Y : C, homProjection X Y x = homProjection X Y y) : x = y :=
  DirectSum.ext_component R fun p ↦ h p.1 p.2

/-- **Induction on the total module of morphisms**: a property closed under sums and holding on
every hom module holds everywhere. -/
@[elab_as_elim]
theorem totalHom_induction {P : TotalHom R C → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (homInclusion : ∀ X Y (f : homModule (R := R) X Y), P (homInclusion X Y f))
    (x : TotalHom R C) : P x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | of a f =>
    have h := homInclusion a.1 a.2 f
    rwa [homInclusion_eq_lof, DirectSum.lof_eq_of] at h

/-- **Componentwise induction on the total module of morphisms**: a property closed under sums
holds on an element once it holds on the inclusion of each of its components. -/
theorem totalHom_induction_homProjection {P : TotalHom R C → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (x : TotalHom R C)
    (homInclusion : ∀ X Y : C, P (homInclusion X Y (homProjection X Y x))) : P x := by
  classical
  rw [← DirectSum.sum_support_of x]
  refine Finset.sum_induction _ P add zero fun a _ ↦ ?_
  have h := homInclusion a.1 a.2
  rwa [homProjection_apply, homInclusion_eq_lof, DirectSum.lof_eq_of] at h

/-- Two linear maps out of the total module of morphisms are equal when they agree on every hom
module. -/
theorem totalHom_linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : TotalHom R C →ₗ[R] M}
    (h : ∀ (X Y : C) (a : homModule (R := R) X Y),
      f (homInclusion X Y a) = g (homInclusion X Y a)) :
    f = g :=
  LinearMap.ext fun x ↦ totalHom_induction (by simp) (fun x y hx hy ↦ by simp [hx, hy]) h x

/-- An element of the image of the morphisms `X ⟶ Y` is the inclusion of its component there. -/
theorem homInclusion_homProjection_of_mem_range {X Y : C} {x : TotalHom R C}
    (hx : x ∈ LinearMap.range (homInclusion (R := R) X Y)) :
    homInclusion X Y (homProjection X Y x) = x := by
  obtain ⟨f, rfl⟩ := hx
  rw [homProjection_homInclusion]

/-- An element of the total module of morphisms has degree `n` exactly when each of its
components has degree `n`. -/
theorem mem_totalGrading_piece_iff (n : ℤ) (x : TotalHom R C) :
    x ∈ (totalGrading R C).piece n ↔
      ∀ X Y : C, homProjection X Y x ∈ (grading (R := R) X Y).piece n := by
  rw [totalGrading, InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
  exact ⟨fun h X Y ↦ h (X, Y), fun h p ↦ h p.1 p.2⟩

/-- The component of an element of degree `n` of the total module has degree `n`. -/
theorem homProjection_mem_piece {n : ℤ} {x : TotalHom R C}
    (hx : x ∈ (totalGrading R C).piece n) (X Y : C) :
    homProjection X Y x ∈ (grading (R := R) X Y).piece n :=
  (mem_totalGrading_piece_iff n x).1 hx X Y

/-- **Induction on the elements of degree `n` of the total module**: a property closed under sums
and holding on the morphisms of degree `n` of every hom module holds on every element of degree
`n`. -/
theorem totalGrading_piece_induction {n : ℤ} {P : TotalHom R C → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (homInclusion : ∀ X Y (f : homModule (R := R) X Y),
      f ∈ (grading (R := R) X Y).piece n → P (homInclusion X Y f))
    {x : TotalHom R C} (hx : x ∈ (totalGrading R C).piece n) : P x := by
  classical
  rw [← DirectSum.sum_support_of x]
  refine Finset.sum_induction _ P add zero fun a _ ↦ ?_
  have h := homInclusion a.1 a.2 _ (homProjection_mem_piece hx a.1 a.2)
  rwa [homProjection_apply, homInclusion_eq_lof, DirectSum.lof_eq_of] at h

/-- An included morphism has degree `n` in the total module exactly when it has degree `n`. -/
@[simp]
theorem homInclusion_mem_totalGrading_piece_iff {X Y : C} (n : ℤ) (f : homModule (R := R) X Y) :
    homInclusion X Y f ∈ (totalGrading R C).piece n ↔ f ∈ (grading (R := R) X Y).piece n := by
  refine ⟨fun h ↦ by simpa using homProjection_mem_piece h X Y, fun h ↦ ?_⟩
  rw [mem_totalGrading_piece_iff]
  intro X' Y'
  by_cases hXY : (X, Y) = (X', Y')
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hXY
    simpa using h
  · rw [homProjection_homInclusion_of_ne hXY]
    exact zero_mem _

/-- The inclusion of a hom module into the total module of morphisms preserves degrees. -/
theorem isHomogeneous_homInclusion (X Y : C) :
    LinearMap.IsHomogeneous (homInclusion (R := R) X Y) (grading (R := R) X Y).piece
      (totalGrading R C).piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p f hf
  rwa [add_zero, homInclusion_mem_totalGrading_piece_iff]

/-- The Koszul twist of the total module of morphisms acts on each hom module by its own Koszul
twist. -/
@[simp]
theorem koszulTwist_homInclusion (q : ℤ) (X Y : C) (f : homModule (R := R) X Y) :
    (totalGrading R C).koszulTwist q (homInclusion X Y f) =
      homInclusion X Y ((grading (R := R) X Y).koszulTwist q f) := by
  simpa using (isHomogeneous_homInclusion X Y).koszulTwist_apply q f

/-- The Koszul twist of the total module of morphisms preserves each hom module. -/
theorem koszulTwist_mem_range_homInclusion (q : ℤ) {X Y : C} {u : TotalHom R C}
    (hu : u ∈ LinearMap.range (homInclusion (R := R) X Y)) :
    (totalGrading R C).koszulTwist q u ∈ LinearMap.range (homInclusion (R := R) X Y) := by
  obtain ⟨f, rfl⟩ := hu
  rw [koszulTwist_homInclusion]
  exact LinearMap.mem_range_self _ _

/-- Expand a total morphism into its finitely many nonzero components. -/
theorem eq_sum_support_homInclusion [DecidableEq C]
    [∀ (p : C × C) (x : homModule (R := R) p.1 p.2), Decidable (x ≠ 0)] (x : TotalHom R C) :
    x = ∑ p ∈ x.support, homInclusion p.1 p.2 (homProjection p.1 p.2 x) := by
  simp only [homProjection_apply, homInclusion_eq_lof, DirectSum.lof_eq_of,
    DirectSum.sum_support_of]

end Ring

section CommRing

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]

/-- **Multilinear maps on homogeneous elements are controlled by homogeneous morphisms.** A
multilinear map out of the total module of morphisms sends every tuple of elements of degrees `d`
into a submodule `S` as soon as it does so on every tuple of morphisms of degrees `d`, each lying
in a single hom module. -/
theorem multilinearMap_apply_mem_of_mem_totalGrading_piece {M : Type*} [AddCommMonoid M]
    [Module R M] {n : ℕ} {f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C) M}
    {S : Submodule R M} {d : Fin n → ℤ}
    (h : ∀ (s t : Fin n → C) (x : ∀ i, homModule (R := R) (s i) (t i)),
      (∀ i, x i ∈ (grading (R := R) (s i) (t i)).piece (d i)) →
        f (fun i ↦ homInclusion (s i) (t i) (x i)) ∈ S)
    {y : Fin n → TotalHom R C} (hy : ∀ i, y i ∈ (totalGrading R C).piece (d i)) : f y ∈ S := by
  classical
  have e : y = fun i ↦ ∑ p ∈ (y i).support, homInclusion p.1 p.2 (homProjection p.1 p.2 (y i)) :=
    funext fun i ↦ eq_sum_support_homInclusion (y i)
  rw [e, MultilinearMap.map_sum_finset]
  exact Submodule.sum_mem _ fun p _ ↦
    h (fun i ↦ (p i).1) (fun i ↦ (p i).2) _ fun i ↦ homProjection_mem_piece (hy i) _ _

/-- A multilinear operation from the total module of morphisms of `C` to that of `C'` is
**path-compatible along** a map of objects `φ : C → C'` when it is an operation on composable
strings of morphisms.  Inputs are ordered `aₙ, …, a₁` with `aᵢ : Xᵢ₋₁ ⟶ Xᵢ`, as for
`TauCeti.GradedLinearQuiver.PathOperation`: the `i`-th input of a string `X : Fin (n + 1) → C`
runs from `X (n - 1 - i)` to `X (n - i)`.  A path-compatible operation sends such a composable
string to a morphism `φ X₀ ⟶ φ Xₙ`, and sends every string of morphisms which is not composable
to zero.

The operations of an `A∞` category on `C` are the path-compatible operations along `id`, and the
components of an `A∞` functor are path-compatible along its object map.  Since a multilinear map on
a direct sum is determined by its values on the summands, a path-compatible operation of positive
arity is determined by its values on composable strings (`IsPathCompatible.ext`).  In arity zero
there may be no composable string to constrain the operation: when `C` is empty, every nullary
operation is path-compatible. -/
structure IsPathCompatible {C' : Type u'} [GradedLinearQuiver.{u', v', w} R C'] (φ : C → C')
    {n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C) (TotalHom R
        C')) : Prop where
  /-- A composable string is sent to a morphism between the images of the endpoints of the
  string. -/
  mem_range_homInclusion (X : Fin (n + 1) → C)
      (x : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    f (fun i ↦ homInclusion _ _ (x i)) ∈
      LinearMap.range (homInclusion (R := R) (φ (X 0)) (φ (X (Fin.last n))))
  /-- A string in which the target of the `j`-th morphism is not the source of the `i`-th, for
  `j = i + 1`, is sent to zero. -/
  eq_zero_of_ne (s t : Fin n → C) (x : ∀ i, homModule (R := R) (s i) (t i)) (i j : Fin n)
      (hij : (j : ℕ) = i + 1) (hne : t j ≠ s i) :
    f (fun k ↦ homInclusion (s k) (t k) (x k)) = 0

/-- The zero operation is path-compatible along any map of objects. -/
theorem IsPathCompatible.zero {C' : Type u'} [GradedLinearQuiver.{u', v', w} R C'] {φ : C → C'}
    {n : ℕ} :
    IsPathCompatible φ (0 : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C)
      (TotalHom R C')) :=
  ⟨fun _ _ ↦ zero_mem _, fun _ _ _ _ _ _ _ ↦ rfl⟩

/-- Restrict a multilinear map to a composable string and project its value to the Hom module
between the images of the endpoints. No path-compatibility hypothesis is needed for projection. -/
noncomputable def _root_.MultilinearMap.restrictToPath {C' : Type u'}
    [GradedLinearQuiver.{u', v', w} R C'] {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C) (TotalHom R C'))
    (φ : C → C') (X : Fin (n + 1) → C) :
    MultilinearMap (RingHom.id R)
      (fun i : Fin n ↦ homModule (R := R) (X i.rev.castSucc) (X i.rev.succ))
      (homModule (R := R) (φ (X 0)) (φ (X (Fin.last n)))) :=
  (homProjection _ _).compMultilinearMap
    (f.compLinearMap fun i ↦ homInclusion (X i.rev.castSucc) (X i.rev.succ))

theorem _root_.MultilinearMap.restrictToPath_apply {C' : Type u'}
    [GradedLinearQuiver.{u', v', w} R C'] {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C) (TotalHom R C'))
    (φ : C → C') (X : Fin (n + 1) → C)
    (x : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    f.restrictToPath φ X x = homProjection (φ (X 0)) (φ (X (Fin.last n)))
      (f fun i ↦ homInclusion _ _ (x i)) := (rfl)

/-- Including a path restriction recovers the original total-module evaluation. -/
@[simp]
theorem IsPathCompatible.homInclusion_restrictToPath {C' : Type u'}
    [GradedLinearQuiver.{u', v', w} R C'] {φ : C → C'} {n : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C) (TotalHom R C')}
    (hf : IsPathCompatible φ f) (X : Fin (n + 1) → C)
    (x : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    homInclusion (φ (X 0)) (φ (X (Fin.last n))) (f.restrictToPath φ X x) =
      f (fun i ↦ homInclusion _ _ (x i)) := by
  rw [MultilinearMap.restrictToPath_apply]
  exact homInclusion_homProjection_of_mem_range (hf.mem_range_homInclusion X x)

/-- A string of morphisms in which the target of each morphism is the source of the one before it
comes from a string of objects. -/
private theorem exists_eq_of_chain {n : ℕ} (s t : Fin (n + 1) → C)
    (hst : ∀ j : Fin n, t j.succ = s j.castSucc) :
    ∃ X : Fin (n + 2) → C, s = (fun i ↦ X i.rev.castSucc) ∧ t = fun i ↦ X i.rev.succ := by
  obtain ⟨X, rfl, rfl⟩ :=
    Fin.exists_eq_tail_eq_init_of_tail_eq_init (s := s) (t := t) (funext hst)
  exact ⟨X ∘ Fin.rev, funext fun i ↦ by simp [Fin.rev_castSucc, Fin.tail_def],
    funext fun i ↦ by simp [Fin.rev_succ, Fin.init_def]⟩

/-- **Multilinear maps on the total module are controlled by strings of morphisms.** A
multilinear map of positive arity out of the total module of morphisms takes values in a
submodule `S` as soon as it sends every composable string into `S` and every string which is not
composable to zero. -/
theorem multilinearMap_apply_mem {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ TotalHom R C) M} {S : Submodule R M}
    (h : ∀ (X : Fin (n + 2) → C)
      (x : ∀ i : Fin (n + 1), homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)),
        f (fun i ↦ homInclusion _ _ (x i)) ∈ S)
    (h₀ : ∀ (s t : Fin (n + 1) → C) (x : ∀ i, homModule (R := R) (s i) (t i)) (i j : Fin (n + 1)),
      (j : ℕ) = i + 1 → t j ≠ s i → f (fun k ↦ homInclusion (s k) (t k) (x k)) = 0)
    (y : Fin (n + 1) → TotalHom R C) : f y ∈ S := by
  classical
  suffices key : ∀ (s t : Fin (n + 1) → C) (x : ∀ i, homModule (R := R) (s i) (t i)),
      f (fun i ↦ homInclusion (s i) (t i) (x i)) ∈ S by
    have hq : S.mkQ.compMultilinearMap f = 0 := by
      refine MultilinearMap.directSum_ext fun p ↦ MultilinearMap.ext fun x ↦ ?_
      have e (i : Fin (n + 1)) : DirectSum.lof R (C × C) (fun q ↦ homModule (R := R) q.1 q.2)
          (p i) = homInclusion (p i).1 (p i).2 := (homInclusion_eq_lof _ _).symm
      simpa [e] using key (fun i ↦ (p i).1) (fun i ↦ (p i).2) x
    simpa using MultilinearMap.congr_fun hq y
  intro s t x
  by_cases hst : ∀ j : Fin n, t j.succ = s j.castSucc
  · obtain ⟨X, rfl, rfl⟩ := exists_eq_of_chain s t hst
    exact h X x
  · obtain ⟨j, hj⟩ := not_forall.1 hst
    rw [h₀ s t x j.castSucc j.succ (by simp) hj]
    exact zero_mem S

/-- **Path-compatible operations are determined by their values on composable strings.**  The
arity is positive: an operation of arity zero is a single element, which no composable string
constrains when `C` has no objects. -/
theorem IsPathCompatible.ext {C' : Type u'} [GradedLinearQuiver.{u', v', w} R C'] {φ : C → C'}
    {n : ℕ} {f g : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ TotalHom R C) (TotalHom R
        C')}
    (hf : IsPathCompatible φ f) (hg : IsPathCompatible φ g)
    (h : ∀ (X : Fin (n + 2) → C)
      (x : ∀ i : Fin (n + 1), homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)),
        f (fun i ↦ homInclusion _ _ (x i)) = g fun i ↦ homInclusion _ _ (x i)) :
    f = g := by
  refine MultilinearMap.ext fun y ↦ sub_eq_zero.1 <| (Submodule.mem_bot R).1 <|
    multilinearMap_apply_mem (f := f - g) (fun X x ↦ by simp [h X x]) (fun s t x i j hij hne ↦ ?_) y
  simp [hf.eq_zero_of_ne s t x i j hij hne, hg.eq_zero_of_ne s t x i j hij hne]

/-- A path-compatible operation along `φ` sends a string of morphisms in which the target of each
morphism is the source of the one before it to a morphism from the image `φ a` of the source `a`
of its last morphism to the image `φ b` of the target `b` of its first.  This is
`IsPathCompatible.mem_range_homInclusion` for a string presented by the sources and targets of its
morphisms rather than by its objects. -/
theorem IsPathCompatible.mem_range_homInclusion_of_chain {C' : Type u'}
    [GradedLinearQuiver.{u', v', w} R C'] {φ : C → C'} {n : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ TotalHom R C) (TotalHom R C')}
    (hf : IsPathCompatible φ f) (s t : Fin (n + 1) → C) (x : ∀ i, homModule (R := R) (s i) (t i))
    (hst : ∀ j : Fin n, t j.succ = s j.castSucc) {a b : C} (ha : s (Fin.last n) = a)
    (hb : t 0 = b) :
    f (fun i ↦ homInclusion (s i) (t i) (x i)) ∈
      LinearMap.range (homInclusion (R := R) (φ a) (φ b)) := by
  subst ha hb
  obtain ⟨X, rfl, rfl⟩ := exists_eq_of_chain s t hst
  beta_reduce
  rw [Fin.rev_last, Fin.castSucc_zero, Fin.rev_zero, Fin.succ_last]
  exact hf.mem_range_homInclusion X x

/-- **Path compatibility can be tested on homogeneous morphisms.** -/
theorem isPathCompatible_of_homogeneous {C' : Type u'} [GradedLinearQuiver.{u', v', w} R C']
    {φ : C → C'} {n : ℕ} {f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C)
        (TotalHom R C')}
    (mem_range : ∀ (X : Fin (n + 1) → C)
      (x : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) (d : Fin n → ℤ),
      (∀ i, x i ∈ (grading (R := R) (X i.rev.castSucc) (X i.rev.succ)).piece (d i)) →
        f (fun i ↦ homInclusion _ _ (x i)) ∈
          LinearMap.range (homInclusion (R := R) (φ (X 0)) (φ (X (Fin.last n)))))
    (eq_zero : ∀ (s t : Fin n → C) (x : ∀ i, homModule (R := R) (s i) (t i)) (d : Fin n → ℤ),
      (∀ i, x i ∈ (grading (R := R) (s i) (t i)).piece (d i)) → ∀ i j : Fin n,
        (j : ℕ) = i + 1 → t j ≠ s i → f (fun k ↦ homInclusion (s k) (t k) (x k)) = 0) :
    IsPathCompatible φ f where
  mem_range_homInclusion X x :=
    InternalGrading.multilinearMap_apply_mem
      (fun i ↦ grading (R := R) (X i.rev.castSucc) (X i.rev.succ))
      (f := f.compLinearMap fun i ↦ homInclusion (X i.rev.castSucc) (X i.rev.succ))
      (fun d x hx ↦ mem_range X x d hx) x
  eq_zero_of_ne s t x i j hij hne :=
    (Submodule.mem_bot R).1 <| InternalGrading.multilinearMap_apply_mem
      (fun k ↦ grading (R := R) (s k) (t k))
      (f := f.compLinearMap fun k ↦ homInclusion (s k) (t k))
      (fun d x hx ↦ (Submodule.mem_bot R).2 (eq_zero s t x d hx i j hij hne)) x

/-- Twisting the inputs of a path-compatible operation by Koszul twists of the total grading
leaves it path-compatible, since the twists act on each hom module separately. -/
theorem IsPathCompatible.compLinearMap_koszulTwist {C' : Type u'}
    [GradedLinearQuiver.{u', v', w} R C'] {φ : C → C'} {n : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C) (TotalHom R C')}
    (hf : IsPathCompatible φ f) (q : Fin n → ℤ) :
    IsPathCompatible φ (f.compLinearMap fun i ↦ (totalGrading R C).koszulTwist (q i)) where
  mem_range_homInclusion X x := by
    simpa only [MultilinearMap.compLinearMap_apply, koszulTwist_homInclusion] using
      hf.mem_range_homInclusion X fun i ↦ (grading (R := R) _ _).koszulTwist (q i) (x i)
  eq_zero_of_ne s t x i j hij hne := by
    simpa only [MultilinearMap.compLinearMap_apply, koszulTwist_homInclusion] using
      hf.eq_zero_of_ne s t (fun k ↦ (grading (R := R) _ _).koszulTwist (q k) (x k)) i j hij hne

end CommRing

end TauCeti.GradedLinearQuiver

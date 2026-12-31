/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.TotalHom
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.Trivial

/-!
# Additive enlargement of a graded linear quiver

Following Koenig–Külshammer–Ovsienko, §5.1, take arbitrary families of multiplicity modules
as objects. The morphism module is `⨁ (i,j), Hom(X i, Y j) ⊗ A(i,j)`. The multiplicity maps
have degree zero, so the grading comes from the original morphisms. Only finitely many
components of each morphism are nonzero.

This graded linear quiver underlies `TauCeti.AInfinityCategory.additiveEnlargement`,
the additive step in constructing one-sided twisted objects.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti.GradedLinearQuiver

universe u v w z

/-- Multiplicity modules indexed by the objects of `C`. Over a field these are families of
vector spaces, or equivalently modules over the discrete linear category on `C`. -/
@[ext]
structure AdditiveEnlargement (R : Type w) [CommRing R] (C : Type u) where
  /-- The multiplicity of each object. -/
  obj : C → ModuleCat.{z} R

namespace AdditiveEnlargement

noncomputable section

variable {R : Type w} [CommRing R] {C : Type u}

variable [GradedLinearQuiver.{u, v, w} R C]

/-- The summand indexed by `(i,j)` of the morphisms from `X` to `Y`. -/
abbrev Component (X Y : AdditiveEnlargement.{u, w, z} R C) (p : C × C) :=
  (X.obj p.1 →ₗ[R] Y.obj p.2) ⊗[R] homModule (R := R) p.1 p.2

/-- The grading of a component is concentrated on its second factor. -/
def componentGrading (X Y : AdditiveEnlargement.{u, w, z} R C) (p : C × C) :
    InternalGrading R (Component X Y p) ℤ :=
  (InternalGrading.ofDecomposition (trivialGrading R (X.obj p.1 →ₗ[R] Y.obj p.2))).tensorProduct
    (grading (R := R) p.1 p.2)

/-- Morphisms are finite sums of tensor components, graded componentwise. -/
instance : GradedLinearQuiver R (AdditiveEnlargement.{u, w, z} R C) where
  homModule X Y := ModuleCat.of R (⨁ p, Component X Y p)
  grading X Y := InternalGrading.directSum (componentGrading X Y)

/-- The morphism module is the direct sum over pairs of indices. -/
theorem homModule_eq (X Y : AdditiveEnlargement.{u, w, z} R C) :
    homModule (R := R) X Y = ModuleCat.of R (⨁ p, Component X Y p) := (rfl)

/-- The grading of a morphism is the direct sum of the component gradings. -/
theorem grading_eq (X Y : AdditiveEnlargement.{u, w, z} R C) :
    grading (R := R) X Y = InternalGrading.directSum (componentGrading X Y) := (rfl)

/-- Include a single component in the morphism module. -/
def inclusion (X Y : AdditiveEnlargement.{u, w, z} R C) (i j : C) :
    Component X Y (i, j) →ₗ[R] homModule (R := R) X Y :=
  letI := Classical.decEq C
  DirectSum.lof R _ (Component X Y) (i, j)

/-- The component inclusion is the canonical map into the direct sum. -/
theorem inclusion_eq_lof [DecidableEq C] (X Y : AdditiveEnlargement.{u, w, z} R C) (i j : C) :
    inclusion X Y i j = DirectSum.lof R _ (Component X Y) (i, j) := by
  rw [inclusion]
  congr
  exact Subsingleton.elim _ _

/-- Read a component of a morphism. -/
def projection (X Y : AdditiveEnlargement.{u, w, z} R C) (i j : C) :
    homModule (R := R) X Y →ₗ[R] Component X Y (i, j) :=
  DirectSum.component R _ (Component X Y) (i, j)

variable (X Y : AdditiveEnlargement.{u, w, z} R C)

/-- Projection reads the corresponding direct sum component. -/
theorem projection_eq_component (i j : C) :
    projection X Y i j = DirectSum.component R _ (Component X Y) (i, j) := (rfl)

-- Both `show` terms expose the direct sum underlying `homModule X Y` by definition.
-- The support and `DirectSum.sum_support_of` need this unbundled type.
open scoped Classical in
/-- A morphism is the sum of its finitely many nonzero components. -/
theorem sum_support_inclusion_projection (x : homModule (R := R) X Y) :
    (∑ p ∈ (show ⨁ p, Component X Y p from x).support,
      inclusion X Y p.1 p.2 (projection X Y p.1 p.2 x)) = x := by
  simp only [inclusion_eq_lof, projection_eq_component]
  exact DirectSum.sum_support_of (show ⨁ p, Component X Y p from x)

/-- Reading an included component returns its value. -/
@[simp]
theorem projection_inclusion (i j : C) (b : Component X Y (i, j)) :
    projection X Y i j (inclusion X Y i j b) = b := by
  classical
  rw [inclusion_eq_lof, projection, DirectSum.component.lof_self]

/-- Every other component is zero. -/
@[simp]
theorem projection_inclusion_of_ne {i j k l : C} (h : (i, j) ≠ (k, l))
    (b : Component X Y (i, j)) : projection X Y k l (inclusion X Y i j b) = 0 := by
  classical
  rw [inclusion_eq_lof, projection]
  exact (DirectSum.component.of R (k, l) (i, j) b).trans (dite_eq_right h)

/-- Component inclusions are injective. -/
theorem inclusion_injective (i j : C) : Function.Injective (inclusion X Y i j) :=
  Function.LeftInverse.injective (projection_inclusion X Y i j)

/-- Components determine a morphism. -/
theorem hom_ext {x y : homModule (R := R) X Y}
    (h : ∀ i j, projection X Y i j x = projection X Y i j y) : x = y :=
  DirectSum.ext_component R fun p ↦ h p.1 p.2

/-- A component carries the tensor grading with the multiplicity maps in degree zero. -/
theorem componentGrading_def (p : C × C) :
    componentGrading X Y p =
      (InternalGrading.ofDecomposition
        (trivialGrading R (X.obj p.1 →ₗ[R] Y.obj p.2))).tensorProduct
          (grading (R := R) p.1 p.2) := (rfl)

/-- A morphism has degree `n` exactly when each component does. -/
theorem mem_piece_iff (n : ℤ) (x : homModule (R := R) X Y) :
    x ∈ (grading (R := R) X Y).piece n ↔
      ∀ i j, projection X Y i j x ∈ (componentGrading X Y (i, j)).piece n := by
  rw [grading_eq, InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
  exact ⟨fun h i j ↦ h (i, j), fun h p ↦ h p.1 p.2⟩

/-- Inclusion preserves and reflects degrees. -/
@[simp]
theorem inclusion_mem_piece_iff (i j : C) (b : Component X Y (i, j)) (n : ℤ) :
    inclusion X Y i j b ∈ (grading (R := R) X Y).piece n ↔
      b ∈ (componentGrading X Y (i, j)).piece n := by
  classical
  constructor
  · intro h
    simpa using (mem_piece_iff X Y n _).mp h i j
  · intro h
    rw [inclusion_eq_lof, grading_eq, InternalGrading.directSum_piece]
    exact InternalGrading.lof_mem_directSumPiece _ _ _ ⟨b, h⟩

/-- An elementary tensor has the degree of its morphism factor. -/
theorem tmul_mem_componentGrading_piece {i j : C} (f : X.obj i →ₗ[R] Y.obj j)
    {a : homModule (R := R) i j} {n : ℤ} (ha : a ∈ (grading (R := R) i j).piece n) :
    f ⊗ₜ[R] a ∈ (componentGrading X Y (i, j)).piece n := by
  rw [componentGrading_def]
  simpa using InternalGrading.tmul_mem_tensorProduct
    (InternalGrading.ofDecomposition (trivialGrading R (X.obj i →ₗ[R] Y.obj j)))
    (grading (R := R) i j) (show f ∈
      (InternalGrading.ofDecomposition (trivialGrading R (X.obj i →ₗ[R] Y.obj j))).piece 0 by
        simp [InternalGrading.ofDecomposition_piece]) ha

/-- Test containment of a homogeneous component on homogeneous elementary tensors. -/
theorem componentGrading_piece_le {i j : C} {n : ℤ} {U : Submodule R (Component X Y (i, j))}
    (h : ∀ (f : X.obj i →ₗ[R] Y.obj j) (a : homModule (R := R) i j),
      a ∈ (grading (R := R) i j).piece n → f ⊗ₜ[R] a ∈ U) :
    (componentGrading X Y (i, j)).piece n ≤ U := by
  rw [componentGrading_def]
  refine InternalGrading.tensorProduct_piece_le_of_add_eq _ _ ?_
  intro r s hrs f hf a ha
  rw [InternalGrading.ofDecomposition_piece, mem_trivialGrading_iff] at hf
  rcases hf with rfl | rfl
  · rw [zero_add] at hrs
    subst s
    exact h f a ha
  · simp

/-- An elementary tensor has the degree of its morphism factor. -/
theorem inclusion_tmul_mem_piece {i j : C} (f : X.obj i →ₗ[R] Y.obj j)
    {a : homModule (R := R) i j} {n : ℤ} (ha : a ∈ (grading (R := R) i j).piece n) :
    inclusion X Y i j (f ⊗ₜ[R] a) ∈ (grading (R := R) X Y).piece n := by
  exact (inclusion_mem_piece_iff X Y _ _ _ _).mpr (tmul_mem_componentGrading_piece X Y f ha)

/-- Induct on a degree-`n` morphism by adding elementary tensors of that degree. -/
@[elab_as_elim]
theorem grading_piece_induction {n : ℤ} {P : homModule (R := R) X Y → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (tmul : ∀ i j (f : X.obj i →ₗ[R] Y.obj j) (a : homModule (R := R) i j),
      a ∈ (grading (R := R) i j).piece n → P (inclusion X Y i j (f ⊗ₜ[R] a)))
    {x : homModule (R := R) X Y} (hx : x ∈ (grading (R := R) X Y).piece n) : P x := by
  classical
  let U : Submodule R (homModule (R := R) X Y) :=
    { carrier := {y | ∀ c : R, P (c • y)}
      zero_mem' := fun c ↦ by simpa using zero
      add_mem' := fun {y z} hy hz c ↦ by rw [smul_add]; exact add _ _ (hy c) (hz c)
      smul_mem' := fun c _ hy d ↦ by rw [smul_smul]; exact hy _ }
  rw [← sum_support_inclusion_projection X Y x]
  refine Finset.sum_induction _ P add zero fun ⟨i, j⟩ _ ↦ ?_
  have h : (componentGrading X Y (i, j)).piece n ≤ U.comap (inclusion X Y i j) := by
    refine componentGrading_piece_le X Y fun f a ha c ↦ ?_
    rw [← map_smul, TensorProduct.smul_tmul']
    exact tmul i j _ a ha
  have hy : ∀ c : R, P (c • inclusion X Y i j (projection X Y i j x)) :=
    h ((mem_piece_iff X Y n x).mp hx i j)
  simpa using hy 1

/-- Induct on a morphism by adding elementary tensors in individual components. -/
@[elab_as_elim]
theorem hom_induction_on {P : homModule (R := R) X Y → Prop} (x : homModule (R := R) X Y)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (tmul : ∀ i j (f : X.obj i →ₗ[R] Y.obj j) (a : homModule (R := R) i j),
      P (inclusion X Y i j (f ⊗ₜ[R] a))) : P x := by
  classical
  -- Expose the direct sum underlying the bundled hom module for DirectSum.induction_on.
  change ⨁ p, Component X Y p at x
  induction x using DirectSum.induction_on with
  | zero => exact zero
  | add x y h k => exact add x y h k
  | of p b =>
    obtain ⟨i, j⟩ := p
    suffices h : P (inclusion X Y i j b) by
      rwa [inclusion_eq_lof, DirectSum.lof_eq_of] at h
    induction b using TensorProduct.inductionOn with
    | add x y h k => rw [map_add]; exact add _ _ h k
    | tmul f a => exact tmul i j f a

section

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- Assemble a linear map out of the morphism module from its component maps. -/
def lift (φ : ∀ i j, Component X Y (i, j) →ₗ[R] N) :
    homModule (R := R) X Y →ₗ[R] N := by
  classical
  exact DirectSum.toModule R (C × C) N (M := Component X Y) fun p ↦ φ p.1 p.2

/-- The assembled map restricts to the prescribed component map. -/
@[simp]
theorem lift_inclusion (φ : ∀ i j, Component X Y (i, j) →ₗ[R] N) (i j : C)
    (b : Component X Y (i, j)) : lift X Y φ (inclusion X Y i j b) = φ i j b := by
  classical
  rw [lift, inclusion_eq_lof, DirectSum.toModule_lof]

/-- Linear maps out of a morphism module agree if they agree on included pure tensors. -/
theorem hom_linearMap_ext {φ ψ : homModule (R := R) X Y →ₗ[R] N}
    (h : ∀ i j (f : X.obj i →ₗ[R] Y.obj j) (a : homModule (R := R) i j),
      φ (inclusion X Y i j (f ⊗ₜ[R] a)) = ψ (inclusion X Y i j (f ⊗ₜ[R] a))) : φ = ψ := by
  apply LinearMap.ext
  intro x
  induction x using hom_induction_on X Y with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul i j f a => exact h i j f a

end

/-- Every morphism is a linear combination of elementary tensors in individual components. -/
theorem mem_span_inclusion_tmul (X Y : AdditiveEnlargement.{u, w, z} R C)
    (x : homModule (R := R) X Y) :
    x ∈ Submodule.span R {y | ∃ (i j : C) (f : X.obj i →ₗ[R] Y.obj j)
      (a : homModule (R := R) i j), inclusion X Y i j (f ⊗ₜ[R] a) = y} := by
  refine hom_induction_on X Y x (Submodule.zero_mem _) (fun _ _ ↦ Submodule.add_mem _) ?_
  exact fun i j f a ↦ Submodule.subset_span ⟨i, j, f, a, rfl⟩

end

end AdditiveEnlargement

end TauCeti.GradedLinearQuiver

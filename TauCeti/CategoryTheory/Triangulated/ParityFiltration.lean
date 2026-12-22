/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.Algebra.DirectSum.FiniteSupport

/-!
# Cohomology of an object filtered by pieces in degrees of one parity

Let `0 = X₀ ⟶ X₁ ⟶ ⋯ ⟶ X_N` be a finite filtration in a pretriangulated category, with
distinguished triangles `Xⱼ ⟶ Xⱼ₊₁ ⟶ grⱼ ⟶ Xⱼ⟦1⟧`, and let `F` be a homological functor. Write
`Hⁿ` for `F.shift n`. If the cohomology of all pieces `grⱼ` lies in degrees of one common parity,
the connecting maps `Hⁿ(grⱼ) ⟶ Hⁿ⁺¹(Xⱼ)` vanish. So the objects `Hⁿ(Xⱼ)` form a filtration of
`Hⁿ(X_N)` by subobjects, with successive quotients `Hⁿ(grⱼ)`. If these are finitely generated
projective modules, so is `Hⁿ(X_N)`; no canonical splitting of the filtration is claimed.

This is the argument that the total cohomology of a sheaf on an affine Grassmannian is finite
projective, when its constant terms have finite projective cohomology in degrees of one parity.

The parity hypothesis is needed: the cone of `2 : ℤ ⟶ ℤ` is filtered by the pieces `ℤ` and `ℤ⟦1⟧`,
and its cohomology in degree `0` is `ℤ/2`. The results in an abelian category need less than
parity: of two consecutive degrees, one carries no cohomology of any piece.

## Main results

* `CategoryTheory.Functor.homologySequence_shortExact_iff`: the long exact sequence of a triangle
  gives a short exact sequence in degree `n` if and only if the two adjacent connecting maps are
  zero.
* `CategoryTheory.Functor.isZero_shift_obj_of_filtration`: the cohomology of a filtered object is
  zero in each degree in which the cohomology of all pieces is zero.
* `CategoryTheory.Functor.isZero_shift_or_isZero_shift_of_parity`: the parity hypothesis implies
  the hypothesis on consecutive degrees.
* `CategoryTheory.Functor.homologySequenceδ_eq_zero_of_filtration`: the connecting maps vanish.
* `CategoryTheory.Functor.homologySequence_shortExact_of_filtration` and
  `CategoryTheory.Functor.mono_shift_map_of_filtration`: the induced filtration on cohomology and
  its successive quotients.
* `CategoryTheory.Functor.prop_shift_obj_of_filtration`: a property of objects that is closed under
  extensions passes from the cohomology of the pieces to the cohomology of the filtered object.
* `CategoryTheory.Functor.finiteProjectiveModules_shift_obj_of_parity` and
  `CategoryTheory.Functor.finiteProjectiveModules_directSum_shift_obj_of_parity`: finite
  projectivity of the cohomology in each degree, and of the total cohomology.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VI.7.
-/

public section

open CategoryTheory Limits Pretriangulated
open scoped DirectSum

universe u

namespace CategoryTheory.Functor

/-- If the cohomology of all objects `Y j` is concentrated in degrees congruent to `ε` modulo two,
then in one of two consecutive degrees the cohomology of all objects `Y j` is zero. -/
theorem isZero_shift_or_isZero_shift_of_parity {D A : Type*} [Category* D] [HasShift D ℤ]
    [Category* A] (F : D ⥤ A) [F.ShiftSequence ℤ] {ι : Type*} {Y : ι → D} {ε : ℤ}
    (hY : ∀ j n, Odd (n - ε) → IsZero ((F.shift n).obj (Y j)))
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (∀ j, IsZero ((F.shift n₀).obj (Y j))) ∨ ∀ j, IsZero ((F.shift n₁).obj (Y j)) := by
  rcases Int.even_or_odd (n₀ - ε) with h₀ | h₀
  · exact .inr fun j ↦ hY j n₁ (by rw [← h, add_sub_right_comm]; exact h₀.add_one)
  · exact .inl fun j ↦ hY j n₀ h₀

variable {D A : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Category* A] [Abelian A]

/-- For a distinguished triangle `T` and a homological functor `F`, the sequence
`0 ⟶ Hⁿ(T.obj₁) ⟶ Hⁿ(T.obj₂) ⟶ Hⁿ(T.obj₃) ⟶ 0` is short exact if and only if the connecting maps
that enter `Hⁿ(T.obj₁)` and leave `Hⁿ(T.obj₃)` are zero. -/
theorem homologySequence_shortExact_iff (F : D ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]
    (T : Triangle D) (hT : T ∈ distTriang D) (n₀ n₁ n₂ : ℤ) (h₀₁ : n₀ + 1 = n₁)
    (h₁₂ : n₁ + 1 = n₂) :
    (ShortComplex.mk _ _ (F.homologySequence_comp T hT n₁)).ShortExact ↔
      F.homologySequenceδ T n₀ n₁ h₀₁ = 0 ∧ F.homologySequenceδ T n₁ n₂ h₁₂ = 0 := by
  rw [← F.homologySequence_mono_shift_map_mor₁_iff T hT,
    ← F.homologySequence_epi_shift_map_mor₂_iff T hT]
  exact ⟨fun h ↦ ⟨h.mono_f, h.epi_g⟩, fun h ↦
    { exact := F.homologySequence_exact₂ T hT n₁, mono_f := h.1, epi_g := h.2 }⟩

section Filtration

-- `F` comes first, so that dot notation does not take it for the functor `X`.
variable (F : D ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]
  {N : ℕ} {X : ComposableArrows D N} {gr : Fin N → D}
  {p : ∀ j : Fin N, X.obj j.succ ⟶ gr j} {d : ∀ j : Fin N, gr j ⟶ (X.obj j.castSucc)⟦(1 : ℤ)⟧}
  (hX : ∀ j : Fin N,
    Triangle.mk (X.map (homOfLE j.castSucc_le_succ)) (p j) (d j) ∈ distTriang D)
  (h0 : IsZero (X.obj 0))

include hX h0

/-- Let `X` be a finite filtration that starts at zero, with pieces `gr j`. If the cohomology of
all pieces is zero in degree `n`, so is the cohomology of each step of the filtration. -/
theorem isZero_shift_obj_of_filtration {n : ℤ} (hgr : ∀ j, IsZero ((F.shift n).obj (gr j)))
    (i : Fin (N + 1)) : IsZero ((F.shift n).obj (X.obj i)) := by
  induction i using Fin.induction with
  | zero => exact (F.shift n).map_isZero h0
  | succ j ih =>
    exact (F.homologySequence_exact₂ _ (hX j) n).isZero_of_both_zeros
      (ih.eq_of_src _ _) ((hgr j).eq_of_tgt _ _)

/-- The connecting maps `Hⁿ(gr j) ⟶ Hⁿ⁺¹(X j)` of a finite filtration are zero, if the cohomology
of all pieces is zero in degree `n` or the cohomology of all pieces is zero in degree `n + 1`. -/
theorem homologySequenceδ_eq_zero_of_filtration (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (hgr : (∀ j, IsZero ((F.shift n₀).obj (gr j))) ∨ ∀ j, IsZero ((F.shift n₁).obj (gr j)))
    (j : Fin N) :
    F.homologySequenceδ (Triangle.mk (X.map (homOfLE j.castSucc_le_succ)) (p j) (d j))
      n₀ n₁ h = 0 := by
  rcases hgr with hgr | hgr
  · exact (hgr j).eq_of_src _ _
  · exact (F.isZero_shift_obj_of_filtration hX h0 hgr j.castSucc).eq_of_tgt _ _

/-- The successive quotients of the filtration on cohomology are the cohomology objects of the
pieces: `0 ⟶ Hⁿ(X j) ⟶ Hⁿ(X (j + 1)) ⟶ Hⁿ(gr j) ⟶ 0` is short exact, if of the degrees `n - 1` and
`n`, and of the degrees `n` and `n + 1`, one carries no cohomology of any piece. -/
theorem homologySequence_shortExact_of_filtration (n₀ n₁ n₂ : ℤ) (h₀₁ : n₀ + 1 = n₁)
    (h₁₂ : n₁ + 1 = n₂)
    (hgr₀₁ : (∀ j, IsZero ((F.shift n₀).obj (gr j))) ∨ ∀ j, IsZero ((F.shift n₁).obj (gr j)))
    (hgr₁₂ : (∀ j, IsZero ((F.shift n₁).obj (gr j))) ∨ ∀ j, IsZero ((F.shift n₂).obj (gr j)))
    (j : Fin N) :
    (ShortComplex.mk _ _ (F.homologySequence_comp _ (hX j) n₁)).ShortExact :=
  (F.homologySequence_shortExact_iff _ (hX j) n₀ n₁ n₂ h₀₁ h₁₂).2
    ⟨F.homologySequenceδ_eq_zero_of_filtration hX h0 n₀ n₁ h₀₁ hgr₀₁ j,
      F.homologySequenceδ_eq_zero_of_filtration hX h0 n₁ n₂ h₁₂ hgr₁₂ j⟩

/-- The maps `Hⁿ(X i) ⟶ Hⁿ(X k)` of a finite filtration are monomorphisms, if of the degrees
`n - 1` and `n` one carries no cohomology of any piece. For the last index `k`, the objects
`Hⁿ(X i)` are therefore subobjects of the cohomology of the filtered object. -/
theorem mono_shift_map_of_filtration (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (hgr : (∀ j, IsZero ((F.shift n₀).obj (gr j))) ∨ ∀ j, IsZero ((F.shift n₁).obj (gr j)))
    {i k : Fin (N + 1)} (f : i ⟶ k) : Mono ((F.shift n₁).map (X.map f)) := by
  induction k using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := Fin.le_zero_iff.1 (leOfHom f)
    rw [Subsingleton.elim f (𝟙 _), X.map_id, Functor.map_id]
    infer_instance
  | succ k ih =>
    rcases (leOfHom f).eq_or_lt with rfl | hik
    · rw [Subsingleton.elim f (𝟙 _), X.map_id, Functor.map_id]
      infer_instance
    · have := ih (homOfLE (Fin.le_castSucc_iff.2 hik))
      have : Mono ((F.shift n₁).map (X.map (homOfLE k.castSucc_le_succ))) :=
        (F.homologySequence_mono_shift_map_mor₁_iff _ (hX k) n₀ n₁ h).2
          (F.homologySequenceδ_eq_zero_of_filtration hX h0 n₀ n₁ h hgr k)
      rw [Subsingleton.elim f (homOfLE (Fin.le_castSucc_iff.2 hik) ≫ homOfLE k.castSucc_le_succ),
        X.map_comp, Functor.map_comp]
      infer_instance

/-- Let `Q` be a property of objects that contains zero and is closed under isomorphisms and
extensions. If `Q` holds for the cohomology of all pieces in degree `n`, it holds for the
cohomology of each step of the filtration in degree `n`, if of the degrees `n - 1` and `n`, and of
the degrees `n` and `n + 1`, one carries no cohomology of any piece. -/
theorem prop_shift_obj_of_filtration (Q : ObjectProperty A) [Q.ContainsZero]
    [Q.IsClosedUnderIsomorphisms] [Q.IsClosedUnderExtensions] (n₀ n₁ n₂ : ℤ)
    (h₀₁ : n₀ + 1 = n₁) (h₁₂ : n₁ + 1 = n₂)
    (hgr₀₁ : (∀ j, IsZero ((F.shift n₀).obj (gr j))) ∨ ∀ j, IsZero ((F.shift n₁).obj (gr j)))
    (hgr₁₂ : (∀ j, IsZero ((F.shift n₁).obj (gr j))) ∨ ∀ j, IsZero ((F.shift n₂).obj (gr j)))
    (hQ : ∀ j, Q ((F.shift n₁).obj (gr j))) (i : Fin (N + 1)) :
    Q ((F.shift n₁).obj (X.obj i)) := by
  induction i using Fin.induction with
  | zero => exact Q.prop_of_isZero ((F.shift n₁).map_isZero h0)
  | succ j ih =>
    exact Q.prop_X₂_of_shortExact
      (F.homologySequence_shortExact_of_filtration hX h0 n₀ n₁ n₂ h₀₁ h₁₂ hgr₀₁ hgr₁₂ j) ih (hQ j)

end Filtration

section Module

variable {R : Type u} [Ring R] (F : D ⥤ ModuleCat.{u} R) [F.IsHomological] [F.ShiftSequence ℤ]
  {N : ℕ} {X : ComposableArrows D N} {gr : Fin N → D}
  {p : ∀ j : Fin N, X.obj j.succ ⟶ gr j} {d : ∀ j : Fin N, gr j ⟶ (X.obj j.castSucc)⟦(1 : ℤ)⟧}
  (hX : ∀ j : Fin N,
    Triangle.mk (X.map (homOfLE j.castSucc_le_succ)) (p j) (d j) ∈ distTriang D)
  (h0 : IsZero (X.obj 0)) {ε : ℤ}
  (hε : ∀ j n, Odd (n - ε) → IsZero ((F.shift n).obj (gr j)))
  (hproj : ∀ j n, TauCeti.finiteProjectiveModules R ((F.shift n).obj (gr j)))

include hX h0 hε hproj

/-- If the pieces of a finite filtration that starts at zero have finitely generated projective
cohomology in degrees of one common parity, then the cohomology of each step of the filtration, in
particular of the filtered object, is finitely generated and projective in every degree. -/
theorem finiteProjectiveModules_shift_obj_of_parity (n : ℤ) (i : Fin (N + 1)) :
    TauCeti.finiteProjectiveModules R ((F.shift n).obj (X.obj i)) :=
  F.prop_shift_obj_of_filtration hX h0 _ (n - 1) n (n + 1) (sub_add_cancel n 1) rfl
    (F.isZero_shift_or_isZero_shift_of_parity hε _ _ (sub_add_cancel n 1))
    (F.isZero_shift_or_isZero_shift_of_parity hε _ _ rfl) (hproj · n) i

/-- If the pieces of a finite filtration that starts at zero have finitely generated projective
cohomology in finitely many degrees of one common parity, then the total cohomology `⨁ n, Hⁿ` of
each step of the filtration, in particular of the filtered object, is finitely generated and
projective. -/
theorem finiteProjectiveModules_directSum_shift_obj_of_parity
    (hfin : ∀ j, {n : ℤ | ¬ IsZero ((F.shift n).obj (gr j))}.Finite) (i : Fin (N + 1)) :
    TauCeti.finiteProjectiveModules R
      (ModuleCat.of R (⨁ n : ℤ, (F.shift n).obj (X.obj i))) := by
  have h n := TauCeti.finiteProjectiveModules_iff.1
    (F.finiteProjectiveModules_shift_obj_of_parity hX h0 hε hproj n i)
  have (n : ℤ) : Module.Finite R ((F.shift n).obj (X.obj i)) := (h n).1
  have (n : ℤ) : Module.Projective R ((F.shift n).obj (X.obj i)) := (h n).2
  refine TauCeti.finiteProjectiveModules_iff.2 ⟨?_, inferInstance⟩
  refine TauCeti.DirectSum.finite_of_subsingleton_notMem _
    (Set.finite_iUnion hfin).toFinset fun n hn ↦ ?_
  refine ModuleCat.subsingleton_of_isZero (F.isZero_shift_obj_of_filtration hX h0 (fun j ↦ ?_) i)
  by_contra hj
  exact hn ((Set.finite_iUnion hfin).mem_toFinset.2 (Set.mem_iUnion.2 ⟨j, hj⟩))

end Module

end CategoryTheory.Functor

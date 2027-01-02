/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Mixed.Complex
public import TauCeti.AlgebraicGeometry.AffineSpace.Homotopy
public import TauCeti.AlgebraicTopology.CubicalModule.Homotopy
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.Basic

/-!
# The cube axis of the mixed cycle complex

Let `X` be a scheme locally of finite type over a field. The mixed cycle complex of `X` is the total
complex of the bicomplex of cycles on the products `X × □ⁿ × Δᵐ` in good position with respect to
all faces, normalized in the direction of the cube. We show that the inclusion
`Chow.cubicalAxisι` of the cube axis `m = 0`, which is the complex of cubical cycles computing the
higher Chow groups of `X`, is a quasi-isomorphism, with integral coefficients
(`Chow.quasiIso_cubicalAxisι`).

It is enough that the degeneracies `σ₀` from simplex degree `m` to simplex degree `m + 1` are
homotopy equivalences of normalized cubical complexes: then the rows of the bicomplex are constant
up to quasi-isomorphism. The face `d₀` is a retraction of `σ₀`, and `σ₀ d₀` is homotopic to the
identity by the algebraic homotopy `AlgebraicGeometry.AffineSpace.mergeHomotopy` of the simplex,
which moves the vertex `0` to the vertex `1`. Pulling a cycle back along this homotopy adds a
coordinate to the cube. So it is a cubical homotopy, once we know that it preserves admissibility.
No cycle has to be moved for this. On a face of the simplex not containing the vertex `0` the
homotopy is constant. On a face containing it, the inverse image of a cycle is its inverse image
under a map of simplices followed by the homotopy `AlgebraicGeometry.AffineSpace.faceHomotopy`
between two faces, whose positive-dimensional fibres lie over a face of codimension two.

The equation `t₀` of the face opposite to the vertex `0` pulls back to `-(s - 1) t₀`, where `s` is
the homotopy parameter. So the inverse image of this face consists of the face `s = 1` and of a
second divisor, which contains no component of the cycles involved because they are admissible. This
gives the equality of cycles, and not only of their supports, at the end of the homotopy.

## Main declarations

* `Chow.IsAdmissibleMixedSupport.preimage_cubeHomotopy_mergeHomotopy`: the homotopy preserves
  admissible supports;
* `Chow.mixedMergeHomotopy`: the pullback of mixed cycles along the homotopy, and its faces;
* `Chow.mixedCycleModuleHomotopy`: the cubical homotopy from the identity to `σ₀ d₀`;
* `Chow.mixedCycleModuleHomotopyEquiv`: the homotopy equivalence `σ₀` of normalized complexes;
* `Chow.quasiIso_cubicalAxisι`: the inclusion of the cube axis is a quasi-isomorphism.

## References

* J. I. Burgos Gil, E. Feliu and Y. Takeda,
  [*On Goncharov's regulator and higher arithmetic Chow groups*](https://arxiv.org/abs/0909.5296),
  §6.4.
* M. Levine, *Bloch's higher Chow groups revisited*, Astérisque 226 (1994), 235–320, §4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace
open scoped Simplicial

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} {j : ℤ} {l m n : ℕ}

section Support

variable [IsLocallyNoetherian X]

namespace IsAdmissibleMixedSupport

/-- The bound on dimensions, for the whole cube, in
`Chow.IsAdmissibleMixedSupport.isAdmissibleCubeSupport_preimage_cubeHomotopy_faceHomotopy`. -/
private lemma exists_height_le_of_cubeHomotopy_faceHomotopy_mem
    {W : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin (l + 1)); X))}
    (hW : IsAdmissibleMixedSupport X j n (l + 1) W)
    {y : 𝔸(ULift.{u} (Fin (n + 1)); 𝔸(ULift.{u} (Fin l); X))}
    (hy : cubeHomotopy n (faceHomotopy X l) y ∈ W) :
    ∃ b : ℕ, height y ≤ b ∧ (b : ℤ) ≤ j + l + (n + 1 : ℕ) := by
  obtain h | ⟨h, ⟨w, hw⟩, hz⟩ := height_le_height_cubeHomotopy_faceHomotopy_or y
  · obtain ⟨b, hb, hj⟩ := hW.isAdmissibleCubeSupport.exists_height_le hy
    exact ⟨b, h.trans hb, by push_cast at hj ⊢; omega⟩
  -- The point lies over the face of codimension two opposite to the vertices `0` and `1`.
  have hw₀ := mem_range_map_simplexMap_succAbove_iff.mp hz
  rw [← hw, ← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top,
    map_simplexMap_appTop_mixedSimplexCoord_of_iff (j := 0) _
      fun i ↦ Fin.succAbove_eq_zero_iff one_ne_zero] at hw₀
  cases l with
  | zero =>
    have h1 : simplexCoord X 0 0 = 1 := by simpa using sum_simplexCoord X 0
    rw [mixedSimplexCoord_def, h1, map_one, Scheme.basicOpen_of_isUnit _ isUnit_one] at hw₀
    exact (hw₀ trivial).elim
  | succ l =>
    obtain ⟨v, rfl⟩ := mem_range_map_simplexMap_succAbove_iff.mpr hw₀
    obtain ⟨b, hb, hj⟩ := (isAdmissibleMixedSupport_iff.mp hW ((Fin.succAboveOrderEmb 0).trans
      (Fin.succAboveOrderEmb 1))).exists_height_le (y := v) (by
        rw [RelEmbedding.coe_trans, Fin.coe_succAboveOrderEmb, Fin.coe_succAboveOrderEmb,
          preimage_map_simplexMap_comp, Set.mem_preimage, Set.mem_preimage, hw]
        exact hy)
    refine ⟨b + 1, h.trans ?_, by push_cast at hj ⊢; omega⟩
    rw [← hw, Scheme.Hom.height_apply_eq_height, Scheme.Hom.height_apply_eq_height]
    push_cast
    gcongr

/-- The inverse image of an admissible support in the `n`-cube over the `(l + 1)`-simplex, under the
homotopy between the faces opposite to the vertices `1` and `0`, is an admissible support in the
`(n + 1)`-cube over the `l`-simplex. -/
lemma isAdmissibleCubeSupport_preimage_cubeHomotopy_faceHomotopy
    {W : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin (l + 1)); X))}
    (hW : IsAdmissibleMixedSupport X j n (l + 1) W) :
    IsAdmissibleCubeSupport 𝔸(ULift.{u} (Fin l); X) (j + l) (n + 1)
      (cubeHomotopy n (faceHomotopy X l) ⁻¹' W) := by
  have h₀ (n : ℕ) {W : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin (l + 1)); X))}
      (hW : IsAdmissibleMixedSupport X j n (l + 1) W) (ε : Bool) :
      IsAdmissibleCubeSupport 𝔸(ULift.{u} (Fin l); X) (j + l) n
        (cubeFace _ 0 (if ε then 1 else 0) ⁻¹' (cubeHomotopy n (faceHomotopy X l) ⁻¹' W)) := by
    rw [← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, cubeFace_zero_cubeHomotopy]
    cases ε
    · simpa using isAdmissibleMixedSupport_iff.mp hW (Fin.succAboveOrderEmb 1)
    · simpa using isAdmissibleMixedSupport_iff.mp hW (Fin.succAboveOrderEmb 0)
  induction n with
  | zero =>
    refine isAdmissibleCubeSupport_succ_iff.mpr
      ⟨fun y hy ↦ hW.exists_height_le_of_cubeHomotopy_faceHomotopy_mem hy, fun i ε ↦ ?_⟩
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact h₀ 0 hW ε
  | succ n ih =>
    refine isAdmissibleCubeSupport_succ_iff.mpr
      ⟨fun y hy ↦ hW.exists_height_le_of_cubeHomotopy_faceHomotopy_mem hy, fun i ε ↦ ?_⟩
    cases i using Fin.cases with
    | zero => exact h₀ (n + 1) hW ε
    | succ i =>
      rw [Scheme.Hom.preimage_preimage_eq_of_comp_eq
        (cubeFace_succ_cubeHomotopy i (b := if ε then 1 else 0) (by cases ε <;> simp))]
      exact ih (hW.preimage_cubeFace i ε)

/-- Inverse images under the homotopy moving the vertex `0` of the simplex to the vertex `1`
preserve admissibility, in the same dimension grading. -/
lemma preimage_cubeHomotopy_mergeHomotopy
    {Z : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin (m + 1)); X))}
    (hZ : IsAdmissibleMixedSupport X j n (m + 1) Z) :
    IsAdmissibleMixedSupport X j (n + 1) (m + 1) (cubeHomotopy n (mergeHomotopy X m) ⁻¹' Z) := by
  refine isAdmissibleMixedSupport_iff.mpr fun l φ ↦ ?_
  rw [← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, map_cubeHomotopy]
  by_cases h₀ : φ 0 = 0
  · have hφ (i) (hi : i ≠ 0) : φ i ≠ 0 := fun h ↦ hi (φ.injective (h.trans h₀.symm))
    rw [map_simplexMap_mergeHomotopy_of_eq h₀ hφ, ← cubeHomotopy_map]
    let χ : Fin (l + 2) →o Fin (m + 2) :=
      ⟨Fin.cons 0 (Fin.succAbove 0 ∘ Fin.predAbove 0 ∘ φ), fun a b hab ↦ by
        cases a using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ a =>
          obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr ((Fin.succ_pos a).trans_le hab).ne'
          simpa using Fin.predAbove_right_monotone 0 (φ.monotone (Fin.succ_le_succ_iff.mp hab))⟩
    exact (hZ.preimage_simplexMap χ).isAdmissibleCubeSupport_preimage_cubeHomotopy_faceHomotopy
  · have hφ (i) : φ i ≠ 0 := fun h ↦ h₀ (Fin.le_zero_iff.mp (h ▸ φ.monotone i.zero_le))
    rw [map_simplexMap_mergeHomotopy_of_ne hφ, cubeHomotopy_over_comp]
    exact (isAdmissibleMixedSupport_iff.mp hZ φ).preimage_cubeForget 0

end IsAdmissibleMixedSupport

end Support

section Homotopy

/-! ### The homotopy on mixed cycles -/

variable [IsLocallyNoetherian X] (k : Type u) [Field k] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- The pullback of mixed cycles along the homotopy `AlgebraicGeometry.AffineSpace.mergeHomotopy`,
which moves the vertex `0` of the simplex to the vertex `1`. The homotopy parameter is the first
coordinate of the cube. -/
def mixedMergeHomotopy (j : ℤ) (n : ℕ) :
    mixedCycles X j n (m + 1) →+ mixedCycles X j (n + 1) (m + 1) :=
  mixedCyclesCodRestrict ((AlgebraicCycle.pullback (cubeHomotopy n (mergeHomotopy X m))).comp
      ((cubicalCycles _ (j + (m + 1 : ℕ)) n).subtype.comp
        (mixedCycles X j n (m + 1)).subtype.toAddMonoidHom))
    fun α y hy ↦ by
      rw [Nat.cast_add n, ← add_assoc]
      exact mem_pointsOfDimension_and_closure_of_mem_support_pullback
        (cubeHomotopy n (mergeHomotopy X m))
        (fun _ ↦ height_eq_height_add_of_isFiberGenericPoint k _ 1)
        (fun _ _ hZ h ↦ hZ.preimage_cubeHomotopy_mergeHomotopy.mono h)
        (fun _ ↦ mem_pointsOfDimension_and_closure_of_mem_support_mixedCycles α) hy

/-- Forgetting admissibility, the homotopy on mixed cycles is the flat pullback of cycles. -/
lemma coe_mixedMergeHomotopy (α : mixedCycles X j n (m + 1)) :
    ((mixedMergeHomotopy k j n α).val : AlgebraicCycle _ ℤ) =
      AlgebraicCycle.pullback (cubeHomotopy n (mergeHomotopy X m)) α.val.val :=
  coe_mixedCyclesCodRestrict_apply _ _ α

/-- At `0`, the homotopy on mixed cycles is the identity. -/
lemma cubicalFace_zero_false_mixedMergeHomotopy (α : mixedCycles X j n (m + 1)) :
    cubicalFace k (j + (m + 1 : ℕ)) 0 false (mixedMergeHomotopy k j n α).val = α.val := by
  apply Subtype.ext
  rw [coe_cubicalFace, coe_mixedMergeHomotopy]
  have hs : cubeFace _ 0 (if false then 1 else 0) ≫ cubeHomotopy n (mergeHomotopy X m) = 𝟙 _ := by
    simp [cubeFace_zero_cubeHomotopy]
  refine principalRestriction_pullback_of_section hs (ker_cubeFace _ _) (fun z hz ↦ ?_) _
  have h := height_eq_height_add_of_isFiberGenericPoint k _ 1 hz
  rw [section_apply hs, Scheme.Hom.height_apply_eq_height] at h
  exact ((ENat.lt_add_one_iff (height_ne_top k z)).mpr le_rfl).ne h

/-- At `1`, the homotopy on mixed cycles is the face `d₀` followed by the degeneracy `σ₀`. -/
lemma cubicalFace_zero_true_mixedMergeHomotopy (α : mixedCycles X j n (m + 1)) :
    cubicalFace k (j + (m + 1 : ℕ)) 0 true (mixedMergeHomotopy k j n α).val =
      (mixedSimplexDegen j n 0 (mixedSimplexFace k j n 0 α)).val := by
  have hU {n : ℕ} (β : mixedCycles X j n (m + 1)) (v) (hv : v ∈ β.val.val.support) :
      v ∈ 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin (m + 1)); X)).basicOpen
        (mixedSimplexCoord _ X (m + 1) 0) :=
    not_not.mp (mem_range_map_simplexMap_succAbove_iff.not.mp
      (notMem_range_map_simplexMap_succAbove_of_mem_support_mixedCycles β hv 0))
  have hl : principalRestriction (cubeFace _ 0 1) (cubeFaceEquation _ 0 1)
      (AlgebraicCycle.pullback (cubeHomotopy n (mergeHomotopy X m)) α.val.val) =
        (cubicalFace k (j + (m + 1 : ℕ)) 0 true (mixedMergeHomotopy k j n α).val).val := by
    rw [coe_cubicalFace, coe_mixedMergeHomotopy, ite_eq_left rfl]
  have hr : AlgebraicCycle.pullback (AffineSpace.map _ (cubeForget X 0))
      (principalRestriction (AffineSpace.map _ (simplexMap X (Fin.succAbove 0)))
        (mixedSimplexCoord _ X (m + 1) 0) α.val.val) =
          (mixedSimplexDegen j n 0 (mixedSimplexFace k j n 0 α)).val.val := by
    rw [coe_mixedSimplexDegen, coe_mixedSimplexFace]
  apply Subtype.ext
  rw [← hl, ← hr]
  refine principalRestriction_pullback_of_associated_mul k 1 ?_
    (ker_map_simplexMap_succAbove _ 0) (ker_cubeFace 0 1)
    (b := mixedSimplexCoord _ X (m + 1) 0) ?_ fun y hy ↦ ?_
  · rw [cubeFace_zero_cubeHomotopy, homOfVector_one_mergeHomotopy, AffineSpace.map_comp]
  · rw [cubeHomotopy_mergeHomotopy_appTop_mixedSimplexCoord_zero]
    exact (Associated.refl _).neg_left
  · rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top, cubeFace_appTop_mixedSimplexCoord]
    rw [hl, hr] at hy
    exact hy.elim (hU ⟨_, cubicalFace_mem_mixedCycles k 0 true
      (mixedMergeHomotopy k j n α).property⟩ y) (hU _ y)

/-- The homotopy on mixed cycles commutes with the faces in the original directions of the cube. -/
lemma cubicalFace_succ_mixedMergeHomotopy (i : Fin (n + 1)) (ε : Bool)
    (α : mixedCycles X j (n + 1) (m + 1)) :
    cubicalFace k (j + (m + 1 : ℕ)) i.succ ε (mixedMergeHomotopy k j (n + 1) α).val =
      (mixedMergeHomotopy k j n ⟨cubicalFace k (j + (m + 1 : ℕ)) i ε α.val,
        cubicalFace_mem_mixedCycles k i ε α.property⟩).val := by
  apply Subtype.ext
  rw [coe_mixedMergeHomotopy k ⟨_, _⟩]
  exact coe_cubicalFace_eq_pullback k 1 (cubeFace_succ_cubeHomotopy i (by cases ε <;> simp))
    (cubeHomotopy_appTop_cubeFaceEquation i (by cases ε <;> simp)) (coe_mixedMergeHomotopy k α)

end Homotopy

section Complex

/-! ### The quasi-isomorphism -/

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- The cubical homotopy on mixed cycles from the identity to the face `d₀` followed by the
degeneracy `σ₀`, in every positive simplex degree. -/
def mixedCycleModuleHomotopy (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) (m : ℕ) :
    CubicalModule.CubicalHomotopy (𝟙 ((mixedCycleModule k X j) _⦋m + 1⦌))
      ((mixedCycleModule k X j).δ (0 : Fin (m + 2)) ≫ (mixedCycleModule k X j).σ 0) :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  -- The terms of the cubical module are the groups of mixed cycles by definition.
  { h n := (mixedMergeHomotopy k j n).toIntLinearMap
    face_zero_false_comp_h n := LinearMap.ext fun α ↦
      Subtype.ext (cubicalFace_zero_false_mixedMergeHomotopy k α)
    face_zero_true_comp_h n := LinearMap.ext fun α ↦ by
      refine (Subtype.ext (cubicalFace_zero_true_mixedMergeHomotopy k α)).trans ?_
      refine Eq.trans ?_ (mixedCycleModule_σ_f_apply k 0 _).symm
      exact congrArg _ (mixedCycleModule_δ_f_apply k 0 α).symm
    face_succ_comp_h i ε := LinearMap.ext fun α ↦
      Subtype.ext (cubicalFace_succ_mixedMergeHomotopy k i ε α) }

/-- The cubical homotopy is given by the pullback along the homotopy of the simplex. -/
@[simp]
lemma mixedCycleModuleHomotopy_h_apply [IsLocallyNoetherian X]
    (α : mixedCycles X j n (m + 1)) :
    (mixedCycleModuleHomotopy k X j m).h n α = mixedMergeHomotopy k j n α :=
  (rfl)

/-- The degeneracy `σ₀` of mixed cycles is a homotopy equivalence of normalized cubical complexes,
with homotopy inverse the face `d₀`. -/
def mixedCycleModuleHomotopyEquiv (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) (m : ℕ) :
    HomotopyEquiv ((mixedCycleModule k X j) _⦋m⦌).normalizedComplex
      ((mixedCycleModule k X j) _⦋m + 1⦌).normalizedComplex :=
  CubicalModule.CubicalHomotopy.normalizedComplexHomotopyEquiv
    ((mixedCycleModule k X j).δ_comp_σ_self (i := 0)) (mixedCycleModuleHomotopy k X j m)

/-- The homotopy equivalence is the degeneracy `σ₀`. -/
@[simp]
lemma mixedCycleModuleHomotopyEquiv_hom (m : ℕ) : (mixedCycleModuleHomotopyEquiv k X j m).hom =
    CubicalModule.normalizedComplexFunctor.map ((mixedCycleModule k X j).σ 0) :=
  CubicalModule.CubicalHomotopy.normalizedComplexHomotopyEquiv_hom _ _

/-- The inverse of the homotopy equivalence is the face `d₀`. -/
@[simp]
lemma mixedCycleModuleHomotopyEquiv_inv (m : ℕ) : (mixedCycleModuleHomotopyEquiv k X j m).inv =
    CubicalModule.normalizedComplexFunctor.map ((mixedCycleModule k X j).δ 0) :=
  CubicalModule.CubicalHomotopy.normalizedComplexHomotopyEquiv_inv _ _

/-- **The cube axis computes the homology of the mixed cycle complex.** For a scheme locally of
finite type over a field, the inclusion of the complex of cubical cycles in the mixed cycle complex
is a quasi-isomorphism, with integral coefficients. -/
instance quasiIso_cubicalAxisι : QuasiIso (cubicalAxisι k X j) := by
  have hσ (m : ℕ) : QuasiIso (CubicalModule.normalizedComplexFunctor.map
      ((mixedCycleModule k X j).σ (0 : Fin (m + 1)))) := by
    rw [← mixedCycleModuleHomotopyEquiv_hom]
    exact (mixedCycleModuleHomotopyEquiv k X j m).quasiIso_hom
  -- The bicomplex is, by definition, the flipped bicomplex of this whiskered simplicial object,
  -- and the degeneracies of that object are the maps in `hσ`, also by definition
  -- (`SimplicialObject.whiskering_obj_obj_σ`).
  have h : QuasiIso (mixedCycleBicomplex k X j).rowZeroι :=
    SimplicialObject.quasiIso_rowZeroι_of_quasiIso_σ_zero
      (((SimplicialObject.whiskering _ _).obj CubicalModule.normalizedComplexFunctor).obj
        (mixedCycleModule k X j)) hσ
  have h' : QuasiIso (CubicalModule.normalizedComplexFunctor.map (cubicalToMixed k X j)) :=
    inferInstance
  rw [cubicalAxisι_def]
  exact quasiIso_comp (hφ := h') (hφ' := h) _ _

end Complex

end TauCeti.AlgebraicGeometry.Chow

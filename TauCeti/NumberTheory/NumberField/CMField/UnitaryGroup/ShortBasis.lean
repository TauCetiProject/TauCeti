/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MixedImage
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.FramedHermitianSpace
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FrameLattice
import TauCeti.NumberTheory.NumberField.InfinitePlace.EuclideanDimension

/-!
# Short bases in framed Hermitian lattices

Changing from the mixed embedding to the inverse archimedean frame carries the full
mixed-image lattice to the Euclidean lattice of archimedean coordinates. Its last Euclidean
successive minimum bounds the lengths of a field basis contained in the original lattice.

This extraction is the last step in the transference argument for a short basis, as in
`New.Space.exists_short_basis_stdSpace` of [lsernau/grh-lean][short-proof]. The field basis need
not be an integral basis of the lattice.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean
-/

public noncomputable section

open Module NumberField NumberField.mixedEmbedding
open scoped NumberField Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

open Classical in
/-- The archimedean coordinates of lattice vectors of length at most `r` are the intersection
of the transported mixed-image lattice with the Euclidean ball of radius `r`. -/
theorem archCoords_image_setOf_mem_lattice_vectorLength_le {r : ℝ} (hr : 0 ≤ r) :
    V.archCoords '' {y | y ∈ V.lattice ∧ V.vectorLength y ≤ r} =
      ↑(ZLattice.comap ℝ (E := ι → mixedSpace E) (F := EuclideanSpace ℂ (ι × InfinitePlace E))
        V.lattice.mixedImage V.archCoordsEquiv.symm.toLinearMap) ∩
        r • ↑(ConvexBody.closedUnitBall (EuclideanSpace ℂ (ι × InfinitePlace E))) := by
  ext z
  have hz : z ∈ ZLattice.comap ℝ V.lattice.mixedImage V.archCoordsEquiv.symm.toLinearMap ↔
      ∃ y ∈ V.lattice, V.archCoords y = z := by
    rw [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe]
    simp only [ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
      Submodule.mem_mixedImage, V.archCoordsEquiv.eq_symm_apply, V.archCoordsEquiv_mixedEmbedding]
  rw [Set.mem_inter_iff, SetLike.mem_coe, hz,
    ConvexBody.mem_smul_iff_norm_le_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall hr]
  constructor
  · rintro ⟨y, ⟨hy, hyn⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, (V.vectorLength_def y) ▸ hyn⟩
  · rintro ⟨⟨y, hy, rfl⟩, hylen⟩
    exact ⟨y, ⟨hy, (V.vectorLength_def y).symm ▸ hylen⟩, rfl⟩

/-- If a set of rational vectors has archimedean images spanning the Euclidean space over `ℝ`,
it already spans the original space over the CM field. -/
theorem span_eq_top_of_span_archCoords_image (S : Set (ι → E))
    (hS : Submodule.span ℝ (V.archCoords '' S) = ⊤) : Submodule.span E S = ⊤ := by
  let d := finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E))
  have hd : d ≤ finrank ℝ (Submodule.span ℝ (V.archCoords '' S)) := by rw [hS, finrank_top]
  obtain ⟨v, hv, hvS⟩ := Submodule.le_finrank_span_iff_exists_linearIndependent.mp hd
  choose y hyS hy using hvS
  let A : (ι → E) →ₗ[ℚ] EuclideanSpace ℂ (ι × InfinitePlace E) :=
    (AddMonoidHom.mk' V.archCoords V.archCoords_add).toRatLinearMap
  have hyIndep : LinearIndependent ℚ y := by
    apply LinearIndependent.of_comp A
    have heq : A ∘ y = v := funext hy
    rw [heq]
    exact hv.restrict_scalars' ℚ
  have hySpan := hyIndep.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin]
    exact
      TauCeti.NumberField.IsTotallyComplex.finrank_real_euclideanSpace_infinitePlace_eq_finrank_rat)
  apply Submodule.span_eq_top_of_span_eq_top ℚ E
  exact top_unique (hySpan ▸ Submodule.span_mono (Set.range_subset_iff.mpr hyS))

open Classical in
/-- A basis over `E` can be chosen inside the original lattice with lengths at most the last
Euclidean successive minimum of the mixed-image lattice transported to the archimedean frame.
The ambient dimension is nonzero so this minimum is indexed by the top element. -/
theorem exists_basis_mem_lattice_vectorLength_le_successiveMin
    [NeZero (finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)))] :
    ∃ b : Basis ι E (ι → E), ∀ j, b j ∈ V.lattice ∧ V.vectorLength (b j) ≤
      ZLattice.successiveMin
        (ZLattice.comap ℝ (E := ι → mixedSpace E) (F := EuclideanSpace ℂ (ι × InfinitePlace E))
          V.lattice.mixedImage V.archCoordsEquiv.symm.toLinearMap)
        (ConvexBody.closedUnitBall _) ⊤ := by
  -- Transport the existing full discrete lattice by a real continuous linear equivalence.
  have : DiscreteTopology V.lattice.mixedImage := by
    rw [V.lattice_eq_frameLattice]
    infer_instance
  have : IsZLattice ℝ V.lattice.mixedImage := by
    refine ⟨?_⟩
    rw [V.lattice_eq_frameLattice]
    exact V.frame.2.isZLattice_mixedImage_frameLattice.span_top
  set L := ZLattice.comap ℝ V.lattice.mixedImage V.archCoordsEquiv.symm.toLinearMap
  set r := ZLattice.successiveMin L (ConvexBody.closedUnitBall _) ⊤
  have hr : 0 ≤ r := ZLattice.successiveMin_nonneg ..
  have hK := ConvexBody.zero_mem_interior_of_coe_eq_closedBall (ConvexBody.coe_closedUnitBall
    (E := EuclideanSpace ℂ (ι × InfinitePlace E)))
  have hdim := (ZLattice.successiveMin_le_iff_finrank L hK hr).mp (le_rfl : _ ≤ r)
  rw [Fin.val_top, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne _))] at hdim
  have hspan :
      Submodule.span ℝ (V.archCoords '' {y | y ∈ V.lattice ∧ V.vectorLength y ≤ r}) = ⊤ := by
    rw [V.archCoords_image_setOf_mem_lattice_vectorLength_le hr]
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hdim)
  have hS := V.span_eq_top_of_span_archCoords_image _ hspan
  let b := Basis.ofSpan hS.ge
  let e : ι ≃ _ := Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_basis b, finrank_fintype_fun_eq_card])
  exact ⟨b.reindex e.symm, fun j ↦ by
    simpa only [b, Basis.reindex_apply, Equiv.symm_symm, Set.mem_ofPred_eq] using
      Basis.ofSpan_subset hS.ge (Set.mem_range_self (e j))⟩

end TauCeti.FramedHermitianSpace

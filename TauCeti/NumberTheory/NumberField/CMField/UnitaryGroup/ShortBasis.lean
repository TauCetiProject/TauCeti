/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.Rank
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Short bases in framed Hermitian lattices

The archimedean image of the rational lattice of a framed Hermitian space is a full discrete
Euclidean lattice. A real basis of short vectors in this image pulls back to a rational
basis, from which one can select a basis over the CM field without increasing the length
bound. In particular the last Euclidean successive minimum bounds the lengths of a
field basis contained in the rational lattice.

This extraction is the last step in the transference argument for a short basis, as in
`New.Space.exists_short_basis_stdSpace` of [lsernau/grh-lean][short-proof]. The field basis need
not be an integral basis of the lattice.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean
-/

public section

open Matrix Module NumberField
open scoped NumberField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

/-- The real `finrank` of the archimedean coordinate space for a totally complex number field
is the rational `finrank` of the original vector space. -/
theorem finrank_real_archCoords_eq {E ι : Type*} [Field E] [NumberField E] [IsTotallyComplex E] :
    finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) = finrank ℚ (ι → E) := by
  have hplace : finrank ℚ E = 2 * Nat.card (InfinitePlace E) := by
    rw [Nat.card_eq_fintype_card, IsTotallyComplex.finrank E,
      InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero E, zero_add]
  rw [finrank_real_of_complex, (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : ι × InfinitePlace E ↦ ℂ)).toLinearEquiv.finrank_eq, finrank_fun_eq_nat_card,
    Nat.card_prod, ← finrank_mul_finrank ℚ E, finrank_fun_eq_nat_card, hplace]
  ac_rfl

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The rational linear map given by the archimedean coordinates. -/
noncomputable def archCoordsLinearMap : (ι → E) →ₗ[ℚ] EuclideanSpace ℂ (ι × InfinitePlace E) :=
  (AddMonoidHom.mk' V.archCoords V.archCoords_add).toRatLinearMap

/-- The linear map computes the given coordinates. -/
@[simp] theorem archCoordsLinearMap_apply (y : ι → E) :
    V.archCoordsLinearMap y = V.archCoords y := (rfl)

/-- The image of the rational lattice in the Euclidean space of archimedean coordinates. -/
noncomputable def archLattice : Submodule ℤ (EuclideanSpace ℂ (ι × InfinitePlace E)) :=
  (V.lattice.restrictScalars ℤ).map (V.archCoordsLinearMap.restrictScalars ℤ)

/-- A Euclidean vector belongs to the archimedean lattice precisely when it is the coordinate
vector of a rational lattice vector. -/
theorem mem_archLattice_iff {z : EuclideanSpace ℂ (ι × InfinitePlace E)} :
    z ∈ V.archLattice ↔ ∃ y ∈ V.lattice, V.archCoords y = z := by
  simp only [archLattice, Submodule.mem_map, LinearMap.restrictScalars_apply,
    archCoordsLinearMap_apply, Submodule.restrictScalars_mem]

/-- A rational vector has archimedean image in the Euclidean lattice exactly when it belongs
to the rational lattice. -/
@[simp] theorem archCoords_mem_archLattice_iff {y : ι → E} :
    V.archCoords y ∈ V.archLattice ↔ y ∈ V.lattice := by
  simp only [mem_archLattice_iff, V.archCoords_injective.eq_iff, exists_eq_right]

open IsDedekindDomain.FiniteAdeleRing in
/-- A positive integer multiple of any rational vector belongs to the framed lattice. -/
theorem exists_nsmul_mem_lattice (y : ι → E) : ∃ n : ℕ, n ≠ 0 ∧ n • y ∈ V.lattice := by
  let a := (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y)
  choose n hn ha using fun i : ι ↦ FiniteAdeleRing.exists_natCast_mul_mem_integralAdeles (a i)
  let N := ∏ i, n i
  refine ⟨N, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn i, V.mem_lattice_iff.mpr fun i ↦ ?_⟩
  have hvec : algebraMap E 𝔸ᶠ[E] ∘ (N • y) =
      (N : 𝔸ᶠ[E]) • (algebraMap E 𝔸ᶠ[E] ∘ y) := by
    ext i
    simp
  rw [hvec, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  have hN : N = n i * m := hm
  rw [hN, Nat.cast_mul, mul_comm (n i : 𝔸ᶠ[E]), mul_assoc]
  exact mul_mem (Subalgebra.natCast_mem _ _) (ha i)

/-- The rational lattice spans the underlying vector space over `ℚ`. -/
theorem span_rat_lattice : Submodule.span ℚ (V.lattice : Set (ι → E)) = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨n, hn, hny⟩ := V.exists_nsmul_mem_lattice y
  have hmem := Submodule.subset_span (R := ℚ) hny
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hmem
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hn)).mp hmem

/-- The archimedean lattice is discrete: its intersection with a bounded ball is finite. -/
instance instDiscreteTopologyArchLattice : DiscreteTopology V.archLattice := by
  apply (V.archLattice.toAddSubgroup.discreteTopology_iff_finite_inter_of_isCompact
    (isCompact_closedBall 0 1) (Metric.closedBall_mem_nhds 0 zero_lt_one)).mpr
  refine ((V.finite_setOf_mem_lattice_vectorLength_le 1).image V.archCoords).subset ?_
  intro z hz
  obtain ⟨y, hy, rfl⟩ := V.mem_archLattice_iff.mp hz.1
  exact ⟨y, ⟨hy, by simpa [vectorLength_def, Metric.mem_closedBall, dist_zero_right] using hz.2⟩,
    rfl⟩

/-- The archimedean lattice has full real span. Both its real span and the underlying rational
space have the same dimension; discreteness identifies the dimension of the real span with
its integer rank. -/
instance instIsZLatticeArchLattice : IsZLattice ℝ V.archLattice where
  span_top := by
    let d := finrank ℚ (ι → E)
    have hd : d ≤ finrank ℚ (Submodule.span ℚ (V.lattice : Set (ι → E))) := by
      rw [V.span_rat_lattice, finrank_top]
    obtain ⟨v, hv, hmem⟩ := Submodule.le_finrank_span_iff_exists_linearIndependent.mp hd
    let A := V.archCoordsLinearMap.restrictScalars ℤ
    have hA : Function.Injective A := by
      simpa only [A, LinearMap.coe_restrictScalars, Function.Injective, archCoordsLinearMap_apply]
        using V.archCoords_injective
    have hi : LinearIndependent ℤ (A ∘ v) :=
      (hv.restrict_scalars' ℤ).map' A (LinearMap.ker_eq_bot.mpr hA)
    let w : Fin d → V.archLattice := fun j ↦ ⟨V.archCoords (v j),
      V.archCoords_mem_archLattice_iff.mpr (hmem j)⟩
    have hw : LinearIndependent ℤ w := by
      apply LinearIndependent.of_comp V.archLattice.subtype
      simpa only [A, LinearMap.coe_restrictScalars, Function.comp_def, archCoordsLinearMap_apply,
        Submodule.subtype_apply, w] using hi
    let := V.archLattice.moduleFinite_of_discreteTopology_of_finiteDimensional_span
    have hr := hw.fintype_card_le_finrank
    rw [Fintype.card_fin,
      TauCeti.discreteTopology_iff_finrank_eq_finrank_span.mp inferInstance] at hr
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      (finrank_real_archCoords_eq.trans_le hr))

/-- If a set of rational vectors has archimedean images spanning the Euclidean space over `ℝ`,
it already spans the original space over the CM field. -/
theorem span_eq_top_of_span_archCoords_image (S : Set (ι → E))
    (hS : Submodule.span ℝ (V.archCoords '' S) = ⊤) : Submodule.span E S = ⊤ := by
  let d := finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E))
  have hd : d ≤ finrank ℝ (Submodule.span ℝ (V.archCoords '' S)) := by rw [hS, finrank_top]
  obtain ⟨v, hv, hvS⟩ := Submodule.le_finrank_span_iff_exists_linearIndependent.mp hd
  choose y hyS hy using hvS
  have hyIndep : LinearIndependent ℚ y := by
    apply LinearIndependent.of_comp V.archCoordsLinearMap
    have heq : V.archCoordsLinearMap ∘ y = v := by
      funext j
      simpa only [Function.comp_apply, archCoordsLinearMap_apply] using hy j
    rw [heq]
    exact hv.restrict_scalars' ℚ
  have hySpan := hyIndep.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin]
    exact finrank_real_archCoords_eq)
  apply Submodule.span_eq_top_of_span_eq_top ℚ E
  exact top_unique (hySpan ▸ Submodule.span_mono (Set.range_subset_iff.mpr hyS))

/-- The last successive minimum of the Euclidean lattice bounds the lengths of a basis over
`E` chosen inside the original lattice. The ambient dimension is nonzero so this minimum
is indexed by the top element of `Fin (finrank ℝ _)`. -/
theorem exists_basis_vectorLength_le_of_successiveMin
    [NeZero (finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)))] :
    ∃ b : Basis ι E (ι → E), ∀ j, b j ∈ V.lattice ∧ V.vectorLength (b j) ≤
      ZLattice.successiveMin V.archLattice (ConvexBody.closedUnitBall _) ⊤ := by
  let K := ConvexBody.closedUnitBall (EuclideanSpace ℂ (ι × InfinitePlace E))
  let r := ZLattice.successiveMin V.archLattice K ⊤
  let S := {y : ι → E | y ∈ V.lattice ∧ V.vectorLength y ≤ r}
  have hr : 0 ≤ r := ZLattice.successiveMin_nonneg ..
  have hK := ConvexBody.zero_mem_interior_of_coe_eq_closedBall (ConvexBody.coe_closedUnitBall
    (E := EuclideanSpace ℂ (ι × InfinitePlace E)))
  have hspan : Submodule.span ℝ (V.archCoords '' S) = ⊤ := by
    have hset : V.archCoords '' S = (V.archLattice : Set _) ∩ r • (K : Set _) := by
      ext z
      rw [Set.mem_inter_iff, SetLike.mem_coe, V.mem_archLattice_iff,
        ConvexBody.mem_smul_iff_norm_le_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall hr]
      constructor
      · rintro ⟨y, ⟨hy, hyn⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, (V.vectorLength_def y) ▸ hyn⟩
      · rintro ⟨⟨y, hy, rfl⟩, hz⟩
        exact ⟨y, ⟨hy, (V.vectorLength_def y).symm ▸ hz⟩, rfl⟩
    have hdim := (ZLattice.successiveMin_le_iff_finrank V.archLattice hK hr).mp
      (le_rfl : ZLattice.successiveMin V.archLattice K ⊤ ≤ r)
    rw [Fin.val_top, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne _)), ← hset] at hdim
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hdim)
  have hS := V.span_eq_top_of_span_archCoords_image S hspan
  have hdim : Fintype.card ι ≤ finrank E (Submodule.span E S) := by
    rw [hS, finrank_top, finrank_fintype_fun_eq_card]
  obtain ⟨x, hx, hxS⟩ := Submodule.le_finrank_span_iff_exists_linearIndependent.mp hdim
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let b := basisOfLinearIndependentOfCardEqFinrank' _ (hx.comp e e.injective)
    (finrank_fintype_fun_eq_card E).symm
  exact ⟨b, fun j ↦ by simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank',
    Function.comp_apply, S, Set.mem_ofPred_eq, r, K] using hxS (e j)⟩

end TauCeti.FramedHermitianSpace

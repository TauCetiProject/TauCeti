/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ChargeDivisor
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Foliation
import TauCeti.Analysis.Complex.UnitDisc.Basic

/-!
# The support of a positive cohomology assignment in a foliation by pseudoholomorphic discs

Let `A` be a positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) to a closed
subset `Z` of locally finite two-dimensional Hausdorff measure in an almost complex manifold
`(Y, J)`. In Taubes's reconstruction of a pseudoholomorphic curve from the large-parameter limits of
Seiberg–Witten solutions, `Z` is the support of the limiting curve and the charges of `A` are its
intersection numbers with discs. This file reads `Z` near one of its points `y` in a chart
`e : N × 𝔻 → Y` foliated by `J`-holomorphic discs (`TauCeti.IsDiscFoliation`).

**The central leaf.** Let `Y` have no boundary and finite real dimension at least four. Then some
foliation at `y`, inside any neighbourhood of `y`, has a central leaf meeting `Z` at most at its
centre `y`, while all its leaves meet `Z` only at parameters `‖z‖ ≤ ρ`, for any prescribed `ρ > 0`
(`TauCeti.PositiveCohomologyAssignment.exists_isDiscFoliation_and_eq_zero`). For closed `Z` of
finite area the central leaf can be taken to meet `Z` in a countable compact set
(`TauCeti.exists_isDiscFoliation_and_norm_le`). The integrality of the charges makes that set finite
(`TauCeti.PositiveCohomologyAssignment.finite_preimage_of_countable`), and the foliation shrinks
around a smaller disc in the central leaf.

**The other leaves.** Suppose that the leaves of a foliation meet `Z` only at parameters
`‖z‖ ≤ ρ < 1`. Then:

* all leaves have the same charge `m`, since the transverse parameters form a path-connected space
  (`TauCeti.PositiveCohomologyAssignment.charge_leaves_eq`);
* if one leaf meets `Z` then `m > 0` and every leaf meets `Z`
  (`TauCeti.PositiveCohomologyAssignment.charge_leaves_pos`,
  `TauCeti.PositiveCohomologyAssignment.exists_leaves_mem`);
* a leaf meeting `Z` in a finite set meets it in the roots of its charge polynomial
  (`TauCeti.PositiveCohomologyAssignment.chargePolynomial`), which is monic of degree `m`, and over
  these leaves the coefficients of the polynomial are continuous
  (`TauCeti.PositiveCohomologyAssignment.isRoot_chargePolynomial_leaves_iff`,
  `TauCeti.PositiveCohomologyAssignment.natDegree_chargePolynomial_leaves`,
  `TauCeti.PositiveCohomologyAssignment.continuousOn_coeff_chargePolynomial_leaves`).

**Four-manifolds.** When `Y` has dimension four and no boundary, almost every leaf meets `Z` in a
finite set (`TauCeti.IsDiscFoliation.ae_finite_preimage_leaves`). So near `y`, over a set `S` of
transverse parameters of full measure containing that of the leaf through `y`, `Z` is the set of
roots of the charge polynomials `P_w` of the leaves, which are monic of one degree `m > 0` with
coefficients continuous on `S`, and `P_0 = Xᵐ`
(`TauCeti.PositiveCohomologyAssignment.exists_isDiscFoliation_and_isRoot_iff`). In particular a leaf
over `S` meets `Z` in at most `m` points. This is the multivalued graph from which the branches of
the curve are obtained; their regularity, and that `Z` is a pseudoholomorphic curve near `y`, are
not proved here.

## Main results

* `TauCeti.PositiveCohomologyAssignment.exists_isDiscFoliation_and_eq_zero`: a foliation at a
  point `y` whose central leaf meets the support at most at `y`.
* `TauCeti.PositiveCohomologyAssignment.charge_leaves_eq`,
  `TauCeti.PositiveCohomologyAssignment.charge_leaves_pos`,
  `TauCeti.PositiveCohomologyAssignment.exists_leaves_mem`: the common charge of the leaves is
  positive, and every leaf meets the support, as soon as one does.
* `TauCeti.PositiveCohomologyAssignment.exists_isDiscFoliation_and_isRoot_iff`: near a point of the
  support in a four-manifold, the support is, over almost all transverse parameters, the root set of
  the charge polynomials of the leaves, of a fixed degree and with continuous coefficients.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Complex.UnitDisc
open Complex Filter Metric Set MeasureTheory Module Polynomial
open TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc ContDiff Manifold Topology

namespace TauCeti

namespace PositiveCohomologyAssignment

section Leaves

variable {N E H Y : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y} {Z : Set Y} (A : PositiveCohomologyAssignment J Z)
  {e : OpenPartialHomeomorph (N × ℂ) Y} (h : IsDiscFoliation J e)

include A h

/-- **All leaves have the same charge.** If the leaves of a foliation by `J`-holomorphic discs meet
the closed set `Z` only at parameters `‖z‖ ≤ ρ < 1`, any two of them have the same charge. -/
theorem charge_leaves_eq (hZ : IsClosed Z) {ρ : ℝ} (hρ : ρ < 1)
    (hT : ∀ w z, ‖z‖ < 1 → e (w, z) ∈ Z → ‖z‖ ≤ ρ) (w w' : N) :
    A.charge (h.leaves.curry w) (h.isCompact_preimage_leaves hZ hρ w (hT w)) =
      A.charge (h.leaves.curry w') (h.isCompact_preimage_leaves hZ hρ w' (hT w')) :=
  A.charge_eq_of_path h.leaves hZ (Complex.UnitDisc.isCompact_setOf_norm_le hρ)
    (PathConnectedSpace.somePath w w') (fun _ z hz ↦ hT _ z z.norm_lt_one (by simpa using hz)) _ _

/-- **All leaves have positive charge if one of them meets `Z`.** Here the leaves of the foliation
meet the closed set `Z` only at parameters `‖z‖ ≤ ρ < 1`. -/
theorem charge_leaves_pos (hZ : IsClosed Z) {ρ : ℝ} (hρ : ρ < 1)
    (hT : ∀ w z, ‖z‖ < 1 → e (w, z) ∈ Z → ‖z‖ ≤ ρ) {w₀ : N} {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1)
    (h₀ : e (w₀, z₀) ∈ Z) (w : N) :
    0 < A.charge (h.leaves.curry w) (h.isCompact_preimage_leaves hZ hρ w (hT w)) := by
  rw [A.charge_leaves_eq h hZ hρ hT w w₀]
  exact A.charge_pos_of_mem _ (fun z ↦ e (w₀, z)) (fun z ↦ by simp) (h.isPseudoholomorphicOn w₀)
    (z := .mk z₀ hz₀) (by simpa using h₀)

/-- **Every leaf meets `Z` if one of them does.** Here `Z` is a closed set carrying a positive
cohomology assignment, which the leaves of the foliation meet only at parameters `‖z‖ ≤ ρ < 1`. -/
theorem exists_leaves_mem (hZ : IsClosed Z) {ρ : ℝ} (hρ : ρ < 1)
    (hT : ∀ w z, ‖z‖ < 1 → e (w, z) ∈ Z → ‖z‖ ≤ ρ) {w₀ : N} {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1)
    (h₀ : e (w₀, z₀) ∈ Z) (w : N) : ∃ z : 𝔻, e (w, z) ∈ Z := by
  by_contra! hw
  exact (A.charge_leaves_pos h hZ hρ hT hz₀ h₀ w).ne'
    (A.charge_eq_zero _ _ fun z ↦ by simpa using hw z)

/-- The local charges of a leaf meeting `Z` in a finite set are positive at its points in `Z`. -/
theorem localCharge_leaves_pos {w : N} (hfin : (h.leaves.curry w ⁻¹' Z).Finite) {z : 𝔻}
    (hz : e (w, z) ∈ Z) : 0 < A.localCharge (h.leaves.curry w) z :=
  A.localCharge_pos_of_finite hfin.toFinset (fun z ↦ by simp) (fun z ↦ e (w, z))
    (fun z ↦ by simp) (h.isPseudoholomorphicOn w) (by simpa using hz)

/-- The charge polynomial of a leaf meeting `Z` in a finite set has degree the charge of the leaf.
-/
theorem natDegree_chargePolynomial_leaves {w : N} (hfin : (h.leaves.curry w ⁻¹' Z).Finite) :
    ((A.chargePolynomial (h.leaves.curry w)).natDegree : ℤ) =
      A.charge (h.leaves.curry w) hfin.isCompact := by
  rw [natDegree_chargePolynomial]
  exact A.card_chargeMultiset hfin.isCompact hfin.toFinset (fun z ↦ by simp)
    fun z hz ↦ (A.localCharge_leaves_pos h hfin (by simpa using hz)).le

/-- **A leaf meets `Z` in the roots of its charge polynomial**, if it meets `Z` in a finite set. -/
theorem isRoot_chargePolynomial_leaves_iff {w : N} (hfin : (h.leaves.curry w ⁻¹' Z).Finite)
    {a : ℂ} :
    (A.chargePolynomial (h.leaves.curry w)).IsRoot a ↔ ‖a‖ < 1 ∧ e (w, a) ∈ Z := by
  rw [A.isRoot_chargePolynomial_iff_of_localCharge_pos hfin.toFinset (fun z ↦ by simp)
    fun z hz ↦ A.localCharge_leaves_pos h hfin (by simpa using hz)]
  refine ⟨?_, fun ⟨ha, haZ⟩ ↦ ⟨.mk a ha, by simp, by simpa using haZ⟩⟩
  rintro ⟨z, rfl, hz⟩
  exact ⟨z.norm_lt_one, by simpa using hz⟩

/-- **The charge polynomials of the leaves have continuous coefficients** over the parameters whose
leaves meet `Z` in finite sets, when the leaves meet `Z` only at parameters `‖z‖ ≤ ρ < 1`. -/
theorem continuousOn_coeff_chargePolynomial_leaves (hZ : IsClosed Z) {ρ : ℝ} (hρ : ρ < 1)
    (hT : ∀ w z, ‖z‖ < 1 → e (w, z) ∈ Z → ‖z‖ ≤ ρ) (k : ℕ) :
    ContinuousOn (fun w ↦ (A.chargePolynomial (h.leaves.curry w)).coeff k)
      {w | (h.leaves.curry w ⁻¹' Z).Finite} :=
  A.continuousOn_coeff_chargePolynomial h.leaves hZ
    (Complex.UnitDisc.isCompact_setOf_norm_le hρ)
    (.of_forall fun w z hz ↦ hT w z z.norm_lt_one (by simpa using hz)) (fun _ hw ↦ hw)
    (fun _ hw z hz ↦ (A.localCharge_leaves_pos h hw (by simpa using hz)).le) k

end Leaves

section Existence

variable {N E H Y : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y} {Z : Set Y} (A : PositiveCohomologyAssignment J Z)

include A

/-- **A local foliation whose central leaf meets the support only at its centre.** Let `Z` be a
closed subset of an almost complex manifold `(Y, J)` without boundary, modelled on a space `E` of
dimension at least `4`, carrying a positive cohomology assignment. Let `y ∈ Y`, with image of
`Z ∩ U` in the extended chart at `y` of finite two-dimensional Hausdorff measure for some
neighbourhood `U` of `y`, and let `ρ > 0`. Then there is a foliation `e` of a neighbourhood of
`y = e (0, 0)` inside `U` by `J`-holomorphic discs, over a given real normed space `N` of
dimension `dim E - 2`, whose leaf through `y` meets `Z` at most at `y`, and all of whose leaves meet
`Z` only at parameters `‖z‖ ≤ ρ`. -/
theorem exists_isDiscFoliation_and_eq_zero (hE : 4 ≤ finrank ℝ E)
    (hN : finrank ℝ N + 2 = finrank ℝ E) (hZc : IsClosed Z) {y : Y} {U : Set Y} (hU : U ∈ 𝓝 y)
    (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ e : OpenPartialHomeomorph (N × ℂ) Y, IsDiscFoliation J e ∧ e 0 = y ∧ e.target ⊆ U ∧
      (∀ z, ‖z‖ < 1 → e (0, z) ∈ Z → z = 0) ∧
      ∀ w z, ‖z‖ < 1 → e (w, z) ∈ Z → ‖z‖ ≤ ρ := by
  have : FiniteDimensional ℝ N := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e₁, h₁, he0, htgt, hcount, ρ₁, hρ₁, hT₁⟩ :=
    exists_isDiscFoliation_and_norm_le (N := N) hE hN J hZc hU hZ
  -- By the integrality of the charges the central leaf meets `Z` in a finite set.
  have hfin : (h₁.leaves.curry 0 ⁻¹' Z).Finite :=
    A.finite_preimage_of_countable (h₁.isCompact_preimage_leaves hZc hρ₁ 0 (hT₁ 0))
      ((hcount.preimage coe_injective).mono fun z hz ↦
        mem_preimage.2 (mem_ofPred.2 ⟨z.norm_lt_one, by simpa using hz⟩))
      (fun z ↦ e₁ (0, z)) (fun z ↦ by simp) (h₁.isPseudoholomorphicOn 0)
  -- So a small disc about the centre contains no other point of `Z`.
  obtain ⟨R₀, hR₀, hiso⟩ := (0 : 𝔻).exists_pos_forall_mem_ball_eq hfin.toFinset
  obtain ⟨R, hR, hRlt⟩ := exists_between (lt_min hR₀ one_pos)
  have hiso' (z : ℂ) (hz : ‖z‖ ≤ R) (hzZ : e₁ (0, z) ∈ Z) : z = 0 := by
    have hz1 : ‖z‖ < 1 := hz.trans_lt (hRlt.trans_le (min_le_right _ _))
    have h0 := hiso (.mk z hz1) (hfin.mem_toFinset.2 (by simpa using hzZ))
      (by simpa using hz.trans_lt (hRlt.trans_le (min_le_left _ _)))
    simpa using congrArg ((↑) : 𝔻 → ℂ) h0
  obtain ⟨e, he, het, heq, hT⟩ := h₁.contMDiffOn.exists_isDiscFoliation_of_forall_notMem
    h₁.contMDiffOn_symm (fun p hp ↦ h₁.isPseudoholomorphicAt p.1 (h₁.mem_source_iff.1 hp)) hZc hR
    (ρ := ρ) (fun z hz ↦ h₁.mem_source_iff.2 (hz.trans_lt (hRlt.trans_le (min_le_right _ _))))
    fun z hz hzR hzZ ↦ by
      rw [hiso' z hzR hzZ, norm_zero] at hz
      exact hz.not_gt (mul_pos hρ hR)
  refine ⟨e, he, ?_, het.trans htgt, fun z hz hzZ ↦ ?_, hT⟩
  · rw [← Prod.mk_zero_zero, heq 0, smul_zero, Prod.mk_zero_zero, he0]
  · refine (smul_eq_zero_iff_right hR.ne').1 (hiso' (R • z) ?_ (heq z ▸ hzZ))
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le hz.le

/-- **The support of a positive cohomology assignment as a root graph over almost every leaf.** Let
`Z` be a closed subset of an almost complex four-manifold `(Y, J)` without boundary carrying a
positive cohomology assignment. Let `y ∈ Z`, with image of `Z ∩ U` in the extended chart at `y` of
finite two-dimensional Hausdorff measure for some neighbourhood `U` of `y`. Then there are a
foliation `e` of a neighbourhood of `y = e (0, 0)` inside `U` by `J`-holomorphic discs, over a given
real plane `N`, an integer `m > 0` and a set `S ⊆ N` of full measure containing `0` such that every
leaf meets `Z`, and for `w ∈ S` the charge polynomial `P w` of the leaf over `w`, which is monic,
has degree `m` and roots exactly the `z` in the unit disc with `e (w, z) ∈ Z`. The coefficients of
`P w` are continuous in `w ∈ S`, and `P 0 = X ^ m`. All leaves, also those over `w ∉ S`, meet `Z`
only at parameters `‖z‖ ≤ ρ`, for one `ρ < 1`, so the preimage of `Z` in each leaf is compact
(`TauCeti.IsDiscFoliation.isCompact_preimage_leaves`) and its charge is defined. -/
theorem exists_isDiscFoliation_and_isRoot_iff [MeasurableSpace N] [BorelSpace N]
    (ν : Measure N) [ν.IsAddHaarMeasure] (hE : finrank ℝ E = 4) (hN : finrank ℝ N = 2)
    (hZc : IsClosed Z) {y : Y} (hy : y ∈ Z) {U : Set Y} (hU : U ∈ 𝓝 y)
    (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ (e : OpenPartialHomeomorph (N × ℂ) Y) (h : IsDiscFoliation J e) (m : ℕ) (S : Set N),
      e 0 = y ∧ e.target ⊆ U ∧ 0 < m ∧
      (∃ ρ < 1, ∀ w z, ‖z‖ < 1 → e (w, z) ∈ Z → ‖z‖ ≤ ρ) ∧
      (∀ w, ∃ z, ‖z‖ < 1 ∧ e (w, z) ∈ Z) ∧ (∀ᵐ w ∂ν, w ∈ S) ∧ 0 ∈ S ∧
      A.chargePolynomial (h.leaves.curry 0) = X ^ m ∧
      (∀ k, ContinuousOn (fun w ↦ (A.chargePolynomial (h.leaves.curry w)).coeff k) S) ∧
      ∀ w ∈ S, (A.chargePolynomial (h.leaves.curry w)).natDegree = m ∧
        ∀ z, (A.chargePolynomial (h.leaves.curry w)).IsRoot z ↔ ‖z‖ < 1 ∧ e (w, z) ∈ Z := by
  have : FiniteDimensional ℝ N := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e, h, he0, htgt, h0, hT⟩ := A.exists_isDiscFoliation_and_eq_zero (N := N) hE.ge
    (by omega) hZc (inter_mem hU ((chartAt H y).open_source.mem_nhds (mem_chart_source H y)))
    (ne_top_of_le_ne_top hZ (measure_mono (image_mono
      (inter_subset_inter_right _ inter_subset_left)))) (ρ := 2⁻¹) (by norm_num)
  have hy0 : e ((0 : N), (0 : ℂ)) ∈ Z := by rwa [Prod.mk_zero_zero, he0]
  have hρ : (2⁻¹ : ℝ) < 1 := by norm_num
  have hfin₀ : (h.leaves.curry 0 ⁻¹' Z).Finite := (finite_singleton (0 : 𝔻)).subset fun z hz ↦
    coe_injective (h0 z z.norm_lt_one (by simpa using hz))
  have hpos := A.charge_leaves_pos h hZc hρ hT (z₀ := 0) (by simp) hy0
  have hdeg {w : N} (hw : (h.leaves.curry w ⁻¹' Z).Finite) :
      (A.chargePolynomial (h.leaves.curry w)).natDegree =
        (A.chargePolynomial (h.leaves.curry 0)).natDegree := by
    rw [← Nat.cast_inj (R := ℤ), A.natDegree_chargePolynomial_leaves h hw,
      A.natDegree_chargePolynomial_leaves h hfin₀, A.charge_leaves_eq h hZc hρ hT w 0]
  refine ⟨e, h, (A.chargePolynomial (h.leaves.curry 0)).natDegree,
    {w | (h.leaves.curry w ⁻¹' Z).Finite}, he0, htgt.trans inter_subset_left, ?_, ⟨2⁻¹, hρ, hT⟩,
    fun w ↦ ?_, ?_, hfin₀, ?_, A.continuousOn_coeff_chargePolynomial_leaves h hZc hρ hT, fun w hw ↦
      ⟨hdeg hw, fun z ↦ A.isRoot_chargePolynomial_leaves_iff h hw⟩⟩
  · exact_mod_cast (hpos 0).trans_eq (A.natDegree_chargePolynomial_leaves h hfin₀).symm
  · obtain ⟨z, hz⟩ := A.exists_leaves_mem h hZc hρ hT (z₀ := 0) (by simp) hy0 w
    exact ⟨z, z.norm_lt_one, hz⟩
  · refine (h.ae_finite_preimage_leaves ν (htgt.trans inter_subset_right)
      (ne_top_of_le_ne_top hZ ?_)).mono fun w hw ↦ hw (h.isCompact_preimage_leaves hZc hρ w (hT w))
    rw [hN, Nat.cast_ofNat]
    exact measure_mono (image_mono (inter_subset_inter_right _ (htgt.trans inter_subset_left)))
  · -- The central leaf meets `Z` only at `0`, so `0` is the only root of its polynomial.
    rw [A.chargePolynomial_eq_X_sub_C_pow (z₀ := 0) fun z hz ↦
      coe_injective (h0 z z.norm_lt_one (by simpa using hz))]
    simp

end Existence

end PositiveCohomologyAssignment

end TauCeti

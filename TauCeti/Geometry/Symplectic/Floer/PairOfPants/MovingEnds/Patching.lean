/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.InteriorEstimate
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Adjoint
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching
import TauCeti.Topology.Compactness.Normed
import TauCeti.Topology.Separation.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral

/-!
# Patching the semi-Fredholm estimates on spheres with moving input ends

This file patches end estimates and the compact-core interior estimate into the global
semi-Fredholm estimates on a sphere with finitely many moving input ends, with centers `c i` and
nonzero scales `a i`, and an output end at `∞`, for any Floer data `(J, K_s, K_t)` that are
regular and compatible along a map `u` into a finite-dimensional symplectic vector space `(V, ω)`:

* `exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearization_add_of_movingEnds_of_ends`
  (in `TauCeti.SymplecticForm`): patches end estimates of the linearized Floer operator `D_u`
  (`TauCeti.SymplecticForm.floerLinearization`) with the interior `L²` estimate of
  `TauCeti.Geometry.Symplectic.Floer.InteriorEstimate`. The section is cut into end pieces
  `β_e ξ`, one for each input end and one for the output end, and the core piece
  `(1 - ∑_e β_e) ξ`, supported in `Σ_{R₀ + 1}`, where `β_e = ψ(2 (s_e - R₀) - 1)` for the smooth
  transition function `ψ` and the longitudinal coordinate `s_e` of the end `e`. The operator
  differentiates the cutoffs only in the compact collars `R₀ ≤ s_e ≤ R₀ + 1`. Beyond the height
  `1` the ends are disjoint, so at most one end cutoff is nonzero at each point.
* For the formal adjoint `D_u^*` (`TauCeti.SymplecticForm.floerLinearizationAdjoint`),
`exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearizationAdjoint_of_movingEnds_of_ends`
  (in `TauCeti.SymplecticForm`) patches end estimates against a weight `w` continuous and
  positive on the sphere with the interior `L²` estimate of the adjoint
  (`exists_forall_setIntegral_sobolevDensity_le_mul_setIntegral_floerLinearizationAdjoint_add`),
  using the same cutoffs.

The patching (the cutoffs, the end and core pieces and their estimates, and the patching at one
height) follows the proof for the pair of pants of
`exists_forall_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearization_add_of_ends`, and
its counterpart for the formal adjoint, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.SemiFredholm`, adapted to moving ends. The end
geometry is in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart`, the
domain-independent patching steps are shared through
`TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching`, and the application to the moving-ends
datum `TauCeti.Floer.puncturedSpherePerturbation` is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.SemiFredholm`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and the associativity of
  the product through families of four-punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on the semi-Fredholm estimate on punctured Riemann surfaces with cylindrical
  ends.
-/

public section

open Filter Function Set MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology NNReal Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} {c a : ι → ℂ}

/-! ### Cutoffs on a sphere with moving input ends -/

/-- The sphere with moving input ends, in real coordinates: the plane minus the centers. -/
private noncomputable def movingEndsDomain (c : ι → ℂ) : Set (ℝ × ℝ) :=
  {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}

private theorem isOpen_movingEndsDomain [Finite ι] (c : ι → ℂ) :
    IsOpen (movingEndsDomain c) :=
  isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous

/-- The truncation `Σ_T` of a sphere with moving input ends, in real coordinates. -/
private noncomputable def movingEndsTruncation (c a : ι → ℂ) (T : ℝ) : Set (ℝ × ℝ) :=
  Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T

private theorem movingEndsTruncation_mono (c a : ι → ℂ) {T T' : ℝ} (h : T ≤ T') :
    movingEndsTruncation c a T ⊆ movingEndsTruncation c a T' :=
  preimage_mono (puncturedSphereTruncation_mono h)

/-- The cutoff `β_e = ψ(2 (s_e - R₀) - 1)` of the end `e`, for the smooth transition function
`ψ`. It vanishes to first order where `s_e ≤ R₀`, and it is `1` where `s_e ≥ R₀ + 1`. -/
private noncomputable def movingEndCutoff (c a : ι → ℂ) (R₀ : ℝ) (e : Option ι) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (2 * (movingEndCoord c a e z - R₀) - 1)

private theorem movingEndCutoff_eq_zero {R₀ : ℝ} {e : Option ι} {z : ℝ × ℝ}
    (h : movingEndCoord c a e z ≤ R₀) : movingEndCutoff c a R₀ e z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem movingEndCutoff_eq_one {R₀ : ℝ} {e : Option ι} {z : ℝ × ℝ}
    (h : R₀ + 1 ≤ movingEndCoord c a e z) : movingEndCutoff c a R₀ e z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem movingEndCutoff_nonneg (R₀ : ℝ) (e : Option ι) (z : ℝ × ℝ) :
    0 ≤ movingEndCutoff c a R₀ e z :=
  Real.smoothTransition.nonneg _

private theorem movingEndCutoff_le_one (R₀ : ℝ) (e : Option ι) (z : ℝ × ℝ) :
    movingEndCutoff c a R₀ e z ≤ 1 :=
  Real.smoothTransition.le_one _

/-- For `R₀ ≥ 0` the cutoff of the output end vanishes near `0`, where the coordinate of the output
end is not smooth. -/
private theorem movingEndCutoff_none_eventuallyEq_zero {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {z : ℝ × ℝ}
    (h₀ : Complex.equivRealProdCLM.symm z = 0) : movingEndCutoff c a R₀ none =ᶠ[𝓝 z] 0 := by
  have hopen : IsOpen {w : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm w‖ < 2} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds (by simp [h₀])] with w hw
  refine movingEndCutoff_eq_zero ((movingEndCoord_none_le le_rfl ?_).trans hR₀)
  rw [mul_zero, Real.exp_zero, mul_one]
  exact hw.le

/-- For `R₀ ≥ 0`, near every point either the cutoff of the end `e` vanishes, or the point is not
`0` when `e` is the output end, so that the coordinate of the end is smooth there. -/
private theorem movingEndCutoff_eventuallyEq_zero_or_ne_zero {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (e : Option ι) (z : ℝ × ℝ) :
    movingEndCutoff c a R₀ e =ᶠ[𝓝 z] 0 ∨ (e = none → Complex.equivRealProdCLM.symm z ≠ 0) := by
  by_cases h₀ : e = none ∧ Complex.equivRealProdCLM.symm z = 0
  · obtain ⟨rfl, h₀⟩ := h₀
    exact .inl (movingEndCutoff_none_eventuallyEq_zero hR₀ h₀)
  · push Not at h₀
    exact .inr h₀

/-- The derivative of the cutoff of the end `e` at a point of the sphere, away from `0` if `e` is
the output end. -/
private theorem hasFDerivAt_movingEndCutoff (R₀ : ℝ) {e : Option ι}
    {z : ℝ × ℝ} (hz : z ∈ movingEndsDomain c)
    (h₀ : e = none → Complex.equivRealProdCLM.symm z ≠ 0) :
    HasFDerivAt (movingEndCutoff c a R₀ e)
      (deriv Real.smoothTransition (2 * (movingEndCoord c a e z - R₀) - 1) •
        (2 : ℝ) • fderiv ℝ (movingEndCoord c a e) z) z :=
  ((((contDiffAt_movingEndCoord (n := 1) (fun i _ _ ↦ hz i) h₀).differentiableAt
    one_ne_zero).hasFDerivAt.sub_const R₀).const_mul 2 |>.sub_const 1).smoothTransition

/-- The cutoff of an end is smooth on the sphere, for `R₀ ≥ 0`. At `0`, where the coordinate of
the output end is not smooth, the cutoff of the output end vanishes near the point. -/
private theorem contDiffAt_movingEndCutoff {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (e : Option ι) {z : ℝ × ℝ} (hz : z ∈ movingEndsDomain c) {n : ℕ∞} :
    ContDiffAt ℝ n (movingEndCutoff c a R₀ e) z := by
  rcases movingEndCutoff_eventuallyEq_zero_or_ne_zero hR₀ e z with h₀ | h₀
  · exact contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq h₀
  · exact Real.smoothTransition.contDiff.contDiffAt.comp z
      ((contDiffAt_const.mul ((contDiffAt_movingEndCoord (fun i _ _ ↦ hz i) h₀).sub
        contDiffAt_const)).sub contDiffAt_const)

/-- Away from the collar `R₀ ≤ s_e ≤ R₀ + 1`, the cutoff of the end `e` is locally constant. -/
private theorem mem_Icc_of_fderiv_movingEndCutoff_ne_zero {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) {e : Option ι} {z : ℝ × ℝ} (hz : z ∈ movingEndsDomain c)
    (h : fderiv ℝ (movingEndCutoff c a R₀ e) z ≠ 0) :
    movingEndCoord c a e z ∈ Icc R₀ (R₀ + 1) := by
  rcases movingEndCutoff_eventuallyEq_zero_or_ne_zero hR₀ e z with h₀ | h₀
  · exact absurd (((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq h₀).fderiv) h
  rw [(hasFDerivAt_movingEndCutoff R₀ hz h₀).fderiv] at h
  refine ⟨?_, ?_⟩ <;> by_contra! h'
  · exact h (by rw [Real.smoothTransition.deriv_of_nonpos (by linarith), zero_smul])
  · exact h (by rw [Real.smoothTransition.deriv_of_one_le (by linarith), zero_smul])

variable [Fintype ι]

/-- The cutoff `1 - ∑_e β_e` of the core of a sphere with moving input ends. -/
private noncomputable def movingCoreCutoff (c a : ι → ℂ) (R₀ : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 - ∑ e, movingEndCutoff c a R₀ e z

private theorem contDiffAt_movingCoreCutoff {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {z : ℝ × ℝ} (hz : z ∈ movingEndsDomain c) {n : ℕ∞} :
    ContDiffAt ℝ n (movingCoreCutoff c a R₀) z :=
  contDiffAt_const.sub (ContDiffAt.sum fun e _ ↦ contDiffAt_movingEndCutoff hR₀ e hz)

private theorem fderiv_movingCoreCutoff {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {z : ℝ × ℝ} (hz : z ∈ movingEndsDomain c) :
    fderiv ℝ (movingCoreCutoff c a R₀) z = -∑ e, fderiv ℝ (movingEndCutoff c a R₀ e) z := by
  have hd (e : Option ι) : DifferentiableAt ℝ (movingEndCutoff c a R₀ e) z :=
    (contDiffAt_movingEndCutoff hR₀ e hz (n := 1)).differentiableAt one_ne_zero
  unfold movingCoreCutoff
  rw [fderiv_const_sub, fderiv_fun_sum fun e _ ↦ hd e]

section Geometry

variable (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
  (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
include ha hsep hout

omit [Fintype ι] ha in
/-- At a point beyond `R₀ ≥ 1` on the end `e`, all other end cutoffs vanish. -/
private theorem movingEndCutoff_eq_zero_of_ne {R₀ : ℝ} (hR₀ : 1 ≤ R₀) {e e' : Option ι}
    (hee' : e ≠ e') {z : ℝ × ℝ} (h : R₀ < movingEndCoord c a e z) :
    movingEndCutoff c a R₀ e' z = 0 :=
  movingEndCutoff_eq_zero
    ((movingEndCoord_le_one_of_ne hsep hout hee' (by linarith)).trans hR₀)

omit ha in
/-- At most one end cutoff is nonzero, so the core cutoff lies in `[0, 1]`. -/
private theorem movingCoreCutoff_mem_Icc {R₀ : ℝ} (hR₀ : 1 ≤ R₀) {z : ℝ × ℝ} :
    movingCoreCutoff c a R₀ z ∈ Icc 0 1 := by
  by_cases h : ∃ e, R₀ < movingEndCoord c a e z
  · obtain ⟨e, he⟩ := h
    rw [movingCoreCutoff, Finset.sum_eq_single e (fun e' _ he' ↦
      movingEndCutoff_eq_zero_of_ne hsep hout hR₀ (Ne.symm he') he) (by simp)]
    exact ⟨by linarith [movingEndCutoff_le_one (c := c) (a := a) R₀ e z],
      by linarith [movingEndCutoff_nonneg (c := c) (a := a) R₀ e z]⟩
  · push Not at h
    simp [movingCoreCutoff, movingEndCutoff_eq_zero (h _)]

omit ha in
private theorem abs_movingCoreCutoff_le_one {R₀ : ℝ} (hR₀ : 1 ≤ R₀) {z : ℝ × ℝ} :
    |movingCoreCutoff c a R₀ z| ≤ 1 :=
  abs_le.2 ⟨by linarith [(movingCoreCutoff_mem_Icc hsep hout hR₀ (z := z)).1],
    (movingCoreCutoff_mem_Icc hsep hout hR₀).2⟩

omit ha in
private theorem movingCoreCutoff_eq_zero {R₀ : ℝ} (hR₀ : 1 ≤ R₀) {e : Option ι} {z : ℝ × ℝ}
    (h : R₀ + 1 ≤ movingEndCoord c a e z) :
    movingCoreCutoff c a R₀ z = 0 := by
  rw [movingCoreCutoff, Finset.sum_eq_single e (fun e' _ he' ↦
    movingEndCutoff_eq_zero_of_ne hsep hout hR₀ (Ne.symm he') (by linarith)) (by simp),
    movingEndCutoff_eq_one h, sub_self]

omit [Fintype ι] in
/-- Where the derivative of an end cutoff is nonzero, the point lies in `Σ_{R₀ + 1}`. -/
private theorem mem_movingEndsTruncation_of_fderiv_movingEndCutoff_ne_zero {R₀ : ℝ}
    (hR₀ : 1 < R₀) {e : Option ι} {z : ℝ × ℝ} (hz : z ∈ movingEndsDomain c)
    (h : fderiv ℝ (movingEndCutoff c a R₀ e) z ≠ 0) :
    z ∈ movingEndsTruncation c a (R₀ + 1) := by
  obtain ⟨h₁, h₂⟩ := mem_Icc_of_fderiv_movingEndCutoff_ne_zero (by linarith) hz h
  refine (mem_preimage_puncturedSphereTruncation_iff ha (by linarith)).2 ⟨hz, fun e' ↦ ?_⟩
  rcases eq_or_ne e e' with rfl | hee'
  · exact h₂
  · linarith [movingEndCoord_le_one_of_ne hsep hout hee' (by linarith)]

/-- Where the derivative of the core cutoff is nonzero, the point lies in `Σ_{R₀ + 1}`. -/
private theorem mem_movingEndsTruncation_of_fderiv_movingCoreCutoff_ne_zero {R₀ : ℝ}
    (hR₀ : 1 < R₀) {z : ℝ × ℝ} (hz : z ∈ movingEndsDomain c)
    (h : fderiv ℝ (movingCoreCutoff c a R₀) z ≠ 0) :
    z ∈ movingEndsTruncation c a (R₀ + 1) := by
  rw [fderiv_movingCoreCutoff (by linarith) hz, neg_ne_zero] at h
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact mem_movingEndsTruncation_of_fderiv_movingEndCutoff_ne_zero ha hsep hout hR₀ hz he

omit hsep hout in
/-- On `Σ_{R₀}` the core cutoff is `1` to first order. -/
private theorem movingCoreCutoff_eq_one_and_fderiv_eq_zero {R₀ : ℝ} (hR₀ : 1 ≤ R₀)
    {z : ℝ × ℝ} (hz : z ∈ movingEndsTruncation c a R₀) :
    movingCoreCutoff c a R₀ z = 1 ∧ fderiv ℝ (movingCoreCutoff c a R₀) z = 0 := by
  obtain ⟨hU, hle⟩ := (mem_preimage_puncturedSphereTruncation_iff ha (by linarith)).1 hz
  refine ⟨by simp [movingCoreCutoff, movingEndCutoff_eq_zero (hle _)], ?_⟩
  rw [fderiv_movingCoreCutoff (by linarith) hU, neg_eq_zero]
  refine Finset.sum_eq_zero fun e _ ↦ by_contra fun h ↦ ?_
  obtain ⟨h₁, -⟩ := mem_Icc_of_fderiv_movingEndCutoff_ne_zero (by linarith) hU h
  -- On the collar the cutoff has derivative `ψ'(2 (s - R₀) - 1) = ψ'(-1) = 0` at `s = R₀`.
  have hs : movingEndCoord c a e z = R₀ := le_antisymm (hle e) h₁
  have h₀ : e = none → Complex.equivRealProdCLM.symm z ≠ 0 := by
    rintro rfl
    exact equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none (c := c) (a := a) (by linarith)
  exact h (by rw [(hasFDerivAt_movingEndCutoff R₀ hU h₀).fderiv, hs,
    Real.smoothTransition.deriv_of_nonpos (by linarith), zero_smul])

omit [FiniteDimensional ℝ V] [Fintype ι] ha hsep hout in
/-- The cut-off section `β_e ξ` of the end `e` is supported in the chart of the end beyond any
height `R < R₀`. -/
private theorem tsupport_movingEndCutoff_smul_subset {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : R < R₀)
    {e : Option ι} {ξ : ℝ × ℝ → V} (hξU : tsupport ξ ⊆ movingEndsDomain c) :
    tsupport (fun z ↦ movingEndCutoff c a R₀ e z • ξ z) ⊆
      movingEndChart c a e '' (Ioi R ×ˢ univ) := by
  intro z hz
  have hzU : z ∈ movingEndsDomain c := hξU (tsupport_smul_subset_right _ _ hz)
  -- The cut-off section vanishes near every point where `s_e < R₀`.
  have hle : R₀ ≤ movingEndCoord c a e z := by
    refine le_of_not_gt fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz
    rcases movingEndCutoff_eventuallyEq_zero_or_ne_zero (c := c) (a := a) hR₀.le e z with h₀ | h₀
    · filter_upwards [h₀] with w hw
      simp [hw]
    filter_upwards [(contDiffAt_movingEndCoord (n := 0) (fun i _ _ ↦ hzU i)
      h₀).continuousAt.eventually (Iio_mem_nhds h)] with w hw
    simp [movingEndCutoff_eq_zero (le_of_lt hw)]
  obtain ⟨ζ, hζ, hζz⟩ := exists_movingEndChart_eq (by linarith)
  exact ⟨ζ, ⟨by rw [mem_Ioi, hζ]; linarith, mem_univ _⟩, hζz⟩

omit [FiniteDimensional ℝ V] in
/-- The cut-off section `(1 - ∑_e β_e) ξ` of the core is supported in `Σ_{R₀ + 1}`. -/
private theorem tsupport_movingCoreCutoff_smul_subset {R₀ : ℝ} (hR₀ : 1 ≤ R₀) {ξ : ℝ × ℝ → V}
    (hξU : tsupport ξ ⊆ movingEndsDomain c) :
    tsupport (fun z ↦ movingCoreCutoff c a R₀ z • ξ z) ⊆ movingEndsTruncation c a (R₀ + 1) := by
  intro z hz
  have hzU : z ∈ movingEndsDomain c := hξU (tsupport_smul_subset_right _ _ hz)
  refine (mem_preimage_puncturedSphereTruncation_iff ha (by linarith)).2
    ⟨hzU, fun e ↦ le_of_not_gt fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  -- Beyond `R₀ + 1 > 0` on the output end, the point is not `0`.
  have h₀ : e = none → Complex.equivRealProdCLM.symm z ≠ 0 := by
    rintro rfl
    exact equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none (c := c) (a := a) (by linarith)
  filter_upwards [(contDiffAt_movingEndCoord (n := 0) (fun i _ _ ↦ hzU i)
      h₀).continuousAt.eventually (Ioi_mem_nhds h)] with w hw
  simp [movingCoreCutoff_eq_zero hsep hout hR₀ (le_of_lt hw)]

end Geometry

/-! ### The linearized operator on cut-off sections -/

omit [Fintype ι] [FiniteDimensional ℝ V] in
/-- The cut-off section `β_e ξ` of the end `e` of a `C²` section supported in the sphere is
`C²`. -/
private theorem contDiff_movingEndCutoff_smul [Finite ι] {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) (e : Option ι) {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 2 ξ)
    (hξU : tsupport ξ ⊆ movingEndsDomain c) :
    ContDiff ℝ 2 fun z ↦ movingEndCutoff c a R₀ e z • ξ z :=
  (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right
    (fun _ hz ↦ (contDiffAt_movingEndCutoff hR₀ e hz).contDiffWithinAt) hξ.contDiffOn
    (isOpen_movingEndsDomain c) hξU

omit [Fintype ι] [FiniteDimensional ℝ V] in
/-- **The end piece.** Let `G ξ` be a field `ξ` read on the end `e`, such that multiplying `ξ` by a
function `f` multiplies `G ξ` by `f ∘ ψ_e`, and such that `G ξ` has integrable energy beyond the
height `2` for every `C¹` field `ξ` with compact support in the sphere. Beyond `R₀ + 1` on the end
`e`, a field agrees with its cut-off `β_e ξ`, so the energy of `G ξ` there is at most the energy of
`G (β_e ξ)` on the end beyond `2`. -/
private theorem setIntegral_sobolevDensity_le_movingEndCutoff [Finite ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ha : ∀ i, a i ≠ 0) {R₀ : ℝ} (hR₀ : 1 ≤ R₀)
    (e : Option ι) {G : (ℝ × ℝ → V) → ℝ × ℝ → F}
    (hG : ∀ (f : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) ζ,
      G (fun z ↦ f z • ξ z) ζ = f (movingEndChart c a e ζ) • G ξ ζ)
    (hGI : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 1 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ movingEndsDomain c → IntegrableOn (sobolevDensity (G ξ)) (Ioi 2 ×ˢ Icc 0 1))
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 2 ξ) (hξc : HasCompactSupport ξ)
    (hξU : tsupport ξ ⊆ movingEndsDomain c) :
    ∫ ζ in Ioi (R₀ + 1) ×ˢ Icc (0 : ℝ) 1, sobolevDensity (G ξ) ζ ≤
      ∫ ζ in Ioi 2 ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (G fun z ↦ movingEndCutoff c a R₀ e z • ξ z) ζ := by
  have hβξ := contDiff_movingEndCutoff_smul (a := a) (R₀ := R₀) (by linarith) e hξ hξU
  calc _ = ∫ ζ in Ioi (R₀ + 1) ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (G fun z ↦ movingEndCutoff c a R₀ e z • ξ z) ζ := by
        refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Icc) fun ζ hζ ↦ ?_
        refine (sobolevDensity_congr_of_eventuallyEq ?_).symm
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ.1] with ζ' hζ'
        rw [hG, movingEndCutoff_eq_one
          (by rw [movingEndCoord_movingEndChart (fun i _ ↦ ha i)]; exact le_of_lt hζ'), one_smul]
    _ ≤ _ := setIntegral_mono_set (hGI (hβξ.of_le one_le_two)
        (hξc.mono (support_smul_subset_right _ ξ)) ((tsupport_smul_subset_right _ _).trans hξU))
        (ae_of_all _ fun ζ ↦ sobolevDensity_nonneg _ ζ)
        (.of_forall fun _ hζ ↦ prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl hζ)

omit [Fintype ι] in
/-- **The end estimate on a cut-off section.** If `D_u` controls the energy on the end `e` in its
chart for sections supported beyond the height `Re < R₀`, then the energy of a section beyond
`R₀ + 1` on that end is controlled by `D_u ξ` and by `ξ` on `Σ_{R₀ + 1}`, through the cut-off
section `β_e ξ`; here `M` bounds the derivative of `β_e` and `B` bounds `J` along `u` on
`Σ_{R₀ + 1}`. -/
private theorem setIntegral_sobolevDensity_comp_movingEndChart_le_of_end [Finite ι]
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z))
    (hu : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1 u z) {R₀ : ℝ} (hR₀ : 1 < R₀) (e : Option ι)
    {Ce Re : ℝ} (hRe : Re < R₀)
    (hend : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ movingEndChart c a e '' (Ioi Re ×ˢ univ) →
      ∫ ζ in Ioi 2 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (ξ ∘ movingEndChart c a e) ζ ≤
        Ce * ∫ z, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2)
    {M B : ℝ}
    (hM : ∀ z ∈ movingEndsTruncation c a (R₀ + 1), ‖fderiv ℝ (movingEndCutoff c a R₀ e) z‖ ≤ M)
    (hB : ∀ z ∈ movingEndsTruncation c a (R₀ + 1), ‖J z (u z)‖ ≤ B) {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ 2 ξ) (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ movingEndsDomain c) :
    ∫ ζ in Ioi (R₀ + 1) ×ˢ Icc (0 : ℝ) 1, sobolevDensity (ξ ∘ movingEndChart c a e) ζ ≤
      max Ce 0 * (2 * (∫ z, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2) +
        2 * (M * (1 + B)) ^ 2 * ∫ z in movingEndsTruncation c a (R₀ + 1), ‖ξ z‖ ^ 2) := by
  have hβξ := contDiff_movingEndCutoff_smul (a := a) (R₀ := R₀) (by linarith) e hξ hξU
  have hD := ω.integral_norm_floerLinearization_fun_smul_sq_le (isOpen_movingEndsDomain c) hJ hKs
    hKt hu (isCompact_preimage_puncturedSphereTruncation c a _)
    (fun z hz ↦ contDiffAt_movingEndCutoff (by linarith) e hz)
    (fun z _ ↦ abs_le.2 ⟨by linarith [movingEndCutoff_nonneg (c := c) (a := a) R₀ e z],
      movingEndCutoff_le_one R₀ e z⟩)
    (fun z hz ↦ mem_movingEndsTruncation_of_fderiv_movingEndCutoff_ne_zero ha hsep hout hR₀ hz)
    hM hB hξ hξc hξU
  have hD₀ : 0 ≤ ∫ z, ‖ω.floerLinearization J Ks Kt u
      (fun w ↦ movingEndCutoff c a R₀ e w • ξ w) z‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  refine (setIntegral_sobolevDensity_le_movingEndCutoff ha hR₀.le e
    (G := fun ξ ↦ ξ ∘ movingEndChart c a e) (fun _ _ _ ↦ rfl) (fun _ hθ hθc hθU ↦ ?_) hξ hξc
    hξU).trans <|
    (hend hβξ (hξc.mono (support_smul_subset_right _ ξ))
      (tsupport_movingEndCutoff_smul_subset (by linarith) hRe hξU)).trans ?_
  · cases e with
    | none =>
      rw [movingEndChart_none]
      exact integrableOn_sobolevDensity_comp_positiveEndChart_inf hθ hθc 2
    | some i =>
      rw [movingEndChart_some]
      exact integrableOn_sobolevDensity_comp_realChart_add_mul_cylindricalEndLift hθ (a i)
        (equivRealProdCLM_notMem_of_subset hθU i) 2
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hD₀).trans
    (mul_le_mul_of_nonneg_left hD (le_max_right _ _))

/-- **Patching at one height.** If `D_u` controls the energy on every end `e` in its chart for
sections supported beyond the height `R e`, then for every height `R₀ > 1` above the `R e`, the
energy of a section beyond `R₀ + 1` on the ends and on the truncation `Σ_{R₀}` is controlled by
`D_u ξ` and by `ξ` on `Σ_{R₀ + 1}`. -/
private theorem exists_forall_sum_setIntegral_add_setIntegral_le_of_movingEnds_aux
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ movingEndsDomain c, ω.Compatible (J z (u z))) {C R : Option ι → ℝ}
    (hend : ∀ e ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ movingEndChart c a e '' (Ioi (R e) ×ˢ univ) →
      ∫ ζ in Ioi 2 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (ξ ∘ movingEndChart c a e) ζ ≤
        C e * ∫ z, ‖ω.floerLinearization
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2)
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hR : ∀ e, R e < R₀) :
    ∃ C', 0 ≤ C' ∧ ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ movingEndsDomain c →
      (∑ e, ∫ ζ in Ioi (R₀ + 1) ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (ξ ∘ movingEndChart c a e) ζ) +
          ∫ z in movingEndsTruncation c a R₀, sobolevDensity ξ z ≤
        C' * ((∫ z, ‖ω.floerLinearization
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2) +
          ∫ z in movingEndsTruncation c a (R₀ + 1), ‖ξ z‖ ^ 2) := by
  set K := movingEndsTruncation c a (R₀ + 1)
  have hK : IsCompact K := isCompact_preimage_puncturedSphereTruncation c a _
  have hKU : K ⊆ movingEndsDomain c := preimage_puncturedSphereTruncation_subset ha _
  set J' : ℝ × ℝ → V → V →L[ℝ] V := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap
  -- Bounds for `J` along `u` and for the derivatives of the cutoffs on `K`.
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun z ↦ J' z (u z))
    fun z hz ↦ ((hJ z (hKU hz)).continuousAt.comp₂ continuousAt_id
      (hu z (hKU hz)).continuousAt).continuousWithinAt
  obtain ⟨M, hMe, hMc⟩ := hK.exists_forall_norm_fderiv_le
    (fun e z hz ↦ contDiffAt_movingEndCutoff (by linarith) e (hKU hz))
    fun z hz ↦ fderiv_movingCoreCutoff (by linarith) (hKU hz)
  -- The estimate on the compact core `K`.
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨C₀, hC₀, hint⟩ :=
   exists_forall_setIntegral_norm_fderiv_sq_le_mul_setIntegral_floerLinearization_of_tsupport_subset
      ω (μ := volume) hK (fun z hz ↦ hJ z (hKU hz)) (fun z hz ↦ hKs z (hKU hz))
      (fun z hz ↦ hKt z (hKU hz)) (fun z hz ↦ hu z (hKU hz)) (fun z hz ↦ hc z (hKU hz))
  set c' := M * (1 + B)
  refine ⟨∑ e, max (C e) 0 * (2 + 2 * c' ^ 2) + C₀ * (3 + 2 * c' ^ 2) + 1, by positivity,
    fun ξ hξ hξc hξU ↦ ?_⟩
  set X := ∫ z, ‖ω.floerLinearization J' Ks Kt u ξ z‖ ^ 2
  set Y := ∫ z in K, ‖ξ z‖ ^ 2
  have hX : 0 ≤ X := integral_nonneg fun _ ↦ sq_nonneg _
  have hY : 0 ≤ Y := setIntegral_nonneg hK.measurableSet fun _ _ ↦ sq_nonneg _
  -- The ends through the end cutoffs, and the core through the core cutoff.
  have hends (e : Option ι) := ω.setIntegral_sobolevDensity_comp_movingEndChart_le_of_end
    (J := J') ha hsep hout hJ hKs hKt hu hR₀ e (hR e) (hend e) (hMe e) hB hξ hξc hξU
  have hDc := ω.integral_norm_floerLinearization_fun_smul_sq_le (J := J')
    (isOpen_movingEndsDomain c) hJ hKs hKt hu hK
    (fun z hz ↦ contDiffAt_movingCoreCutoff (by linarith) hz)
    (fun _ _ ↦ abs_movingCoreCutoff_le_one hsep hout hR₀.le)
    (fun z hz ↦ mem_movingEndsTruncation_of_fderiv_movingCoreCutoff_ne_zero ha hsep hout hR₀ hz)
    hMc hB hξ hξc hξU
  have hcore : ∫ z in movingEndsTruncation c a R₀, sobolevDensity ξ z ≤
      C₀ * (2 * X + 2 * c' ^ 2 * Y + Y) + Y :=
    (ω.setIntegral_sobolevDensity_le_mul_integral_floerLinearization_smul_add (J := J')
      (isOpen_movingEndsDomain c) hJ hKs hKt hu
      (isCompact_preimage_puncturedSphereTruncation c a R₀).measurableSet hK
      (movingEndsTruncation_mono c a (by linarith)) hKU
      (fun z hz ↦ contDiffAt_movingCoreCutoff (by linarith) hz)
      (fun _ _ ↦ abs_movingCoreCutoff_le_one hsep hout hR₀.le)
      (fun z hz ↦ movingCoreCutoff_eq_one_and_fderiv_eq_zero ha hR₀.le hz) hC₀ hint hξ hξc hξU
      (tsupport_movingCoreCutoff_smul_subset ha hsep hout hR₀.le hξU)).trans (by gcongr)
  -- Summing the pieces.
  exact sum_add_le_mul_add (fun e ↦ le_max_right _ _) hC₀ hX hY hends hcore

/-! ### The formal adjoint on cut-off covector fields -/

omit [Fintype ι] in
/-- **The end estimate of the adjoint on a cut-off covector field.** If `D_u^*` controls the energy
of the pulled-back form on the end `e` in its chart, against a weight `w`, for covector fields
supported beyond the height `Re < R₀`, then the energy of the pulled-back form of a covector field
beyond `R₀ + 1` on that end is controlled by the `w`-weighted norm of `D_u^* η` and by `η` on
`Σ_{R₀ + 1}`, through the cut-off field `β_e η`; here `M` bounds the derivative of `β_e`, `B` bounds
`J` along `u` and `Λ` bounds `w` on `Σ_{R₀ + 1}`. -/
private theorem setIntegral_sobolevDensity_covectorPullback_movingEndChart_le_of_end [Finite ι]
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z))
    (hu : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1 u z) {w : ℝ × ℝ → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hwc : ContinuousOn w (movingEndsDomain c)) {R₀ : ℝ} (hR₀ : 1 < R₀) (e : Option ι)
    {Ce Re : ℝ} (hRe : Re < R₀)
    (hend : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ movingEndChart c a e '' (Ioi Re ×ˢ univ) →
      ∫ ζ in Ioi 2 ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (movingEndChart c a e) J u η) ζ ≤
        Ce * ∫ z, w z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2)
    {M B Λ : ℝ}
    (hM : ∀ z ∈ movingEndsTruncation c a (R₀ + 1), ‖fderiv ℝ (movingEndCutoff c a R₀ e) z‖ ≤ M)
    (hB : ∀ z ∈ movingEndsTruncation c a (R₀ + 1), ‖J z (u z)‖ ≤ B)
    (hΛ : ∀ z ∈ movingEndsTruncation c a (R₀ + 1), w z ≤ Λ) {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ movingEndsDomain c) :
    ∫ ζ in Ioi (R₀ + 1) ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (movingEndChart c a e) J u η) ζ ≤
      max Ce 0 * (2 * (∫ z, w z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2) +
        2 * (M * (1 + B)) ^ 2 * Λ * ∫ z in movingEndsTruncation c a (R₀ + 1), ‖η z‖ ^ 2) := by
  have hβη := contDiff_movingEndCutoff_smul (a := a) (R₀ := R₀) (by linarith) e hη hηU
  have hD := ω.integral_mul_norm_floerLinearizationAdjoint_fun_smul_sq_le
    (isOpen_movingEndsDomain c) hJ hKs hKt hu (isCompact_preimage_puncturedSphereTruncation c a _)
    (fun z hz ↦ contDiffAt_movingEndCutoff (by linarith) e hz)
    (fun z _ ↦ abs_le.2 ⟨by linarith [movingEndCutoff_nonneg (c := c) (a := a) R₀ e z],
      movingEndCutoff_le_one R₀ e z⟩)
    (fun z hz ↦ mem_movingEndsTruncation_of_fderiv_movingEndCutoff_ne_zero ha hsep hout hR₀ hz)
    hM hB hw hwc hΛ (hη.of_le one_le_two) hηc hηU
  have hD₀ : 0 ≤ ∫ z, w z * ‖ω.floerLinearizationAdjoint J Ks Kt u
      (fun z ↦ movingEndCutoff c a R₀ e z • η z) z‖ ^ 2 :=
    integral_nonneg fun z ↦ mul_nonneg (hw z) (sq_nonneg _)
  refine (setIntegral_sobolevDensity_le_movingEndCutoff ha hR₀.le e
    (G := covectorPullback (movingEndChart c a e) J u) (covectorPullback_fun_smul _ J u)
    (fun _ hθ hθc hθU ↦ ?_) hη hηc hηU).trans <|
    (hend hβη (hηc.smul_left (f := movingEndCutoff c a R₀ e))
      (tsupport_movingEndCutoff_smul_subset (by linarith) hRe hηU)).trans ?_
  · cases e with
    | none =>
      rw [movingEndChart_none]
      exact integrableOn_sobolevDensity_covectorPullback_positiveEndChart_inf
        (fun z hz ↦ hJ z (hθU hz)) (fun z hz ↦ hu z (hθU hz)) hθ hθc 2
    | some i =>
      rw [movingEndChart_some]
      exact integrableOn_sobolevDensity_covectorPullback_realChart_add_mul_cylindricalEndLift
        (fun z hz ↦ hJ z (hθU hz)) (fun z hz ↦ hu z (hθU hz)) hθ (a i)
        (equivRealProdCLM_notMem_of_subset hθU i) 2
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hD₀).trans
    (mul_le_mul_of_nonneg_left hD (le_max_right _ _))

/-- **Patching the adjoint at one height.** If the formal adjoint `D_u^*` controls the energy of
the pulled-back form on every end `e` in its chart, against a weight `w` that is continuous and
positive on the sphere, for covector fields supported beyond the height `R e`, then for every
height `R₀ > 1` above the `R e`, the energy of a covector field beyond `R₀ + 1` on the ends and on
the truncation `Σ_{R₀}` is controlled by the `w`-weighted norm of `D_u^* η` and by `η` on
`Σ_{R₀ + 1}`. -/
private theorem exists_forall_sum_setIntegral_add_setIntegral_le_of_movingEnds_adjoint_aux
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ movingEndsDomain c, ω.Compatible (J z (u z))) {w : ℝ × ℝ → ℝ}
    (hw : ∀ z, 0 ≤ w z) (hwc : ContinuousOn w (movingEndsDomain c))
    (hwU : ∀ z ∈ movingEndsDomain c, 0 < w z) {C R : Option ι → ℝ}
    (hend : ∀ e ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ movingEndChart c a e '' (Ioi (R e) ×ˢ univ) →
      ∫ ζ in Ioi 2 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (movingEndChart c a e)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ ≤
        C e * ∫ z, w z * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2)
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hR : ∀ e, R e < R₀) :
    ∃ C', 0 ≤ C' ∧ ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ movingEndsDomain c →
      (∑ e, ∫ ζ in Ioi (R₀ + 1) ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (movingEndChart c a e) (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
          ∫ z in movingEndsTruncation c a R₀, sobolevDensity η z ≤
        C' * ((∫ z, w z * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) +
          ∫ z in movingEndsTruncation c a (R₀ + 1), ‖η z‖ ^ 2) := by
  set K := movingEndsTruncation c a (R₀ + 1)
  have hK : IsCompact K := isCompact_preimage_puncturedSphereTruncation c a _
  have hKU : K ⊆ movingEndsDomain c := preimage_puncturedSphereTruncation_subset ha _
  set J' : ℝ × ℝ → V → V →L[ℝ] V := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap
  -- Bounds on `K` for `J` along `u`, for the derivatives of the cutoffs, and for `w` and `w⁻¹`.
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun z ↦ J' z (u z))
    fun z hz ↦ ((hJ z (hKU hz)).continuousAt.comp₂ continuousAt_id
      (hu z (hKU hz)).continuousAt).continuousWithinAt
  obtain ⟨M, hMe, hMc⟩ := hK.exists_forall_norm_fderiv_le
    (fun e z hz ↦ contDiffAt_movingEndCutoff (by linarith) e (hKU hz))
    fun z hz ↦ fderiv_movingCoreCutoff (by linarith) (hKU hz)
  obtain ⟨Λ, hΛ₀, hΛ⟩ := hK.exists_forall_le_and_one_le_mul_of_continuousOn (hwc.mono hKU)
    fun z hz ↦ hwU z (hKU hz)
  -- The estimate on the compact core `K`.
  obtain ⟨C₀, hC₀, hint⟩ :=
    ω.exists_forall_setIntegral_sobolevDensity_le_mul_setIntegral_floerLinearizationAdjoint_add hK
      (fun z hz ↦ hJ z (hKU hz)) (fun z hz ↦ hKs z (hKU hz)) (fun z hz ↦ hKt z (hKU hz))
      (fun z hz ↦ hu z (hKU hz)) (fun z hz ↦ hc z (hKU hz))
  set c' := M * (1 + B)
  refine ⟨∑ e, max (C e) 0 * (2 + 2 * c' ^ 2 * Λ) + C₀ * Λ * (2 + 2 * c' ^ 2 * Λ) + C₀,
    by positivity, fun η hη hηc hηU ↦ ?_⟩
  set X := ∫ z, w z * ‖ω.floerLinearizationAdjoint J' Ks Kt u η z‖ ^ 2
  set Y := ∫ z in K, ‖η z‖ ^ 2
  have hX : 0 ≤ X := integral_nonneg fun z ↦ mul_nonneg (hw z) (sq_nonneg _)
  have hY : 0 ≤ Y := setIntegral_nonneg hK.measurableSet fun _ _ ↦ sq_nonneg _
  -- The ends and the core, through their cutoffs.
  have hends (e : Option ι) :=
    ω.setIntegral_sobolevDensity_covectorPullback_movingEndChart_le_of_end (J := J') ha hsep hout
      hJ hKs hKt hu hw hwc hR₀ e (hR e) (hend e) (hMe e) hB (fun z hz ↦ (hΛ z hz).1) hη hηc
      hηU
  have hcore : ∫ z in movingEndsTruncation c a R₀, sobolevDensity η z ≤
      C₀ * (Λ * (2 * X + 2 * c' ^ 2 * Λ * Y) + Y) :=
    (ω.setIntegral_sobolevDensity_le_mul_integral_mul_norm_floerLinearizationAdjoint_smul_add
      (J := J') (isOpen_movingEndsDomain c) hJ hKs hKt hu
      (isCompact_preimage_puncturedSphereTruncation c a R₀).measurableSet hK
      (movingEndsTruncation_mono c a (by linarith)) hKU
      (fun z hz ↦ contDiffAt_movingCoreCutoff (by linarith) hz)
      (fun _ _ ↦ abs_movingCoreCutoff_le_one hsep hout hR₀.le)
      (fun z hz ↦ movingCoreCutoff_eq_one_and_fderiv_eq_zero ha hR₀.le hz) hw hwc hΛ₀
      (fun z hz ↦ (hΛ z hz).2) hC₀ hint hη hηU
      (by simpa only [K] using tsupport_movingCoreCutoff_smul_subset ha hsep hout hR₀.le hηU)).trans
      (by gcongr; exact ω.integral_mul_norm_floerLinearizationAdjoint_fun_smul_sq_le (J := J')
            (isOpen_movingEndsDomain c) hJ hKs hKt hu hK
            (fun z hz ↦ contDiffAt_movingCoreCutoff (by linarith) hz)
            (fun _ _ ↦ abs_movingCoreCutoff_le_one hsep hout hR₀.le)
            (fun z hz ↦
              mem_movingEndsTruncation_of_fderiv_movingCoreCutoff_ne_zero ha hsep hout hR₀ hz)
            hMc hB hw hwc (fun z hz ↦ (hΛ z hz).1) (hη.of_le one_le_two) hηc hηU)
  -- Summing the pieces.
  exact sum_add_le_mul_add_of_weight (fun e ↦ le_max_right _ _) hC₀ hΛ₀ hX hY hends hcore

/-! ### Patching the semi-Fredholm estimates -/

/-- **Patching end estimates into the semi-Fredholm estimate on a sphere with moving input ends.**
Let the discs `‖w - c i‖ < ‖a i‖ / 2` of the input ends be pairwise disjoint and lie in the disc
`‖w‖ ≤ 2 exp (2π)`, with nonzero scales. Let `J(z)` be compatible along `u` on the sphere minus
the centers `c i`, with `J` `C¹` and `K_s`, `K_t` `C²` at the points `(z, u z)`, and `u` `C¹` there.
Suppose that on each end the linearized Floer operator `D_u` controls the energy in the chart of
the end: on the input end `i`, read in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))`, every
`C²` section `ξ` with compact support in `ψ_i ((R i, ∞) × ℝ)` satisfies
`∫_{(2, ∞) × [0, 1]} (‖∂s (ξ ∘ ψ_i)‖² + ‖∂t (ξ ∘ ψ_i)‖² + ‖ξ ∘ ψ_i‖²) ≤ C i ∫ ‖D_u ξ‖²`, and
likewise on the output end in the chart `φ'_∞` beyond `Rout`, with the constant `Cout`. Then there
are `C ≥ 0` and `T ≥ 2` such that every `C²` section `ξ` with compact support in the sphere minus
the centers satisfies

`∑_i ∫_{(T, ∞) × [0, 1]} (‖∂s (ξ ∘ ψ_i)‖² + ‖∂t (ξ ∘ ψ_i)‖² + ‖ξ ∘ ψ_i‖²)`
`  + ∫_{(T, ∞) × [0, 1]} (‖∂s (ξ ∘ φ'_∞)‖² + ‖∂t (ξ ∘ φ'_∞)‖² + ‖ξ ∘ φ'_∞‖²)`
`  + ∫_{Σ_T} (‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²) ≤ C (∫ ‖D_u ξ‖² + ∫_{Σ_{T + 1}} ‖ξ‖²)`,

where `Σ_T` is the truncation `TauCeti.ThricePuncturedSphere.puncturedSphereTruncation c a T`. -/
theorem
    exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearization_add_of_movingEnds_of_ends
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J z (u z)))
    {C R : ι → ℝ}
    (hend : ∀ i ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆
        realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) '' (Ioi (R i) ×ˢ univ) →
      ∫ ζ in Ioi 2 ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (ξ ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ ≤
        C i * ∫ z, ‖ω.floerLinearization
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2)
    {Cout Rout : ℝ}
    (hendOut : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ positiveEndChart inf '' (Ioi Rout ×ˢ univ) →
      ∫ ζ in Ioi 2 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (ξ ∘ positiveEndChart inf) ζ ≤
        Cout * ∫ z, ‖ω.floerLinearization
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2) :
    ∃ C', 0 ≤ C' ∧ ∃ T, 2 ≤ T ∧ ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} →
      (∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (ξ ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) +
        (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (ξ ∘ positiveEndChart inf) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T,
          sobolevDensity ξ z ≤
        C' * ((∫ z, ‖ω.floerLinearization
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2) +
          ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (T + 1),
            ‖ξ z‖ ^ 2) := by
  -- Index the ends by `Option ι`, with `none` the output end.
  let Ce : Option ι → ℝ := fun e ↦ e.elim Cout C
  let Re : Option ι → ℝ := fun e ↦ e.elim Rout R
  have hend' (e : Option ι) ⦃ξ : ℝ × ℝ → V⦄ (hξ : ContDiff ℝ 2 ξ) (hξc : HasCompactSupport ξ)
      (hξR : tsupport ξ ⊆ movingEndChart c a e '' (Ioi (Re e) ×ˢ univ)) :
      ∫ ζ in Ioi 2 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (ξ ∘ movingEndChart c a e) ζ ≤
        Ce e * ∫ z, ‖ω.floerLinearization
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2 := by
    cases e with
    | none =>
      rw [movingEndChart_none] at hξR ⊢
      exact hendOut hξ hξc hξR
    | some i =>
      rw [movingEndChart_some] at hξR ⊢
      exact hend i hξ hξc hξR
  obtain ⟨C', hC', T, hT, hest⟩ := exists_forall_sum_setIntegral_add_setIntegral_le_of_forall_le
    (K := movingEndsTruncation c a) (isCompact_preimage_puncturedSphereTruncation c a)
    (fun _ _ h ↦ movingEndsTruncation_mono c a h) (r := 2) (S := movingEndsDomain c) (R := Re)
    (G := fun e ξ ↦ ξ ∘ movingEndChart c a e) fun _ hR₀ hR ↦
      ω.exists_forall_sum_setIntegral_add_setIntegral_le_of_movingEnds_aux ha hsep hout hJ hKs hKt
        hu hc hend' (by linarith) hR
  refine ⟨C', hC', T, hT, fun ξ hξ hξc hξU ↦ ?_⟩
  have h := hest hξ hξc hξU
  rw [Fintype.sum_option] at h
  simp only [movingEndChart_none, movingEndChart_some, movingEndsTruncation] at h
  linarith

/-- **Patching end estimates into the semi-Fredholm estimate of the formal adjoint on a sphere with
moving input ends.** Let the discs `‖w - c i‖ < ‖a i‖ / 2` of the input ends be pairwise disjoint
and lie in the disc `‖w‖ ≤ 2 exp (2π)`, with nonzero scales. Let `J(z)` be compatible along `u` on
the sphere minus the centers `c i`, with `J` `C¹` and `K_s`, `K_t` `C²` at the points `(z, u z)`,
and `u` `C¹` there, and let `w ≥ 0` be a weight that is continuous and positive there. Suppose that
on each end the formal adjoint `D_u^*` of the linearized Floer operator controls the energy of
covector fields read in the chart of the end: on the input end `i`, read in the chart
`ψ_i = realChart (z ↦ c i + a i φ₀(z))`, every `C²` covector field `η` with compact support in
`ψ_i ((R i, ∞) × ℝ)` satisfies
`∫_{(2, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ C i ∫ w ‖D_u^* η‖²`, where
`η' = η (ψ_i ·) ∘ (a + b J)` is `η` read in the chart as a `(0, 1)`-form
(`TauCeti.Floer.covectorPullback`), and likewise on the output end in the chart `φ'_∞` beyond
`Rout`, with the constant `Cout`. Then there are `C ≥ 0` and `T ≥ 2` such that every `C²` covector
field `η` with compact support in the sphere minus the centers satisfies

`∑_i ∫_{(T, ∞) × [0, 1]} (‖∂s η'_i‖² + ‖∂t η'_i‖² + ‖η'_i‖²)`
`  + ∫_{(T, ∞) × [0, 1]} (‖∂s η'_∞‖² + ‖∂t η'_∞‖² + ‖η'_∞‖²)`
`  + ∫_{Σ_T} (‖∂s η‖² + ‖∂t η‖² + ‖η‖²) ≤ C (∫ w ‖D_u^* η‖² + ∫_{Σ_{T + 1}} ‖η‖²)`,

where `η'_i` and `η'_∞` are `η` read in the charts `ψ_i` and `φ'_∞`, and `Σ_T` is the truncation
`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation c a T`. This is the counterpart for the
formal adjoint of
`exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearization_add_of_movingEnds_of_ends`.
-/
theorem
  exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearizationAdjoint_of_movingEnds_of_ends
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J z (u z)))
    {w : ℝ × ℝ → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hwc : ContinuousOn w {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hwU : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → 0 < w z) {C R : ι → ℝ}
    (hend : ∀ i ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆
        realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) '' (Ioi (R i) ×ˢ univ) →
      ∫ ζ in Ioi 2 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ ≤
        C i * ∫ z, w z * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2)
    {Cout Rout : ℝ}
    (hendOut : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ positiveEndChart inf '' (Ioi Rout ×ˢ univ) →
      ∫ ζ in Ioi 2 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart inf)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ ≤
        Cout * ∫ z, w z * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) :
    ∃ C', 0 ≤ C' ∧ ∃ T, 2 ≤ T ∧ ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η →
      HasCompactSupport η → tsupport η ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} →
      (∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart inf)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T,
          sobolevDensity η z ≤
        C' * ((∫ z, w z * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) +
          ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (T + 1),
            ‖η z‖ ^ 2) := by
  -- Index the ends by `Option ι`, with `none` the output end.
  let Ce : Option ι → ℝ := fun e ↦ e.elim Cout C
  let Re : Option ι → ℝ := fun e ↦ e.elim Rout R
  have hend' (e : Option ι) ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄ (hη : ContDiff ℝ 2 η)
      (hηc : HasCompactSupport η)
      (hηR : tsupport η ⊆ movingEndChart c a e '' (Ioi (Re e) ×ˢ univ)) :
      ∫ ζ in Ioi 2 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (movingEndChart c a e)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ ≤
        Ce e * ∫ z, w z * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2 := by
    cases e with
    | none =>
      rw [movingEndChart_none] at hηR ⊢
      exact hendOut hη hηc hηR
    | some i =>
      rw [movingEndChart_some] at hηR ⊢
      exact hend i hη hηc hηR
  obtain ⟨C', hC', T, hT, hest⟩ := exists_forall_sum_setIntegral_add_setIntegral_le_of_forall_le
    (K := movingEndsTruncation c a) (isCompact_preimage_puncturedSphereTruncation c a)
    (fun _ _ h ↦ movingEndsTruncation_mono c a h) (r := 2) (S := movingEndsDomain c) (R := Re)
    (G := fun e η ↦ covectorPullback (movingEndChart c a e)
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) fun _ hR₀ hR ↦
      ω.exists_forall_sum_setIntegral_add_setIntegral_le_of_movingEnds_adjoint_aux ha hsep hout hJ
        hKs hKt hu hc hw hwc hwU hend' (by linarith) hR
  refine ⟨C', hC', T, hT, fun η hη hηc hηU ↦ ?_⟩
  have h := hest hη hηc hηU
  rw [Fintype.sum_option] at h
  simp only [movingEndChart_none, movingEndChart_some, movingEndsTruncation] at h
  linarith

end TauCeti.SymplecticForm

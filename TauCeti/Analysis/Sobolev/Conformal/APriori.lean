/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Sobolev.Conformal.Height
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Data.ENNReal.Absorption

/-!
# A priori estimates for bounded solutions of first-order equations

Let `U` be an open subset of the plane with a conformal metric `ρ (ds² + dt²)` and a height function
(`TauCeti.ConformalSobolev.IsHeight`), such as a punctured sphere with cylindrical ends, and let
`D` be a first-order operator with closed range and finite-dimensional kernel on `W^{1,p}_0(U)`,
`1 < p < ∞`. This file shows that a bounded `C¹` map `ξ` on `U` which solves the equation of `D` up
to a small multiple of its jet and a term `g` in `Lᵖ` satisfies

`‖(ξ, ξ₁, ξ₂)‖_{Lᵖ} ≤ C (‖g‖_{Lᵖ} + ‖ξ‖_{Lᵖ(L)})`

for a compact set `L ⊆ U`, where `(ξ, ξ₁, ξ₂)` is the orthonormal jet of `ξ`, whose `Lᵖ` norm is
the `W^{1,p}` norm. No decay of `ξ` along the ends of `U` is assumed, nor that its jet is in `Lᵖ`.

Consequently, for a quasilinear equation `ξ₁ + A(z, ξ) ξ₂ + G(z, ξ) = 0` with `G(z, 0) = 0` whose
linearization at `0` is of this kind, the solutions which are uniformly small are in
`W^{1,p}_0(U)` and small there, and so are those of an equation with a small perturbation
supported over a fixed compact set. This compares the topology of uniform convergence, in which
solutions of elliptic equations on manifolds are given, with that of the Sobolev space in which the
implicit function theorem and the Sard-Smale theorem apply.

## The proof

By composing the height function with functions on the line there are cutoffs `χ n` which exhaust
`U` with gradients tending to `0` in `Lᵖ`
(`TauCeti.ConformalSobolev.IsHeight.exists_cutoff_tendsto_eLpNorm`); this is where `p > 1` is used.
The cut-off sections `χ n ξ` are in `W^{1,p}_0(U)` and satisfy the a priori estimate of a
semi-Fredholm operator
(`TauCeti.ConformalSobolev.IsHeight.exists_norm_le_mul_norm_add_norm_restrictValue`). The multiple
of the jet is absorbed, and the error from the gradient of `χ n` is at most a constant times
`sup ‖ξ‖` times its norm. Let `n → ∞` and use Fatou's lemma.

## Main results

In the namespace `TauCeti.ConformalSobolev`:

* `IsHeight.eLpNorm_orthonormalJet_le_of_estimate`: an estimate on `W^{1,p}_0(U)` holds for bounded
  approximate solutions.
* `IsHeight.exists_eLpNorm_orthonormalJet_le`: the estimate for a first-order operator with closed
  range and finite-dimensional kernel.
* `exists_pos_forall_norm_firstOrderJetCoeff_sub_le`: at a jet with small value a quasilinear
  expression differs from its linearization at `0` by at most a small multiple of the jet.
* `IsHeight.exists_pos_forall_exists_norm_lt_ae_eq_orthonormalJet`: uniformly small solutions of a
  slightly perturbed quasilinear equation are small in `W^{1,p}_0(U)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A, on the implicit function theorem, and
  Section 3.1, on its application to the Cauchy-Riemann operator.
* R. Lockhart and R. McOwen, *Elliptic differential operators on noncompact manifolds*, Ann. Scuola
  Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), 409-447, on Fredholm operators on manifolds with
  cylindrical ends.
-/

public section

open Function MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set (ℝ × ℝ)} {ρ τ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If the coefficient field `M` is small on the jet `v` with value of norm at most `R`, up to an
error `g`, then its value on the jet cut off by `χ` with `|χ| ≤ 1` is bounded by that jet, the
gradient of `χ` and `g`. -/
private theorem norm_apply_cutoffCoeff_le {M : V × V × V →L[ℝ] W} {χ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    {v : V × V × V} {η C R g : ℝ} (hη : 0 ≤ η) (hC : ‖M‖ ≤ C) (hR : ‖v.1‖ ≤ R)
    (hχ : ‖χ z‖ ≤ 1) (hM : ‖M v‖ ≤ η * ‖v‖ + g) :
    ‖M (cutoffCoeff V ρ χ z v)‖ ≤ η * ‖cutoffCoeff V ρ χ z v‖ +
      (η + C) * R * ((√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖) + |g| := by
  set h := cutoffCoeff V ρ χ z v
  set d := (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖
  have he : ‖h - χ z • v‖ ≤ d * R := (norm_cutoffCoeff_sub_smul_le χ z v).trans (by gcongr)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  calc ‖M h‖ = ‖χ z • M v + M (h - χ z • v)‖ := by rw [← map_smul, ← map_add, add_sub_cancel]
    _ ≤ ‖χ z‖ * (η * ‖v‖ + |g|) + C * (d * R) := by
        refine norm_add_le_of_le ?_ ((M.le_opNorm _).trans (by gcongr))
        rw [norm_smul]
        gcongr
        exact hM.trans (by gcongr; exact le_abs_self g)
    _ ≤ η * ‖h - (h - χ z • v)‖ + |g| + C * (d * R) := by
        rw [sub_sub_cancel, norm_smul]
        nlinarith [mul_le_of_le_one_left (abs_nonneg g) hχ]
    _ ≤ η * (‖h‖ + d * R) + |g| + C * (d * R) := by
        gcongr
        exact norm_sub_le_of_le le_rfl he
    _ = _ := by ring

variable [CompleteSpace V]

/-- The orthonormal jet of a `C¹` map, cut off by a `C¹` function with compact support in `U`, is an
element of `W^{1,p}_0(U)`. -/
private theorem exists_toLp_cutoffCoeff_orthonormalJet_mem_W1p (hρ : IsWeight U ρ)
    (hτ : IsHeight U ρ τ) (hpt : p ≠ ∞) {ξ : ℝ × ℝ → V} (hξ : ContDiffOn ℝ 1 ξ U) {χ : ℝ × ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    ∃ h : MemLp (fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)) p (areaMeasure U ρ),
      h.toLp _ ∈ W1p V U ρ p := by
  have h : MemLp (fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)) p (areaMeasure U ρ) := by
    refine memLp_areaMeasure_of_continuousOn hρ ((continuousOn_cutoffCoeff hρ.continuousOn hρ.pos
      hχ.continuous.continuousOn (hχ.continuous_fderiv one_ne_zero).continuousOn).clm_apply
        (continuousOn_orthonormalJet hρ hξ)) hχc hχU (fun z hz ↦ ?_) p
    rw [cutoffCoeff_of_eventuallyEq (b := 0) (notMem_tsupport_iff_eventuallyEq.1 hz)]
    simp
  exact ⟨h, ((isWeakJet_orthonormalJet hρ hξ).cutoffCoeff hρ hχ.contDiffOn one_ne_zero).toLp_mem_W1p
    hρ hτ hpt h⟩

/-- **The cut-off jet of an approximate solution.** Let `ξ` be bounded by `R` and satisfy
`‖M z (j z)‖ ≤ η ‖j z‖ + g z` for its orthonormal jet `j`. If `‖x‖ ≤ K (‖D x‖ + ‖x‖_{Lᵖ(L)})` on
`W^{1,p}_0(U)` for the first-order operator `D` of `M`, and `K η ≤ 1 / 2`, then the `Lᵖ` norm of the
jet cut off by `χ` is bounded by the gradient of `χ` in the metric, by `g` and by `ξ` on `L`. -/
private theorem eLpNorm_cutoffCoeff_orthonormalJet_le (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ)
    (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (areaMeasure U ρ)) {K : ℝ≥0}
    {L : Set (ℝ × ℝ)} (hK : ∀ x : W1p V U ρ p, ‖x‖ₑ ≤ K * (‖jetOperator p (areaMeasure U ρ) M x‖ₑ +
      ‖restrictValue V U ρ p L x‖ₑ))
    {C η R : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ z ∂areaMeasure U ρ, ‖M z‖ ≤ C) (hη : 0 ≤ η)
    (hKη : (K : ℝ≥0∞) * ENNReal.ofReal η ≤ 2⁻¹) {ξ : ℝ × ℝ → V} (hξ : ContDiffOn ℝ 1 ξ U)
    (hR : ∀ z ∈ U, ‖ξ z‖ ≤ R) {g : ℝ × ℝ → ℝ}
    (hMξ : ∀ z ∈ U, ‖M z (orthonormalJet ρ ξ z)‖ ≤ η * ‖orthonormalJet ρ ξ z‖ + g z)
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hχ1 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) :
    eLpNorm (fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)) p (areaMeasure U ρ) ≤
      2 * (K * eLpNorm ξ p ((areaMeasure U ρ).restrict L) + K * (ENNReal.ofReal ((η + C) * |R|) *
        eLpNorm (fun z ↦ (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖) p (areaMeasure U ρ) +
          eLpNorm g p (areaMeasure U ρ))) := by
  set μ := areaMeasure U ρ
  set h : ℝ × ℝ → V × V × V := fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)
  set d : ℝ × ℝ → ℝ := fun z ↦ (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖
  have hχ1' (z) : ‖χ z‖ ≤ 1 := (Real.norm_of_nonneg (hχ1 z).1).trans_le (hχ1 z).2
  obtain ⟨hh, hhW⟩ := exists_toLp_cutoffCoeff_orthonormalJet_mem_W1p hρ hτ hpt hξ hχ hχc hχU
  set x : W1p V U ρ p := ⟨hh.toLp h, hhW⟩
  have hdm : AEStronglyMeasurable d μ := (hρ.aemeasurable.sqrt.inv.mul
    (hχ.continuous_fderiv one_ne_zero).norm.aemeasurable).aestronglyMeasurable
  have hxh : ‖x‖ₑ = eLpNorm h p μ := by
    rw [← ofReal_norm, ← Submodule.norm_coe, ofReal_norm, ← Lp.eNorm_toLp hh]
  have hg : eLpNorm (fun z ↦ |g z|) p μ ≤ eLpNorm g p μ := by
    by_cases hg : AEStronglyMeasurable g μ
    · exact (eLpNorm_norm g hg).le
    · simp [eLpNorm_of_not_aestronglyMeasurable hg]
  -- On `L` the value of `x` is at most that of `ξ`.
  have hL : ‖restrictValue V U ρ p L x‖ₑ ≤ eLpNorm ξ p (μ.restrict L) := by
    rw [Lp.eNorm_def]
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [coeFn_restrictValue L (x : Lp (V × V × V) p μ),
      ae_restrict_of_ae hh.coeFn_toLp] with z hz₁ hz₂
    rw [hz₁, hz₂, cutoffCoeff_apply, orthonormalJet_apply, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1' z)
  suffices hD : ‖jetOperator p μ M x‖ₑ ≤
      ENNReal.ofReal ((η + C) * |R|) * eLpNorm d p μ + eLpNorm g p μ +
        ENNReal.ofReal η * eLpNorm h p μ by
    have hx : eLpNorm h p μ ≤ K * eLpNorm ξ p (μ.restrict L) + K * ‖jetOperator p μ M x‖ₑ := by
      calc eLpNorm h p μ = ‖x‖ₑ := hxh.symm
        _ ≤ K * (‖jetOperator p μ M x‖ₑ + ‖restrictValue V U ρ p L x‖ₑ) := hK x
        _ = K * ‖restrictValue V U ρ p L x‖ₑ + K * ‖jetOperator p μ M x‖ₑ := by ring
        _ ≤ K * eLpNorm ξ p (μ.restrict L) + K * ‖jetOperator p μ M x‖ₑ := by gcongr
    simpa only [mul_one] using ENNReal.le_two_mul_of_le_add_mul_of_le_mul_add (c := 1)
      hh.eLpNorm_ne_top hx (by rwa [one_mul]) (by rwa [mul_one])
  rw [Lp.eNorm_def]
  calc _ ≤ eLpNorm (fun z ↦ η * ‖h z‖ + (η + C) * |R| * d z + |g z|) p μ := by
        refine eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) ?_
        filter_upwards [coeFn_jetOperator hM (x : Lp (V × V × V) p μ), hh.coeFn_toLp, hC,
          ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet] with z hz₁ hz₂ hz₃ hz
        rw [hz₁, hz₂]
        refine norm_apply_cutoffCoeff_le hη hz₃ ?_ (hχ1' z) (hMξ z hz)
        simpa only [orthonormalJet_apply] using (hR z hz).trans (le_abs_self R)
    _ ≤ eLpNorm (fun z ↦ η * ‖h z‖) p μ + eLpNorm (fun z ↦ (η + C) * |R| * d z) p μ +
          eLpNorm g p μ :=
        (eLpNorm_add_le Fact.out).trans
          (add_le_add (eLpNorm_add_le Fact.out) hg)
    _ ≤ ENNReal.ofReal η * eLpNorm h p μ + ENNReal.ofReal ((η + C) * |R|) * eLpNorm d p μ +
          eLpNorm g p μ := by
        gcongr
        · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hh.aestronglyMeasurable.norm.const_mul η)
            (.of_forall fun z ↦ by rw [norm_mul, norm_norm, Real.norm_of_nonneg hη]) p
        · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hdm.const_mul _) (.of_forall fun z ↦ by
            rw [norm_mul, Real.norm_of_nonneg (by positivity)]) p
    _ = ENNReal.ofReal ((η + C) * |R|) * eLpNorm d p μ + eLpNorm g p μ +
          ENNReal.ofReal η * eLpNorm h p μ := by ring

/-- **An estimate on `W^{1,p}_0` holds for bounded approximate solutions.** Let `U` have a height
function for the metric `ρ (ds² + dt²)`, let `1 < p < ∞`, and let `M` be a bounded field of
coefficients whose first-order operator `D` satisfies `‖x‖ ≤ K (‖D x‖ + ‖x‖_{Lᵖ(L)})` on
`W^{1,p}_0(U)`. Let `K η ≤ 1 / 2`. If a bounded `C¹` map `ξ` on `U` satisfies
`‖M z (j z)‖ ≤ η ‖j z‖ + g z` for its orthonormal jet `j`, then
`‖j‖_{Lᵖ} ≤ 2 K (‖ξ‖_{Lᵖ(L)} + ‖g‖_{Lᵖ})`. No decay of `ξ` at the ends of `U` is assumed, nor that
its jet is in `Lᵖ`, and the bound of `ξ` does not enter the estimate. -/
theorem IsHeight.eLpNorm_orthonormalJet_le_of_estimate (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ)
    (hp : 1 < p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (areaMeasure U ρ)) {K : ℝ≥0} {L : Set (ℝ × ℝ)}
    (hK : ∀ x : W1p V U ρ p, ‖x‖ₑ ≤ K * (‖jetOperator p (areaMeasure U ρ) M x‖ₑ +
      ‖restrictValue V U ρ p L x‖ₑ))
    {η R : ℝ} (hη : 0 ≤ η) (hKη : (K : ℝ≥0∞) * ENNReal.ofReal η ≤ 2⁻¹) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 1 ξ U) (hR : ∀ z ∈ U, ‖ξ z‖ ≤ R) {g : ℝ × ℝ → ℝ}
    (hMξ : ∀ z ∈ U, ‖M z (orthonormalJet ρ ξ z)‖ ≤ η * ‖orthonormalJet ρ ξ z‖ + g z) :
    eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ) ≤
      2 * (K * eLpNorm ξ p ((areaMeasure U ρ).restrict L) + K * eLpNorm g p (areaMeasure U ρ)) := by
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂areaMeasure U ρ, ‖M z‖ ≤ C :=
    ⟨_, lpNorm_nonneg, ae_le_lpNorm_exponent_top hM⟩
  obtain ⟨χ, hχ, hχc, hχU, hχI, hχ1, hχt⟩ := hτ.exists_cutoff_tendsto_eLpNorm hρ hp hpt
  -- The jets cut off by `χ n` converge to the jet of `ξ` pointwise.
  have hlim : ∀ᵐ z ∂areaMeasure U ρ, Tendsto (fun n ↦ cutoffCoeff V ρ (χ n) z
      (orthonormalJet ρ ξ z)) atTop (𝓝 (orthonormalJet ρ ξ z)) := by
    filter_upwards [ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχ1 z hz] with n hn
    rw [cutoffCoeff_of_eventuallyEq hn]
    simp
  -- Their norms are bounded, up to the gradients of the `χ n`, which tend to `0`.
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ (exists_toLp_cutoffCoeff_orthonormalJet_mem_W1p hρ hτ hpt hξ (hχ n) (hχc n)
      (hχU n)).choose.aestronglyMeasurable) _ (aestronglyMeasurable_orthonormalJet hρ hξ)
    hlim).trans ?_
  refine (liminf_le_liminf (.of_forall fun n ↦ eLpNorm_cutoffCoeff_orthonormalJet_le hρ hτ hpt hM
    hK hC0 hC hη hKη hξ hR hMξ (hχ n) (hχc n) (hχU n) (hχI n))).trans_eq (Tendsto.liminf_eq ?_)
  refine ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_
    (.inr ENNReal.coe_ne_top))) (.inr ENNReal.ofNat_ne_top)
  simpa using (ENNReal.Tendsto.const_mul hχt (.inr ENNReal.ofReal_ne_top)).add_const
    (eLpNorm g p (areaMeasure U ρ))

/-- **The a priori estimate for bounded approximate solutions.** Let `U` have a height function for
the metric `ρ (ds² + dt²)`, let `1 < p < ∞`, and let `M` be a bounded field of coefficients whose
first-order operator has closed range and finite-dimensional kernel on `W^{1,p}_0(U)`. Then there
are a compact set `L ⊆ U`, a constant `C` and `η > 0` such that
`‖j‖_{Lᵖ} ≤ C (‖ξ‖_{Lᵖ(L)} + ‖g‖_{Lᵖ})` for the orthonormal jet `j` of every bounded `C¹` map `ξ` on
`U` with `‖M z (j z)‖ ≤ η ‖j z‖ + g z`. -/
theorem IsHeight.exists_eLpNorm_orthonormalJet_le [CompleteSpace W] (hρ : IsWeight U ρ)
    (hτ : IsHeight U ρ τ) (hp : 1 < p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (areaMeasure U ρ))
    (hker : FiniteDimensional ℝ
      ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).ker)
    (hcl : IsClosed (range ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL))) :
    ∃ L ⊆ U, IsCompact L ∧ ∃ (C : ℝ≥0), ∃ η > 0, ∀ {ξ : ℝ × ℝ → V} {R : ℝ} {g : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 1 ξ U → (∀ z ∈ U, ‖ξ z‖ ≤ R) →
      (∀ z ∈ U, ‖M z (orthonormalJet ρ ξ z)‖ ≤ η * ‖orthonormalJet ρ ξ z‖ + g z) →
      eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ) ≤
        C * (eLpNorm ξ p ((areaMeasure U ρ).restrict L) + eLpNorm g p (areaMeasure U ρ)) := by
  obtain ⟨L, hLU, hL, C, hC, h⟩ := hτ.exists_norm_le_mul_norm_add_norm_restrictValue hρ hker hcl
  lift C to ℝ≥0 using hC.le
  obtain ⟨η, hη, hCη⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := C) (b := 2⁻¹)
    ENNReal.coe_ne_top (by simp)
  refine ⟨L, hLU, hL, 2 * C, η, hη, fun {ξ R g} hξ hR hMξ ↦ ?_⟩
  refine (hτ.eLpNorm_orthonormalJet_le_of_estimate hρ hp hpt hM (K := C) (L := L) (fun x ↦ ?_)
    η.coe_nonneg (by rw [ENNReal.ofReal_coe_nnreal, mul_comm]; exact hCη.le) hξ hR hMξ).trans_eq ?_
  · rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_add, ← ENNReal.coe_mul,
      ENNReal.coe_le_coe]
    exact h x
  · push_cast
    ring

omit [CompleteSpace V] in
/-- **The linearization of a quasilinear expression at small values.** Let `A z y`
and `G z y` be `C¹` in `y` near `0`, uniformly in `z ∈ U`, with `G z 0 = 0`, and let `η > 0`. If
the value `j.1` of a jet `j = (j.1, j.2.1, j.2.2)` is small, uniformly in `z`, then the
linearization at `0` of the expression `j.2.1 + A(z, j.1) j.2.2 + G(z, j.1)` differs from it by at
most `η ‖j‖`. Applied to the orthonormal jet of a map `ξ`, this compares the quasilinear equation
`ξ₁ + A(z, ξ) ξ₂ + G(z, ξ) = 0` with its linearization at `0` at uniformly small maps. -/
theorem exists_pos_forall_norm_firstOrderJetCoeff_sub_le {r : ℝ} (hr : 0 < r)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} (hA : IsUniformlyC1On U (ball 0 r) A)
    (hG : IsUniformlyC1On U (ball 0 r) G) (hG0 : ∀ z ∈ U, G z 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ z ∈ U, ∀ j : V × V × V, ‖j.1‖ < ε →
      ‖firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0) j - (j.2.1 + A z j.1 j.2.2 + G z j.1)‖ ≤
        η * ‖j‖ := by
  have h0 : (0 : V) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨L, hL⟩ := hA.exists_norm_fderiv_le
  obtain ⟨δ, hδ, hδG⟩ := hG.uniformEquicontinuousOn_fderiv
    |>.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt (G := fun z : U ↦ G z)
      (fun z y hy ↦ (hG.differentiableAt z z.property y hy).hasFDerivAt) (half_pos hη)
  refine ⟨min (min δ r) (η / 2 / (L + 1)), by positivity, fun z hz j hjε ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 hjε
  have hy : j.1 ∈ ball (0 : V) r := mem_ball_zero_iff.2 (h₁.trans_le (min_le_right _ _))
  have hj₁ : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have hj₂ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  -- The change of the leading coefficient is at most `η / 2`.
  have hAL : ‖A z 0 - A z j.1‖ ≤ η / 2 := by
    rw [norm_sub_rev]
    calc ‖A z j.1 - A z 0‖ ≤ L * ‖j.1 - 0‖ :=
          Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (hA.differentiableAt z hz)
            (hL z hz) (convex_ball 0 r) h0 hy
      _ ≤ (L + 1) * (η / 2 / (L + 1)) := by
          rw [sub_zero]
          gcongr
          linarith
      _ = η / 2 := mul_div_cancel₀ _ (by positivity)
  have hGξ : ‖G z j.1 - G z 0 - fderiv ℝ (G z) 0 j.1‖ ≤ η / 2 * ‖j.1‖ := by
    simpa using hδG ⟨z, hz⟩ 0 (min δ r) (min_le_left _ _) (ball_subset_ball (min_le_right _ _))
      j.1 (mem_ball_zero_iff.2 h₁) 0 (mem_ball_self (lt_min hδ hr))
  have key : firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0) j -
      (j.2.1 + A z j.1 j.2.2 + G z j.1) =
        (A z 0 - A z j.1) j.2.2 - (G z j.1 - G z 0 - fderiv ℝ (G z) 0 j.1) := by
    rw [firstOrderJetCoeff_apply, hG0 z hz, sub_apply, sub_zero]
    abel
  rw [key]
  calc _ ≤ η / 2 * ‖j‖ + η / 2 * ‖j‖ := norm_sub_le_of_le
        ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)) (hGξ.trans (by gcongr))
    _ = _ := by ring

omit [Fact (1 ≤ p)] [CompleteSpace V] in
/-- The coefficient field of the linearization at `0` of a quasilinear equation with uniformly `C¹`
coefficients and bounded leading coefficient is essentially bounded. -/
theorem memLp_top_firstOrderJetCoeff_of_isUniformlyC1On (hρ : IsWeight U ρ) {r C : ℝ} (hr : 0 < r)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} (hA : IsUniformlyC1On U (ball 0 r) A)
    (hA0 : ∀ z ∈ U, ‖A z 0‖ ≤ C) (hG : IsUniformlyC1On U (ball 0 r) G) :
    MemLp (fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)) ∞ (areaMeasure U ρ) := by
  have h0 : (0 : V) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨L, hL⟩ := hG.exists_norm_fderiv_le
  have hU := hρ.isOpen.measurableSet
  have hc : MapsTo (fun z : ℝ × ℝ ↦ (z, (0 : V))) U (U ×ˢ ball 0 r) := fun z hz ↦ ⟨hz, h0⟩
  exact memLp_top_firstOrderJetCoeff
    (memLp_top_of_bound (((hA.continuousOn.comp (by fun_prop) hc).aestronglyMeasurable
      hU).mono_ac areaMeasure_absolutelyContinuous) C ((ae_areaMeasure_mem hU).mono hA0))
    (memLp_top_of_bound (((hG.continuousOn_fderiv.comp (by fun_prop) hc).aestronglyMeasurable
      hU).mono_ac areaMeasure_absolutelyContinuous) L
        ((ae_areaMeasure_mem hU).mono fun z hz ↦ hL z hz 0 h0))

/-- **Uniformly small solutions of a quasilinear equation are small in `W^{1,p}`.** Let `U` have a
height function for the metric `ρ (ds² + dt²)`, let `1 < p < ∞`, and let `A z y` and `G z y` be `C¹`
in `y` near `0`, uniformly in `z ∈ U`, with `A z 0` bounded and `G z 0 = 0`. Suppose that the
linearization at `0` of the equation `ξ₁ + A(z, ξ) ξ₂ + G(z, ξ) = 0`, in which `ξ₁` and `ξ₂` are the
derivatives of `ξ` along the orthonormal frame of the metric, has closed range and
finite-dimensional kernel on `W^{1,p}_0(U)`, and let `K ⊆ U` be compact. Then for every `δ > 0`
there is `ε > 0` such that every `C¹` map `ξ` with `‖ξ‖ < ε` on `U` which solves the equation up to
an error that is at most `ε` on `K` and zero off `K` represents an element of `W^{1,p}_0(U)` of norm
less than `δ`. -/
theorem IsHeight.exists_pos_forall_exists_norm_lt_ae_eq_orthonormalJet (hρ : IsWeight U ρ)
    (hτ : IsHeight U ρ τ) (hp : 1 < p) (hpt : p ≠ ∞) {r C : ℝ} (hr : 0 < r)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} (hA : IsUniformlyC1On U (ball 0 r) A)
    (hA0 : ∀ z ∈ U, ‖A z 0‖ ≤ C) (hG : IsUniformlyC1On U (ball 0 r) G) (hG0 : ∀ z ∈ U, G z 0 = 0)
    (hker : FiniteDimensional ℝ ((jetOperator p (areaMeasure U ρ)
      fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)).comp (W1p V U ρ p).subtypeL).ker)
    (hcl : IsClosed (range ((jetOperator p (areaMeasure U ρ)
      fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)).comp (W1p V U ρ p).subtypeL)))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ {ξ : ℝ × ℝ → V}, ContDiffOn ℝ 1 ξ U → (∀ z ∈ U, ‖ξ z‖ < ε) →
      (∀ z ∈ U, ‖(orthonormalJet ρ ξ z).2.1 + A z (ξ z) (orthonormalJet ρ ξ z).2.2 + G z (ξ z)‖ ≤
        K.indicator (fun _ ↦ ε) z) →
      ∃ x : W1p V U ρ p, ‖x‖ < δ ∧
        (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ ξ := by
  set μ := areaMeasure U ρ
  obtain ⟨L, hLU, hL, C', η, hη, h⟩ := hτ.exists_eLpNorm_orthonormalJet_le hρ hp hpt
    (memLp_top_firstOrderJetCoeff_of_isUniformlyC1On hρ hr hA hA0 hG) hker hcl
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_pos_forall_norm_firstOrderJetCoeff_sub_le hr hA hG hG0 hη
  -- The sets `L` and `K` have finite area.
  set B : ℝ≥0∞ := C' * (μ L ^ p.toReal⁻¹ + μ K ^ p.toReal⁻¹)
  have hB : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) (hρ.areaMeasure_lt_top hL hLU).ne,
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (hρ.areaMeasure_lt_top hK hKU).ne⟩)
  have hε₂ : 0 < δ / (B.toReal + 1) := by positivity
  refine ⟨min ε₁ (δ / (B.toReal + 1)), lt_min hε₁ hε₂, fun {ξ} hξ hξε hsol ↦ ?_⟩
  set ε := min ε₁ (δ / (B.toReal + 1))
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hj : eLpNorm (orthonormalJet ρ ξ) p μ < ENNReal.ofReal δ := by
    calc _ ≤ C' * (eLpNorm ξ p (μ.restrict L) + eLpNorm (K.indicator fun _ ↦ ε) p μ) :=
          h hξ (fun z hz ↦ (hξε z hz).le) fun z hz ↦ by
            have hj : (orthonormalJet ρ ξ z).1 = ξ z := by rw [orthonormalJet_apply]
            have h₁z := h₁ z hz (orthonormalJet ρ ξ z)
              (hj ▸ (hξε z hz).trans_le (min_le_left _ _))
            rw [hj] at h₁z
            exact (norm_le_norm_add_norm_sub' _ _).trans <| (add_comm _ _).trans_le <|
              add_le_add h₁z (hsol z hz)
      _ ≤ C' * (μ L ^ p.toReal⁻¹ * ENNReal.ofReal ε + μ K ^ p.toReal⁻¹ * ENNReal.ofReal ε) := by
          gcongr
          · exact (eLpNorm_le_of_ae_bound ((hξ.continuousOn.mono hLU).aestronglyMeasurable
              hL.measurableSet) (ae_restrict_of_forall_mem hL.measurableSet
                fun z hz ↦ (hξε z (hLU hz)).le)).trans_eq (by rw [Measure.restrict_apply_univ])
          · refine (eLpNorm_indicator_const_le ε p hK.measurableSet.nullMeasurableSet).trans_eq ?_
            rw [one_div, mul_comm, Real.eNorm_of_nonneg hε.le]
      _ = B * ENNReal.ofReal ε := by ring
      _ = ENNReal.ofReal (B.toReal * ε) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal δ := by
          refine (ENNReal.ofReal_lt_ofReal_iff hδ).2 ?_
          calc B.toReal * ε < (B.toReal + 1) * ε := by gcongr; linarith
            _ ≤ (B.toReal + 1) * (δ / (B.toReal + 1)) := by gcongr; exact min_le_right _ _
            _ = δ := mul_div_cancel₀ _ (by positivity)
  have hmem : MemLp (orthonormalJet ρ ξ) p μ :=
    (memLp_iff_eLpNorm_of_ne_zero (one_pos.trans hp).ne').2 (hj.trans ENNReal.ofReal_lt_top)
  refine ⟨⟨hmem.toLp _, (isWeakJet_orthonormalJet hρ hξ).toLp_mem_W1p hρ hτ hpt hmem⟩, ?_,
    hmem.coeFn_toLp⟩
  rw [← Submodule.norm_coe, Lp.norm_toLp]
  exact ENNReal.toReal_lt_of_lt_ofReal hj

end TauCeti.ConformalSobolev

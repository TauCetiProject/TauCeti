/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Sobolev.JetOperator
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Data.ENNReal.Absorption

/-!
# Approximate solutions of injective first-order equations vanish

Let `μ` be a measure on the plane, `S` a space of jets in `Lᵖ(μ)`, such as the Sobolev space
`W^{1,p}` of a surface with cylindrical ends, and `M` a bounded field of coefficients whose
first-order operator `D` is injective with closed range on `S`. Let `j` be the jet of a map, which
need not be in `Lᵖ`, such that `M j` is small in comparison with `j`. If `j` can be cut off to
elements of `S` with errors that tend to `0` in `Lᵖ`, then `j` vanishes. For a map `ξ` which is
bounded on a cylindrical end the cutoffs by functions whose gradients tend to `0` in `Lᵖ` are of
this kind, so no decay of `ξ` along the end has to be known.

For a small solution `ξ` of a quasilinear equation `ξ₁ + A(z, ξ) ξ₂ + G(z, ξ) = 0`, with `A` and `G`
of class `C¹` in `ξ` uniformly in `z` and `G(z, 0) = 0`, the coefficients `M` of the linearization
at `0` satisfy the smallness condition. Together the two facts show that `0` is an isolated solution
in the topology of uniform convergence.

## Main results

* `TauCeti.exists_pos_forall_ae_eq_zero_of_cutoff`: jets on which `M` is small vanish, if they can
  be cut off.
* `TauCeti.IsUniformlyC1On.exists_pos_forall_norm_firstOrderJetCoeff_le`: the coefficients of the
  linearization are small on small solutions of a quasilinear equation.
* `TauCeti.IsUniformlyC1On.memLp_top_firstOrderJetCoeff`: these coefficients are bounded.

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

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)}

/-- If `M` is small on `v` and `h` is within `g` of a multiple of `v`, then `M h` is bounded by `h`
and `g`. -/
private theorem norm_apply_le_of_norm_sub_smul_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {M : X →L[ℝ] W} {v h : X} {c η C g : ℝ} (hη : 0 ≤ η) (hC : ‖M‖ ≤ C)
    (hh : ‖h - c • v‖ ≤ g) (hM : ‖M v‖ ≤ η * ‖v‖) : ‖M h‖ ≤ η * ‖h‖ + (η + C) * g := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  calc ‖M h‖ = ‖c • M v + M (h - c • v)‖ := by rw [← map_smul, ← map_add, add_sub_cancel]
    _ ≤ ‖c‖ * (η * ‖v‖) + C * g := by
        refine norm_add_le_of_le ?_ ((M.le_opNorm _).trans (by gcongr))
        rw [norm_smul]
        gcongr
    _ = η * ‖h - (h - c • v)‖ + C * g := by rw [sub_sub_cancel, norm_smul]; ring
    _ ≤ η * (‖h‖ + g) + C * g := by
        gcongr
        exact norm_sub_le_of_le le_rfl hh
    _ = _ := by ring

/-- **The norm of a jet which is cut off.** If the first-order operator of `M` is bounded below by
`1 / K` on `S`, if `‖M z (j z)‖ ≤ η ‖j z‖` with `K η ≤ 1 / 2`, and if `h ∈ S` is within `g` of a
multiple of `j`, then the `Lᵖ` norm of `h` is at most a constant times that of `g`. -/
private theorem eLpNorm_le_of_norm_sub_smul_le {S : Submodule ℝ (Lp (V × V × V) p μ)}
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ μ) {K : ℝ≥0}
    (hK : AntilipschitzWith K ((jetOperator p μ M).comp S.subtypeL)) {C η : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ z ∂μ, ‖M z‖ ≤ C) (hη : 0 ≤ η) (hKη : (K : ℝ≥0∞) * ENNReal.ofReal η ≤ 2⁻¹)
    {j h : ℝ × ℝ → V × V × V} (hj : ∀ᵐ z ∂μ, ‖M z (j z)‖ ≤ η * ‖j z‖) (hh : MemLp h p μ)
    (hhS : hh.toLp h ∈ S) {χ g : ℝ × ℝ → ℝ} (hg : AEStronglyMeasurable g μ)
    (hhg : ∀ᵐ z ∂μ, ‖h z - χ z • j z‖ ≤ g z) :
    eLpNorm h p μ ≤ 2 * (K * (ENNReal.ofReal (η + C) * eLpNorm g p μ)) := by
  set x : S := ⟨hh.toLp h, hhS⟩
  -- The operator is bounded below by `1 / K`, and small on `x`.
  have h₁ : eLpNorm h p μ ≤ K * eLpNorm (jetOperator p μ M (x : Lp (V × V × V) p μ)) p μ := by
    have hx := hK x 0
    rw [map_zero, edist_zero_right, edist_zero_right, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Lp.eNorm_def] at hx
    have hxh : ‖x‖ₑ = eLpNorm h p μ := by
      rw [← ofReal_norm, ← Submodule.norm_coe, ofReal_norm, ← Lp.eNorm_toLp hh]
    exact hxh ▸ hx
  suffices eLpNorm (jetOperator p μ M (x : Lp (V × V × V) p μ)) p μ ≤
      ENNReal.ofReal (η + C) * eLpNorm g p μ + ENNReal.ofReal η * eLpNorm h p μ by
    have h₂ := ENNReal.le_two_mul_of_le_add_mul_of_le_mul_add (L := 0) (c := 1)
      hh.eLpNorm_ne_top (h₁.trans_eq (zero_add _).symm) (this.trans_eq (one_mul _).symm)
      (by rwa [mul_one])
    rwa [zero_add, mul_one] at h₂
  rw [add_comm]
  calc _ ≤ eLpNorm (fun z ↦ η * ‖h z‖ + (η + C) * g z) p μ := by
        refine eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) ?_
        filter_upwards [coeFn_jetOperator hM (x : Lp (V × V × V) p μ), hh.coeFn_toLp, hC, hj, hhg]
          with z hz₁ hz₂ hz₃ hz₄ hz₅
        rw [hz₁, hz₂]
        exact norm_apply_le_of_norm_sub_smul_le hη hz₃ hz₅ hz₄
    _ ≤ eLpNorm (fun z ↦ η * ‖h z‖) p μ + eLpNorm (fun z ↦ (η + C) * g z) p μ :=
        eLpNorm_add_le Fact.out
    _ ≤ _ := by
        gcongr
        · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hh.aestronglyMeasurable.norm.const_mul η)
            (.of_forall fun z ↦ by rw [norm_mul, norm_norm, Real.norm_of_nonneg hη]) p
        · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hg.const_mul _) (.of_forall fun z ↦ by
            rw [norm_mul, Real.norm_of_nonneg (by positivity)]) p

/-- **Jets on which an injective first-order operator is small vanish, if they can be cut off.** Let
`M` be a bounded field of coefficients whose first-order operator is injective with closed range on
a closed subspace `S` of `Lᵖ(μ, V × V × V)`. Then there is `η > 0` with the following property. Let
`j` be a field of jets with `‖M z (j z)‖ ≤ η ‖j z‖`, and let `h n` be elements of `S` which are
eventually equal to `j` at almost every point, and within `g n` of a multiple `χ n • j`, for
functions `g n` which tend to `0` in `Lᵖ`. Then `j` vanishes almost everywhere. The jet `j` need not
be in `Lᵖ`. -/
theorem exists_pos_forall_ae_eq_zero_of_cutoff [CompleteSpace W]
    {S : Submodule ℝ (Lp (V × V × V) p μ)} [CompleteSpace S] {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ μ) (hinj : Injective ((jetOperator p μ M).comp S.subtypeL))
    (hclosed : IsClosed (range ((jetOperator p μ M).comp S.subtypeL))) :
    ∃ η > 0, ∀ {j : ℝ × ℝ → V × V × V} {h : ℕ → ℝ × ℝ → V × V × V} {χ g : ℕ → ℝ × ℝ → ℝ},
      (∀ᵐ z ∂μ, ‖M z (j z)‖ ≤ η * ‖j z‖) →
      (∀ n, ∃ hh : MemLp (h n) p μ, hh.toLp (h n) ∈ S) →
      (∀ n, AEStronglyMeasurable (g n) μ) → (∀ n, ∀ᵐ z ∂μ, ‖h n z - χ n z • j z‖ ≤ g n z) →
      (∀ᵐ z ∂μ, ∀ᶠ n in atTop, h n z = j z) →
      Tendsto (fun n ↦ eLpNorm (g n) p μ) atTop (𝓝 0) → j =ᵐ[μ] 0 := by
  obtain ⟨K, hK⟩ := ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range _ hinj hclosed
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂μ, ‖M z‖ ≤ C :=
    ⟨_, lpNorm_nonneg, ae_le_lpNorm_exponent_top hM⟩
  have hη : (0 : ℝ) < (2 * (K + 1))⁻¹ := by positivity
  have hKη : (K : ℝ≥0∞) * ENNReal.ofReal (2 * (K + 1))⁻¹ ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
      show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_inv, mul_left_comm]
    exact mul_le_of_le_one_right (by norm_num) (mul_inv_le_one_of_le₀ (by simp) (by positivity))
  refine ⟨_, hη, fun {j h χ g} hj hh hg hhg hhj hg0 ↦ ?_⟩
  -- The jets `h n` tend to `0` in `Lᵖ`, as the errors `g n` do.
  have hlim : Tendsto (fun n ↦ eLpNorm (h n - 0) p μ) atTop (𝓝 0) := by
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_le_of_norm_sub_smul_le hM hK hC0 hC hη.le hKη hj (hh n).choose
        (hh n).choose_spec (hg n) (hhg n)
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hg0
      (.inr ENNReal.ofReal_ne_top)) (.inr ENNReal.coe_ne_top)) (.inr ENNReal.ofNat_ne_top)
  -- They converge to `j` pointwise, so `j` vanishes.
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' hlim).exists_seq_tendsto_ae
  filter_upwards [hae, hhj] with z hz hzj
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((hφ.tendsto_atTop.eventually hzj).mono fun n hn ↦ hn.symm)) hz

namespace IsUniformlyC1On

variable {U : Set (ℝ × ℝ)} {r C : ℝ} {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V}

/-- **The linearization at `0` is small on small solutions.** Let `A z y` and `G z y` be `C¹` in `y`
near `0`, uniformly in `z ∈ U`, with `G z 0 = 0`. For every `η > 0` there is `ε > 0` such that for
all `z ∈ U` and jets `j = (ξ, ξ₁, ξ₂)` with `‖ξ‖ < ε` which solve the quasilinear equation
`ξ₁ + A(z, ξ) ξ₂ + G(z, ξ) = 0`, the linearization at `0` of the equation is at most `η ‖j‖` on
`j`. -/
theorem exists_pos_forall_norm_firstOrderJetCoeff_le (hr : 0 < r)
    (hA : IsUniformlyC1On U (ball 0 r) A) (hG : IsUniformlyC1On U (ball 0 r) G)
    (hG0 : ∀ z ∈ U, G z 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ z ∈ U, ∀ j : V × V × V, ‖j.1‖ < ε → j.2.1 + A z j.1 j.2.2 + G z j.1 = 0 →
      ‖firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0) j‖ ≤ η * ‖j‖ := by
  have h0 : (0 : V) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨L, hL⟩ := hA.exists_norm_fderiv_le
  obtain ⟨δ, hδ, hδG⟩ := hG.uniformEquicontinuousOn_fderiv
    |>.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt (G := fun z : U ↦ G z)
      (fun z y hy ↦ (hG.differentiableAt z z.property y hy).hasFDerivAt) (half_pos hη)
  refine ⟨min (min δ r) (η / 2 / (L + 1)), by positivity, fun z hz j hjε hsol ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 hjε
  have hy : j.1 ∈ ball (0 : V) r := mem_ball_zero_iff.2 (h₁.trans_le (min_le_right _ _))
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
  have key : firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0) j =
      (A z 0 - A z j.1) j.2.2 - (G z j.1 - G z 0 - fderiv ℝ (G z) 0 j.1) := by
    have hj₀ : j.2.1 = -(A z j.1 j.2.2 + G z j.1) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hsol)
    rw [firstOrderJetCoeff_apply, hG0 z hz, sub_apply, sub_zero, hj₀]
    abel
  rw [key]
  calc _ ≤ η / 2 * ‖j‖ + η / 2 * ‖j‖ := norm_sub_le_of_le
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (by gcongr; exact (norm_snd_le j.2).trans (norm_snd_le j)))
        (hGξ.trans (by gcongr; exact norm_fst_le j))
    _ = η * ‖j‖ := by ring

/-- The coefficients of the linearization at `0` of a quasilinear first-order equation whose
coefficients `A z y` and `G z y` are `C¹` in `y` near `0`, uniformly in `z ∈ U`, are essentially
bounded for every measure carried by `U` with a density, if `A z 0` is bounded. -/
theorem memLp_top_firstOrderJetCoeff (hU : MeasurableSet U) (hμ : μ ≪ volume.restrict U)
    (hr : 0 < r) (hA : IsUniformlyC1On U (ball 0 r) A) (hA0 : ∀ z ∈ U, ‖A z 0‖ ≤ C)
    (hG : IsUniformlyC1On U (ball 0 r) G) :
    MemLp (fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)) ∞ μ := by
  have h0 : (0 : V) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨L, hL⟩ := hG.exists_norm_fderiv_le
  have hc : MapsTo (fun z : ℝ × ℝ ↦ (z, (0 : V))) U (U ×ˢ ball 0 r) := fun z hz ↦ ⟨hz, h0⟩
  have hae : ∀ᵐ z ∂μ, z ∈ U := hμ.ae_le (ae_restrict_mem hU)
  exact TauCeti.memLp_top_firstOrderJetCoeff
    (memLp_top_of_bound (((hA.continuousOn.comp (by fun_prop) hc).aestronglyMeasurable
      hU).mono_ac hμ) C (hae.mono hA0))
    (memLp_top_of_bound (((hG.continuousOn_fderiv.comp (by fun_prop) hc).aestronglyMeasurable
      hU).mono_ac hμ) L (hae.mono fun z hz ↦ hL z hz 0 h0))

end IsUniformlyC1On

end TauCeti

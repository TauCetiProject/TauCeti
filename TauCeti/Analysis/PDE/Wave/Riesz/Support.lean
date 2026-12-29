/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Riesz.Distribution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Algebra.Support.LeftInverse

/-!
# Exact supports of the Minkowski Riesz distributions

The future distribution of order `α` has support the whole closed future cone unless a
reciprocal Gamma factor vanishes. At nonpositive even orders it is supported just at the
origin. At the remaining exceptional orders its support is exactly the future light cone.
Time reversal gives the corresponding statements for the past family.

The two recursions for the wave operator and multiplication by `t² - ‖x‖²` show that
the support is unchanged by raising the order by two except at `0` and `n - 1`.
At the latter order we compute the distribution multiplied by time by integrating
a time derivative over the open cone. The resulting surface integral detects every
point of the light cone if `n > 1`.

## References

* C. Bär, N. Ginoux and F. Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*,
  Proposition 1.2.4.
-/

public section

noncomputable section

open Complex MeasureTheory Module Set TopologicalSpace Distribution
open scoped Distributions ContDiff Topology ComplexOrder

namespace TauCeti.Minkowski

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {α : ℂ}

/-- At every complex order the future family is supported in the closed future cone. -/
theorem dsupport_rieszDistribution_subset (α : ℂ) :
    dsupport (rieszDistribution μ α) ⊆ {p : ℝ × E | ‖p.2‖ ≤ p.1} := by
  refine IsVanishingOn.dsupport_subset ?_ (isClosed_le continuous_snd.norm continuous_fst)
  intro φ hφ
  rw [rieszDistribution_apply]
  exact rieszPairing_eq_zero_of_notMem_tsupport
    (fun p hp ht ↦ hφ (tsupport_comp_subset ofReal_zero φ ht) hp) α

/-- At every complex order the past family is supported in the closed past cone. -/
theorem dsupport_pastRieszDistribution_subset (α : ℂ) :
    dsupport (pastRieszDistribution μ α) ⊆ {p : ℝ × E | ‖p.2‖ ≤ -p.1} := by
  rw [dsupport_pastRieszDistribution]
  exact preimage_mono (dsupport_rieszDistribution_subset μ α)

/-- The distributional support can grow under `α ↦ α + 2` only at the two zeros of the
coefficient in the quadratic recursion. -/
theorem dsupport_rieszDistribution_eq_add_two (h₀ : α ≠ 0)
    (hn : α ≠ finrank ℝ E - 1) :
    dsupport (rieszDistribution μ α) = dsupport (rieszDistribution μ (α + 2)) := by
  apply subset_antisymm
  · refine dsupport_subset_dsupport fun s _ h φ hφ ↦ ?_
    rw [← rieszDistribution_add_two_dAlembertianCLM]
    apply h
    rw [TestFunction.coe_dAlembertianCLM]
    exact (tsupport_dAlembertian_subset φ).trans hφ
  refine dsupport_subset_dsupport fun s _ h φ hφ ↦ ?_
  let γ : ℝ × E → ℝ := fun p ↦ p.1 ^ 2 - ‖p.2‖ ^ 2
  have hγ : ContDiff ℝ ∞ γ :=
    (contDiff_fst.pow 2).sub ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hz := h (TestFunction.smulLeftCLM ⊤ ℝ ⊤ γ φ)
    ((TestFunction.tsupport_smulLeftCLM_subset_right γ φ).trans hφ)
  have hd : ContDiff ℝ ∞ (fun p ↦ (φ p : ℂ)) := ofRealCLM.contDiff.comp φ.contDiff
  rw [rieszDistribution_apply, TestFunction.smulLeftCLM_apply hγ] at hz
  simp only [smul_eq_mul, ofReal_mul, γ] at hz
  rw [rieszPairing_sq_sub_sq_norm_mul hd (φ.hasCompactSupport.comp_left ofReal_zero)] at hz
  have hne : α - finrank ℝ E + 1 ≠ 0 := by
    intro he
    exact hn (by linear_combination he)
  rw [rieszDistribution_apply]
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₀ hne)

/-- At nonpositive even orders the support consists of the origin alone. -/
@[simp]
theorem dsupport_rieszDistribution_neg_two_mul (k : ℕ) :
    dsupport (rieszDistribution μ (-(2 * k))) = {0} := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, neg_zero]
    have hpos : 0 < (Measure.addHaarScalarFactor μ volume : ℝ) :=
      Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
    rw [rieszDistribution_eq_smul μ volume, FunLike.coe_smul, dsupport_smul_of_ne_zero hpos.ne',
      rieszDistribution_zero]
    ext p
    rw [← dsupport_delta (Ω := (⊤ : Opens (ℝ × E))) (n := ⊤) 0 (by trivial),
      mem_dsupport_iff_forall_exists_ne, mem_dsupport_iff_forall_exists_ne]
    simp
  | succ k ih =>
    have hneg : -(2 * ((k + 1 : ℕ) : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
    have hn : -(2 * ((k + 1 : ℕ) : ℂ)) ≠ finrank ℝ E - 1 := by
      intro he
      have hr := congrArg re he
      simp at hr
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]
    rw [dsupport_rieszDistribution_eq_add_two μ hneg hn,
      show -(2 * ((k + 1 : ℕ) : ℂ)) + 2 = -(2 * k) by push_cast; ring, ih]

/-- In the initial half-plane the nonvanishing density detects the whole open cone. -/
private theorem mem_dsupport_rieszDistribution_of_lt_re
    (hα : (finrank ℝ E : ℝ) - 1 < α.re) (hc : rieszConst (finrank ℝ E) α ≠ 0)
    {p : ℝ × E} (hp : ‖p.2‖ < p.1) : p ∈ dsupport (rieszDistribution μ α) := by
  rw [rieszDistribution_eq_ofFun μ hα]
  by_contra h
  have hi := (locallyIntegrable_rieszFunction (E := E) (μ := μ) hα).locallyIntegrableOn
    (⊤ : Opens (ℝ × E))
  have hd := Measure.dense_of_ae (ae_eq_zero_of_notMem_dsupport_ofFun (n := ⊤) hi)
  obtain ⟨q, ⟨hq, hq'⟩, hz⟩ := hd.inter_open_nonempty _
    ((isOpen_lt (continuous_snd.norm) continuous_fst).inter isClosed_dsupport.isOpen_compl)
    ⟨p, hp, h⟩
  have he := hz (by trivial) hq'
  rw [rieszFunction_of_norm_lt hq] at he
  exact (mul_ne_zero hc (cpow_ne_zero_iff.mpr (.inl
    (ofReal_ne_zero.mpr (sq_sub_sq_norm_pos hq).ne')))) he

/-- Away from the zeros of the Riesz constant the support is the entire closed future cone. -/
theorem dsupport_rieszDistribution_of_rieszConst_ne_zero
    (hc : rieszConst (finrank ℝ E) α ≠ 0) :
    dsupport (rieszDistribution μ α) = {p : ℝ × E | ‖p.2‖ ≤ p.1} := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((finrank ℝ E : ℝ) - α.re)
  have h : (finrank ℝ E : ℝ) - 1 < α.re + 2 * k := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  clear hk
  induction k generalizing α with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero] at h
    refine subset_antisymm (dsupport_rieszDistribution_subset μ α) ?_
    rintro ⟨t, x⟩ ht
    have hs : IsClosed {s : ℝ | (s, x) ∈ dsupport (rieszDistribution μ α)} :=
      isClosed_dsupport.preimage (continuous_id.prodMk continuous_const)
    refine closure_minimal (s := Ioi ‖x‖) (fun s hs ↦
      mem_dsupport_rieszDistribution_of_lt_re μ h hc (p := (s, x)) hs) hs ?_
    rwa [closure_Ioi]
  | succ k ih =>
    rw [rieszConst_eq_mul_rieszConst_add_two, mul_ne_zero_iff, mul_ne_zero_iff] at hc
    have hn : α ≠ finrank ℝ E - 1 := fun he ↦ hc.1.2 (by rw [he]; ring)
    rw [dsupport_rieszDistribution_eq_add_two μ hc.1.1 hn]
    apply ih hc.2
    push_cast at h
    simp only [add_re, re_ofNat]
    linarith

/-- At spacetime dimension the Riesz function is constant on the open cone. Integrating
a time derivative over each half-line picks out its lower endpoint. -/
private theorem rieszPairing_finrank_add_one_fderiv {φ : ℝ × E → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    rieszPairing μ (finrank ℝ E + 1) (fun p ↦ fderiv ℝ φ p (1, 0)) =
      -(rieszConst (finrank ℝ E) (finrank ℝ E + 1) * ∫ x, φ (‖x‖, x) ∂μ) := by
  let n := finrank ℝ E
  have hn : (n : ℝ) - 1 < ((n : ℂ) + 1).re := by simp; linarith
  have hd : ContDiff ℝ ∞ (fun p ↦ fderiv ℝ φ p (1, 0)) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdc := hc.fderiv_apply (𝕜 := ℝ) ((1 : ℝ), (0 : E))
  have hi : Integrable (fun p ↦ rieszFunction (n + 1) p * fderiv ℝ φ p (1, 0))
      (volume.prod μ) :=
    (locallyIntegrable_rieszFunction hn).integrable_smul_right_of_hasCompactSupport
      hd.continuous hdc
  rw [rieszPairing_eq_integral hd hdc hn, integral_prod_symm _ hi, ← integral_const_mul,
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hder (t : ℝ) : deriv (fun s ↦ φ (s, x)) t = fderiv ℝ φ (t, x) (1, 0) :=
    ((hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv
  have hslice : ContDiff ℝ 1 (fun s ↦ φ (s, x)) :=
    (hφ.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  dsimp only
  rw [← mul_neg, ← (hc.comp_prodMk_left x).integral_Ioi_deriv_eq hslice ‖x‖,
    ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [rieszFunction_def, indicator_apply, mem_Ioi, hder]
  split <;> simp [n]

/-- The order `n - 1` Riesz distribution multiplied by time is the image of spatial Haar
measure under `x ↦ (‖x‖, x)`, scaled by `(n - 1) C(n + 1, n)`. -/
theorem rieszPairing_finrank_sub_one_fst_mul {φ : ℝ × E → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    rieszPairing μ (finrank ℝ E - 1) (fun p ↦ (p.1 : ℂ) * φ p) =
      (finrank ℝ E - 1 : ℂ) * (rieszConst (finrank ℝ E) (finrank ℝ E + 1) *
        ∫ x, φ (‖x‖, x) ∂μ) := by
  have h := mul_rieszPairing_add_two_fderiv (μ := μ) hφ hc (1, 0) (finrank ℝ E - 1)
  have ht : ContDiff ℝ ∞ (fun p ↦ (p.1 : ℂ) * φ p) :=
    (ofRealCLM.contDiff.comp contDiff_fst).mul hφ
  have he : (fun p ↦ (lorentzForm p (1, (0 : E)) : ℂ) * φ p) =
      (-1 : ℂ) • (fun p ↦ (p.1 : ℂ) * φ p) := by
    funext p
    simp
  rw [show (finrank ℝ E : ℂ) - 1 + 2 = finrank ℝ E + 1 by ring,
    rieszPairing_finrank_add_one_fderiv μ hφ hc, he,
    rieszPairing_const_smul ht hc.mul_left, mul_neg, neg_one_mul] at h
  exact (neg_inj.mp h).symm

/-- In space dimension greater than one every neighbourhood of every light-cone point is
detected by the distribution at order `n - 1`. -/
private theorem mem_dsupport_rieszDistribution_finrank_sub_one
    (hn : (finrank ℝ E : ℂ) - 1 ≠ 0) {p : ℝ × E} (hp : ‖p.2‖ = p.1) :
    p ∈ dsupport (rieszDistribution μ (finrank ℝ E - 1)) := by
  refine (mem_dsupport_iff_forall_exists_ne p).2 fun s hps hs ↦ ?_
  obtain ⟨φ, hφ, hφp, hφs⟩ := TestFunction.exists_cutoff_tsupport_subset
    (Ω := (⊤ : Opens (ℝ × E))) (n := ⊤) (isCompact_singleton (x := p))
    (by rw [nhdsSet_singleton]; exact hs.mem_nhds hps) (subset_univ _)
  have hpos : 0 < ∫ x, φ (‖x‖, x) ∂μ := by
    have hgraph : Continuous (fun x : E ↦ (‖x‖, x)) := continuous_norm.prodMk continuous_id
    exact (φ.continuous.comp hgraph).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (φ.hasCompactSupport.comp_of_leftInverse hgraph continuous_snd (fun _ ↦ rfl))
      (x := p.2) (fun x ↦ (hφ _).1) (by simp [hp, hφp.self_of_nhdsSet p rfl])
  have hC : rieszConst (finrank ℝ E) (finrank ℝ E + 1) ≠ 0 := by
    have h := (rieszConst_pos (n := finrank ℝ E) (x := (finrank ℝ E : ℝ) + 1)
      (by positivity) (by linarith)).ne'
    simpa using h
  refine ⟨TestFunction.smulLeftCLM ⊤ ℝ ⊤ Prod.fst φ,
    (TestFunction.tsupport_smulLeftCLM_subset_right _ _).trans hφs, ?_⟩
  have hd : ContDiff ℝ ∞ (fun p ↦ (φ p : ℂ)) := ofRealCLM.contDiff.comp φ.contDiff
  rw [rieszDistribution_apply, TestFunction.smulLeftCLM_apply contDiff_fst]
  simp only [smul_eq_mul, ofReal_mul]
  rw [rieszPairing_finrank_sub_one_fst_mul μ hd (φ.hasCompactSupport.comp_left ofReal_zero),
    integral_complex_ofReal]
  exact mul_ne_zero hn (mul_ne_zero hC (ofReal_ne_zero.mpr hpos.ne'))

/-- The exceptional orders `n - 1 - 2j` that are not nonpositive even integers have support
exactly the future light cone. -/
theorem dsupport_rieszDistribution_of_rieszConst_eq_zero
    (hc : rieszConst (finrank ℝ E) α = 0) (hα : ∀ k : ℕ, α ≠ -(2 * k)) :
    dsupport (rieszDistribution μ α) = {p : ℝ × E | ‖p.2‖ = p.1} := by
  obtain ⟨j, rfl⟩ := ((rieszConst_eq_zero_iff _ _).mp hc).resolve_left
    (not_exists.mpr hα)
  clear hc
  induction j with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hα ⊢
    refine subset_antisymm (IsVanishingOn.dsupport_subset ?_
      (isClosed_eq continuous_snd.norm continuous_fst))
      (fun _ hp ↦ mem_dsupport_rieszDistribution_finrank_sub_one μ (by simpa using hα 0) hp)
    intro φ hφ
    rw [rieszDistribution_apply]
    exact rieszPairing_eq_zero_of_rieszConst_eq_zero
      (φ := fun p ↦ (φ p : ℂ)) (ofRealCLM.contDiff.comp φ.contDiff)
      (φ.hasCompactSupport.comp_left ofReal_zero)
      (fun _ hp ht ↦ hφ (tsupport_comp_subset ofReal_zero φ ht) hp)
      (rieszConst_natCast_sub_one _)
  | succ j ih =>
    have hn : (finrank ℝ E : ℂ) - 1 - 2 * ((j + 1 : ℕ) : ℂ) ≠ finrank ℝ E - 1 := by
      intro he
      exact (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)))
        (sub_eq_self.mp he)
    rw [dsupport_rieszDistribution_eq_add_two μ (by simpa using hα 0) hn,
      show (finrank ℝ E : ℂ) - 1 - 2 * ((j + 1 : ℕ) : ℂ) + 2 = finrank ℝ E - 1 - 2 * j by
        push_cast; ring]
    apply ih
    intro k hk
    apply hα (k + 1)
    push_cast
    linear_combination hk

/-- **Flat Huygens principle.** In odd space dimension at least three, the order-two
future Riesz distribution has support exactly the future light cone. -/
theorem dsupport_rieszDistribution_two (hodd : Odd (finrank ℝ E)) (h3 : 3 ≤ finrank ℝ E) :
    dsupport (rieszDistribution μ 2) = {p : ℝ × E | ‖p.2‖ = p.1} := by
  apply dsupport_rieszDistribution_of_rieszConst_eq_zero
  · obtain ⟨_ | k, hk⟩ := hodd
    · omega
    refine (rieszConst_eq_zero_iff _ _).mpr (.inr ⟨k, ?_⟩)
    rw [hk]
    push_cast
    ring
  · intro k hk
    have hr := congrArg re hk
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- The past distribution at nonpositive even orders is supported at the origin alone. -/
@[simp]
theorem dsupport_pastRieszDistribution_neg_two_mul (k : ℕ) :
    dsupport (pastRieszDistribution μ (-(2 * k))) = {0} := by
  rw [dsupport_pastRieszDistribution, dsupport_rieszDistribution_neg_two_mul]
  ext p
  simp [Prod.ext_iff]

/-- Away from zeros of the Riesz constant the whole closed past cone is the support. -/
theorem dsupport_pastRieszDistribution_of_rieszConst_ne_zero
    (hc : rieszConst (finrank ℝ E) α ≠ 0) :
    dsupport (pastRieszDistribution μ α) = {p : ℝ × E | ‖p.2‖ ≤ -p.1} := by
  rw [dsupport_pastRieszDistribution, dsupport_rieszDistribution_of_rieszConst_ne_zero μ hc]
  rfl

/-- At the remaining exceptional orders the support is exactly the past light cone. -/
theorem dsupport_pastRieszDistribution_of_rieszConst_eq_zero
    (hc : rieszConst (finrank ℝ E) α = 0) (hα : ∀ k : ℕ, α ≠ -(2 * k)) :
    dsupport (pastRieszDistribution μ α) = {p : ℝ × E | ‖p.2‖ = -p.1} := by
  rw [dsupport_pastRieszDistribution, dsupport_rieszDistribution_of_rieszConst_eq_zero μ hc hα]
  rfl

/-- In odd space dimension at least three the order-two past Riesz distribution has support
exactly the past light cone. -/
theorem dsupport_pastRieszDistribution_two (hodd : Odd (finrank ℝ E)) (h3 : 3 ≤ finrank ℝ E) :
    dsupport (pastRieszDistribution μ 2) = {p : ℝ × E | ‖p.2‖ = -p.1} := by
  rw [dsupport_pastRieszDistribution, dsupport_rieszDistribution_two μ hodd h3]
  rfl

end TauCeti.Minkowski

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.PiLp
public import TauCeti.Probability.Distributions.Rademacher.Moment
public import TauCeti.Probability.Distributions.Steinhaus.Moment
public import TauCeti.MeasureTheory.Function.Lp.PiLp
public import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
public import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison
import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Distortion
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Sharp type constants of finite scalar ℓ¹ spaces

For `1 ≤ p ≤ 2`, the optimal type multiplier of scalar `ℓ¹` in dimension `N ≥ 1`
at moment `p` is `N ^ (1 - 1 / p)`. This holds for real signs over either scalar
field and for uniform complex phases. Coordinate vectors attain the bound.
These sharp constants obstruct uniform containment of finite ℓ¹ spaces in a
space with nontrivial type.
The coordinate-vector lower bounds for `typeAt` and `tau` hold for every coefficient
probability law concentrated on the scalars of norm one, such as real signs or uniform complex
phases, at independent positive finite sequence exponents and random moments.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 59–62.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [RCLike 𝕜]

/-- The sharp upper type estimate for finite scalar ℓ¹, with real signs and matching
moment `1 ≤ p ≤ 2`, over either real or complex scalars. -/
theorem rademacherMoment_piLp_one_le {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (x : ι → PiLp 1 (fun _ : κ ↦ 𝕜)) :
    rademacherMoment p x ≤ (Fintype.card κ : ℝ) ^ (1 - 1 / p) *
      ‖WithLp.toLp (.ofReal p) x‖ := by
  classical
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have hscalar (a : ι → 𝕜) : rademacherMoment p a ≤ ‖WithLp.toLp (.ofReal p) a‖ := by
    calc
      _ ≤ rademacherMoment 2 a := rademacherMoment_mono_exponent hp₀ hp₂ a
      _ = ‖WithLp.toLp 2 a‖ := by
        rw [rademacherMoment_two, rademacherSecondMoment_eq_norm_toLp_two 𝕜]
      _ ≤ _ := PiLp.norm_toLp_ofLp_le_of_le (WithLp.toLp (.ofReal p) a)
        (by positivity) (by exact_mod_cast hp₂)
  have h := eLpNorm_sum_smul_piLp_one_le_of_scalar_bound
    (μ := uniformOn (Set.univ : Set (ι → ℤˣ))) (p := .ofReal p)
    (fun i ε ↦ ((ε i : ℤ) : 𝕜)) (fun _ ↦ .of_discrete) (fun a ↦ ?_) x
  · simp only [Int.cast_smul_eq_zsmul, ← Units.smul_def,
      eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hp₀,
      ENNReal.toReal_ofReal hp₀.le, ← ofReal_norm] at h
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  · simpa only [← smul_eq_mul, Int.cast_smul_eq_zsmul, ← Units.smul_def,
      eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hp₀, ← ofReal_norm] using
        ENNReal.ofReal_le_ofReal (hscalar a)

omit [DecidableEq ι] in
/-- The sharp upper type estimate for finite scalar ℓ¹ with independent uniform
complex phases, on any probability model. -/
theorem IndependentPhases.eLpNorm_sum_smul_piLp_one_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ι → Ω → Circle} (hr : IndependentPhases μ r)
    {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (x : ι → PiLp 1 (fun _ : κ ↦ ℂ)) :
    eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) (.ofReal p) μ ≤
      ENNReal.ofReal ((Fintype.card κ : ℝ) ^ (1 - 1 / p)) *
        ENNReal.ofReal ‖WithLp.toLp (.ofReal p) x‖ := by
  classical
  have := hr.independent.isProbabilityMeasure
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have h := eLpNorm_sum_smul_piLp_one_le_of_scalar_bound
    (μ := μ) (p := .ofReal p) (fun i ω ↦ (r i ω : ℂ))
    (fun i ↦ (Circle.measurable_coe.comp (hr.measurable i)).aestronglyMeasurable)
    (fun a ↦ ?_) x
  · simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), ofReal_norm] using h
  · calc
      _ ≤ eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) * a i) 2 μ :=
        eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hp₂)
      _ = ENNReal.ofReal ‖WithLp.toLp 2 a‖ := by
        simpa only [smul_eq_mul, PiLp.norm_eq_of_L2] using hr.eLpNorm_sum_smul_two_eq a
      _ ≤ _ := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (PiLp.norm_toLp_ofLp_le_of_le
          (WithLp.toLp (.ofReal p) a) (by positivity) (by exact_mod_cast hp₂))

/-- The upper type estimate for finite scalar ℓ¹ on the canonical phase torus. -/
theorem steinhausMoment_piLp_one_le {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) {n : ℕ}
    (x : Fin n → PiLp 1 (fun _ : κ ↦ ℂ)) :
    steinhausMoment p x ≤ (Fintype.card κ : ℝ) ^ (1 - 1 / p) *
      ‖WithLp.toLp (.ofReal p) x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have h := (independentPhases_addCircle (ι := Fin n)).eLpNorm_sum_smul_piLp_one_le hp hp₂ x
  have hreal := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  simpa only [steinhausMoment_def, AddCircle.fourier_one] using hreal

/-- The coordinate vectors of complex ℓ¹ have constant randomized norm equal to
the dimension, at every positive phase moment. -/
@[simp]
theorem steinhausMoment_piLp_one_single {p : ℝ} (hp : 0 < p) (N : ℕ) :
    steinhausMoment p (fun i : Fin N ↦ PiLp.single 1 i (1 : ℂ)) = N := by
  have := (independentPhases_addCircle (ι := Fin N)).independent.isProbabilityMeasure
  have hnorm (ω : Fin N → AddCircle (1 : ℝ)) :
      ‖∑ i, AddCircle.fourier (1 : ℤ) (ω i) • PiLp.single 1 i (1 : ℂ)‖ = (N : ℝ) := by
    simp [PiLp.norm_eq_of_L1, Pi.single_apply, mul_ite, AddCircle.fourier_apply]
  have heq := eLpNorm_congr_norm_ae (μ := volume) (p := .ofReal p)
    (f := fun ω : Fin N → AddCircle (1 : ℝ) ↦
      ∑ i, AddCircle.fourier (1 : ℤ) (ω i) • PiLp.single 1 i (1 : ℂ))
    (g := fun _ ↦ (N : ℝ)) (by
      apply Continuous.aestronglyMeasurable
      simp_rw [AddCircle.fourier_one]
      fun_prop)
    aestronglyMeasurable_const
    (.of_forall fun ω ↦ by rw [hnorm, Real.norm_natCast])
  rw [steinhausMoment_def, heq, eLpNorm_const' _ (by positivity) ENNReal.ofReal_ne_top]
  simp

/-- The sharpness step shared by the sign and phase characterizations: if the
coordinate vectors force `N ≤ C * N ^ (1 / p)`, then `N ^ (1 - 1 / p) ≤ C`. -/
private theorem rpow_one_sub_one_div_le_of_le_mul_norm_single {p C : ℝ} (hp : 0 < p)
    {N : ℕ} (hN : 0 < N)
    (h : (N : ℝ) ≤ C * ‖WithLp.toLp (.ofReal p)
      (fun i : Fin N ↦ (PiLp.single 1 i (1 : 𝕜) : PiLp 1 (fun _ : Fin N ↦ 𝕜)))‖) :
    (N : ℝ) ^ (1 - 1 / p) ≤ C := by
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [PiLp.norm_toLp_piLp_single_one (by simpa only [ENNReal.toReal_ofReal hp.le] using hp),
    ENNReal.toReal_ofReal hp.le, Fintype.card_fin] at h
  rwa [Real.rpow_sub hN₀, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hN₀ _)]

/-- For nonzero dimension, a real-sign type multiplier at matching moment
`1 ≤ p ≤ 2` works at every length exactly when it is at least `N ^ (1 - 1 / p)`. -/
theorem forall_rademacherMoment_piLp_one_le_iff {p C : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    {N : ℕ} (hN : 0 < N) :
    (∀ n (x : Fin n → PiLp 1 (fun _ : Fin N ↦ 𝕜)),
      rademacherMoment p x ≤ C * ‖WithLp.toLp (.ofReal p) x‖) ↔
        (N : ℝ) ^ (1 - 1 / p) ≤ C := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  constructor
  · intro h
    have hb := h N fun i ↦ PiLp.single 1 i (1 : 𝕜)
    rw [rademacherMoment_piLp_single hp₀.ne', PiLp.norm_eq_of_L1] at hb
    simp only [norm_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Fintype.card_fin] at hb
    exact rpow_one_sub_one_div_le_of_le_mul_norm_single hp₀ hN hb
  · intro h n x
    exact (rademacherMoment_piLp_one_le hp hp₂ x).trans
      (by simpa only [Fintype.card_fin] using mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- For nonzero dimension, a phase type multiplier at matching moment
`1 ≤ p ≤ 2` works at every length exactly when it is at least `N ^ (1 - 1 / p)`. -/
theorem forall_steinhausMoment_piLp_one_le_iff {p C : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    {N : ℕ} (hN : 0 < N) :
    (∀ n (x : Fin n → PiLp 1 (fun _ : Fin N ↦ ℂ)),
      steinhausMoment p x ≤ C * ‖WithLp.toLp (.ofReal p) x‖) ↔
        (N : ℝ) ^ (1 - 1 / p) ≤ C := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  constructor
  · intro h
    have hb := h N fun i ↦ PiLp.single 1 i (1 : ℂ)
    rw [steinhausMoment_piLp_one_single hp₀] at hb
    exact rpow_one_sub_one_div_le_of_le_mul_norm_single hp₀ hN hb
  · intro h n x
    exact (steinhausMoment_piLp_one_le hp hp₂ x).trans
      (by simpa only [Fintype.card_fin] using mul_le_mul_of_nonneg_right h (norm_nonneg _))

end TauCeti

namespace TauCeti.TypeCotype

/-- A nonzero finite scalar ℓ¹ space has type constant at its dimension at least
`(card κ) ^ (1 - 1 / p)`, at every positive finite random moment, for every coefficient
probability law concentrated on the scalars of norm one, such as real signs or uniform complex
phases. -/
theorem ofReal_rpow_le_typeAt_piLp_one {κ 𝕜 𝕜' : Type*} [Fintype κ] [Nonempty κ]
    [RCLike 𝕜] [NormedField 𝕜'] [MeasurableSpace 𝕜'] [OpensMeasurableSpace 𝕜']
    [SecondCountableTopology 𝕜'] [NormedSpace 𝕜' 𝕜] {ν : Measure 𝕜'} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ENNReal.ofReal ((Fintype.card κ : ℝ) ^ (1 - 1 / p)) ≤
      typeAt (PiLp 1 (fun _ : κ ↦ 𝕜)) ν (.ofReal p) (.ofReal s) (Fintype.card κ) := by
  classical
  have h := div_le_typeAt (ν := ν) (p := .ofReal p) (s := .ofReal s)
    (fun i : Fin (Fintype.card κ) ↦ PiLp.single 1 i (1 : 𝕜))
  have hmem : MemLp id (.ofReal s) ν :=
    (memLp_top_of_bound aestronglyMeasurable_id 1 (hν.mono fun _ hc ↦ hc.le)).mono_exponent
      le_top
  -- Almost surely every coefficient has norm one, so the random ℓ¹ norm is the dimension.
  have hlaw : Measure.lawNorm ν (.ofReal s)
      (fun i : Fin (Fintype.card κ) ↦ PiLp.single 1 i (1 : 𝕜)) =
        ENNReal.ofReal (Fintype.card κ) := by
    rw [Measure.lawNorm_def, eLpNorm_congr_norm_ae (hmem.sum_smul_pi _).aestronglyMeasurable
      (aestronglyMeasurable_const (b := (Fintype.card κ : ℝ))), eLpNorm_const' _
        (by positivity) ENNReal.ofReal_ne_top]
    · simp
    filter_upwards [Measure.ae_pi_le_pi (Filter.eventually_pi fun _ ↦ hν)] with z hz
    simp [PiLp.norm_eq_of_L1, Pi.single_apply, norm_smul, hz]
  rw [hlaw, PiLp.norm_toLp_piLp_single_one (by simpa only [ENNReal.toReal_ofReal hp.le] using hp),
    ENNReal.toReal_ofReal hp.le, Fintype.card_fin] at h
  have hκ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.rpow_sub hκ, Real.rpow_one,
    ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hκ _)]
  exact h.trans (LinearIsometryEquiv.piLpCongrLeft 1 𝕜' 𝕜
    (Fintype.equivFin κ).symm).toLinearIsometry.typeAt_le

/-- The uniform type constant of a nonzero finite scalar ℓ¹ space is at least
`(card κ) ^ (1 - 1 / p)`, at every positive finite random moment, for every coefficient
probability law concentrated on the scalars of norm one. -/
theorem ofReal_rpow_le_tau_piLp_one {κ 𝕜 𝕜' : Type*} [Fintype κ] [Nonempty κ]
    [RCLike 𝕜] [NormedField 𝕜'] [MeasurableSpace 𝕜'] [OpensMeasurableSpace 𝕜']
    [SecondCountableTopology 𝕜'] [NormedSpace 𝕜' 𝕜] {ν : Measure 𝕜'} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ENNReal.ofReal ((Fintype.card κ : ℝ) ^ (1 - 1 / p)) ≤
      tau (PiLp 1 (fun _ : κ ↦ 𝕜)) ν (.ofReal p) (.ofReal s) :=
  (ofReal_rpow_le_typeAt_piLp_one hν hp hs).trans (typeAt_le_tau (Fintype.card κ))

/-- A nontrivial type bound at any nonzero random moment, including infinity, rules out
finite representability of some finite scalar ℓ¹ space. An almost isometry of a sufficiently
large block would contradict the type test on its coordinate vectors. -/
theorem exists_not_finitelyRepresentable_piLp_one_of_tau_lt_top
    {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {u : Measure 𝕜} [IsProbabilityMeasure u] (hu : ∀ᵐ z ∂u, ‖z‖ = 1)
    {p s : ℝ≥0∞} (hp : 1 < p) (hs : s ≠ 0) (ht : tau E u p s < ∞) :
    ∃ n : ℕ, ¬ FinitelyRepresentable 𝕜 (PiLp 1 (fun _ : Fin n ↦ 𝕜)) E := by
  by_contra! h
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨r, -, hr, hrp⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp
  obtain ⟨t, -, ht₀, hts⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hs)
  have hr₁ := ENNReal.one_lt_ofReal.mp hr
  have hpos : 0 < 1 - 1 / r :=
    sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt zero_lt_one hr₁)
  refine ht.ne (ENNReal.eq_top_of_forall_mul_natCast_rpow_le hpos one_ne_zero fun n hn ↦ ?_)
  have : NeZero n := ⟨hn⟩
  let X := PiLp 1 (fun _ : Fin n ↦ 𝕜)
  let e := (LinearIsometryEquiv.ofTop X (⊤ : Submodule 𝕜 X) rfl).symm
  have hbound : tau X u p s ≤ tau E u p s := by
    rw [e.tau_eq]
    refine (h n).le_of_forall_antilipschitz ⊤ fun T K hT ↦ ?_
    rw [eNorm_eq_nnNorm, mul_right_comm]
    refine T.toLinearMap.tau_le ?_ ?_
    · rw [ContinuousLinearMap.coe_coe]
      exact hT.le_mul_norm (map_zero T)
    · rw [ContinuousLinearMap.coe_coe, coe_nnNorm]
      exact T.le_opNorm
  have hlow := ofReal_rpow_le_tau_piLp_one (κ := Fin n) (𝕜 := 𝕜) hu
    (zero_lt_one.trans hr₁) (ENNReal.ofReal_pos.mp ht₀)
  have hmono : tau X u (.ofReal r) (.ofReal t) ≤ tau X u p s :=
    (tau_mono_moment hts.le).trans (tau_mono_sequence_exponent (zero_lt_one.trans hr).ne' hrp.le)
  simpa only [one_mul, Fintype.card_fin,
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hpos.le, ENNReal.ofReal_natCast] using
    hlow.trans (hmono.trans hbound)

end TauCeti.TypeCotype

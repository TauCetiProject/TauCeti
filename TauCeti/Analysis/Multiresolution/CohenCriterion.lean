/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.Analysis.Multiresolution.RefinementProduct
public import TauCeti.Analysis.Fourier.LpSpace.Translates
public import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.LpSpace.Conjugation
import TauCeti.Analysis.Fourier.LpSpace.RefinementEquation
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.MeasureTheory.Function.Lp.RCLike
import TauCeti.MeasureTheory.Group.FundamentalDomain

/-!
# Cohen's criterion for orthonormal scaling functions

Let `m` be a quadrature mirror filter, that is, `|m(ξ)|² + |m(ξ + 1/2)|² = 1` and `m(0) = 1`, and
let `θ(ξ) = ∏_{k ≥ 1} m(ξ / 2ᵏ)` (`TauCeti.refinementProduct`). The product is always square
integrable, so it is the Fourier transform of some `φ ∈ L²(ℝ)`. If `m(ξ) = ½ ∑ₙ hₙ exp(-2πinξ)` is
the symbol of a finite mask `h`, then `φ(x) = ∑ₙ hₙ φ(2x - n)`.

The integer translates of `φ` need not be orthonormal: for `m(ξ) = (1 + exp(-6πiξ)) / 2` one finds
`φ = ⅓` on `[0, 3)`. **Cohen's criterion** is that they are orthonormal if `θ` has no zero on some
compact set `K` that is a fundamental domain for the translations by integers. In particular this
holds if `m` has no zero in `[-1/4, 1/4]`, with `K = [-1/2, 1/2]`.

The proof compares `θ` with the partial products `θ_J(ξ) = ∏_{1 ≤ k ≤ J} m(ξ / 2ᵏ)` cut off to
`2ᴶ K`. The quadrature identity gives `∫ exp(2πinξ) |θ_J(ξ)|² dξ = δ_{n,0}` for each `J`, by
folding one period onto half of it. Fatou's lemma then bounds `∫ |θ|²` by `1`, and a positive lower
bound of `|θ|` on `K` gives `|θ_J| ≤ C |θ|`, so that the integrals converge.

Usually `K` is also required to be a neighbourhood of `0`. This follows from the other conditions,
since `θ` vanishes at the nonzero integers.

## Main statements

* `TauCeti.IsQuadratureMirrorFilter.eLpNorm_refinementProduct_le_one`: `‖θ‖₂ ≤ 1`.
* `TauCeti.IsQuadratureMirrorFilter.integral_fourierChar_mul_norm_refinementProduct_sq`: under the
  condition on `K`, `∫ exp(2πinξ) |θ(ξ)|² dξ = δ_{n,0}`.
* `TauCeti.IsQuadratureMirrorFilter.orthonormal_translateLp`,
  `TauCeti.IsQuadratureMirrorFilter.orthonormal_translateLp_real`: Cohen's criterion, for complex
  and for real functions `φ`.
* `TauCeti.IsQuadratureMirrorFilter.exists_refinable_orthonormal_translateLp`: a finite real mask
  whose symbol satisfies the criterion has a real refinable function in `L²(ℝ)` with orthonormal
  integer translates.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its
  Applications 32, North-Holland, 2003, §§2.6–2.7.
* A. Cohen, *Ondelettes, analyses multirésolutions et filtres miroirs en quadrature*, Ann. Inst.
  H. Poincaré Anal. Non Linéaire 7 (1990), 439–459.
* S. Mallat, *Multiresolution approximations and wavelet orthonormal bases of L²(ℝ)*, Trans. Amer.
  Math. Soc. 315 (1989), 69–87.
* I. Daubechies, *Ten Lectures on Wavelets*, SIAM, 1992, §§6.2–6.3.
-/

public section

open Filter MeasureTheory Real Set
open scoped ComplexConjugate ENNReal FourierTransform Pointwise Topology

namespace TauCeti

/-- If `w(η) + w(η + 1/2) = 1` and `G` has period `1`, the weight `w` can be averaged out of
`∫₀¹ w(η) G(2η) dη`. -/
private theorem intervalIntegral_mul_comp_two_mul {w G : ℝ → ℂ} (hw : Continuous w)
    (hG : Continuous G) (h : ∀ η, w η + w (η + 1 / 2) = 1) (hper : Function.Periodic G 1) :
    ∫ η in (0 : ℝ)..1, w η * G (2 * η) = 1 / 2 * ∫ η in (0 : ℝ)..1, G η := by
  have hc : Continuous fun η ↦ w η * G (2 * η) := by fun_prop
  have hshift : ∫ η in (1 / 2 : ℝ)..1, w η * G (2 * η) =
      ∫ η in (0 : ℝ)..1 / 2, w (η + 1 / 2) * G (2 * η) := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := 1 / 2)
      (fun η ↦ w η * G (2 * η)) (1 / 2)
    rw [zero_add, add_halves] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    simp only [mul_add, mul_one_div_cancel (two_ne_zero' ℝ), hper (2 * η)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
    (hc.intervalIntegrable (1 / 2) 1), hshift, ← intervalIntegral.integral_add
    (hc.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [← add_mul, h, one_mul]
  rw [intervalIntegral.integral_comp_mul_left G (two_ne_zero' ℝ)]
  simp

namespace IsQuadratureMirrorFilter

variable {m : ℝ → ℂ}

/-- The products `∏_{k < J} |m(2ᵏη)|² exp(2πin2ᴶη)` have period `1`. -/
private theorem periodic_prod (hm : IsQuadratureMirrorFilter m) (n : ℤ) (J : ℕ) :
    Function.Periodic (fun η : ℝ ↦ (∏ k ∈ Finset.range J, (‖m (2 ^ k * η)‖ ^ 2 : ℝ) : ℂ) *
      𝐞 (n * (2 ^ J * η))) 1 := fun η ↦ by
  have h₁ (k : ℕ) : ‖m (2 ^ k * (η + 1))‖ ^ 2 = ‖m (2 ^ k * η)‖ ^ 2 := by
    simpa [mul_add] using hm.periodic_norm_sq.nat_mul (2 ^ k) (2 ^ k * η)
  have h₂ : 𝐞 (n * (2 ^ J * (η + 1))) = 𝐞 (n * (2 ^ J * η)) := by
    have h : 𝐞 (n * 2 ^ J : ℝ) = 1 := fourierChar_eq_one_iff.2 ⟨n * 2 ^ J, by push_cast; rfl⟩
    rw [mul_add, mul_add, AddChar.map_add_eq_mul, mul_one, h, mul_one]
  simp only [h₁, h₂]

/-- The Fourier integrals of the square moduli of the partial products over a period. -/
private theorem intervalIntegral_prod (hm : IsQuadratureMirrorFilter m) (n : ℤ) (J : ℕ) :
    ∫ η in (0 : ℝ)..1, (∏ k ∈ Finset.range J, (‖m (2 ^ k * η)‖ ^ 2 : ℝ) : ℂ) *
      𝐞 (n * (2 ^ J * η)) = (1 / 2) ^ J * if n = 0 then 1 else 0 := by
  have hcont := hm.continuous
  induction J with
  | zero =>
    have h := congrFun (AddCircle.fourierCoeff_fourier (T := 1) n) 0
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, Pi.single_apply] at h
    simp only [zero_add, div_one, one_smul, neg_zero, AddCircle.fourier_coe_apply,
      Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero] at h
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, pow_zero, eq_comm (a := n), ← h,
      fourierChar_apply]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    congr 1
    push_cast
    ring
  | succ J ih =>
    rw [pow_succ' (1 / 2 : ℂ), mul_assoc, ← ih, ← intervalIntegral_mul_comp_two_mul
      (w := fun η ↦ (‖m η‖ ^ 2 : ℝ)) (by fun_prop) (by fun_prop)
      (fun η ↦ mod_cast hm.norm_sq_add_norm_sq η)]
    · refine intervalIntegral.integral_congr fun η _ ↦ ?_
      simp only [Finset.prod_range_succ', pow_zero, one_mul, pow_succ, mul_assoc]
      ring
    · exact hm.periodic_prod n J

/-- The truncated product: the first `J` factors, cut off to `2ᴶ K`. -/
private noncomputable def truncation (m : ℝ → ℂ) (K : Set ℝ) (J : ℕ) : ℝ → ℂ :=
  ((fun ξ ↦ ξ / 2 ^ J) ⁻¹' K).indicator fun ξ ↦ ∏ k ∈ Finset.range J, m (ξ / 2 ^ (k + 1))

private theorem truncation_of_mem {K : Set ℝ} {J : ℕ} {ξ : ℝ} (hξ : ξ / 2 ^ J ∈ K) :
    truncation m K J ξ = ∏ k ∈ Finset.range J, m (ξ / 2 ^ (k + 1)) :=
  indicator_of_mem (s := (fun ξ ↦ ξ / 2 ^ J) ⁻¹' K) hξ _

private theorem truncation_of_notMem {K : Set ℝ} {J : ℕ} {ξ : ℝ} (hξ : ξ / 2 ^ J ∉ K) :
    truncation m K J ξ = 0 :=
  indicator_of_notMem (s := (fun ξ ↦ ξ / 2 ^ J) ⁻¹' K) hξ _

/-- The square moduli of the truncated products have the Fourier integrals `δ_{n,0}`. -/
private theorem integral_truncation (hm : IsQuadratureMirrorFilter m) {K : Set ℝ}
    (hK : IsAddFundamentalDomain (AddSubgroup.zmultiples (1 : ℝ)) K) (n : ℤ) (J : ℕ) :
    ∫ ξ, (𝐞 (n * ξ) : ℂ) * (‖truncation m K J ξ‖ ^ 2 : ℝ) = if n = 0 then 1 else 0 := by
  set F : ℝ → ℂ := fun η ↦ (∏ k ∈ Finset.range J, (‖m (2 ^ k * η)‖ ^ 2 : ℝ) : ℂ) *
      𝐞 (n * (2 ^ J * η)) with hF
  have h (ξ : ℝ) : (𝐞 (n * ξ) : ℂ) * (‖truncation m K J ξ‖ ^ 2 : ℝ) =
      K.indicator F (ξ / 2 ^ J) := by
    by_cases hξ : ξ / 2 ^ J ∈ K
    · rw [truncation_of_mem hξ, indicator_of_mem hξ, hF,
        ← Finset.prod_range_reflect]
      simp only [norm_prod, mul_div_cancel₀ ξ (pow_ne_zero J (two_ne_zero' ℝ))]
      rw [mul_comm, ← Finset.prod_pow, Complex.ofReal_prod]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' : J = J - 1 - k + (k + 1) := by have := Finset.mem_range.1 hk; omega
      congr 4
      nth_rw 2 [hk']
      rw [pow_add]
      field_simp
      ring
    · simp [truncation_of_notMem hξ, hξ]
  have hper (g : AddSubgroup.zmultiples (1 : ℝ)) (η : ℝ) : F (g +ᵥ η) = F η := by
    obtain ⟨-, l, rfl⟩ := g
    simpa [AddSubgroup.vadd_def, add_comm, hF] using (hm.periodic_prod n J).int_mul l η
  simp_rw [h]
  rw [Measure.integral_comp_div, integral_indicator₀ hK.nullMeasurableSet,
    hK.setIntegral_eq (isAddFundamentalDomain_Ioc one_pos 0) hper, zero_add,
    ← intervalIntegral.integral_of_le zero_le_one, hm.intervalIntegral_prod n J]
  simp

private theorem aestronglyMeasurable_truncation (hm : IsQuadratureMirrorFilter m) {K : Set ℝ}
    (hK : NullMeasurableSet K) (J : ℕ) : AEStronglyMeasurable (truncation m K J) := by
  have := hm.continuous
  refine Continuous.aestronglyMeasurable (by fun_prop) |>.indicator₀ (hK.preimage ?_)
  simpa [div_eq_inv_mul] using Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero (pow_ne_zero J (two_ne_zero' ℝ)))

/-- On a neighbourhood of `0`, the truncated products converge to the infinite product. -/
private theorem tendsto_truncation (hm : IsQuadratureMirrorFilter m) {K : Set ℝ} (hK : K ∈ 𝓝 0)
    (ξ : ℝ) : Tendsto (fun J ↦ truncation m K J ξ) atTop (𝓝 (refinementProduct m ξ)) := by
  have hlim : Tendsto (fun J : ℕ ↦ ξ / 2 ^ J) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  rw [refinementProduct_def]
  refine (multipliable_refinementProduct hm.isBigO_sub_one ξ).hasProd.tendsto_prod_nat.congr' ?_
  filter_upwards [hlim.eventually hK] with J hJ
  rw [truncation_of_mem hJ]

/-- The infinite product of a quadrature mirror filter is square integrable,
with `L²` norm at most `1`; no condition on its zeros is needed. -/
theorem eLpNorm_refinementProduct_le_one (hm : IsQuadratureMirrorFilter m) :
    eLpNorm (refinementProduct m) 2 ≤ 1 := by
  set K : Set ℝ := Ioc (-(1 / 2)) (-(1 / 2) + 1)
  have hK : IsAddFundamentalDomain (AddSubgroup.zmultiples (1 : ℝ)) K :=
    isAddFundamentalDomain_Ioc one_pos _
  have hmeas := hm.aestronglyMeasurable_truncation hK.nullMeasurableSet
  have hone (J : ℕ) : eLpNorm (truncation m K J) 2 = 1 := by
    have h : ∫ ξ, ‖truncation m K J ξ‖ ^ 2 = 1 := by
      have := hm.integral_truncation hK 0 J
      simp only [Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, Circle.coe_one, one_mul,
        ite_true] at this
      exact Complex.ofReal_injective (integral_complex_ofReal.symm.trans (by simpa using this))
    have hL : MemLp (truncation m K J) 2 := (memLp_two_iff_integrable_sq_norm (hmeas J)).2 <|
      not_imp_comm.1 integral_undef (by rw [h]; exact one_ne_zero)
    rw [hL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp [h]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _
    (continuous_refinementProduct hm.continuous hm.isBigO_sub_one).aestronglyMeasurable
    (.of_forall (hm.tendsto_truncation (Ioc_mem_nhds (by norm_num) (by norm_num))))).trans ?_
  simp [hone]

/-- The infinite product of a quadrature mirror filter is square integrable. -/
theorem memLp_refinementProduct (hm : IsQuadratureMirrorFilter m) :
    MemLp (refinementProduct m) 2 :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    hm.eLpNorm_refinementProduct_le_one.trans_lt ENNReal.one_lt_top

/-- A compact fundamental domain of `ℤ` on which the infinite product does not vanish is a
neighbourhood of `0`, because the product vanishes at the other integers. -/
private theorem mem_nhds_zero (hm : IsQuadratureMirrorFilter m) {K : Set ℝ} (hK : IsCompact K)
    (hKd : IsAddFundamentalDomain (AddSubgroup.zmultiples (1 : ℝ)) K)
    (hne : ∀ ξ ∈ K, refinementProduct m ξ ≠ 0) : K ∈ 𝓝 0 := by
  -- The union `S` of the translates of `K` by nonzero integers is closed and does not contain `0`.
  set S : Set ℝ := K + ((↑) : ℤ → ℝ) '' {n | n ≠ 0}
  have hS : IsClosed S :=
    (Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)).add_left_of_isCompact hK
  have h0 : (0 : ℝ) ∈ Sᶜ := by
    rintro ⟨x, hx, -, ⟨n, hn, rfl⟩, h⟩
    refine hne x hx ?_
    rw [eq_neg_of_add_eq_zero_left h, ← Int.cast_neg]
    exact hm.refinementProduct_intCast (neg_ne_zero.2 hn)
  -- Almost every point has an integer translate in `K`; outside `S` it lies in `K` itself.
  have hae : ∀ᵐ ξ : ℝ, ξ ∈ Sᶜ → ξ ∈ K := by
    refine hKd.ae_covers.mono ?_
    rintro ξ ⟨⟨-, n, rfl⟩, hξ⟩ hξS
    simp only [AddSubgroup.vadd_def, zsmul_eq_mul, mul_one, vadd_eq_add] at hξ
    by_cases hn : n = 0
    · simpa [hn] using hξ
    · exact absurd ⟨_, hξ, _, ⟨-n, neg_ne_zero.2 hn, rfl⟩, by push_cast; ring⟩ hξS
  have hnull : volume (Sᶜ \ K) = 0 := by
    refine measure_mono_null (fun ξ hξ ↦ ?_) (ae_iff.1 hae)
    simpa using hξ
  have hempty := ((hS.isOpen_compl.sdiff hK.isClosed).measure_eq_zero_iff volume).1 hnull
  exact mem_of_superset (hS.isOpen_compl.mem_nhds h0) (sdiff_eq_empty.1 hempty)

/-- **Cohen's criterion** on the Fourier side: if the infinite product `θ` of a quadrature mirror
filter does not vanish on some compact fundamental domain of `ℤ`, then `∫ exp(2πinξ) |θ(ξ)|² dξ` is
`1` for `n = 0` and `0` for every other integer `n`. -/
theorem integral_fourierChar_mul_norm_refinementProduct_sq (hm : IsQuadratureMirrorFilter m)
    {K : Set ℝ} (hK : IsCompact K)
    (hKd : IsAddFundamentalDomain (AddSubgroup.zmultiples (1 : ℝ)) K)
    (hne : ∀ ξ ∈ K, refinementProduct m ξ ≠ 0) (n : ℤ) :
    ∫ ξ, (𝐞 (n * ξ) : ℂ) * (‖refinementProduct m ξ‖ ^ 2 : ℝ) = if n = 0 then 1 else 0 := by
  have hK0 := hm.mem_nhds_zero hK hKd hne
  obtain ⟨c, hc, hcK⟩ : ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ K, c ≤ ‖refinementProduct m ξ‖ := by
    obtain ⟨ξ₀, hξ₀, hmin⟩ := hK.exists_isMinOn ⟨0, mem_of_mem_nhds hK0⟩
      (continuous_refinementProduct hm.continuous hm.isBigO_sub_one).norm.continuousOn
    exact ⟨_, norm_pos_iff.2 (hne ξ₀ hξ₀), fun ξ hξ ↦ hmin hξ⟩
  -- On `2ᴶ K` the first `J` factors are the infinite product divided by its value at `ξ / 2ᴶ ∈ K`.
  have hbound (J : ℕ) (ξ : ℝ) : ‖truncation m K J ξ‖ ≤ c⁻¹ * ‖refinementProduct m ξ‖ := by
    by_cases hξ : ξ / 2 ^ J ∈ K
    · rw [truncation_of_mem hξ, le_inv_mul_iff₀ hc,
        ← prod_mul_refinementProduct_div hm.isBigO_sub_one J ξ, norm_mul, mul_comm]
      gcongr
      exact hcK _ hξ
    · rw [truncation_of_notMem hξ, norm_zero]
      positivity
  have hint : Integrable fun ξ ↦ (c⁻¹ * ‖refinementProduct m ξ‖) ^ 2 := by
    simp_rw [mul_pow]
    exact ((memLp_two_iff_integrable_sq_norm hm.memLp_refinementProduct.aestronglyMeasurable).1
      hm.memLp_refinementProduct).const_mul _
  have hchar : Continuous fun ξ : ℝ ↦ (𝐞 (n * ξ) : ℂ) := by fun_prop
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _
    (F := fun (J : ℕ) ξ ↦ (𝐞 (n * ξ) : ℂ) * (‖truncation m K J ξ‖ ^ 2 : ℝ))
    (fun J ↦ hchar.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hm.aestronglyMeasurable_truncation hKd.nullMeasurableSet J).norm.pow 2))) hint
    (fun J ↦ .of_forall fun ξ ↦ ?_) (.of_forall fun ξ ↦ ?_)) ?_
  · rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, norm_pow, norm_norm]
    gcongr
    exact hbound J ξ
  · exact ((Complex.continuous_ofReal.tendsto _).comp
      ((hm.tendsto_truncation hK0 ξ).norm.pow 2)).const_mul _
  · simp only [hm.integral_truncation hKd, tendsto_const_nhds]

/-- **Cohen's criterion.** Let `φ ∈ L²(ℝ)` have the Fourier transform `∏_{k ≥ 1} m(ξ / 2ᵏ)`. If the
product does not vanish on some compact fundamental domain of `ℤ`, the integer translates of `φ`
are orthonormal. -/
theorem orthonormal_translateLp (hm : IsQuadratureMirrorFilter m) {K : Set ℝ} (hK : IsCompact K)
    (hKd : IsAddFundamentalDomain (AddSubgroup.zmultiples (1 : ℝ)) K)
    (hne : ∀ ξ ∈ K, refinementProduct m ξ ≠ 0) {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hφ : ⇑(𝓕 φ : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] refinementProduct m) :
    Orthonormal ℂ fun k : ℤ ↦ volume.translateLp 2 (-(k : ℝ)) φ := by
  refine (Lp.orthonormal_translateLp_intCast_iff φ).2 fun n ↦ ?_
  rw [← hm.integral_fourierChar_mul_norm_refinementProduct_sq hK hKd hne n]
  exact integral_congr_ae (hφ.mono fun ξ hξ ↦ by simp only [hξ])

/-- If `m(-ξ)` is the conjugate of `m(ξ)`, the infinite product of the filter `m` is the Fourier
transform of a real function in `L²(ℝ)`. -/
theorem exists_fourier_ofRealLI_ae_eq (hm : IsQuadratureMirrorFilter m)
    (hconj : ∀ ξ, m (-ξ) = conj (m ξ)) :
    ∃ φ : Lp ℝ 2 (volume : Measure ℝ),
      ⇑(𝓕 (Lp.ofRealLI ℂ 2 volume φ) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        refinementProduct m := by
  set θ : Lp ℂ 2 (volume : Measure ℝ) := hm.memLp_refinementProduct.toLp _
  have hθ : θ =ᵐ[volume] refinementProduct m := hm.memLp_refinementProduct.coeFn_toLp
  set ψ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ θ
  have hψ : 𝓕 ψ = θ := FourierTransform.fourier_fourierInv_eq θ
  -- The conjugate symmetry of `θ` says that `ψ` is real.
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hstar : star ψ = ψ := by
    refine Lp.ext_fourier ?_
    rw [Lp.fourier_star, hψ]
    filter_upwards [Lp.coeFn_compMeasurePreserving (star θ) hneg,
      hneg.quasiMeasurePreserving.ae (Lp.coeFn_star θ), hθ,
      hneg.quasiMeasurePreserving.ae hθ] with ξ h₁ h₂ h₃ h₄
    rw [h₁, Function.comp_apply, h₂, Pi.star_apply, h₄, h₃, refinementProduct_neg hconj]
    exact star_star _
  refine ⟨Lp.reCLM ℂ 2 volume ψ, ?_⟩
  have hre : Lp.ofRealLI ℂ 2 volume (Lp.reCLM ℂ 2 volume ψ) = ψ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) (Lp.reCLM ℂ 2 volume ψ), Lp.coeFn_reCLM ψ,
      Lp.coeFn_star ψ] with x h₁ h₂ h₃
    rw [hstar, Pi.star_apply] at h₃
    rw [h₁, h₂]
    exact Complex.conj_eq_iff_re.1 h₃.symm
  rwa [hre, hψ]

/-- **Cohen's criterion for real functions.** Let `φ ∈ L²(ℝ)` be real, with the Fourier transform
`∏_{k ≥ 1} m(ξ / 2ᵏ)`. If the product does not vanish on some compact fundamental domain of `ℤ`,
the integer translates of `φ` are orthonormal. -/
theorem orthonormal_translateLp_real (hm : IsQuadratureMirrorFilter m) {K : Set ℝ}
    (hK : IsCompact K) (hKd : IsAddFundamentalDomain (AddSubgroup.zmultiples (1 : ℝ)) K)
    (hne : ∀ ξ ∈ K, refinementProduct m ξ ≠ 0) {φ : Lp ℝ 2 (volume : Measure ℝ)}
    (hφ : ⇑(𝓕 (Lp.ofRealLI ℂ 2 volume φ) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      refinementProduct m) :
    Orthonormal ℝ fun k : ℤ ↦ volume.translateLp 2 (-(k : ℝ)) φ := by
  have h := hm.orthonormal_translateLp hK hKd hne hφ
  have hφ' : Lp.ofRealLI ℂ 2 volume φ = (RCLike.ofRealCLM (K := ℂ)).compLp φ :=
    Lp.ext ((Lp.coeFn_ofRealLI φ).trans
      (EventuallyEq.symm ((RCLike.ofRealCLM (K := ℂ)).coeFn_compLp φ)))
  have key (k : ℤ) : volume.translateLp 2 (-(k : ℝ)) (Lp.ofRealLI ℂ 2 volume φ) =
      (RCLike.ofRealCLM (K := ℂ)).compLp (volume.translateLp 2 (-(k : ℝ)) φ) := by
    rw [hφ']
    exact ((RCLike.ofRealCLM (K := ℂ)).compLpL_translateLp (-(k : ℝ)) φ).symm
  classical
  rw [orthonormal_iff_ite] at h ⊢
  intro k l
  have hkl := h k l
  rw [key, key, Lp.inner_ofRealCLM_compLp] at hkl
  exact Complex.ofReal_injective (hkl.trans (by split_ifs <;> simp))

/-- **Orthonormal refinable functions from finite masks.** Let the quadrature mirror filter
`m(ξ) = ½ ∑ₙ hₙ exp(-2πinξ)` be the symbol of a finite real mask `h`. If the product
`∏_{k ≥ 1} m(ξ / 2ᵏ)` does not vanish on some compact fundamental domain of `ℤ`, there is a real
`φ ∈ L²(ℝ)` with this product as Fourier transform; it satisfies `φ(x) = ∑ₙ hₙ φ(2x - n)`, and its
integer translates are orthonormal. -/
theorem exists_refinable_orthonormal_translateLp (hm : IsQuadratureMirrorFilter m) {s : Finset ℤ}
    {h : ℤ → ℝ} (hmh : ∀ ξ, m ξ = 1 / 2 * ∑ n ∈ s, (h n : ℂ) * 𝐞 (-(n * ξ)))
    {K : Set ℝ} (hK : IsCompact K)
    (hKd : IsAddFundamentalDomain (AddSubgroup.zmultiples (1 : ℝ)) K)
    (hne : ∀ ξ ∈ K, refinementProduct m ξ ≠ 0) :
    ∃ φ : Lp ℝ 2 (volume : Measure ℝ),
      (φ =ᵐ[volume] fun x ↦ ∑ n ∈ s, h n * φ (2 * x - n)) ∧
      (Orthonormal ℝ fun k : ℤ ↦ volume.translateLp 2 (-(k : ℝ)) φ) ∧
      ⇑(𝓕 (Lp.ofRealLI ℂ 2 volume φ) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        refinementProduct m := by
  obtain ⟨φ, hφ⟩ := hm.exists_fourier_ofRealLI_ae_eq fun ξ ↦ by
    simp only [hmh, map_mul, map_sum, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
      ← AddChar.map_neg_eq_inv, mul_neg]
    simp [Complex.conj_ofNat]
  refine ⟨φ, ?_, hm.orthonormal_translateLp_real hK hKd hne hφ, hφ⟩
  have h2 : QuasiMeasurePreserving (fun ξ : ℝ ↦ 2 * ξ) :=
    Measure.quasiMeasurePreserving_smul volume two_ne_zero
  have href := (Lp.ae_eq_sum_smul_comp_two_mul_sub_iff s (fun n ↦ (h n : ℂ))
    (Lp.ofRealLI ℂ 2 volume φ)).2 <| by
      filter_upwards [hφ, h2.ae hφ] with ξ h₁ h₂
      rw [h₁, h₂, refinementProduct_two_mul hm.isBigO_sub_one, smul_eq_mul, hmh]
  have hreal := Lp.coeFn_ofRealLI (𝕜 := ℂ) φ
  have hreal' : ∀ᵐ x : ℝ, ∀ n : ℤ, Lp.ofRealLI ℂ 2 volume φ (2 * x - n) = (φ (2 * x - n) : ℂ) :=
    ae_all_iff.2 fun n ↦
      h2.ae ((measurePreserving_sub_right volume (n : ℝ)).quasiMeasurePreserving.ae hreal)
  filter_upwards [href, hreal, hreal'] with x h₁ h₂ h₃
  rw [h₂] at h₁
  simp only [h₃, smul_eq_mul] at h₁
  exact Complex.ofReal_injective (h₁.trans (by push_cast; rfl))

/-- The case `K = [-1/2, 1/2]` of
`TauCeti.IsQuadratureMirrorFilter.exists_refinable_orthonormal_translateLp`: it suffices that the
symbol `m` of the mask has no zero in `[-1/4, 1/4]`. This is the form that applies to the
Daubechies masks, whose symbols vanish only at the half-integers that are not integers. -/
theorem exists_refinable_orthonormal_translateLp_of_ne_zero (hm : IsQuadratureMirrorFilter m)
    {s : Finset ℤ} {h : ℤ → ℝ} (hmh : ∀ ξ, m ξ = 1 / 2 * ∑ n ∈ s, (h n : ℂ) * 𝐞 (-(n * ξ)))
    (hne : ∀ ξ, |ξ| ≤ 1 / 4 → m ξ ≠ 0) :
    ∃ φ : Lp ℝ 2 (volume : Measure ℝ),
      (φ =ᵐ[volume] fun x ↦ ∑ n ∈ s, h n * φ (2 * x - n)) ∧
      (Orthonormal ℝ fun k : ℤ ↦ volume.translateLp 2 (-(k : ℝ)) φ) ∧
      ⇑(𝓕 (Lp.ofRealLI ℂ 2 volume φ) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        refinementProduct m := by
  have hK : IsAddFundamentalDomain (AddSubgroup.zmultiples (1 : ℝ))
      (Icc (-(1 / 2) : ℝ) (-(1 / 2) + 1)) :=
    (isAddFundamentalDomain_Ioc one_pos _).congr_set Ioc_ae_eq_Icc fun g ↦
      (measurePreserving_vadd g volume).quasiMeasurePreserving
  refine hm.exists_refinable_orthonormal_translateLp hmh isCompact_Icc hK fun ξ hξ ↦
    refinementProduct_ne_zero_of_abs_le hm.isBigO_sub_one hne (abs_le.2 ⟨?_, ?_⟩)
  · linarith [hξ.1]
  · linarith [hξ.2]

end IsQuadratureMirrorFilter

end TauCeti

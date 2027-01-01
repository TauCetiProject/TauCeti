/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.ChangeExponent.Basic
public import TauCeti.Analysis.Normed.Module.UMD.Duality
import TauCeti.Analysis.Normed.Module.UMD.FiniteRepresentability
import TauCeti.Probability.Martingale.Transform.Maximal.PredictableJumps
import TauCeti.Probability.Martingale.Transform.Maximal.ConjugateFactor
import TauCeti.Probability.Independence.FairBits

/-!
# Binary comparison of UMD constants at different exponents

For real or complex normed spaces and `p, q > 1`, the optimal UMD constants satisfy
`βₚ ≤ 8(3e + 1)(p/q + p′/q′) βq`. Binary martingales have predictable jump norms,
so extrapolation on the sign cube avoids the loss from a Davis decomposition.
Duality gives a second estimate at the conjugate exponents. Taking the smaller
of these two estimates gives the stated coefficient, without assuming reflexivity.

The direct cube estimate also applies over an arbitrary normed scalar field and
allows the source exponent to equal one. The final estimate includes infinite
optimal constants and the zero space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 3.5.4 and 4.2.7 and Lemma 3.5.15.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti.UMD

section Direct

variable {𝕜 E Ω : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {C : ℝ≥0}

private theorem CubeBound.binary_process_bound
    {r : ℕ → Ω → Bool} (hr : ∀ i, Measurable (r i))
    (hind : iIndepFun r μ) (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹)
    {p q : ℝ} (hC : CubeBound 𝕜 E (.ofReal q) C) (hq : 1 ≤ q) (hp : 1 < p)
    (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜)
    (hc : ∀ j, ‖c j‖ = 1) (n : ℕ) :
    eLpNorm (paleyWalshProcess r (c 0 • x) (fun k a ↦ c (k + 1) • v k a) n)
      (.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + p / q) * (p / (p - 1))) * C *
          eLpNorm (paleyWalshProcess r x v n) (.ofReal p) μ := by
  have := hind.isProbabilityMeasure
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim (paleyWalshProcess r (c 0 • x)
      (fun k a ↦ c (k + 1) • v k a) n) 0]
  have hC₁ : 1 ≤ C := hC.one_le (by simpa using (zero_lt_one.trans_le hq))
  let d (j : ℤ) := c j.toNat
  let w (j : ℤ) (_ : Ω) : E →L[𝕜] E := d j • ContinuousLinearMap.id 𝕜 E
  have hf := martingale_paleyWalshProcess hr hind hfair x v
  have hg := martingale_paleyWalshProcess hr hind hfair (c 0 • x)
    (fun k a ↦ c (k + 1) • v k a)
  have hstep (j : ℤ) (hj : j ∈ Ioc 0 (n : ℤ)) (ω : Ω) :
      paleyWalshProcess r (c 0 • x) (fun k a ↦ c (k + 1) • v k a) j ω -
        paleyWalshProcess r (c 0 • x) (fun k a ↦ c (k + 1) • v k a) (j - 1) ω =
          d j • (paleyWalshProcess r x v j ω - paleyWalshProcess r x v (j - 1) ω) := by
    have hj₀ : 0 ≤ j - 1 := by have := (mem_Ioc.mp hj).1; omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hj₀
    have hjk : j = ((k + 1 : ℕ) : ℤ) := by omega
    simp [hjk, d, paleyWalshProcess_natCast_add_one]
  have ht := ((isPaleyWalshFiltration_binaryFiltration hr hind hfair).binaryFiltrationThrough
    n).eLpNorm_transform_le (v := w) (K := C) (L := 1) (q := .ofReal q)
    (by simpa using (zero_lt_one.trans_le hq)) ENNReal.ofReal_ne_top hp
    (fun a b hab u hu hua _ _ ↦ by
      simpa [w] using hC.eLorentzNorm_sum_Ioc_smul_le hq hu hab (hua a le_rfl) d
        (fun j _ ↦ hc j.toNat))
    (by simpa using (le_trans (by exact_mod_cast hC₁)
      (le_mul_of_one_le_left C.coe_nonneg (Real.one_le_rpow one_le_two (by positivity)))))
    hf.martingaleOnCover (fun j _ ↦ hg.stronglyAdapted j)
    (.of_forall fun ω ↦ by simp [paleyWalshProcess_of_nonpos, norm_smul, hc])
    (fun j hj ↦ .of_forall fun ω ↦ by simpa [w] using hstep j hj ω)
    (fun j _ ↦ .of_forall fun ω ↦ by simp [w, d, norm_smul, hc])
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hq)] using ht

/-- Binary extrapolation transports an admissible cube bound at `q ≥ 1` to `p > 1`.
The direct coefficient includes Doob's factor `p / (p - 1)`. -/
theorem CubeBound.change_exponent_binary {q p : ℝ} (hC : CubeBound 𝕜 E (.ofReal q) C)
    (hq : 1 ≤ q) (hp : 1 < p) :
    CubeBound 𝕜 E (.ofReal p)
      ((2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + p / q) * (p / (p - 1))).toNNReal * C) := by
  obtain ⟨Ω, m, μ, r, hr, hind, hfair, _⟩ := exists_independent_fair_bits ℕ
  apply (cubeBound_iff_paleyWalshProcess_transform_bound_with_initial_value_of_independent
    hr hind hfair).mpr
  intro n x v c hc
  simpa only [ENNReal.coe_mul, ENNReal.coe_toNNReal, ENNReal.ofReal] using
    hC.binary_process_bound hr hind hfair hq hp x v c hc n

/-- The direct binary extrapolation estimate for optimal cube constants, including
infinite constants. The source exponent may equal one. -/
theorem beta_le_mul_of_exponent_binary {q p : ℝ} (hq : 1 ≤ q) (hp : 1 < p) :
    beta 𝕜 E (.ofReal p) ≤
      ENNReal.ofReal (2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + p / q) * (p / (p - 1))) * beta 𝕜 E (.ofReal q) := by
  by_cases h : beta 𝕜 E (.ofReal q) = ∞
  · simp [h, ne_of_gt (by positivity : 0 < ENNReal.ofReal
      (2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) * (1 + p / q) * (p / (p - 1))))]
  · have ht := ((cubeBound_beta_toNNReal h).change_exponent_binary hq hp).beta_le
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal h] at ht
    simpa only [ENNReal.ofReal] using ht

end Direct

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The quantitative UMD exponent comparison with coefficient `8(3e + 1)`.
The conjugate exponents are written explicitly. No completeness or reflexivity is assumed. -/
theorem beta_le_mul_exponent_ratio {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    beta 𝕜 E (.ofReal p) ≤
      ENNReal.ofReal (8 * (3 * Real.exp 1 + 1) *
        (p / q + (p / (p - 1)) / (q / (q - 1)))) * beta 𝕜 E (.ofReal q) := by
  suffices h : beta 𝕜 (UniformSpace.Completion E) (.ofReal p) ≤
      ENNReal.ofReal (8 * (3 * Real.exp 1 + 1) *
        (p / q + (p / (p - 1)) / (q / (q - 1)))) *
          beta 𝕜 (UniformSpace.Completion E) (.ofReal q) by
    simpa only [beta_completion] using h
  let := NormedSpace.restrictScalars ℝ 𝕜 (UniformSpace.Completion E)
  let := IsScalarTower.restrictScalars ℝ 𝕜 (UniformSpace.Completion E)
  have hpc := Real.HolderConjugate.conjExponent hp
  have hqc := Real.HolderConjugate.conjExponent hq
  let := hpc.symm.ennrealOfReal
  let := hqc.symm.ennrealOfReal
  have hd := beta_le_mul_of_exponent_binary (𝕜 := 𝕜)
    (E := UniformSpace.Completion E) hq.le hp
  have ha := beta_le_mul_of_exponent_binary (𝕜 := 𝕜)
    (E := StrongDual 𝕜 (UniformSpace.Completion E))
    hqc.symm.lt.le hpc.symm.lt
  rw [beta_dual (p := .ofReal p), beta_dual (p := .ofReal q)] at ha
  have hpp : Real.conjExponent p / (Real.conjExponent p - 1) = p :=
    hpc.symm.conjExponent_eq
  rw [hpp] at ha
  simp only [Real.conjExponent] at ha
  have hmin := le_min hd ha
  rw [← min_mul, ← ENNReal.ofReal_min] at hmin
  exact hmin.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (min_binary_extrapolation_constants_le hp hq)) le_rfl)

/-- The factor charged for passing from a UMD bound at exponent `q` to one at `p`.
At equal exponents there is no loss. Otherwise this is the binary extrapolation
coefficient of `TauCeti.UMD.beta_le_mul_exponent_ratio`. -/
def exponentChangeFactor (p q : ℝ) : ℝ≥0 :=
  if p = q then 1 else
    (8 * (3 * Real.exp 1 + 1) * (p / q + Real.conjExponent p / Real.conjExponent q)).toNNReal

/-- Changing to the same exponent incurs no loss. -/
@[simp] theorem exponentChangeFactor_self (p : ℝ) : exponentChangeFactor p p = 1 := by
  simp [exponentChangeFactor]

/-- At distinct exponents the factor is the sum of the exponent ratios times `8(3e + 1)`. -/
theorem exponentChangeFactor_of_ne {p q : ℝ} (h : p ≠ q) :
    exponentChangeFactor p q =
      (8 * (3 * Real.exp 1 + 1) * (p / q + Real.conjExponent p / Real.conjExponent q)).toNNReal :=
  ite_eq_right h

/-- The UMD exponent comparison with loss one on the diagonal. -/
theorem beta_le_exponentChangeFactor_mul {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    beta 𝕜 E (.ofReal p) ≤ exponentChangeFactor p q * beta 𝕜 E (.ofReal q) := by
  rcases eq_or_ne p q with rfl | h
  · simp
  rw [exponentChangeFactor_of_ne h, ENNReal.ofNNReal_toNNReal, Real.conjExponent,
    Real.conjExponent]
  exact beta_le_mul_exponent_ratio hp hq

/-- An admissible cube bound at `q > 1` gives the exponent-ratio bound at `p > 1`,
with the same constant `8(3e + 1)` as the optimal-constant comparison. -/
theorem CubeBound.change_exponent_ratio {p q : ℝ} {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal q) C) (hp : 1 < p) (hq : 1 < q) :
    CubeBound 𝕜 E (.ofReal p)
      ((8 * (3 * Real.exp 1 + 1) *
        (p / q + (p / (p - 1)) / (q / (q - 1)))).toNNReal * C) := by
  apply cubeBound_iff_beta_le.mpr
  simpa only [ENNReal.coe_mul, ENNReal.coe_toNNReal, ENNReal.ofReal] using
    (beta_le_mul_exponent_ratio (𝕜 := 𝕜) (E := E) hp hq).trans
      (mul_le_mul' le_rfl hC.beta_le)

end TauCeti.UMD

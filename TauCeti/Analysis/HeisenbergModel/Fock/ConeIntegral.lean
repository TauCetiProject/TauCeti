/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.MixedModel
public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar.Radial
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.LogSqWeight

/-!
# The real cone integral of a Fock vector

Let `h : TauCeti.Fock.MixedModel q ε' ε` be a mixed Schrödinger–Fock model from `𝓕(ε')` to
`𝓕(ε)`, `emb : (Φ → ℂ) → (q → ℂ)` an embedding of a finite family of complex places into the
slice parameter space with `‖a‖ₑ ≤ ‖emb a‖ₑ`, and `K` a compact space acting on `𝓕(ε')` through a
continuous map `u : K → U(ε')` and a continuous scalar factor `χ : K → ℂ`. For a weight
`μ : Φ → ℤ`, a real exponent `z` and a vector `v ∈ 𝓕(ε')`, the **cone integrand** at
`(k, a) ∈ K × (Φ → ℂˣ)` is

`(∏ w, (a w / ‖a w‖) ^ (2 * μ w)) * (∏ w, ‖a w‖ ^ 2) ^ z • h.slice (emb a) (χ k • ω(u k) v)`.

Its integral over `K × (Φ → ℂˣ)` against `ν × ∏_w μ_ℂˣ` (where `ν` is a finite measure on `K` and
`μ_ℂˣ` is the multiplicative Haar measure `TauCeti.complexUnitsMultHaar` on `ℂˣ`) is the
**cone integral** of `v`.

For `z > 0` and a vector `v` with finite moments (`TauCeti.Fock.HasFiniteMoments v`), the polynomial
growth of `(∏ w, ‖a w‖ ^ 2) ^ z` is absorbed by the rapid decay of the mixed-model slice
(`TauCeti.Fock.MixedModel.exists_moment_slice_le`), leaving the integrable radial log-Cauchy weight
`∏ w, (1 + log² ‖a w‖)⁻¹` (`TauCeti.integrable_prod_inv_one_add_log_sq_units`) multiplied by a
continuous bound over the compact space `K`. Hence the cone integrand is Bochner integrable and the
cone integral again has finite moments.

## Main definitions

* `TauCeti.Fock.conePhase`: the scalar factor
  `(∏ w, (a w / ‖a w‖) ^ (2 * μ w)) * (∏ w, ‖a w‖ ^ 2) ^ z` on `Φ → ℂˣ`.
* `TauCeti.Fock.MixedModel.coneIntegrand`: the cone integrand on `K × (Φ → ℂˣ)`.
* `TauCeti.Fock.MixedModel.coneIntegral`: the Bochner integral of `coneIntegrand` against
  `ν.prod (Measure.pi fun _ ↦ complexUnitsMultHaar)`.

## Main results

* `TauCeti.Fock.norm_conePhase`, `TauCeti.Fock.continuous_conePhase`: modulus and continuity of
  the phase factor.
* `TauCeti.Fock.MixedModel.continuous_coneIntegrand`: continuity of the cone integrand for every
  real exponent `z`.
* `TauCeti.Fock.MixedModel.moment_coneIntegrand`: exact formula for the `N`-th moment of the cone
  integrand.
* `TauCeti.Fock.MixedModel.exists_integrable_moment_coneIntegrand_le`: integrable majorant for the
  `N`-th moment of the cone integrand when `z > 0` and `v` has finite moments.
* `TauCeti.Fock.MixedModel.integrable_coneIntegrand`: Bochner integrability of the cone integrand.
* `TauCeti.Fock.MixedModel.hasFiniteMoments_coneIntegral`: the cone integral has finite moments.

## Provenance

Adapted and generalized (from a CM-field `IsBaseAdapted` line-term splitting and `maxCompact` to
an arbitrary `TauCeti.Fock.MixedModel`, finite index type `Φ`, compact space `K` with finite
measure `ν`, and continuous maps `χ : K → ℂ` and `u : K → U(ε')`) from
`New.Exchange.coneIntegrand`, `New.Exchange.cone`, `New.Exchange.dualCone`,
`New.Exchange.fockMoment_coneIntegrand`,
`New.Exchange.exists_integrable_fockMoment_coneIntegrand_le`,
`New.Exchange.continuous_coneIntegrand`, `New.Exchange.integrable_coneIntegrand`, and
`New.Exchange.isSchwartzVector_integral_coneIntegrand` in
`grh/src/Lib/SiegelWeil/Tower/RealConeIntegral.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* S. Rallis, *On the Howe duality conjecture*, Compositio Math. 51 (1984), Theorem I.1.1.
* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis (1950).
* C. Wu, *Irreducibility of theta lifting for unitary groups*, J. Number Theory 133 (2013),
  Proposition 3.1.
-/

public noncomputable section

open MeasureTheory Measure Complex
open scoped ENNReal

namespace TauCeti.Fock

section ConePhase

variable {Φ : Type*} [Fintype Φ]

/-- The archimedean Tate phase-and-norm factor on `Φ → ℂˣ`:
`(∏ w, (a w / ‖a w‖) ^ (2 * μ w)) * (∏ w, ‖a w‖ ^ 2) ^ z`. -/
def conePhase (μ : Φ → ℤ) (z : ℝ) (a : Φ → ℂˣ) : ℂ :=
  (∏ w : Φ, ((a w : ℂ) / (‖(a w : ℂ)‖ : ℂ)) ^ (2 * μ w)) *
    (((∏ w : Φ, ‖(a w : ℂ)‖ ^ 2) ^ z : ℝ) : ℂ)

/-- Unfold `conePhase` into its product of phases and its real norm power. -/
theorem conePhase_def (μ : Φ → ℤ) (z : ℝ) (a : Φ → ℂˣ) :
    conePhase μ z a = (∏ w : Φ, ((a w : ℂ) / (‖(a w : ℂ)‖ : ℂ)) ^ (2 * μ w)) *
      (((∏ w : Φ, ‖(a w : ℂ)‖ ^ 2) ^ z : ℝ) : ℂ) :=
  (rfl)

/-- The modulus of `conePhase μ z a` is `(∏ w, ‖a w‖ ^ 2) ^ z`. -/
@[simp]
theorem norm_conePhase (μ : Φ → ℤ) (z : ℝ) (a : Φ → ℂˣ) :
    ‖conePhase μ z a‖ = (∏ w : Φ, ‖(a w : ℂ)‖ ^ 2) ^ z := by
  have h_nonneg : 0 ≤ (∏ w : Φ, ‖(a w : ℂ)‖ ^ 2) ^ z :=
    Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) z
  have h_unit (w : Φ) : ‖((a w : ℂ) / (‖(a w : ℂ)‖ : ℂ)) ^ (2 * μ w)‖ = 1 := by
    rw [norm_zpow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 (a w).ne_zero), one_zpow]
  rw [conePhase_def, norm_mul, norm_prod, Finset.prod_eq_one fun w _ ↦ h_unit w, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h_nonneg]

/-- The extended norm of `conePhase μ z a` is `‖(∏ w, ‖a w‖ ^ 2) ^ z‖ₑ`. -/
@[simp]
theorem eNorm_conePhase (μ : Φ → ℤ) (z : ℝ) (a : Φ → ℂˣ) :
    ‖conePhase μ z a‖ₑ = ‖(∏ w : Φ, ‖(a w : ℂ)‖ ^ 2) ^ z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_conePhase, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) z)]

/-- The phase-and-norm factor `conePhase μ z` is continuous on `Φ → ℂˣ` for every real `z`. -/
@[fun_prop]
theorem continuous_conePhase (μ : Φ → ℤ) (z : ℝ) : Continuous (conePhase μ z) := by
  have h_coord (w : Φ) : Continuous fun a : Φ → ℂˣ ↦ (a w : ℂ) :=
    Units.continuous_val.comp (continuous_apply w)
  have h_phase : Continuous fun a : Φ → ℂˣ ↦
      ∏ w : Φ, ((a w : ℂ) / (‖(a w : ℂ)‖ : ℂ)) ^ (2 * μ w) :=
    continuous_finsetProd _ fun w _ ↦
      ((h_coord w).div (Complex.continuous_ofReal.comp (h_coord w).norm) fun a ↦
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (a w).ne_zero)).zpow₀ _ fun a ↦
        Or.inl (div_ne_zero (a w).ne_zero
          (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (a w).ne_zero)))
  have h_pow : Continuous fun a : Φ → ℂˣ ↦ (((∏ w : Φ, ‖(a w : ℂ)‖ ^ 2) ^ z : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp <|
      (continuous_finsetProd _ fun w _ ↦ ((h_coord w).norm.pow 2)).rpow_const fun a ↦
        Or.inl (Finset.prod_ne_zero_iff.2 fun w _ ↦
          pow_ne_zero 2 (norm_ne_zero_iff.2 (a w).ne_zero))
  exact h_phase.mul h_pow

end ConePhase

namespace MixedModel

variable {ι ι' q Φ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype q] [DecidableEq q] [Fintype Φ] {ε' : ι' → ℤˣ} {ε : ι → ℤˣ}
  (h : MixedModel q ε' ε) (emb : (Φ → ℂ) → (q → ℂ))

/-- The **cone integrand** of a Fock vector `v` along a mixed model `h` and slice embedding `emb`,
with compact-factor action `k ↦ χ k • ω(u k)`, weight `μ : Φ → ℤ` and exponent `z : ℝ`. -/
def coneIntegrand (χ : K → ℂ) (u : K → unitaryGroup ε') (μ : Φ → ℤ) (z : ℝ)
    (v : FockSpace ε') (p : K × (Φ → ℂˣ)) : FockSpace ε :=
  conePhase μ z p.2 • h.slice (emb fun w ↦ (p.2 w : ℂ)) (χ p.1 • weilRep ε' (u p.1) v)

/-- Unfold `coneIntegrand` into its phase factor, mixed-model slice, and compact-factor action. -/
theorem coneIntegrand_def (χ : K → ℂ) (u : K → unitaryGroup ε') (μ : Φ → ℤ) (z : ℝ)
    (v : FockSpace ε') (p : K × (Φ → ℂˣ)) :
    h.coneIntegrand emb χ u μ z v p =
      conePhase μ z p.2 • h.slice (emb fun w ↦ (p.2 w : ℂ)) (χ p.1 • weilRep ε' (u p.1) v) :=
  (rfl)

/-- The **cone integral** of a Fock vector `v`, integrating `coneIntegrand` over `K × (Φ → ℂˣ)`
against `ν.prod (Measure.pi fun _ ↦ complexUnitsMultHaar)`. -/
def coneIntegral [MeasurableSpace K] (ν : Measure K) (χ : K → ℂ) (u : K → unitaryGroup ε')
    (μ : Φ → ℤ) (z : ℝ) (v : FockSpace ε') : FockSpace ε :=
  ∫ p : K × (Φ → ℂˣ), h.coneIntegrand emb χ u μ z v p
    ∂(ν.prod (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar))

/-- Unfold `coneIntegral` as the Bochner integral of `coneIntegrand`. -/
theorem coneIntegral_def [MeasurableSpace K] (ν : Measure K) (χ : K → ℂ) (u : K → unitaryGroup ε')
    (μ : Φ → ℤ) (z : ℝ) (v : FockSpace ε') :
    h.coneIntegral emb ν χ u μ z v =
      ∫ p : K × (Φ → ℂˣ), h.coneIntegrand emb χ u μ z v p
        ∂(ν.prod (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar)) :=
  (rfl)

/-- The `N`-th moment of the cone integrand at `(k, a)` factors into the scalar norms and the
`N`-th moment of the slice of `ω(u k) v`. -/
theorem moment_coneIntegrand (χ : K → ℂ) (u : K → unitaryGroup ε') (μ : Φ → ℤ) (z : ℝ)
    (v : FockSpace ε') (N : ℕ) (k : K) (a : Φ → ℂˣ) :
    moment N (h.coneIntegrand emb χ u μ z v (k, a)) =
      ‖χ k‖ₑ * ‖(∏ w : Φ, ‖(a w : ℂ)‖ ^ 2) ^ z‖ₑ *
        moment N (h.slice (emb fun w ↦ (a w : ℂ)) (weilRep ε' (u k) v)) := by
  rw [coneIntegrand_def, map_smul, smul_smul, moment_smul, eNorm_mul, eNorm_conePhase]
  dsimp only
  ring

/-- The cone integrand is continuous on `K × (Φ → ℂˣ)` for every real exponent `z`, whenever `emb`,
`χ`, and `u` are continuous. -/
@[fun_prop]
theorem continuous_coneIntegrand [TopologicalSpace K] {χ : K → ℂ} {u : K → unitaryGroup ε'}
    (hemb : Continuous emb) (hχ : Continuous χ) (hu : Continuous u) (μ : Φ → ℤ) (z : ℝ)
    (v : FockSpace ε') :
    Continuous (h.coneIntegrand emb χ u μ z v) := by
  have h_val : Continuous fun p : K × (Φ → ℂˣ) ↦ fun w : Φ ↦ (p.2 w : ℂ) :=
    continuous_pi fun w ↦ Units.continuous_val.comp ((continuous_apply w).comp continuous_snd)
  have h_vec : Continuous fun p : K × (Φ → ℂˣ) ↦ χ p.1 • weilRep ε' (u p.1) v :=
    (hχ.comp continuous_fst).smul <|
      continuous_weilRep.comp ((hu.comp continuous_fst).prodMk continuous_const)
  exact ((continuous_conePhase μ z).comp continuous_snd).smul <|
    h.continuous_slice.comp ((hemb.comp h_val).prodMk h_vec)

open scoped Matrix.Norms.Operator in
/-- For `z > 0`, a compact space `K` with a finite measure `ν`, a slice embedding `emb` with
`‖a‖ₑ ≤ ‖emb a‖ₑ`, and a Fock vector `v` with finite moments, there is a real-valued function `φ`
integrable against `ν × ∏_w μ_ℂˣ` that dominates the `N`-th moment of the cone integrand
pointwise. -/
theorem exists_integrable_moment_coneIntegrand_le [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] (ν : Measure K) [IsFiniteMeasure ν]
    {χ : K → ℂ} {u : K → unitaryGroup ε'} (hemb : ∀ a : Φ → ℂ, ‖a‖ₑ ≤ ‖emb a‖ₑ)
    (hχ : Continuous χ) (hu : Continuous u) (μ : Φ → ℤ) {z : ℝ} (hz : 0 < z)
    {v : FockSpace ε'} (hv : HasFiniteMoments v) (N : ℕ) :
    ∃ φ : K × (Φ → ℂˣ) → ℝ,
      Integrable φ (ν.prod (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar)) ∧
      ∀ p : K × (Φ → ℂˣ), moment N (h.coneIntegrand emb χ u μ z v p) ≤ ‖φ p‖ₑ := by
  let c : ℝ := (1 + z⁻¹ ^ 2) ^ Fintype.card Φ
  let M : ℕ := (⌈2 * z⌉₊ + 2) * Fintype.card Φ
  obtain ⟨C, hC, h_decay⟩ := h.exists_moment_slice_le N M
  -- Radial log-Cauchy factor on `Φ → ℂˣ` and uniform constant bound over compact `K`.
  let L (a : Φ → ℂˣ) : ℝ := c * ∏ w : Φ, (1 + Real.log ‖(a w : ℂ)‖ ^ 2)⁻¹
  have hL : Integrable L (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) :=
    integrable_prod_inv_one_add_log_sq_units.const_mul c
  let m₀ : ℝ≥0∞ := moment (N + M) (ReproducingModel.vacuum : FockSpace ε')
  let Kbound (k : K) : ℝ≥0∞ := C * (‖χ k‖ₑ * (‖multiplier ε' (u k)‖ₑ *
    ((1 + ‖((u k : GL ι' ℂ) : Matrix ι' ι' ℂ)‖ₑ) ^ (N + M) * m₀ * moment (N + M) v)))
  have hK_ne_top (k : K) : Kbound k ≠ ⊤ := by
    simp [Kbound, m₀, ENNReal.mul_eq_top, hC, hv.moment_ne_top (N + M),
      hasFiniteMoments_vacuum.moment_ne_top (N + M)]
  have hK_cont : Continuous fun k : K ↦ (Kbound k).toReal := by
    have : Continuous fun k : K ↦ ‖multiplier ε' (u k)‖ :=
      ((multiplier ε').continuous.comp hu).norm
    have : Continuous fun k : K ↦ ‖((u k : GL ι' ℂ) : Matrix ι' ι' ℂ)‖ :=
      (Units.continuous_val.comp (continuous_subtypeVal.comp hu)).norm
    have h_toReal (k : K) : (Kbound k).toReal = C.toReal * (‖χ k‖ * (‖multiplier ε' (u k)‖ *
        ((1 + ‖((u k : GL ι' ℂ) : Matrix ι' ι' ℂ)‖) ^ (N + M) * m₀.toReal *
          (moment (N + M) v).toReal))) := by
      simp [Kbound, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_add ENNReal.one_ne_top eNorm_ne_top]
    simp_rw [h_toReal]
    fun_prop
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  refine ⟨fun p ↦ max B 0 * L p.2, (integrable_const (max B 0)).mul_prod hL, fun ⟨k, a⟩ ↦ ?_⟩
  -- Absorb `(∏ w, ‖a w‖ ^ 2) ^ z` into `(1 + ‖a‖) ^ M * L a`, then apply slice decay and Weil.
  let a' : Φ → ℂ := fun w ↦ (a w : ℂ)
  have h_scalar : (∏ w : Φ, ‖a' w‖ ^ 2) ^ z ≤ (1 + ‖a'‖) ^ M * L a := by
    have h_raw := prod_norm_sq_rpow_le_one_add_norm_pow_mul_prod_inv_one_add_log_sq hz a'
    calc (∏ w : Φ, ‖a' w‖ ^ 2) ^ z
        ≤ c * (1 + ‖a'‖) ^ M * ∏ w : Φ, (1 + Real.log ‖a' w‖ ^ 2)⁻¹ := h_raw
      _ = (1 + ‖a'‖) ^ M * L a := by simp only [L, a']; ring
  have h_enorm : ‖(∏ w : Φ, ‖a' w‖ ^ 2) ^ z‖ₑ ≤ (1 + ‖a'‖ₑ) ^ M * ‖L a‖ₑ := by
    have hL_nonneg : 0 ≤ L a :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    have h_lhs_nonneg : 0 ≤ (∏ w : Φ, ‖a' w‖ ^ 2) ^ z :=
      Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) z
    calc ‖(∏ w : Φ, ‖a' w‖ ^ 2) ^ z‖ₑ
        = ENNReal.ofReal ((∏ w : Φ, ‖a' w‖ ^ 2) ^ z) := by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg h_lhs_nonneg]
      _ ≤ ENNReal.ofReal ((1 + ‖a'‖) ^ M * L a) := ENNReal.ofReal_le_ofReal h_scalar
      _ = (1 + ‖a'‖ₑ) ^ M * ‖L a‖ₑ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_add zero_le_one (norm_nonneg a'), ENNReal.ofReal_one, ofReal_norm,
            Real.eNorm_eq_ofReal hL_nonneg]
  calc moment N (h.coneIntegrand emb χ u μ z v (k, a))
      = ‖χ k‖ₑ * ‖(∏ w : Φ, ‖a' w‖ ^ 2) ^ z‖ₑ *
          moment N (h.slice (emb a') (weilRep ε' (u k) v)) :=
        h.moment_coneIntegrand emb χ u μ z v N k a
    _ ≤ ‖χ k‖ₑ * ((1 + ‖a'‖ₑ) ^ M * ‖L a‖ₑ) *
          moment N (h.slice (emb a') (weilRep ε' (u k) v)) := by grw [h_enorm]
    _ = ‖χ k‖ₑ * ((1 + ‖a'‖ₑ) ^ M * moment N (h.slice (emb a') (weilRep ε' (u k) v))) *
          ‖L a‖ₑ := by ring
    _ ≤ ‖χ k‖ₑ * ((1 + ‖emb a'‖ₑ) ^ M * moment N (h.slice (emb a') (weilRep ε' (u k) v))) *
          ‖L a‖ₑ := by grw [hemb a']
    _ ≤ ‖χ k‖ₑ * (C * moment (N + M) (weilRep ε' (u k) v)) * ‖L a‖ₑ := by grw [h_decay]
    _ ≤ Kbound k * ‖L a‖ₑ := by
        grw [moment_weilRep_le]
        exact le_of_eq (by simp only [Kbound]; ring)
    _ ≤ ‖max B 0 * L a‖ₑ := by
        rw [eNorm_mul (max B 0) (L a), Real.eNorm_eq_ofReal (le_max_right B 0)]
        gcongr
        calc Kbound k = ENNReal.ofReal (Kbound k).toReal :=
              (ENNReal.ofReal_toReal (hK_ne_top k)).symm
          _ ≤ ENNReal.ofReal (max B 0) := ENNReal.ofReal_le_ofReal
              ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB k (Set.mem_univ k)).trans
                (le_max_left B 0)))

/-- For `z > 0`, a compact second-countable space `K` with a finite measure `ν`, and a Fock vector
`v` with finite moments, the cone integrand is Bochner integrable against `ν × ∏_w μ_ℂˣ`. -/
theorem integrable_coneIntegrand [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (ν : Measure K) [IsFiniteMeasure ν]
    {χ : K → ℂ} {u : K → unitaryGroup ε'} (hemb_cont : Continuous emb)
    (hemb_norm : ∀ a : Φ → ℂ, ‖a‖ₑ ≤ ‖emb a‖ₑ) (hχ : Continuous χ) (hu : Continuous u)
    (μ : Φ → ℤ) {z : ℝ} (hz : 0 < z) {v : FockSpace ε'} (hv : HasFiniteMoments v) :
    Integrable (h.coneIntegrand emb χ u μ z v)
      (ν.prod (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar)) := by
  obtain ⟨φ, hφ, h_le⟩ :=
    h.exists_integrable_moment_coneIntegrand_le emb ν hemb_norm hχ hu μ hz hv 0
  refine ⟨(h.continuous_coneIntegrand emb hemb_cont hχ hu μ z v).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.2 ?_⟩
  exact (lintegral_mono fun p ↦ by simpa only [moment_zero] using h_le p).trans_lt
    hφ.hasFiniteIntegral

/-- For `z > 0`, a compact second-countable space `K` with a finite measure `ν`, and a Fock vector
`v` with finite moments, the cone integral again has finite moments. -/
theorem hasFiniteMoments_coneIntegral [TopologicalSpace K] [CompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [OpensMeasurableSpace K] (ν : Measure K)
    [IsFiniteMeasure ν] {χ : K → ℂ} {u : K → unitaryGroup ε'} (hemb_cont : Continuous emb)
    (hemb_norm : ∀ a : Φ → ℂ, ‖a‖ₑ ≤ ‖emb a‖ₑ) (hχ : Continuous χ) (hu : Continuous u)
    (μ : Φ → ℤ) {z : ℝ} (hz : 0 < z) {v : FockSpace ε'} (hv : HasFiniteMoments v) :
    HasFiniteMoments (h.coneIntegral emb ν χ u μ z v) := by
  refine (hasFiniteMoments_integral
    (h.continuous_coneIntegrand emb hemb_cont hχ hu μ z v).aestronglyMeasurable fun N ↦ ?_).2
  obtain ⟨φ, hφ, h_le⟩ :=
    h.exists_integrable_moment_coneIntegrand_le emb ν hemb_norm hχ hu μ hz hv N
  exact ((lintegral_mono h_le).trans_lt hφ.hasFiniteIntegral).ne

end MixedModel

end TauCeti.Fock

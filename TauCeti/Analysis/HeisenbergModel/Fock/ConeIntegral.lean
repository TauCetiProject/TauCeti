/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.MixedModel
public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar.Radial
import TauCeti.Analysis.SpecialFunctions.Pow.LogSqWeight

/-!
# The real cone integral of a Fock vector

Let `h : TauCeti.Fock.MixedModel q ε' ε` be a mixed Schrödinger–Fock model from `𝓕(ε')` to
`𝓕(ε)`, `emb : (Φ → ℂ) → (q → ℂ)` an embedding of a finite family of complex places into the
slice parameter space, continuous and with `‖a‖ₑ ≤ ‖emb a‖ₑ`, and `K` a compact space acting on
`𝓕(ε')` through a continuous map `u : K → U(ε')` and a continuous scalar factor `χ : K → ℂ`. For a
weight `μ : Φ → ℤ`, a real exponent `z` and a vector `v ∈ 𝓕(ε')`, the **cone integrand** at
`(k, a) ∈ K × (Φ → ℂˣ)` is

`(∏ w, (a w / ‖a w‖) ^ (2 * μ w)) * (∏ w, ‖a w‖ ^ 2) ^ z • h.slice (emb a) (χ k • ω(u k) v)`.

Its integral over `K × (Φ → ℂˣ)` against `ν × ∏_w μ_ℂˣ` (where `ν` is a finite measure on `K` and
`μ_ℂˣ` is the multiplicative Haar measure `TauCeti.complexUnitsMultHaar` on `ℂˣ`) is the
**cone integral** of `v`. The scalar factor is the character
`∏ w, complexUnitsCharacter (2 * z) (2 * μ w) (a w)` of `Φ → ℂˣ`.

For `z > 0` and a vector `v` with finite moments (`TauCeti.Fock.HasFiniteMoments v`), the polynomial
growth of `(∏ w, ‖a w‖ ^ 2) ^ z` is absorbed by the rapid decay of the mixed-model slice
(`TauCeti.Fock.MixedModel.exists_moment_slice_le`), leaving the integrable radial log-Cauchy weight
`∏ w, (1 + log² ‖a w‖)⁻¹` (`TauCeti.integrable_prod_inv_one_add_log_sq_units`) multiplied by a
uniform bound over the compact space `K`. Hence, when the open sets of `K` are measurable, the cone
integrand is Bochner integrable and the cone integral again has finite moments.

## Main definitions

* `TauCeti.Fock.coneCharacter`: the character
  `a ↦ (∏ w, (a w / ‖a w‖) ^ (2 * μ w)) * (∏ w, ‖a w‖ ^ 2) ^ z` of `Φ → ℂˣ`.
* `TauCeti.Fock.MixedModel.coneIntegrand`: the cone integrand on `K × (Φ → ℂˣ)`.
* `TauCeti.Fock.MixedModel.coneIntegral`: the Bochner integral of `coneIntegrand` against
  `ν.prod (Measure.pi fun _ ↦ complexUnitsMultHaar)`.

## Main results

* `TauCeti.Fock.coneCharacter_eq_prod_mul_rpow`, `TauCeti.Fock.norm_coneCharacter`,
  `TauCeti.Fock.continuous_coneCharacter`: explicit formula, modulus and continuity of the
  character.
* `TauCeti.Fock.exists_moment_smul_weilRep_le`: the moments of `χ k • ω(u k) v` are bounded
  uniformly over a compact space.
* `TauCeti.Fock.MixedModel.continuous_coneIntegrand`: continuity of the cone integrand for every
  real exponent `z`.
* `TauCeti.Fock.MixedModel.moment_coneIntegrand`: exact formula for the `N`-th moment of the cone
  integrand.
* `TauCeti.Fock.MixedModel.exists_integrable_moment_coneIntegrand_le`: integrable majorant for the
  `N`-th moment of the cone integrand when `z > 0` and `v` has finite moments.
* `TauCeti.Fock.MixedModel.stronglyMeasurable_coneIntegrand`: strong measurability of the cone
  integrand for measurable data.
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

section ConeCharacter

variable {Φ : Type*} [Fintype Φ]

/-- The archimedean Tate character `a ↦ ∏ w, |a w| ^ (2 * z) * (a w / |a w|) ^ (2 * μ w)` of
`Φ → ℂˣ`, the product of the characters `complexUnitsCharacter (2 * z) (2 * μ w)`. -/
def coneCharacter (μ : Φ → ℤ) (z : ℝ) (a : Φ → ℂˣ) : ℂ :=
  ∏ w : Φ, (complexUnitsCharacter ((2 * z : ℝ) : ℂ) (2 * μ w) (a w) : ℂ)

/-- Unfold `coneCharacter` into its product of characters of `ℂˣ`. -/
theorem coneCharacter_def (μ : Φ → ℤ) (z : ℝ) (a : Φ → ℂˣ) :
    coneCharacter μ z a =
      ∏ w : Φ, (complexUnitsCharacter ((2 * z : ℝ) : ℂ) (2 * μ w) (a w) : ℂ) :=
  (rfl)

/-- `coneCharacter μ z` takes the value `1` at `1`. -/
@[simp]
theorem coneCharacter_one (μ : Φ → ℤ) (z : ℝ) : coneCharacter μ z 1 = 1 := by
  simp [coneCharacter_def, -coe_complexUnitsCharacter_apply]

/-- `coneCharacter μ z` is multiplicative. -/
theorem coneCharacter_mul (μ : Φ → ℤ) (z : ℝ) (a b : Φ → ℂˣ) :
    coneCharacter μ z (a * b) = coneCharacter μ z a * coneCharacter μ z b := by
  simp [coneCharacter_def, Finset.prod_mul_distrib, -coe_complexUnitsCharacter_apply]

private theorem prod_norm_sq_rpow (z : ℝ) (a : Φ → ℂˣ) :
    (∏ w : Φ, ‖(a w : ℂ)‖ ^ 2) ^ z = ∏ w : Φ, ‖(a w : ℂ)‖ ^ (2 * z) := by
  rw [← Real.finsetProd_rpow _ _ fun _ _ ↦ sq_nonneg _]
  exact Finset.prod_congr rfl fun w _ ↦ by
    rw [← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat]

/-- `coneCharacter μ z a` is the product of the angular factors `(a w / ‖a w‖) ^ (2 * μ w)` and of
the real power `(∏ w, ‖a w‖ ^ 2) ^ z`. -/
theorem coneCharacter_eq_prod_mul_rpow (μ : Φ → ℤ) (z : ℝ) (a : Φ → ℂˣ) :
    coneCharacter μ z a = (∏ w : Φ, ((a w : ℂ) / (‖(a w : ℂ)‖ : ℂ)) ^ (2 * μ w)) *
      (((∏ w : Φ, ‖(a w : ℂ)‖ ^ 2) ^ z : ℝ) : ℂ) := by
  rw [prod_norm_sq_rpow, ofReal_prod, ← Finset.prod_mul_distrib, coneCharacter_def]
  exact Finset.prod_congr rfl fun w _ ↦ by
    rw [coe_complexUnitsCharacter_apply, ofReal_cpow (norm_nonneg _), mul_comm]

/-- The modulus of `coneCharacter μ z a` is `(∏ w, ‖a w‖ ^ 2) ^ z`. -/
@[simp]
theorem norm_coneCharacter (μ : Φ → ℤ) (z : ℝ) (a : Φ → ℂˣ) :
    ‖coneCharacter μ z a‖ = (∏ w : Φ, ‖(a w : ℂ)‖ ^ 2) ^ z := by
  simp only [coneCharacter_def, norm_prod, norm_coe_complexUnitsCharacter_apply, ofReal_re,
    prod_norm_sq_rpow]

/-- The extended norm of `coneCharacter μ z a` is `‖(∏ w, ‖a w‖ ^ 2) ^ z‖ₑ`. -/
@[simp]
theorem eNorm_coneCharacter (μ : Φ → ℤ) (z : ℝ) (a : Φ → ℂˣ) :
    ‖coneCharacter μ z a‖ₑ = ‖(∏ w : Φ, ‖(a w : ℂ)‖ ^ 2) ^ z‖ₑ := by
  rw [← norm_coneCharacter μ z a, eNorm_norm]

/-- `coneCharacter μ z` is continuous on `Φ → ℂˣ` for every real `z`. -/
@[fun_prop]
theorem continuous_coneCharacter (μ : Φ → ℤ) (z : ℝ) : Continuous (coneCharacter μ z) :=
  continuous_finsetProd _ fun w _ ↦
    Units.continuous_val.comp ((map_continuous _).comp (continuous_apply w))

end ConeCharacter

open scoped Matrix.Norms.Operator in
/-- For continuous maps `χ : K → ℂ` and `u : K → U(ε)` on a compact space `K` and a Fock vector `v`
with finite moments, the `N`-th moments of the vectors `χ k • ω(u k) v` have a finite bound that
does not depend on `k`. -/
theorem exists_moment_smul_weilRep_le {ι K : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    [TopologicalSpace K] [CompactSpace K] {χ : K → ℂ} {u : K → unitaryGroup ε}
    (hχ : Continuous χ) (hu : Continuous u) {v : FockSpace ε} (hv : HasFiniteMoments v) (N : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, moment N (χ k • weilRep ε (u k) v) ≤ C := by
  -- The operator bound for the Weil representation is continuous in `k`, so bounded.
  let b (k : K) : ℝ := ‖χ k‖ * (‖multiplier ε (u k)‖ *
    (1 + ‖((u k : GL ι ℂ) : Matrix ι ι ℂ)‖) ^ N)
  have hb : Continuous b := by
    have h_mult : Continuous fun k ↦ ‖multiplier ε (u k)‖ :=
      ((multiplier ε).continuous.comp hu).norm
    have h_coe : Continuous fun k ↦ ‖((u k : GL ι ℂ) : Matrix ι ι ℂ)‖ :=
      (Units.continuous_val.comp (continuous_subtypeVal.comp hu)).norm
    exact hχ.norm.mul (h_mult.mul ((h_coe.const_add 1).pow N))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  let m : ℝ≥0∞ := moment N (ReproducingModel.vacuum : FockSpace ε) * moment N v
  refine ⟨ENNReal.ofReal B * m, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (hasFiniteMoments_vacuum.moment_ne_top N) (hv.moment_ne_top N)),
    fun k ↦ ?_⟩
  have h_one_add : 1 + ‖((u k : GL ι ℂ) : Matrix ι ι ℂ)‖ₑ =
      ‖1 + ‖((u k : GL ι ℂ) : Matrix ι ι ℂ)‖‖ₑ := by
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_add zero_le_one (norm_nonneg _),
      ENNReal.ofReal_one, ofReal_norm]
  calc moment N (χ k • weilRep ε (u k) v)
      ≤ ‖χ k‖ₑ * (‖multiplier ε (u k)‖ₑ * ((1 + ‖((u k : GL ι ℂ) : Matrix ι ι ℂ)‖ₑ) ^ N *
          moment N (ReproducingModel.vacuum : FockSpace ε) * moment N v)) := by
        rw [moment_smul]
        gcongr
        exact moment_weilRep_le N (u k) v
    _ = ‖b k‖ₑ * m := by
        simp only [b, m, eNorm_mul, eNorm_norm, eNorm_pow, h_one_add]
        ring
    _ ≤ ENNReal.ofReal B * m := by
        rw [← ofReal_norm]
        gcongr
        exact hB k (Set.mem_univ k)

namespace MixedModel

variable {ι ι' q Φ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype q] [DecidableEq q] [Fintype Φ] {ε' : ι' → ℤˣ} {ε : ι → ℤˣ}
  (h : MixedModel q ε' ε) (emb : (Φ → ℂ) → (q → ℂ))

/-- The **cone integrand** of a Fock vector `v` along a mixed model `h` and slice embedding `emb`,
with compact-factor action `k ↦ χ k • ω(u k)`, weight `μ : Φ → ℤ` and exponent `z : ℝ`. -/
def coneIntegrand (χ : K → ℂ) (u : K → unitaryGroup ε') (μ : Φ → ℤ) (z : ℝ)
    (v : FockSpace ε') (p : K × (Φ → ℂˣ)) : FockSpace ε :=
  coneCharacter μ z p.2 • h.slice (emb fun w ↦ (p.2 w : ℂ)) (χ p.1 • weilRep ε' (u p.1) v)

/-- Unfold `coneIntegrand` into its character, mixed-model slice, and compact-factor action. -/
theorem coneIntegrand_def (χ : K → ℂ) (u : K → unitaryGroup ε') (μ : Φ → ℤ) (z : ℝ)
    (v : FockSpace ε') (p : K × (Φ → ℂˣ)) :
    h.coneIntegrand emb χ u μ z v p =
      coneCharacter μ z p.2 • h.slice (emb fun w ↦ (p.2 w : ℂ)) (χ p.1 • weilRep ε' (u p.1) v) :=
  (rfl)

/-- The cone integrand of the zero vector vanishes. -/
@[simp]
theorem coneIntegrand_zero (χ : K → ℂ) (u : K → unitaryGroup ε') (μ : Φ → ℤ) (z : ℝ)
    (p : K × (Φ → ℂˣ)) : h.coneIntegrand emb χ u μ z 0 p = 0 := by
  simp [coneIntegrand_def]

/-- The cone integrand is additive in the Fock vector. -/
theorem coneIntegrand_add (χ : K → ℂ) (u : K → unitaryGroup ε') (μ : Φ → ℤ) (z : ℝ)
    (v w : FockSpace ε') (p : K × (Φ → ℂˣ)) :
    h.coneIntegrand emb χ u μ z (v + w) p =
      h.coneIntegrand emb χ u μ z v p + h.coneIntegrand emb χ u μ z w p := by
  simp [coneIntegrand_def]

/-- The cone integrand commutes with scalars in the Fock vector. -/
@[simp]
theorem coneIntegrand_smul (χ : K → ℂ) (u : K → unitaryGroup ε') (μ : Φ → ℤ) (z : ℝ)
    (c : ℂ) (v : FockSpace ε') (p : K × (Φ → ℂˣ)) :
    h.coneIntegrand emb χ u μ z (c • v) p = c • h.coneIntegrand emb χ u μ z v p := by
  simp only [coneIntegrand_def, map_smul, smul_smul]
  congr 1
  ring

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

/-- The cone integral of the zero vector vanishes. -/
@[simp]
theorem coneIntegral_zero [MeasurableSpace K] (ν : Measure K) (χ : K → ℂ)
    (u : K → unitaryGroup ε') (μ : Φ → ℤ) (z : ℝ) : h.coneIntegral emb ν χ u μ z 0 = 0 := by
  simp [coneIntegral_def]

/-- The cone integral is additive on Fock vectors whose cone integrands are integrable. -/
theorem coneIntegral_add [MeasurableSpace K] (ν : Measure K) (χ : K → ℂ)
    (u : K → unitaryGroup ε') (μ : Φ → ℤ) (z : ℝ) {v w : FockSpace ε'}
    (hv : Integrable (h.coneIntegrand emb χ u μ z v)
      (ν.prod (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar)))
    (hw : Integrable (h.coneIntegrand emb χ u μ z w)
      (ν.prod (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar))) :
    h.coneIntegral emb ν χ u μ z (v + w) =
      h.coneIntegral emb ν χ u μ z v + h.coneIntegral emb ν χ u μ z w := by
  simp only [coneIntegral_def, coneIntegrand_add, integral_add hv hw]

/-- The cone integral commutes with scalars in the Fock vector. -/
@[simp]
theorem coneIntegral_smul [MeasurableSpace K] (ν : Measure K) (χ : K → ℂ)
    (u : K → unitaryGroup ε') (μ : Φ → ℤ) (z : ℝ) (c : ℂ) (v : FockSpace ε') :
    h.coneIntegral emb ν χ u μ z (c • v) = c • h.coneIntegral emb ν χ u μ z v := by
  simp only [coneIntegral_def, coneIntegrand_smul, integral_smul]

/-- The `N`-th moment of the cone integrand at `(k, a)` factors into the scalar norms and the
`N`-th moment of the slice of `ω(u k) v`. -/
theorem moment_coneIntegrand (χ : K → ℂ) (u : K → unitaryGroup ε') (μ : Φ → ℤ) (z : ℝ)
    (v : FockSpace ε') (N : ℕ) (k : K) (a : Φ → ℂˣ) :
    moment N (h.coneIntegrand emb χ u μ z v (k, a)) =
      ‖χ k‖ₑ * ‖(∏ w : Φ, ‖(a w : ℂ)‖ ^ 2) ^ z‖ₑ *
        moment N (h.slice (emb fun w ↦ (a w : ℂ)) (weilRep ε' (u k) v)) := by
  rw [coneIntegrand_def, map_smul, smul_smul, moment_smul, eNorm_mul, eNorm_coneCharacter]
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
  exact ((continuous_coneCharacter μ z).comp continuous_snd).smul <|
    h.continuous_slice.comp ((hemb.comp h_val).prodMk h_vec)

/-- For `z > 0`, a compact space `K` with a finite measure `ν`, continuous `χ : K → ℂ` and
`u : K → U(ε')`, a slice embedding `emb` with `‖a‖ₑ ≤ ‖emb a‖ₑ`, and a Fock vector `v` with finite
moments, there is a real-valued function `φ` integrable against `ν × ∏_w μ_ℂˣ` that dominates the
`N`-th moment of the cone integrand pointwise. -/
theorem exists_integrable_moment_coneIntegrand_le [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] (ν : Measure K) [IsFiniteMeasure ν]
    {χ : K → ℂ} {u : K → unitaryGroup ε'} (hemb : ∀ a : Φ → ℂ, ‖a‖ₑ ≤ ‖emb a‖ₑ)
    (hχ : Continuous χ) (hu : Continuous u) (μ : Φ → ℤ) {z : ℝ} (hz : 0 < z)
    {v : FockSpace ε'} (hv : HasFiniteMoments v) (N : ℕ) :
    ∃ φ : K × (Φ → ℂˣ) → ℝ,
      Integrable φ (ν.prod (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar)) ∧
      ∀ p : K × (Φ → ℂˣ), moment N (h.coneIntegrand emb χ u μ z v p) ≤ ‖φ p‖ₑ := by
  let M : ℕ := (⌈2 * z⌉₊ + 2) * Fintype.card Φ
  obtain ⟨C, hC, h_decay⟩ := h.exists_moment_slice_le N M
  obtain ⟨B, hB, h_act⟩ := exists_moment_smul_weilRep_le hχ hu hv (N + M)
  let L (a : Φ → ℂˣ) : ℝ :=
    (1 + z⁻¹ ^ 2) ^ Fintype.card Φ * ∏ w : Φ, (1 + Real.log ‖(a w : ℂ)‖ ^ 2)⁻¹
  have hL : Integrable L (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) :=
    integrable_prod_inv_one_add_log_sq_units.const_mul _
  refine ⟨fun p ↦ (C * B).toReal * L p.2, (integrable_const (C * B).toReal).mul_prod hL,
    fun ⟨k, a⟩ ↦ ?_⟩
  let a' : Φ → ℂ := fun w ↦ (a w : ℂ)
  let v' : FockSpace ε' := χ k • weilRep ε' (u k) v
  -- The slice decay absorbs the polynomial growth of the character, leaving the weight `L`.
  calc moment N (h.coneIntegrand emb χ u μ z v (k, a))
      = ‖(∏ w : Φ, ‖a' w‖ ^ 2) ^ z‖ₑ * moment N (h.slice (emb a') v') := by
        rw [coneIntegrand_def, moment_smul, eNorm_coneCharacter]
    _ ≤ (1 + ‖a'‖ₑ) ^ M * ‖L a‖ₑ * moment N (h.slice (emb a') v') := by
        gcongr
        exact eNorm_prod_norm_sq_rpow_le hz a'
    _ ≤ (1 + ‖emb a'‖ₑ) ^ M * ‖L a‖ₑ * moment N (h.slice (emb a') v') := by grw [hemb a']
    _ = (1 + ‖emb a'‖ₑ) ^ M * moment N (h.slice (emb a') v') * ‖L a‖ₑ := by ring
    _ ≤ C * B * ‖L a‖ₑ := by grw [h_decay, h_act k]
    _ = ‖(C * B).toReal * L a‖ₑ := by
        rw [eNorm_mul (C * B).toReal (L a), Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.mul_ne_top hC hB)]

/-- The cone integrand is strongly measurable for every real exponent `z`, whenever `emb` is
measurable and `χ` and `u` are strongly measurable. -/
theorem stronglyMeasurable_coneIntegrand [MeasurableSpace K] {χ : K → ℂ}
    {u : K → unitaryGroup ε'} (hemb : Measurable emb) (hχ : StronglyMeasurable χ)
    (hu : StronglyMeasurable u) (μ : Φ → ℤ) (z : ℝ) (v : FockSpace ε') :
    StronglyMeasurable (h.coneIntegrand emb χ u μ z v) := by
  have h_val : Measurable fun p : K × (Φ → ℂˣ) ↦ fun w : Φ ↦ (p.2 w : ℂ) :=
    Measurable.of_eval fun w ↦
      Units.continuous_val.measurable.comp ((measurable_pi_apply w).comp measurable_snd)
  have h_vec : StronglyMeasurable fun p : K × (Φ → ℂˣ) ↦ χ p.1 • weilRep ε' (u p.1) v :=
    (hχ.comp_measurable measurable_fst).smul <| continuous_weilRep.comp_stronglyMeasurable <|
      (hu.comp_measurable measurable_fst).prodMk stronglyMeasurable_const
  exact ((continuous_coneCharacter μ z).comp_stronglyMeasurable
    measurable_snd.stronglyMeasurable).smul <| h.continuous_slice.comp_stronglyMeasurable <|
      (hemb.comp h_val).stronglyMeasurable.prodMk h_vec

/-- The cone integrand is Bochner integrable against `ν × ∏_w μ_ℂˣ` for `z > 0`, a Fock vector `v`
with finite moments, a finite measure `ν` on a compact space `K` whose open sets are measurable,
continuous `χ : K → ℂ` and `u : K → U(ε')`, and a continuous slice embedding `emb` with
`‖a‖ₑ ≤ ‖emb a‖ₑ`. -/
theorem integrable_coneIntegrand [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (ν : Measure K) [IsFiniteMeasure ν]
    {χ : K → ℂ} {u : K → unitaryGroup ε'} (hemb_cont : Continuous emb)
    (hemb_norm : ∀ a : Φ → ℂ, ‖a‖ₑ ≤ ‖emb a‖ₑ) (hχ : Continuous χ) (hu : Continuous u)
    (μ : Φ → ℤ) {z : ℝ} (hz : 0 < z) {v : FockSpace ε'} (hv : HasFiniteMoments v) :
    Integrable (h.coneIntegrand emb χ u μ z v)
      (ν.prod (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar)) := by
  obtain ⟨φ, hφ, h_le⟩ :=
    h.exists_integrable_moment_coneIntegrand_le emb ν hemb_norm hχ hu μ hz hv 0
  refine ⟨(h.stronglyMeasurable_coneIntegrand emb hemb_cont.measurable hχ.stronglyMeasurable
    hu.stronglyMeasurable μ z v).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
  exact (lintegral_mono fun p ↦ by simpa only [moment_zero] using h_le p).trans_lt
    hφ.hasFiniteIntegral

/-- The cone integral has finite moments for `z > 0`, a Fock vector `v` with finite moments, a
finite measure `ν` on a compact space `K` whose open sets are measurable, continuous `χ : K → ℂ`
and `u : K → U(ε')`, and a continuous slice embedding `emb` with `‖a‖ₑ ≤ ‖emb a‖ₑ`. -/
theorem hasFiniteMoments_coneIntegral [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (ν : Measure K)
    [IsFiniteMeasure ν] {χ : K → ℂ} {u : K → unitaryGroup ε'} (hemb_cont : Continuous emb)
    (hemb_norm : ∀ a : Φ → ℂ, ‖a‖ₑ ≤ ‖emb a‖ₑ) (hχ : Continuous χ) (hu : Continuous u)
    (μ : Φ → ℤ) {z : ℝ} (hz : 0 < z) {v : FockSpace ε'} (hv : HasFiniteMoments v) :
    HasFiniteMoments (h.coneIntegral emb ν χ u μ z v) := by
  refine (hasFiniteMoments_integral
    (h.stronglyMeasurable_coneIntegrand emb hemb_cont.measurable hχ.stronglyMeasurable
      hu.stronglyMeasurable μ z v).aestronglyMeasurable fun N ↦ ?_).2
  obtain ⟨φ, hφ, h_le⟩ :=
    h.exists_integrable_moment_coneIntegrand_le emb ν hemb_norm hχ hu μ hz hv N
  exact ((lintegral_mono h_le).trans_lt hφ.hasFiniteIntegral).ne

end MixedModel

end TauCeti.Fock

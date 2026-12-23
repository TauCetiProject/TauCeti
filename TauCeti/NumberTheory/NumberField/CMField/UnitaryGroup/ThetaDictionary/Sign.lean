/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaDictionary
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# The signs of the semicharacter on the standard lattice

Let `E` be a CM field with Weil data `(j, α, υ)` and let `n` be a finite set. For a rational
vector `γ ∈ Eⁿ` let `|γ|² = Σ_{w,i} |Φ_w(γ_i)|²` be its squared length in the standard space
(`TauCeti.FramedHermitianSpace.vectorLength`). This file computes the semicharacter at the finite
image `α⁻¹ γ` of `γ`: it is `exp (-π i |γ|²)`. On the lattice `𝔞₀ⁿ = Eⁿ ∩ α Ôⁿ` the semicharacter
is `±1`, so `|γ|²` is an integer `k` and the sign is `(-1)^k`.

## Main results

* `TauCeti.WeilData.semichar_finImage_eq_fourierChar`: `semi(α⁻¹ γ) = e(-|γ|²/2)` for every
  `γ ∈ Eⁿ`, where `e(x) = exp (2πi x)`.
* `TauCeti.WeilData.exists_vectorLength_sq_eq_and_semichar_finImage_eq_neg_one_zpow`: for
  `γ ∈ 𝔞₀ⁿ` there is an integer `k` with `|γ|² = k` and `semi(α⁻¹ γ) = (-1)^k`.

## Attribution

Adapted from `New.semichar_finiteImage_eq_exp` and `New.exists_semichar_finiteImage_eq_neg_one_zpow`
in `grh/src/Lib/Weil/Construction/ThetaDictionary.lean` of https://github.com/lsernau/grh-lean at
revision `72fead1` (Apache 2.0). Here the squared length is the length in Tau Ceti's standard
framed Hermitian space, and the computation goes through the trace of `γ* γ`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix Complex
open scoped NumberField NumberField.AdeleRing Real
open TauCeti.GlobalNumberFields

namespace TauCeti

namespace WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The semicharacter at a rational vector**: `semi(α⁻¹ γ) = e(-|γ|²/2) = exp (-π i |γ|²)`,
where `|γ|` is the length of `γ` in the standard space. -/
theorem semichar_finImage_eq_fourierChar (γ : n → E) :
    W.semichar (W.finImage γ) =
      Real.fourierChar (-(2⁻¹ * (FramedHermitianSpace.standard E n).vectorLength γ ^ 2)) := by
  have hL := (FramedHermitianSpace.standard E n).trace_gram_self_eq_two_mul_vectorLength_sq γ
  rw [FramedHermitianSpace.gram_standard, one_mulVec] at hL
  have hα (i : n) : W.α • W.finImage γ i = algebraMap E 𝔸ᶠ[E] (γ i) :=
    congrFun (W.smul_finImage γ) i
  -- `ψ_f(-¼ γ* γ)` is the trace character of the rational number `-¼ γ* γ`.
  have hq : (-4⁻¹ : E) * ∑ i, star (γ i) * γ i = (-4⁻¹ : ℚ) • (star γ ⬝ᵥ γ) := by
    simp [Algebra.smul_def, dotProduct]
  rw [semichar_eq_finiteAdeleAddChar]
  simp only [hα, ← algebraMap_star_comm, ← map_mul, ← map_sum, finiteAdeleAddChar_algebraMap,
    numberFieldTraceChar_apply, hq, LinearMap.map_smul_of_tower, smul_eq_mul, Rat.cast_mul, hL]
  congr 1
  push_cast
  ring

/-- **The signs of the semicharacter on `𝔞₀ⁿ`**: for `γ ∈ 𝔞₀ⁿ` the squared length `|γ|²` of `γ`
in the standard space is an integer `k`, and `semi(α⁻¹ γ) = (-1)^k`. -/
theorem exists_vectorLength_sq_eq_and_semichar_finImage_eq_neg_one_zpow {γ : n → E}
    (hγ : γ ∈ W.idealLattice n) :
    ∃ k : ℤ, (FramedHermitianSpace.standard E n).vectorLength γ ^ 2 = k ∧
      (W.semichar (W.finImage γ) : ℂ) = (-1) ^ k := by
  have hsq := W.semichar_sq_of_forall_mem (mem_piIntegralAdeles.1 (W.mem_idealLattice.1 hγ))
  rw [semichar_finImage_eq_fourierChar, ← AddChar.map_nsmul_eq_pow] at hsq
  obtain ⟨m, hm⟩ := Real.fourierChar_eq_one_iff.1 hsq
  have hk : (FramedHermitianSpace.standard E n).vectorLength γ ^ 2 = ((-m : ℤ) : ℝ) := by
    rw [nsmul_eq_mul] at hm
    push_cast
    linarith
  refine ⟨-m, hk, ?_⟩
  have h_neg_one : (-1 : ℂ) = exp (-(π * I)) := by rw [exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  rw [semichar_finImage_eq_fourierChar, hk, Real.fourierChar_apply, h_neg_one,
    ← exp_intCast_mul]
  congr 1
  push_cast
  ring

end WeilData

end TauCeti

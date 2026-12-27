/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Combination
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.StandardData

/-!
# Data from functions modulo an ideal are multiples of standard data

Let `W` be Weil data for a CM type of a CM field `E`, `S` a set of finite places disjoint from its
conjugate, `N ≠ ⊥` an ideal of `𝒪_E`, `Ψ` a complex function on `R_N^n`, where `R_N = Ô / N Ô`,
and `vac°_c = c ^ #n • vac` the integral vacuum of scale `c`. Let `q, k` be natural numbers with
`q * k ∈ N`, and let `v` be a valuation of `ℂ` with `v q = 1` for which the values of
`Ψ` are integral. Then `k ^ ([E : ℚ] * #n)` times the datum `Ψ · vac°_c` named by the lift of `Ψ`
is a standard datum of level `k`, for every set `T` of finite places that contains the places
dividing `q`.

When `v` is the pull-back of the `ℓ`-adic valuation along an embedding `ℂ → ℂ_ℓ` for a prime
`ℓ ∤ q`, and `T` is the set of places not above `ℓ`, this says that `k ^ (2f #n) · F_Ψ` is a
standard datum for `k` at `ℓ`, where `f` is the number of infinite places of `E`.

## Main results

* `TauCeti.WeilData.smul_schrodingerOp_integralBoxResidueLift_integralVacuum_mem_standardData`:
  the datum `k ^ ([E : ℚ] * #n) • (Ψ · vac°_c)` lies in the standard data `𝒟(V, k)` of the
  scaled vacuum `c ^ #n • vac`, integral outside `T`, over the valuation ring of `v`.

## Provenance

Adapted from `New.Modulus.card_residueRing_le`,
`New.Parameters.smul_schrodingerOp_mem_standardData` and
`New.Parameters.smul_vacuumDatum_mem_standardData` in
`src/New/UpperBound/Kernels/ThetaLiftGauge.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), generalized from the `ℓ`-adic place to any
valuation of `ℂ` with `v q = 1`, from the places above `ℓ` to any set of places containing those
dividing `q`, from the places of a modulus to any set of places disjoint from its conjugate, and
from the vacuum scale to any scale `c`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {S : Set (HeightOneSpectrum (𝓞 E))}
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation ℂ Γ₀)

local notation "O" => integralAdeles (𝓞 E) E

/-- **Functions modulo an ideal name multiples of standard data.** Let `q` and `k` be natural
numbers with `q * k ∈ N`, let `v` be a valuation of `ℂ` with `v q = 1`, and let the values of `Ψ`
have valuation at most one. Then `k ^ ([E : ℚ] * #n)` times the datum named by the lift of `Ψ`,
applied to the integral vacuum `c ^ #n • vac`, is a standard datum of level `k` for the scaled
vacuum `c ^ #n • vac` and any set `T` of finite places containing the places dividing `q`: an
integral combination, for `v`, of translates of `c ^ #n • vac` by vectors `y` with `k y` integral
outside `T`. -/
theorem smul_schrodingerOp_integralBoxResidueLift_integralVacuum_mem_standardData
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) {q k : ℕ} (hvq : v q = 1)
    (hqk : ((q * k : ℕ) : 𝓞 E) ∈ N) {Ψ : (n → O ⧸ completedIdeal E N) → ℂ}
    (hΨ : ∀ a, v (Ψ a) ≤ 1) {T : Set (HeightOneSpectrum (𝓞 E))}
    (hT : {w | (q : 𝓞 E) ∈ w.asIdeal} ⊆ T) (c : ℂ) :
    ((k ^ (Module.finrank ℚ E * Fintype.card n) : ℕ) : ℂ) •
        W.schrodingerOp s hc (W.integralBoxResidueLiftRange hc hN Ψ) (W.integralVacuum c s) ∈
      W.standardData v s k T (c ^ Fintype.card n) := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hvq
  -- The coefficients lie in the valuation ring of `v`, which contains the roots of unity and `q⁻¹`.
  have hR (ζ : ℂ) (hζ : IsOfFinOrder ζ) : ζ ∈ v.valuationSubring.toSubring := by
    obtain ⟨m, hm, hpow⟩ := hζ.exists_pow_eq_one
    rw [ValuationSubring.mem_toSubring, Valuation.mem_valuationSubring_iff]
    exact (v.map_eq_one_of_pow_eq_one hm.ne' hpow).le
  have hqR : (q : ℂ)⁻¹ ∈ v.valuationSubring.toSubring := by
    rw [ValuationSubring.mem_toSubring, Valuation.mem_valuationSubring_iff, map_inv₀, hvq, inv_one]
  have hk : (k : 𝓞 E) * q ∈ N := by
    rw [mul_comm]
    exact_mod_cast hqk
  have hd : (k : O) * q ∈ completedIdeal E N := by
    have h := algebraMap_mem_completedIdeal (K := E) hqk
    rw [map_natCast] at h
    rw [mul_comm]
    exact_mod_cast h
  have h := W.isBoundedCombination_schrodingerOp_integralBoxResidueLift_of_mul_mem (s := s)
    (isEmptyElim : Empty → ℂ ≃+* ℂ) hR hc hN hq hqR hk hd (B := 0)
    (fun a ↦ (v.mem_valuationSubring_iff _).2 (hΨ a)) isEmptyElim
    (W.integralVacuum c s)
  have hproj : W.projOn s S (W.integralVacuum c s) = W.integralVacuum c s := by
    rw [W.integralVacuum_def, map_smul, W.projOn_dataVacuum]
  rw [hproj] at h
  -- The norm of the ideal `(k)` is `k ^ [E : ℚ]`.
  have hnorm : Ideal.absNorm (Ideal.span {(k : 𝓞 E)}) ^ Fintype.card n =
      k ^ (Module.finrank ℚ E * Fintype.card n) := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, pow_mul]
  rw [← hnorm, Nat.cast_pow]
  refine h.smul_mem (M := W.standardData v s k T (c ^ Fintype.card n)) fun y hy ↦ ?_
  rw [W.integralVacuum_def]
  refine W.finHeisenbergOp_smul_dataVacuum_mem_standardData (mem_integralAfter.2 fun i ↦ ?_)
  rw [map_natCast]
  convert sIntegralAdeles_mono (𝓞 E) E hT (hy i) using 2
  simp

end TauCeti.WeilData

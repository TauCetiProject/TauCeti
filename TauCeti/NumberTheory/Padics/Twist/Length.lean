/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Twist.Exceptions
public import TauCeti.NumberTheory.Padics.TwistCentres
import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import TauCeti.RingTheory.Length.PrimePower
import TauCeti.RingTheory.Length.SMulTop

/-!
# Uniform cokernel length bounds for cyclotomic twists

For an integral endomorphism that is unipotent modulo `p`, the p-adic centres for a
single layer control the lengths of the twisted cokernels at every layer. The same
finite exceptional set therefore works across the tower for each twist cutoff.

This combines the single-layer centre bound with the cokernel growth argument of
Levent Alpöge's [`UpperTheory.V.PropA.exists_centres`][centres].

[centres]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/ExistsCentresLevel.lean
-/

public section

open IsDiscreteValuationRing IsLocalRing LinearMap

namespace Module.End

variable {p : ℕ} [Fact p.Prime] {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℤ_[p] M]

/-- The centres chosen at a layer `k ≥ logₚ(#ι) + 2` bound the cokernel length at every
layer `m`, including `m < k`. Here `#ι` is the number of generators in the given free
presentation and `g` is unipotent modulo `p`. -/
theorem exists_twist_centers_length_quotient_range_le_all_layers (g : End ℤ_[p] M)
    (π : (ι → ℤ_[p]) →ₗ[ℤ_[p]] M) (hπ : Function.Surjective π)
    (hg : ∃ n : ℕ, LinearMap.range ((g - 1) ^ n) ≤ maximalIdeal ℤ_[p] • ⊤)
    {u : ℤ_[p]} (hu : ‖u - 1‖ < TauCeti.amiceRadius p 0) {k : ℕ}
    (hk : Nat.log p (Fintype.card ι) + 2 ≤ k) :
    ∃ s : ι → ℤ_[p], ∀ m e : ℕ,
      Module.length ℤ_[p] (M ⧸ LinearMap.range (u ^ (e * p ^ m) • g ^ (p ^ m) - 1)) ≤
        ∑ i, ((max m k : ℕ) + addVal ℤ_[p] (u - 1) + addVal ℤ_[p] ((e : ℤ_[p]) - s i)) := by
  obtain ⟨s, hs⟩ := g.exists_twist_centers_length_quotient_range_le π hπ hu k
  have : Module.Finite ℤ_[p] M := Module.Finite.of_surjective π hπ
  refine ⟨s, fun m e ↦ ?_⟩
  have hu₁ : u - 1 ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
    exact hu.trans (TauCeti.amiceRadius_lt_one 0)
  have hstep := g.length_quotient_range_smul_pow_prime_pow_sub_one_le (m := m)
    ((maximalIdeal ℤ_[p]).pow_sub_one_mem hu₁ e) (Fact.out : p.Prime)
    PadicInt.maximalIdeal_eq_span_p hg
    (π.length_quotient_smul_top_le_card hπ (maximalIdeal ℤ_[p])) hk
  rw [← pow_mul, ← pow_mul] at hstep
  refine hstep.trans ((add_le_add_left (hs e) _).trans_eq ?_)
  have hm : max m k = k + (m - k) := by omega
  simp only [hm, Nat.cast_add, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

/-- For a fixed twist cutoff `Z`, at most `#ι` positive exponents up to `Z` are exceptional.
Away from them, the length bound is logarithmic in `Z` with the same exceptional set at every
layer. The valuation `c` of `u - 1` is finite in this estimate. -/
theorem exists_twistExceptions_length_quotient_range_le (g : End ℤ_[p] M)
    (π : (ι → ℤ_[p]) →ₗ[ℤ_[p]] M) (hπ : Function.Surjective π)
    (hg : ∃ n : ℕ, LinearMap.range ((g - 1) ^ n) ≤ maximalIdeal ℤ_[p] • ⊤)
    {u : ℤ_[p]} (hu : ‖u - 1‖ < TauCeti.amiceRadius p 0) {c : ℕ}
    (hc : addVal ℤ_[p] (u - 1) = c) {k : ℕ} (hk : Nat.log p (Fintype.card ι) + 2 ≤ k) :
    ∃ s : ι → ℤ_[p], ∀ Z : ℕ,
      (TauCeti.twistExceptions s Z).card ≤ Fintype.card ι ∧
      ∀ m e : ℕ, 1 ≤ e → e ≤ Z → e ∉ TauCeti.twistExceptions s Z →
        Module.length ℤ_[p] (M ⧸ LinearMap.range (u ^ (e * p ^ m) • g ^ (p ^ m) - 1)) ≤
          ((Fintype.card ι * (max m k + c + Nat.log p Z) : ℕ) : ℕ∞) := by
  obtain ⟨s, hs⟩ := g.exists_twist_centers_length_quotient_range_le_all_layers π hπ hg hu hk
  refine ⟨s, fun Z ↦ ⟨TauCeti.card_twistExceptions_le s Z, fun m e he heZ hE ↦ ?_⟩⟩
  have h := hs m e
  rw [hc, ← Nat.cast_add] at h
  exact h.trans (TauCeti.sum_addVal_le_of_notMem_twistExceptions he heZ hE (max m k + c))

end Module.End

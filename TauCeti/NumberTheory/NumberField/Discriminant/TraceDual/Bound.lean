/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Discriminant.TraceDual.Pairing
import TauCeti.NumberTheory.NumberField.Ideal.TraceBound
import TauCeti.RingTheory.Ideal.Norm.Annihilator

/-!
# Trace lengths in the dual of a Hermitian lattice

The annihilator of `L∨ / (L ∩ L∨)`, where `L∨` is the integral dual, clears the extra
denominators in the self-pairings of trace-dual vectors. Its norm is bounded by the index
`[L∨ : L ∩ L∨]`. This yields the lower bound on squared trace lengths needed in the
transference argument for short vectors. The estimate is the trace-length step of
`Lib/Adelic/Reduction/FirstMinimumShortBases.lean` in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open scoped ComplexOrder NumberField nonZeroDivisors
open Module

namespace LinearMap

/-- For a trace-dual vector `x` with nonzero, totally nonnegative self-pairing, the trace of
`B x x` is at least `[K : ℚ] · (|disc K|² q)^(-1/[K : ℚ])`, where `q` is the index of
`L ∩ L∨` in the integral dual `L∨`. If `L` is integral then `q = [L∨ : L]`; if `L` contains
its integral dual then `q = 1`. For infinite index the bound reads `0 ≤ Tr(B x x)`. -/
theorem finrank_mul_discr_sq_mul_relIndex_rpow_neg_inv_le_trace_apply_self
    {K V : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {σ : K ≃ₐ[ℚ] K}
    (B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K)
    (hσ : ∀ a : 𝓞 K, σ (algebraMap (𝓞 K) K a) ∈ (1 : Submodule (𝓞 K) K))
    (L : Submodule (𝓞 K) V) {x : V} (hx₀ : B x x ≠ 0)
    (hpos : ∀ φ : K →+* ℂ, 0 ≤ φ (B x x))
    (hx : ∀ z ∈ L, Algebra.trace ℚ K (B x z) ∈ (algebraMap ℤ ℚ).range) :
    (finrank ℚ K : ℝ) * ((NumberField.discr K).natAbs ^ 2 *
        (L.toAddSubgroup.relIndex (B.dualSubmodule hσ L).toAddSubgroup) : ℝ) ^
      (-(finrank ℚ K : ℝ)⁻¹) ≤ (Algebra.trace ℚ K (B x x) : ℝ) := by
  let D := B.dualSubmodule hσ L
  let S := L.comap D.subtype
  let q := L.toAddSubgroup.relIndex D.toAddSubgroup
  -- The submodule and subgroup quotients both use the intersection with `D`.
  have hcard : S.cardQuot = q := (rfl)
  by_cases hq : q = 0
  · have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    have ht := TauCeti.NumberField.finrank_mul_abs_norm_rpow_le_trace hpos
    have hq' : L.toAddSubgroup.relIndex (B.dualSubmodule hσ L).toAddSubgroup = 0 := hq
    rw [hq', Nat.cast_zero, mul_zero, Real.zero_rpow (neg_ne_zero.mpr (inv_ne_zero hd.ne')),
      mul_zero]
    exact le_trans (by positivity) ht
  let J := Module.annihilator (𝓞 K) (D ⧸ S)
  have hdvd : J.absNorm ∣ q := by
    rw [← hcard, Submodule.cardQuot_apply]
    exact Module.absNorm_annihilator_dvd_natCard (𝓞 K) (D ⧸ S)
  have hJ₀ : J ≠ ⊥ := by
    intro h
    exact hq (zero_dvd_iff.mp (by simpa [h] using hdvd))
  have hJ : J • D ≤ L := by
    refine Submodule.smul_le.mpr fun a ha z hz ↦ ?_
    have han := Module.mem_annihilator.mp ha (S.mkQ ⟨z, hz⟩)
    rw [← map_smul] at han
    exact (Submodule.Quotient.mk_eq_zero S).mp han
  have hpair := B.apply_mem_inv_differentIdeal_sq_mul_of_forall_trace_mem hJ₀ hJ hx hx
  have htrace := J.finrank_mul_discr_sq_mul_absNorm_rpow_neg_inv_le_trace
    (by simpa only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow] using hpair)
    hx₀ hpos
  have hnorm : (J.absNorm : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hdvd
  have hposNorm : (0 : ℝ) < J.absNorm := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ₀)
  have hdiscr : (0 : ℝ) < (NumberField.discr K).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hbase := mul_le_mul_of_nonneg_left hnorm (sq_nonneg ((NumberField.discr K).natAbs : ℝ))
  have hexp : -(finrank ℚ K : ℝ)⁻¹ ≤ 0 := neg_nonpos.mpr (by positivity)
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbase hexp
  exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans htrace

end LinearMap

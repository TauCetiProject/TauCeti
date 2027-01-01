/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Valuations of conjugates of prime-power generators

A conjugate of a generator of a power of a prime ideal has nontrivial
valuation at that prime precisely when the conjugating automorphism
belongs to the decomposition group, provided the power is positive.
-/

public section

open scoped NumberField Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

open Classical in
/-- If `a` generates the `n`th power of the prime ideal `w.asIdeal`, the valuation of
its conjugate by `σ` at `w` is `WithZero.exp (-(n : ℤ))` when `σ` stabilizes that ideal
and is one otherwise. -/
theorem valuation_algEquiv_algebraMap_eq_ite_of_span_singleton_eq_pow
    {k L : Type*} [Field k] [Field L] [NumberField L] [Algebra k L]
    (w : HeightOneSpectrum (𝓞 L)) {a : 𝓞 L} {n : ℕ}
    (ha : Ideal.span {a} = w.asIdeal ^ n) (σ : L ≃ₐ[k] L) :
    w.valuation L (σ (algebraMap (𝓞 L) L a)) =
      if σ ∈ MulAction.stabilizer (L ≃ₐ[k] L) w.asIdeal
      then WithZero.exp (-(n : ℤ)) else 1 := by
  classical
  have he : σ⁻¹ • w = w ↔ σ ∈ MulAction.stabilizer (L ≃ₐ[k] L) w.asIdeal := by
    rw [MulAction.mem_stabilizer_iff, inv_smul_eq_iff]
    constructor
    · intro h
      rw [← asIdeal_smul, ← h]
    · intro h
      exact (HeightOneSpectrum.ext (by simpa only [asIdeal_smul] using h)).symm
  rw [valuation_apply_eq_of_asIdeal_eq_smul σ (w := σ⁻¹ • w)
    (w' := w) (by rw [asIdeal_smul, smul_inv_smul]), valuation_of_algebraMap]
  split_ifs with h
  · rw [he.mpr h]
    exact w.intValuation_eq_exp_neg_of_span_singleton_eq_pow ha
  · exact (σ⁻¹ • w).intValuation_eq_one_of_span_singleton_eq_pow (fun h' ↦ h (he.mp h')) ha

end IsDedekindDomain.HeightOneSpectrum

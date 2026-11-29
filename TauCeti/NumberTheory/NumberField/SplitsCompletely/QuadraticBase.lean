/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.RingTheory.Ideal.Pointwise

/-!
# Prime fibers over an imaginary quadratic base

For a rational prime that splits in an imaginary quadratic field, its two primes are
exchanged by complex conjugation. In a CM extension of that field, this identifies the
primes over either one as a transversal of the conjugate pairs over the rational prime.
-/

public section

open NumberField
open scoped Pointwise

namespace Ideal

/-- Contraction of primes in a tower of CM fields is equivariant for complex conjugation. -/
theorem under_complexConj_smul {K E : Type*} [Field K] [NumberField K] [IsCMField K]
    [Field E] [NumberField E] [IsCMField E] [Algebra K E] (Q : Ideal (𝓞 E)) :
    (IsCMField.complexConj E • Q).under (𝓞 K) = IsCMField.complexConj K • Q.under (𝓞 K) := by
  refine Ideal.under_smul_eq_smul_under (fun a ↦ ?_) Q
  apply FaithfulSMul.algebraMap_injective (𝓞 E) E
  simpa only [NumberField.algebraMap_smul_eq_apply,
    ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E,
    IsScalarTower.algebraMap_apply (𝓞 K) K E] using
    (IsCMField.complexConj_algebraMap K E (algebraMap (𝓞 K) K a)).symm

/-- In an imaginary quadratic field, the fiber of a completely split rational prime
consists of any chosen prime above it and its distinct conjugate. -/
theorem primesOver_eq_pair_complexConj_smul {K : Type*} [Field K] [NumberField K]
    [IsCMField K] [Algebra.IsQuadraticExtension ℚ K] {p : Ideal ℤ}
    (hsplit : (p.primesOver (𝓞 K)).ncard = 2) (Q : p.primesOver (𝓞 K)) :
    p.primesOver (𝓞 K) = {(Q : Ideal (𝓞 K)), IsCMField.complexConj K • (Q : Ideal (𝓞 K))} := by
  have := Q.property.1
  have := Q.property.2
  let c := (IsCMField.complexConj K).restrictScalars ℚ
  have hdim : Module.finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  have hstab := (NumberField.ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot ℚ K p Q.val).1
    (hsplit.trans hdim.symm)
  have hne : (Q : Ideal (𝓞 K)) ≠ IsCMField.complexConj K • Q.val := by
    intro h
    have hc : c ∈ MulAction.stabilizer Gal(K/ℚ) Q.val := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.restrictScalars_smul_ideal, ← h]
    rw [hstab, Subgroup.mem_bot] at hc
    exact IsCMField.complexConj_ne_one K (AlgEquiv.restrictScalars_injective ℚ hc)
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ (by rw [Set.ncard_pair hne, hsplit]) ?_
  · intro W hW
    rcases Set.mem_insert_iff.mp hW with h | h
    · exact h ▸ Q.property
    · rw [Set.mem_singleton_iff] at h
      rw [h, ← AlgEquiv.restrictScalars_smul_ideal (R := ℚ)]
      simpa only [TauCeti.coe_smul_primesOver_ringOfIntegers] using (c • Q).property
  · exact Set.finite_of_ncard_pos (by rw [hsplit]; decide)

/-- Among primes over a split rational prime, conjugation exchanges the primes lying over
one fixed prime of the imaginary quadratic base with all the remaining primes. -/
theorem complexConj_smul_under_eq_iff {K E : Type*} [Field K] [NumberField K] [IsCMField K]
    [Algebra.IsQuadraticExtension ℚ K] [Field E] [NumberField E] [IsCMField E] [Algebra K E]
    {p : Ideal ℤ} (hsplit : (p.primesOver (𝓞 K)).ncard = 2)
    (Q R : p.primesOver (𝓞 E)) :
    (IsCMField.complexConj E • R.val).under (𝓞 K) = Q.val.under (𝓞 K) ↔
      R.val.under (𝓞 K) ≠ Q.val.under (𝓞 K) := by
  have := Q.property.1
  have := Q.property.2
  have := R.property.1
  have := R.property.2
  let q : p.primesOver (𝓞 K) := ⟨Q.val.under (𝓞 K), IsPrime.under _ _, inferInstance⟩
  have hR : R.val.under (𝓞 K) ∈ p.primesOver (𝓞 K) := ⟨IsPrime.under _ _, inferInstance⟩
  have hpair := primesOver_eq_pair_complexConj_smul hsplit q
  have hn : q.val ≠ IsCMField.complexConj K • q.val :=
    Set.ncard_pair_eq_two_iff.mp (hpair ▸ hsplit)
  rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hR
  rw [under_complexConj_smul]
  rcases hR with heq | heq
  · rw [heq]
    exact iff_of_false (Ne.symm hn) (not_not_intro rfl)
  · rw [heq]
    refine iff_of_true ?_ (Ne.symm hn)
    have hc : IsCMField.complexConj K * IsCMField.complexConj K = 1 :=
      AlgEquiv.ext (IsCMField.complexConj_apply_apply K)
    rw [← mul_smul, hc, one_smul]

end Ideal

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Splitting of finite primes in a CM extension

A prime of the maximal real subfield splits in the CM field if and only if complex
conjugation moves a prime above it. This expresses complete splitting using the only
nonidentity automorphism of the quadratic extension. In that case the prime generates the product
of the two conjugate primes above it
(`Ideal.map_under_eq_mul_map_ringOfIntegersComplexConj`).
-/

public section

open NumberField NumberField.IsCMField
open scoped NumberField Pointwise

namespace Ideal

/-- A prime splits in a CM extension if and only if complex conjugation does not fix a prime
above it. -/
theorem ncard_primesOver_eq_two_iff_complexConj_notMem_stabilizer
    {E : Type*} [Field E] [NumberField E] [IsCMField E] (P : Ideal (𝓞 E)) [P.IsPrime] :
    ((P.under (𝓞 (maximalRealSubfield E))).primesOver (𝓞 E)).ncard = 2 ↔
      complexConj E ∉ MulAction.stabilizer (E ≃ₐ[maximalRealSubfield E] E) P := by
  have : P.LiesOver (P.under (𝓞 (maximalRealSubfield E))) := ⟨rfl⟩
  rw [← Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E,
    ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot _ _ _ P]
  refine ⟨fun h hc ↦ complexConj_ne_one E (Subgroup.mem_bot.mp (h ▸ hc)), fun h ↦ ?_⟩
  have hcard : Nat.card (E ≃ₐ[maximalRealSubfield E] E) = 2 :=
    (IsGalois.card_aut_eq_finrank (maximalRealSubfield E) E).trans
      (Algebra.IsQuadraticExtension.finrank_eq_two _ _)
  have : Fact (Nat.card (E ≃ₐ[maximalRealSubfield E] E)).Prime := ⟨hcard ▸ Nat.prime_two⟩
  exact (MulAction.stabilizer (E ≃ₐ[maximalRealSubfield E] E) P).eq_bot_or_eq_top_of_prime_card
    |>.resolve_right fun ht ↦ h (ht ▸ Subgroup.mem_top _)

/-- **A prime of a CM field not fixed by conjugation splits its contraction.** If `P` is a nonzero
prime of `𝓞 E` with `conj P ≠ P`, then the prime of `𝓞 E⁺` below `P` generates `P · conj P` in
`𝓞 E`. -/
theorem map_under_eq_mul_map_ringOfIntegersComplexConj {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (P : Ideal (𝓞 E)) [P.IsPrime] (hP : P ≠ ⊥)
    (hne : P.map (ringOfIntegersComplexConj E) ≠ P) :
    (P.under (𝓞 (maximalRealSubfield E))).map (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E)) =
      P * P.map (ringOfIntegersComplexConj E) := by
  set 𝔮 := P.under (𝓞 (maximalRealSubfield E))
  set P' : Ideal (𝓞 E) := P.map (ringOfIntegersComplexConj E)
  have : P.LiesOver 𝔮 := ⟨rfl⟩
  have h𝔮 : 𝔮 ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hP
  have : 𝔮.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔮
  -- `Gal(E/E⁺)` acts on `𝓞 E` through `ringOfIntegersComplexConj`, by definition of the action.
  have hsmul : complexConj E • P = P' := by rw [Ideal.pointwise_smul_def]; rfl
  -- `P` and `conj P` are the two primes above `𝔮`.
  have hP' : P' ∈ 𝔮.primesOver (𝓞 E) := by
    rw [← hsmul]
    exact ⟨inferInstance, inferInstance⟩
  have h2 : (𝔮.primesOver (𝓞 E)).ncard = 2 :=
    (ncard_primesOver_eq_two_iff_complexConj_notMem_stabilizer P).mpr
      (by rw [MulAction.mem_stabilizer_iff, hsmul]; exact hne)
  have hset : ({P, P'} : Set (Ideal (𝓞 E))) = 𝔮.primesOver (𝓞 E) :=
    Set.eq_of_subset_of_ncard_le
      (Set.insert_subset ⟨inferInstance, inferInstance⟩ (Set.singleton_subset_iff.mpr hP'))
      (by rw [h2, Set.ncard_pair (Ne.symm hne)]) (IsDedekindDomain.primesOver_finite 𝔮 (𝓞 E))
  -- Two primes in a Galois extension of degree two force ramification index one.
  have he : 𝔮.ramificationIdxIn (𝓞 E) = 1 := by
    have h := 𝔮.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (𝓞 E)
      (E ≃ₐ[maximalRealSubfield E] E)
    rw [h2, IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two] at h
    exact Nat.eq_one_of_mul_eq_one_right (by simpa using h)
  have : P'.IsPrime := hP'.1
  have : P'.LiesOver 𝔮 := hP'.2
  have heP : P.ramificationIdx (𝓞 (maximalRealSubfield E)) = 1 := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx 𝔮 P (E ≃ₐ[maximalRealSubfield E] E), he]
  have heP' : P'.ramificationIdx (𝓞 (maximalRealSubfield E)) = 1 := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx 𝔮 P' (E ≃ₐ[maximalRealSubfield E] E), he]
  classical
  have hfin : (𝔮.primesOver (𝓞 E)).toFinset = {P, P'} := by
    ext Q
    simp [← hset]
  rw [Ideal.map_algebraMap_eq_finsetProd_pow h𝔮, hfin, Finset.prod_pair (Ne.symm hne), heP, heP',
    pow_one, pow_one]

end Ideal

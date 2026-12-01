/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.FrobeniusRiesz.Host
public import TauCeti.RingTheory.Cyclotomic.ComplexField
import TauCeti.NumberTheory.FrobeniusRiesz.HostDegree
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Basic
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Cyclotomic.DyadicCompositum

/-!
# Choice of dyadic layers for cyclic hosts

The degree of the maximal real subfield of a two-prime dyadic host is twice the degree of
its base-and-dyadic compositum. The dyadic layer can therefore be chosen to place the real
degree in a given multiplicative interval before choosing the two auxiliary primes.

For the cyclic host setup, see Levent Alpöge's `UpperTheory.Top.IsChiField` in
`Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean`.
-/

public section

open IntermediateField Module NumberField
open TauCeti.Cyclotomic

namespace TauCeti.FrobeniusRiesz

open TauCeti.IsCyclotomicExtension.Rat

/-- For a dyadic host in a complex cyclotomic field, the real degree is twice the degree of the
compositum of the base field and the real dyadic layer, independent of the two auxiliary primes.
The ambient level need not be the conductor. -/
theorem finrank_maximalRealSubfield_dyadicHost_pair {N f n q d : ℕ} [NeZero N]
    (M : IntermediateField ℚ ℂ) (hM : M ≤ complexField f) (hfN : f ∣ N)
    (h₂ : 2 ^ (n + 2) ∣ N) (hQ : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N)
    (hq : q.Prime) (hd : d.Prime) (hq₄ : q % 4 = 3) (hd₄ : d % 4 = 3)
    (hcop : f.Coprime (q * d)) (hqd : q.Coprime d) :
    finrank ℚ (maximalRealSubfield ↥(dyadicHost (M.comap (complexField N).val) {q, d} h₂ hQ)) =
      2 * finrank ℚ ↥(ℚ⟮complexRoot (2 ^ (n + 2)) + (complexRoot (2 ^ (n + 2)))⁻¹⟯ ⊔ M) := by
  have : NeZero f := ⟨fun hf ↦ NeZero.ne N (Nat.eq_zero_of_zero_dvd (hf ▸ hfN))⟩
  let j := (complexField N).val
  have hf : (M.comap j).map j = M := by
    apply map_comap_eq_self
    rw [fieldRange_val]
    exact hM.trans (IntermediateField.isCyclotomicExtension_le_of_dvd ℚ ℂ f N _ _ hfN)
  let ζ := complexRoot (2 ^ (n + 2))
  have hζmem : ζ ∈ complexField N := by
    exact (IntermediateField.isCyclotomicExtension_le_of_dvd ℚ ℂ _ N _ _ h₂)
      (complexRoot_mem_complexField (e := 2 ^ (n + 2)))
  have hζ : IsPrimitiveRoot ζ (2 ^ (n + 2)) := isPrimitiveRoot_complexRoot
  have hz : IsPrimitiveRoot (⟨ζ, hζmem⟩ : complexField N) (2 ^ (n + 2)) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have hreal : (realCyclotomicSubfield h₂).map j = ℚ⟮ζ + ζ⁻¹⟯ := by
    rw [realCyclotomicSubfield_eq_adjoin_add_inv h₂ hz, adjoin_map, Set.image_singleton,
      map_add, map_inv₀]
    rfl
  let qi : ({q, d} : Finset ℕ) := ⟨q, by simp⟩
  let di : ({q, d} : Finset ℕ) := ⟨d, by simp⟩
  have hcases (p : ({q, d} : Finset ℕ)) : p = qi ∨ p = di :=
    ((Finset.mem_insert.1 p.property).imp_right Finset.mem_singleton.1).imp Subtype.ext Subtype.ext
  obtain ⟨r, hr, hhost⟩ := exists_dyadicHost_eq_sup_iSup_adjoin (M.comap j) _ h₂ hQ
    (fun p ↦ (hcases p).elim (fun h ↦ h.symm ▸ hq) (fun h ↦ h.symm ▸ hd))
    (fun p ↦ (hcases p).elim (fun h ↦ h.symm ▸ hq₄) (fun h ↦ h.symm ▸ hd₄))
  let x := r qi
  let y := r di
  have haux : (⨆ p, ℚ⟮r p⟯) = ℚ⟮x⟯ ⊔ ℚ⟮y⟯ := by
    apply le_antisymm
    · exact iSup_le fun p ↦ (hcases p).elim (fun h ↦ h.symm ▸ le_sup_left)
        (fun h ↦ h.symm ▸ le_sup_right)
    · exact sup_le (le_iSup (fun p ↦ ℚ⟮r p⟯) qi) (le_iSup (fun p ↦ ℚ⟮r p⟯) di)
  -- Compare the degree in the ambient field with the degree of the embedded compositum.
  rw [(IntermediateField.equivMap _ j).finrank_maximalRealSubfield_eq, hhost, haux]
  rw [IntermediateField.map_sup, IntermediateField.map_sup, hf, hreal, IntermediateField.map_sup]
  rw [adjoin_map, adjoin_map, Set.image_singleton, Set.image_singleton, sup_comm M, ← sup_assoc]
  have hDq := Multiquadratic.isFundamentalDiscr_neg_of_prime_of_mod_four_eq_three hq hq₄
  have hDd := Multiquadratic.isFundamentalDiscr_neg_of_prime_of_mod_four_eq_three hd hd₄
  have hcop₂ : (2 : ℕ).Coprime (q * d) := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨(Nat.coprime_primes Nat.prime_two hq).2 (by omega),
      (Nat.coprime_primes Nat.prime_two hd).2 (by omega)⟩
  have hlcm : (Nat.lcm (2 ^ (n + 2)) f).Coprime (q * d) :=
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _) ((hcop₂.pow_left _).mul_left hcop)
  have hsq (p : ({q, d} : Finset ℕ)) : j (r p) ^ 2 = -(p.val : ℂ) := by
    simpa only [map_pow, map_neg, map_natCast] using congrArg j (hr p)
  exact TauCeti.finrank_maximalRealSubfield_dyadicHost hM hDq hDd (by omega)
    (neg_neg_of_pos (by exact_mod_cast hd.pos)) (by simpa using hlcm) (by simpa using hqd)
    (by simpa using hsq qi) (by simpa using hsq di) hζ

end TauCeti.FrobeniusRiesz

namespace TauCeti.ThetaLift

open FrobeniusRiesz

/-- For every sufficiently large target size `X`, one can choose a dyadic layer `n` above a
prescribed cutoff such that every two-prime host at that layer has real degree in `[2X, 4X]`.
The layer, which satisfies `2^n ≤ 2X`, depends on the base field but not on its cyclotomic
presentation, the auxiliary primes or the ambient level. -/
theorem exists_finrank_maximalRealSubfield_dyadicHost_mem_Icc (M : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ M] (n₀ : ℕ) :
    ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ n ≥ n₀, (2 : ℝ) ^ n ≤ 2 * X ∧
      ∀ {N f q d : ℕ} [NeZero N], M ≤ complexField f → f ∣ N →
        ∀ (h₂ : 2 ^ (n + 2) ∣ N)
        (hQ : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N),
        q.Prime → d.Prime → q % 4 = 3 → d % 4 = 3 → f.Coprime (q * d) → q.Coprime d →
        (finrank ℚ (maximalRealSubfield
          ↥(dyadicHost (M.comap (complexField N).val) {q, d} h₂ hQ)) : ℝ) ∈
          Set.Icc (2 * X) (4 * X) := by
  obtain ⟨X₀, hX₀⟩ :=
    CompatibleCyclotomicTower.complex.exists_finrank_sup_adjoin_add_inv_two_pow_mem_Icc M n₀
  refine ⟨X₀, fun X hX ↦ ?_⟩
  obtain ⟨n, hn, hsize, hpow⟩ := hX₀ X hX
  refine ⟨n, hn, hpow, fun hM hfN h₂ hQ hq hd hq₄ hd₄ hcop hqd ↦ ?_⟩
  rw [finrank_maximalRealSubfield_dyadicHost_pair M hM hfN h₂ hQ hq hd hq₄ hd₄ hcop hqd,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [CompatibleCyclotomicTower.root_complex, ← complexRoot_def] at hsize
  exact ⟨by linarith [hsize.1], by linarith [hsize.2]⟩

end TauCeti.ThetaLift

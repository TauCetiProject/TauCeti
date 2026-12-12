/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Quadratic.Degree
public import TauCeti.NumberTheory.FrobeniusRiesz.Host.Basic
import TauCeti.Algebra.GroupWithZero.Divisibility
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Basic
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield

/-!
# Degrees of dyadic host fields

A dyadic host field is a compositum `ℚ_n · M · ℚ(√D₁) · ℚ(√D₂)` of the real dyadic
cyclotomic layer `ℚ_n = ℚ(ζ + ζ⁻¹)` at level `2 ^ (n + 2)`, a base subfield `M` of a
cyclotomic field, and two quadratic fields, the second imaginary. Adjoining the two quadratic
fields, whose conductors are coprime to each other and to the lcm of the base and dyadic
levels, multiplies the degree by four; the base and dyadic levels need not be coprime. The
resulting field is CM, so its maximal real subfield has twice the degree of the
base-and-dyadic compositum. This gives the number of archimedean places and its dyadic
divisibility without needing the exact conductor of the host. The cyclic hosts
`E_n(ψ, {q, d})` of the Frobenius-restricted Riesz sums roadmap are a special case.

For the cyclic host setup, see Levent Alpöge's `UpperTheory.Top.IsChiField` in
`Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean`.
-/

public section

open IntermediateField Module NumberField
open TauCeti.Cyclotomic

namespace TauCeti

/-- For the dyadic host field obtained from a base subfield of `ℚ(ζ_f)`, the real dyadic layer
at level `2 ^ (n + 2)` and two auxiliary quadratic fields (the second imaginary), the real
degree is twice the degree before adjoining the auxiliary fields. The base and dyadic
levels need not be coprime to one another. -/
theorem finrank_maximalRealSubfield_dyadicHost {f : ℕ}
    {M : IntermediateField ℚ ℂ} (hM : M ≤ complexField f) {n : ℕ}
    {D₁ D₂ : ℤ} (hD₁ : D₁.IsFundamentalDiscr) (hD₂ : D₂.IsFundamentalDiscr)
    (h₁ : D₁ ≠ 1) (h₂ : D₂ < 0)
    (hcop : (Nat.lcm (2 ^ (n + 2)) f).Coprime (D₁.natAbs * D₂.natAbs))
    (hcop' : D₁.natAbs.Coprime D₂.natAbs) {x y ζ : ℂ}
    (hx : x ^ 2 = (D₁ : ℂ)) (hy : y ^ 2 = (D₂ : ℂ)) (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2))) :
    let B := ℚ⟮ζ + ζ⁻¹⟯ ⊔ M
    finrank ℚ (maximalRealSubfield ↥(B ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯)) = 2 * finrank ℚ B := by
  let m := Nat.lcm (2 ^ (n + 2)) f
  have : NeZero f := ⟨fun hf ↦ by
    have hcop₀ : Nat.Coprime 0 D₂.natAbs := by
      simpa [hf] using (Nat.coprime_mul_iff_right.mp hcop).2
    have heq := hD₂.natAbs_eq_one_iff.mp ((Nat.coprime_zero_left _).mp hcop₀)
    omega⟩
  have : NeZero m := ⟨Nat.lcm_ne_zero (by positivity) (NeZero.ne f)⟩
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  apply Multiquadratic.finrank_maximalRealSubfield_adjoin_two_quadratic
    (m := m) _ hD₁ hD₂ h₁ h₂ hcop hcop' hx hy
  refine sup_le ?_ (hM.trans (_root_.IntermediateField.isCyclotomicExtension_le_of_dvd
    ℚ ℂ f m (complexField f) (complexField m) (Nat.dvd_lcm_right _ _)))
  refine (adjoin_simple_le_iff.mpr ?_ : ℚ⟮ζ + ζ⁻¹⟯ ≤ ℚ⟮ζ⟯).trans
    (_root_.IntermediateField.isCyclotomicExtension_le_of_dvd
      ℚ ℂ (2 ^ (n + 2)) m ℚ⟮ζ⟯ (complexField m) (Nat.dvd_lcm_left _ _))
  exact add_mem (mem_adjoin_simple_self ℚ ζ) (inv_mem (mem_adjoin_simple_self ℚ ζ))

/-- The real degree of the dyadic host field is divisible by `2 ^ (n + 1)`. In particular it is
a multiple of four at every positive layer. -/
theorem two_pow_dvd_finrank_maximalRealSubfield_dyadicHost {f : ℕ}
    {M : IntermediateField ℚ ℂ} (hM : M ≤ complexField f) {n : ℕ}
    {D₁ D₂ : ℤ} (hD₁ : D₁.IsFundamentalDiscr) (hD₂ : D₂.IsFundamentalDiscr)
    (h₁ : D₁ ≠ 1) (h₂ : D₂ < 0)
    (hcop : (Nat.lcm (2 ^ (n + 2)) f).Coprime (D₁.natAbs * D₂.natAbs))
    (hcop' : D₁.natAbs.Coprime D₂.natAbs) {x y ζ : ℂ}
    (hx : x ^ 2 = (D₁ : ℂ)) (hy : y ^ 2 = (D₂ : ℂ)) (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2))) :
    2 ^ (n + 1) ∣ finrank ℚ (maximalRealSubfield ↥(ℚ⟮ζ + ζ⁻¹⟯ ⊔ M ⊔ ℚ⟮x⟯ ⊔ ℚ⟮y⟯)) := by
  rw [finrank_maximalRealSubfield_dyadicHost hM hD₁ hD₂ h₁ h₂ hcop hcop' hx hy hζ,
    pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  have hlevel : 2 < 2 ^ (n + 2) := by
    rw [pow_add]
    have : 0 < 2 ^ n := by positivity
    omega
  have hdeg := hζ.finrank_adjoin_add_inv_rat hlevel
  rw [Nat.totient_prime_pow_succ Nat.prime_two] at hdeg
  simp only [Nat.reduceSub, mul_one, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)] at hdeg
  rw [← hdeg]
  exact finrank_dvd_of_le_right le_sup_left

namespace FrobeniusRiesz

open TauCeti.IsCyclotomicExtension.Rat

/-- The real degree of a dyadic host is divisible by the degree `2 ^ n` of its real dyadic
layer. This does not require the base and auxiliary levels to be coprime. -/
theorem two_pow_dvd_finrank_maximalRealSubfield_dyadicHost {N n : ℕ} [NeZero N] {L : Type*}
    [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L] (M : IntermediateField ℚ L)
    (Q : Finset ℕ) (h₂ : 2 ^ (n + 2) ∣ N) (hQ : ∀ p : Q, p.val ∣ N) :
    2 ^ n ∣ finrank ℚ (maximalRealSubfield (dyadicHost M Q h₂ hQ)) := by
  let E := dyadicHost M Q h₂ hQ
  let z := IsCyclotomicExtension.zeta N ℚ L ^ (N / 2 ^ (n + 2))
  have hz : IsPrimitiveRoot z (2 ^ (n + 2)) := (IsCyclotomicExtension.zeta_spec N ℚ L).pow
    (NeZero.pos N) (Nat.div_mul_cancel h₂).symm
  let K := ℚ⟮z⟯
  let : IsCyclotomicExtension {2 ^ (n + 2)} ℚ K :=
    hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hRE : realCyclotomicSubfield h₂ ≤ E := (realCyclotomicSubfield_le_iff h₂ E).mpr fun σ hσ ↦ by
    rw [fixingSubgroup_dyadicHost, Subgroup.mem_comap] at hσ
    exact ((mem_dyadicHostSubgroup_iff M Q h₂ hQ _).mp hσ).2.1
  let R := (maximalRealSubfield K).toIntermediateField (K := ℚ)
    fun x ↦ SubfieldClass.ratCast_mem _ x
  let e := (R.equivMap (IsScalarTower.toAlgHom ℚ K L)).toAlgHom
  have hmap := realCyclotomicSubfield_eq_map_maximalRealSubfield h₂ K
  let i : R →ₐ[ℚ] E := (IntermediateField.inclusion (hmap ▸ hRE)).comp e
  have : IsTotallyReal i.fieldRange.toSubfield :=
    IsTotallyReal.ofRingEquiv i.equivFieldRange.toRingEquiv
  let F := (maximalRealSubfield E).toIntermediateField (K := ℚ)
    fun x ↦ SubfieldClass.ratCast_mem _ x
  have hi : i.fieldRange ≤ F := IsTotallyReal.le_maximalRealSubfield i.fieldRange.toSubfield
  have hdeg := IntermediateField.finrank_dvd_of_le_right hi
  have hR : finrank ℚ R = 2 ^ n := (Subfield.finrank_rat_toIntermediateField _ _).trans
    (finrank_rat_maximalRealSubfield_two_pow n K)
  rwa [← i.equivFieldRange.toLinearEquiv.finrank_eq, hR,
    Subfield.finrank_rat_toIntermediateField] at hdeg

private theorem exists_map_dyadicHost_pair_eq {N n q d : ℕ} [NeZero N]
    {M : IntermediateField ℚ ℂ} (hM : M ≤ complexField N) (h₂ : 2 ^ (n + 2) ∣ N)
    (hqdN : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N)
    (hq : q.Prime) (hd : d.Prime) (hq₄ : q % 4 = 3) (hd₄ : d % 4 = 3) :
    let ι := (complexField N).val
    let ζ := complexRoot (2 ^ (n + 2))
    ∃ u v : ℂ, u ^ 2 = -(q : ℂ) ∧ v ^ 2 = -(d : ℂ) ∧
      (dyadicHost (M.comap ι) {q, d} h₂ hqdN).map ι = ℚ⟮ζ + ζ⁻¹⟯ ⊔ M ⊔ ℚ⟮u⟯ ⊔ ℚ⟮v⟯ := by
  let L := complexField N
  let ι := L.val
  let ζ := complexRoot (2 ^ (n + 2))
  have hζ : IsPrimitiveRoot ζ (2 ^ (n + 2)) := isPrimitiveRoot_complexRoot
  have hζL : ζ ∈ L := IntermediateField.isCyclotomicExtension_le_of_dvd ℚ ℂ _ _
    (complexField (2 ^ (n + 2))) L h₂ (complexRoot_mem_complexField _)
  let z : L := ⟨ζ, hζL⟩
  have hz : IsPrimitiveRoot z (2 ^ (n + 2)) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have hbase : (M.comap ι).map ι = M :=
    IntermediateField.map_comap_eq_self (by rwa [IntermediateField.fieldRange_val])
  have hreal : (realCyclotomicSubfield h₂).map ι = ℚ⟮ζ + ζ⁻¹⟯ := by
    rw [realCyclotomicSubfield_eq_adjoin_add_inv h₂ hz, IntermediateField.adjoin_map,
      Set.image_singleton, map_add, map_inv₀]
    simp only [ι, IntermediateField.coe_val, z]
  let qi : ({q, d} : Finset ℕ) := ⟨q, by simp⟩
  let di : ({q, d} : Finset ℕ) := ⟨d, by simp⟩
  -- The index set `{q, d}` has exactly the two elements `qi` and `di`.
  have hcases (p : ({q, d} : Finset ℕ)) : p = qi ∨ p = di :=
    ((Finset.mem_insert.1 p.property).imp_right Finset.mem_singleton.1).imp Subtype.ext Subtype.ext
  obtain ⟨r, hr, hE⟩ := exists_dyadicHost_eq_sup_iSup_adjoin (M.comap ι) {q, d} h₂ hqdN
    (fun p ↦ by rcases hcases p with rfl | rfl <;> assumption)
    (fun p ↦ by rcases hcases p with rfl | rfl <;> assumption)
  let u := ι (r qi)
  let v := ι (r di)
  have hsquare (p : ({q, d} : Finset ℕ)) : (ι (r p)) ^ 2 = -(p.val : ℂ) := by
    simpa using congrArg ι (hr p)
  have hroots : (⨆ p : ({q, d} : Finset ℕ), ℚ⟮ι (r p)⟯) = ℚ⟮u⟯ ⊔ ℚ⟮v⟯ := by
    refine le_antisymm (iSup_le fun p ↦ ?_) (sup_le (le_iSup (fun p ↦ ℚ⟮ι (r p)⟯) qi)
      (le_iSup (fun p ↦ ℚ⟮ι (r p)⟯) di))
    rcases hcases p with rfl | rfl
    exacts [le_sup_left, le_sup_right]
  have hmap : (dyadicHost (M.comap ι) {q, d} h₂ hqdN).map ι =
      ℚ⟮ζ + ζ⁻¹⟯ ⊔ M ⊔ ℚ⟮u⟯ ⊔ ℚ⟮v⟯ := by
    rw [hE, IntermediateField.map_sup, IntermediateField.map_sup, hbase, hreal,
      IntermediateField.map_iSup]
    simp only [IntermediateField.adjoin_map, Set.image_singleton, hroots]
    ac_rfl
  exact ⟨u, v, hsquare qi, hsquare di, hmap⟩

/-- The two-prime fixed-field host has real degree twice that of the base-and-layer compositum.
The ambient cyclotomic level can be any common multiple of the base level, the dyadic level
and the two auxiliary primes. -/
theorem finrank_maximalRealSubfield_dyadicHost_pair {N n f q d : ℕ} [NeZero N]
    {M : IntermediateField ℚ ℂ} (hM : M ≤ complexField f) (hf : f ∣ N) (h₂ : 2 ^ (n + 2) ∣ N)
    (hqdN : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N)
    (hq : q.Prime) (hd : d.Prime) (hq₄ : q % 4 = 3) (hd₄ : d % 4 = 3)
    (hqd : q ≠ d) (hqf : ¬ q ∣ f) (hdf : ¬ d ∣ f) :
    let ζ := complexRoot (2 ^ (n + 2))
    let E := dyadicHost (M.comap (complexField N).val) {q, d} h₂ hqdN
    finrank ℚ (maximalRealSubfield E) = 2 * finrank ℚ ↥(ℚ⟮ζ + ζ⁻¹⟯ ⊔ M) := by
  have : NeZero f := NeZero.of_dvd hf
  obtain ⟨u, v, hu, hv, hmap⟩ := exists_map_dyadicHost_pair_eq
    (hM.trans (IntermediateField.isCyclotomicExtension_le_of_dvd ℚ ℂ _ _ _ _ hf))
    h₂ hqdN hq hd hq₄ hd₄
  let ι := (complexField N).val
  let E := dyadicHost (M.comap ι) {q, d} h₂ hqdN
  let ζ := complexRoot (2 ^ (n + 2))
  have hD₁ := Multiquadratic.isFundamentalDiscr_neg_of_prime_of_mod_four_eq_three hq hq₄
  have hD₂ := Multiquadratic.isFundamentalDiscr_neg_of_prime_of_mod_four_eq_three hd hd₄
  have hcop (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) (hpf : ¬ p ∣ f) :
      ((2 ^ (n + 2)).lcm f).Coprime p :=
    have hp₂' : Nat.Coprime 2 p :=
      (hp.coprime_iff_not_dvd.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr hp₂)).symm
    ((hp₂'.pow_left _).mul_left (hp.coprime_iff_not_dvd.mpr hpf).symm).coprime_dvd_left
      (Nat.lcm_dvd_mul ..)
  have hcop' := (hcop q hq (by omega) hqf).mul_right (hcop d hd (by omega) hdf)
  have heq : finrank ℚ (maximalRealSubfield (E.map ι)) =
      2 * finrank ℚ ↥(ℚ⟮ζ + ζ⁻¹⟯ ⊔ M) := by
    have he : E.map ι = ℚ⟮ζ + ζ⁻¹⟯ ⊔ M ⊔ ℚ⟮u⟯ ⊔ ℚ⟮v⟯ := hmap
    rw [he]
    exact finrank_maximalRealSubfield_dyadicHost hM hD₁ hD₂ (by omega) (by omega)
      (by simpa using hcop')
      (by simpa using hq.coprime_iff_not_dvd.mpr ((Nat.prime_dvd_prime_iff_eq hq hd).not.mpr hqd))
      (by simpa using hu) (by simpa using hv) isPrimitiveRoot_complexRoot
  exact (E.equivMap ι).toRingEquiv.finrank_maximalRealSubfield_eq.trans heq

end FrobeniusRiesz

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.NumberField.Units.CharacterMultiplicity.Reduction
public import TauCeti.RingTheory.Henselian.Teichmuller.Character
import TauCeti.NumberTheory.NumberField.Cyclotomic.Compositum
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The inverse cyclotomic eigenspace in the units of `F(ζ_p)`

Let `p` be a prime, `F` a number field without a primitive `p`-th root of unity, and `L = F(ζ_p)`.
Then `p` is odd, `L` is totally complex, and the character `ω : Gal(L/F) → (ZMod p)ˣ` by which the
Galois group acts on `ζ_p` (`IsPrimitiveRoot.autToPow`) is injective, so its order is prime to `p`.
This file computes the `ω⁻¹`-eigenspace of the units of `L`, which receives the Chern class of
`K₃(F)` modulo `p`, in two forms that must be distinguished.

* Over `ℤ_p`, the eigenspace of `ℤ_p ⊗[ℤ] (𝓞 L)ˣ` for the Teichmüller lift of `ω⁻¹` has rank
  `r₂(F)`.
* Modulo `p`, the eigenspace of `k ⊗[ℤ] (𝓞 L)ˣ` for `ω⁻¹` has dimension `r₂(F)`, except that it has
  dimension `r₂(F) + 1` when `ω⁻¹ = ω`, that is, when `L/F` is quadratic. The class of `ζ_p`, on
  which the Galois group acts by `ω`, then lies in the eigenspace. If `p` is prime to the
  discriminant of `F` then `[L : F] = p - 1`, so the exception occurs exactly for `p = 3`.

For `F = ℚ` the eigenspace modulo `p` is zero for `p ≥ 5` and is a line for `p = 3`, although
`r₂(ℚ) = 0`.

## Main results

* `TauCeti.NumberField.Units.finrank_charEigenspace_units_teichmullerCharacter_inv`: the rank over a
  Henselian local domain of characteristic zero, such as `ℤ_p`.
* `TauCeti.NumberField.Units.inv_autToPow_eq_autToPow_iff`: `ω⁻¹ = ω` if and only if `[L : F] = 2`.
* `TauCeti.NumberField.Units.finrank_charEigenspace_units_inv_autToPow`: the dimension over a field
  of characteristic `p`.
* `TauCeti.NumberField.Units.finrank_charEigenspace_units_inv_autToPow_of_coprime_discr`: the
  dimension when `p` is odd and prime to the discriminant of `F`.
* `TauCeti.NumberField.Units.finrank_charEigenspace_units_inv_autToPow_rat`: the case `F = ℚ`.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, Proposition 2.12.
-/

public section

open Module NumberField NumberField.InfinitePlace Representation TensorProduct

namespace TauCeti.NumberField.Units

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {p : ℕ}
  [Fact p.Prime] [IsCyclotomicExtension {p} F L] {ζ : L}

omit [Fact p.Prime] [IsCyclotomicExtension {p} F L] in
/-- A field containing a primitive `p`-th root of unity is a proper extension of any subfield
containing none. -/
private theorem finrank_ne_one (hζ : IsPrimitiveRoot ζ p) (hF : ¬ ∃ x : F, IsPrimitiveRoot x p) :
    finrank F L ≠ 1 := fun h ↦ by
  obtain ⟨x, hx⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h).2 ζ
  exact hF ⟨x, .of_map_of_injective (hx ▸ hζ) (algebraMap F L).injective⟩

variable (F) in
/-- The degree of `F(ζ_p)/F` divides `p - 1`, so it is prime to `p`. -/
private theorem not_dvd_finrank (hζ : IsPrimitiveRoot ζ p) : ¬ p ∣ finrank F L := by
  have : IsGalois F L := IsCyclotomicExtension.isGalois {p} F L
  have hdvd := Subgroup.card_dvd_of_injective _ (hζ.autToPow_injective F)
  rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ZMod.card_units] at hdvd
  intro h
  have hp := (Fact.out : p.Prime).two_le
  have := Nat.le_of_dvd (by omega) (h.trans hdvd)
  omega

omit [Fact p.Prime] [NumberField L] [IsCyclotomicExtension {p} F L] in
/-- The prime `p` is odd if `F` has no primitive `p`-th root of unity. -/
private theorem ne_two (hF : ¬ ∃ x : F, IsPrimitiveRoot x p) : p ≠ 2 := by
  rintro rfl
  exact hF ⟨-1, IsPrimitiveRoot.neg_one 0 (by norm_num)⟩

omit [Algebra F L] [IsCyclotomicExtension {p} F L] in
/-- The field `F(ζ_p)` is totally complex if `F` has no primitive `p`-th root of unity. -/
private theorem isTotallyComplex (hζ : IsPrimitiveRoot ζ p)
    (hF : ¬ ∃ x : F, IsPrimitiveRoot x p) : IsTotallyComplex L :=
  nrRealPlaces_eq_zero_iff.1 <| hζ.nrRealPlaces_eq_zero_of_two_lt <|
    lt_of_le_of_ne (Fact.out : p.Prime).two_le (ne_two hF).symm

omit [Fact p.Prime] in
/-- The group `Gal(F(ζ_p)/F)` is nontrivial if `F` has no primitive `p`-th root of unity. -/
private theorem nontrivial_gal (hζ : IsPrimitiveRoot ζ p) (hF : ¬ ∃ x : F, IsPrimitiveRoot x p) :
    Nontrivial Gal(L/F) := by
  have : IsGalois F L := IsCyclotomicExtension.isGalois {p} F L
  refine not_subsingleton_iff_nontrivial.1 fun _ ↦ finrank_ne_one hζ hF ?_
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_of_subsingleton 1]

open IsLocalRing in
/-- **The free rank of the inverse cyclotomic eigenspace in the units of `F(ζ_p)`.** Let `p` be a
prime, `F` a number field without a primitive `p`-th root of unity, and `L = F(ζ_p)`. Let `O` be
a Henselian local domain of characteristic zero with finite residue field of characteristic `p`,
for instance `ℤ_p`. For the Teichmüller lift `χ` of the inverse of the cyclotomic character
`Gal(L/F) → (ZMod p)ˣ`, the `χ`-eigenspace of `O ⊗[ℤ] (𝓞 L)ˣ` has rank `r₂(F)`. -/
theorem finrank_charEigenspace_units_teichmullerCharacter_inv
    (hζ : IsPrimitiveRoot ζ p) (hF : ¬ ∃ x : F, IsPrimitiveRoot x p) (O : Type*) [CommRing O]
    [IsDomain O] [CharZero O] [HenselianLocalRing O] [Finite (ResidueField O)]
    [Algebra (ZMod p) (ResidueField O)] :
    finrank O (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange O).charEigenspace
        (teichmullerCharacter O ((Units.map (algebraMap (ZMod p) (ResidueField O) :
          ZMod p →* ResidueField O)).comp (hζ.autToPow F))⁻¹)) =
      nrComplexPlaces F := by
  have : IsGalois F L := IsCyclotomicExtension.isGalois {p} F L
  have : IsTotallyComplex L := isTotallyComplex hζ hF
  have : Nontrivial Gal(L/F) := nontrivial_gal hζ hF
  refine finrank_charEigenspace_units_eq_nrComplexPlaces_of_injective ?_
  rw [← MonoidHom.ker_eq_bot_iff, ker_teichmullerCharacter, MonoidHom.ker_eq_bot_iff]
  exact inv_injective.comp ((Units.map_injective (algebraMap (ZMod p) _).injective).comp
    (hζ.autToPow_injective F))

/-- The cyclotomic character of `F(ζ_p)/F` is its own inverse exactly when `F(ζ_p)/F` is quadratic,
provided `F` has no primitive `p`-th root of unity. -/
theorem inv_autToPow_eq_autToPow_iff (hζ : IsPrimitiveRoot ζ p)
    (hF : ¬ ∃ x : F, IsPrimitiveRoot x p) :
    (hζ.autToPow F)⁻¹ = hζ.autToPow F ↔ finrank F L = 2 := by
  have : IsGalois F L := IsCyclotomicExtension.isGalois {p} F L
  have hinj := hζ.autToPow_injective F
  have hiff : (hζ.autToPow F)⁻¹ = hζ.autToPow F ↔ ∀ g : Gal(L/F), g ^ 2 = 1 := by
    rw [MonoidHom.ext_iff]
    refine forall_congr' fun g ↦ ?_
    rw [inv_apply, inv_eq_iff_mul_eq_one, ← map_mul, ← sq, map_eq_one_iff _ hinj]
  have : IsCyclic Gal(L/F) := isCyclic_of_injective _ hinj
  rw [hiff, ← Monoid.exponent_dvd_iff_forall_pow_eq_one, IsCyclic.exponent_eq_card,
    IsGalois.card_aut_eq_finrank, Nat.dvd_prime Nat.prime_two]
  exact or_iff_right (finrank_ne_one hζ hF)

variable {k : Type*} [Field k] [Algebra (ZMod p) k]

/-- **The dimension of the inverse cyclotomic eigenspace in the units of `F(ζ_p)` modulo `p`.** Let
`p` be a prime, `F` a number field without a primitive `p`-th root of unity, and `L = F(ζ_p)`.
Over a field `k` of characteristic `p`, let `ω` be the character by which `Gal(L/F)` acts on `ζ_p`.
The `ω⁻¹`-eigenspace of `k ⊗[ℤ] (𝓞 L)ˣ` has dimension `r₂(F) + 1` if `L/F` is quadratic,
equivalently if `ω⁻¹ = ω` (`TauCeti.NumberField.Units.inv_autToPow_eq_autToPow_iff`), and `r₂(F)`
otherwise. The extra dimension comes from the torsion units. -/
theorem finrank_charEigenspace_units_inv_autToPow (hζ : IsPrimitiveRoot ζ p)
    (hF : ¬ ∃ x : F, IsPrimitiveRoot x p) :
    finrank k (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange k).charEigenspace
        ((Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow F))⁻¹) =
      nrComplexPlaces F + if finrank F L = 2 then 1 else 0 := by
  classical
  have : IsGalois F L := IsCyclotomicExtension.isGalois {p} F L
  have : IsTotallyComplex L := isTotallyComplex hζ hF
  have : Nontrivial Gal(L/F) := nontrivial_gal hζ hF
  have hmap : Function.Injective (Units.map (algebraMap (ZMod p) k : ZMod p →* k)) :=
    Units.map_injective (algebraMap (ZMod p) k).injective
  have hinj : Function.Injective
      (((Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow F))⁻¹ :
        Gal(L/F) →* kˣ) := fun a b h ↦ by
    rw [inv_apply, inv_apply, inv_inj] at h
    exact hmap.comp (hζ.autToPow_injective F) h
  rw [finrank_charEigenspace_units_eq_nrComplexPlaces_add hζ
    (not_dvd_finrank F hζ)
    (fun h ↦ not_subsingleton Gal(L/F) ⟨fun _ _ ↦ hinj (by rw [h]; rfl)⟩)
    fun _ ↦ not_stabilizer_le_ker_of_injective hinj]
  refine congrArg _ (if_congr ?_ rfl rfl)
  rw [← inv_autToPow_eq_autToPow_iff hζ hF, ← MonoidHom.comp_inv, MonoidHom.cancel_left hmap]

/-- **The dimension of the inverse cyclotomic eigenspace for `p` prime to the discriminant.** Let
`p` be an odd prime not dividing the discriminant of the number field `F`, and `L = F(ζ_p)`. Then
`Gal(L/F)` is all of `(ZMod p)ˣ`, and over a field `k` of characteristic `p` the eigenspace of
`k ⊗[ℤ] (𝓞 L)ˣ` for the inverse of the cyclotomic character has dimension `r₂(F) + 1` for `p = 3`
and `r₂(F)` for `p ≥ 5`. -/
theorem finrank_charEigenspace_units_inv_autToPow_of_coprime_discr (hp : p ≠ 2)
    (hζ : IsPrimitiveRoot ζ p) (hcop : (discr F).natAbs.Coprime p) :
    finrank k (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange k).charEigenspace
        ((Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow F))⁻¹) =
      nrComplexPlaces F + if p = 3 then 1 else 0 := by
  have hdeg : finrank F L = p - 1 := by
    rw [IsCyclotomicExtension.finrank_eq_totient F L p hcop, Nat.totient_prime Fact.out]
  have hp2 := (Fact.out : p.Prime).two_le
  have hF : ¬ ∃ x : F, IsPrimitiveRoot x p := by
    rintro ⟨x, hx⟩
    have : IsGalois F L := IsCyclotomicExtension.isGalois {p} F L
    obtain ⟨i, -, hi⟩ := (hx.map_of_injective (algebraMap F L).injective).eq_pow_of_pow_eq_one
      hζ.pow_eq_one
    have h1 (g : Gal(L/F)) : g = 1 := (map_eq_one_iff _ (hζ.autToPow_injective F)).1 <|
      (hζ.autToPow_eq_one_iff g).2 <| by rw [← hi, map_pow, g.commutes]
    have : Subsingleton Gal(L/F) := ⟨fun g h ↦ (h1 g).trans (h1 h).symm⟩
    have := IsGalois.card_aut_eq_finrank F L
    rw [Nat.card_of_subsingleton 1] at this
    omega
  rw [finrank_charEigenspace_units_inv_autToPow hζ hF, hdeg]
  exact congrArg _ (if_congr (by omega) rfl rfl)

/-- **The units of `ℚ(ζ_p)`.** For an odd prime `p` and a field `k` of characteristic `p`, the
eigenspace of `k ⊗[ℤ] ℤ[ζ_p]ˣ` for the inverse of the cyclotomic character has dimension `1` for
`p = 3` and `0` for `p ≥ 5`, although `r₂(ℚ) = 0`. -/
theorem finrank_charEigenspace_units_inv_autToPow_rat {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ L] {ζ : L} (hp : p ≠ 2) (hζ : IsPrimitiveRoot ζ p) :
    finrank k (((ofMulDistribMulAction Gal(L/ℚ) (𝓞 L)ˣ).baseChange k).charEigenspace
        ((Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow ℚ))⁻¹) =
      if p = 3 then 1 else 0 := by
  rw [finrank_charEigenspace_units_inv_autToPow_of_coprime_discr hp hζ (by simp),
    IsTotallyReal.nrComplexPlaces_eq_zero, zero_add]

end TauCeti.NumberField.Units

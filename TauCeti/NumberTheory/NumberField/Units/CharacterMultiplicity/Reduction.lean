/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Units.CharacterMultiplicity.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.NumberTheory.NumberField.Units.Torsion.Representation
import TauCeti.RepresentationTheory.LinearCharacter.BaseChange
import TauCeti.RingTheory.WittVector.PadicInt

/-!
# The multiplicity of a character in the units of a number field modulo `p`

Let `L` be a number field, `G = Aut(L/K)` for a subfield `K`, and `k` a field of characteristic `p`,
where the prime `p` does not divide the order of `G`. This file computes the dimension of the
`χ`-eigenspace of `k ⊗[ℤ] (𝓞 L)ˣ` for a nontrivial character `χ : G →* kˣ`. For `k = ZMod p` this
is an eigenspace of the group `(𝓞 L)ˣ/((𝓞 L)ˣ)^p` of units modulo `p`-th powers.

Two terms contribute. Modulo torsion the units form a lattice, whose multiplicities can be computed
in characteristic zero: lift `χ` to the Teichmüller character with values in the Witt vectors of an
algebraic closure of `k`, a domain of characteristic zero to which
`TauCeti.NumberField.Units.finrank_charEigenspace_units` applies. This gives the multiplicity of `χ`
in the permutation module `k[S_∞(L)]` of the infinite places, which for an odd character of
`Gal(L/F)` is `r₂(F)`. The torsion units, which vanish in characteristic zero, survive modulo `p`
when `L` contains a primitive `p`-th root of unity `ζ`. They are cyclic, so they contribute the line
spanned by the class of a generator, on which `G` acts through its action on `ζ`, that is, through
the cyclotomic character `IsPrimitiveRoot.autToPow`. The multiplicity of that one character is
therefore larger by one than its rank in characteristic zero.

## Main results

* `TauCeti.NumberField.Units.finrank_charEigenspace_units_eq_add_of_isPrimitiveRoot`,
  `TauCeti.NumberField.Units.finrank_charEigenspace_units_of_not_exists_isPrimitiveRoot`: the
  multiplicity of a nontrivial character in the units modulo `p`, when `L` contains a primitive
  `p`-th root of unity and when it does not.
* For an odd character of `Gal(L/F)` the first term is `r₂(F)`:
  `TauCeti.NumberField.Units.finrank_charEigenspace_units_eq_nrComplexPlaces_add` with a primitive
  `p`-th root of unity, and, in the same namespace,
  `finrank_charEigenspace_units_eq_nrComplexPlaces_of_not_exists_isPrimitiveRoot` without one.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, Proposition 2.12.
-/

public section

open Module NumberField NumberField.InfinitePlace NumberField.Units Representation TensorProduct

namespace TauCeti.NumberField.Units

variable {K L k : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] [Field k] {p : ℕ}
  [Algebra (ZMod p) k]

/-- The multiplicity in characteristic `p`, with the torsion units kept as an explicit term. -/
private theorem finrank_charEigenspace_units_eq_add_torsion (hp : p.Prime)
    (hG : ¬ p ∣ Nat.card (L ≃ₐ[K] L)) (χ : (L ≃ₐ[K] L) →* kˣ) (hχ : χ ≠ 1) :
    finrank k (((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      finrank k ((ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ) +
        finrank k (((ofMulDistribMulAction (L ≃ₐ[K] L)
          (𝓞 L)ˣ).torsionSubrepresentation.toRepresentation.baseChange k).charEigenspace χ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (L ≃ₐ[K] L) := Nat.finite_of_card_ne_zero fun h ↦ hG (h ▸ dvd_zero p)
  let E := AlgebraicClosure k
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  let _ : Algebra (WittVector p E) E := WittVector.constantCoeff.toAlgebra
  -- the Teichmüller lift `ψ` of `χ` to characteristic zero
  let ψ : (L ≃ₐ[K] L) →* (WittVector p E)ˣ :=
    (Units.map (WittVector.teichmuller p)).comp ((Units.map (algebraMap k E : k →* E)).comp χ)
  -- `algebraMap (WittVector p E) E` is the constant coefficient, by the choice of algebra above
  have hψ : (Units.map (algebraMap (WittVector p E) E : WittVector p E →* E)).comp ψ =
      (Units.map (algebraMap k E : k →* E)).comp χ :=
    MonoidHom.ext fun g ↦ Units.ext (WittVector.teichmuller_coeff_zero p _)
  have hψ1 : ψ ≠ 1 := fun h ↦ hχ <|
    (MonoidHom.comp_eq_one_iff (g := Units.map (algebraMap k E : k →* E))
      (Units.map_injective (algebraMap k E).injective)).1 <| by rw [← hψ, h, MonoidHom.comp_one]
  have hunit : IsUnit (Nat.card (L ≃ₐ[K] L) : WittVector p E) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ fun h ↦ hG ?_
    rwa [← CharP.cast_eq_zero_iff E p, ← map_natCast (WittVector.constantCoeff (p := p) (R := E)),
      WittVector.constantCoeff_apply]
  -- the infinite places give the same multiplicity for `ψ` as for `χ`: compare both over `E`
  have hplaces : finrank (WittVector p E)
        ((ofMulAction (WittVector p E) (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace ψ) =
      finrank k ((ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ) := by
    rw [← finrank_charEigenspace_baseChange_of_isUnit (A := E) hunit, hψ,
      ← finrank_charEigenspace_baseChange (A := E) (ofMulAction k _ _),
      ((baseChangeOfMulActionEquiv k E _ _).charEigenspaceEquiv _).finrank_eq,
      ((baseChangeOfMulActionEquiv (WittVector p E) E _ _).charEigenspaceEquiv _).finrank_eq]
  -- the multiplicities of `χ` in the units and in the torsion units do not change from `k` to `E`
  have hunits := finrank_charEigenspace_baseChange_tower (B := E)
    (ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ) χ
  have htorsion := finrank_charEigenspace_baseChange_tower (B := E)
    (ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).torsionSubrepresentation.toRepresentation χ
  -- over `E`, reduce from the Witt vectors, where the units and the infinite places agree
  rw [← hunits, ← htorsion, ← hψ, finrank_charEigenspace_baseChange_eq_add_torsion _ hunit,
    finrank_charEigenspace_units ψ hψ1, hplaces]

/-- **The multiplicity of a character in the units modulo `p`, with `p`-th roots of unity.** Let `L`
be a number field containing a primitive `p`-th root of unity `ζ`, and let `k` be a field of
characteristic `p`, where the prime `p` does not divide the order of `Aut(L/K)`. The multiplicity of
a nontrivial character `χ : Aut(L/K) →* kˣ` in `k ⊗[ℤ] (𝓞 L)ˣ` is its multiplicity in the
permutation module `k[S_∞(L)]` of the infinite places, plus one if `χ` is the character by which
`Aut(L/K)` acts on `ζ`. The extra term is the class of the roots of unity. -/
theorem finrank_charEigenspace_units_eq_add_of_isPrimitiveRoot [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (hG : ¬ p ∣ Nat.card (L ≃ₐ[K] L)) (χ : (L ≃ₐ[K] L) →* kˣ)
    (hχ : χ ≠ 1)
    [Decidable (χ = (Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow K))] :
    finrank k (((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      finrank k ((ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ) +
        if χ = (Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow K)
          then 1 else 0 := by
  obtain ⟨v, hv, hspan, hmem⟩ :=
    exists_span_eq_top_and_mem_charEigenspace_torsion_units (K := K) (k := k) hζ
  rw [finrank_charEigenspace_units_eq_add_torsion Fact.out hG χ hχ,
    finrank_charEigenspace_of_span_singleton_eq_top _ hv hspan hmem]

/-- **The multiplicity of a character in the units modulo `p`, without `p`-th roots of unity.** Let
`L` be a number field without a primitive `p`-th root of unity, and let `k` be a field of
characteristic `p`, where the prime `p` does not divide the order of `Aut(L/K)`. The multiplicity of
a nontrivial character `χ : Aut(L/K) →* kˣ` in `k ⊗[ℤ] (𝓞 L)ˣ` is its multiplicity in the
permutation module `k[S_∞(L)]` of the infinite places. -/
theorem finrank_charEigenspace_units_of_not_exists_isPrimitiveRoot (hp : p.Prime)
    (hroot : ¬ ∃ ζ : L, IsPrimitiveRoot ζ p) (hG : ¬ p ∣ Nat.card (L ≃ₐ[K] L))
    (χ : (L ≃ₐ[K] L) →* kˣ) (hχ : χ ≠ 1) :
    finrank k (((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      finrank k ((ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ) := by
  have := subsingleton_tensorProduct_torsion_units (K := K) (k := k) hp hroot
  exact (finrank_charEigenspace_units_eq_add_torsion hp hG χ hχ).trans
    (add_eq_left.2 finrank_zero_of_subsingleton)

section Odd

variable {F : Type*} [Field F] [NumberField F] [Algebra F L] [IsGalois F L]

/-- **The multiplicity of an odd character in the units modulo `p`, with `p`-th roots of unity.**
Let `L/F` be a finite Galois extension of number fields whose degree is prime to `p`, with a
primitive `p`-th root of unity `ζ` in `L`, and let `k` be a field of characteristic `p`. Let `χ` be
a nontrivial character of `Gal(L/F)` with values in `k` that is not trivial on the stabilizer of any
infinite place above a real place of `F`. Then its multiplicity in `k ⊗[ℤ] (𝓞 L)ˣ` is `r₂(F) + 1`
if `χ` is the character by which `Gal(L/F)` acts on `ζ`, and `r₂(F)` otherwise. -/
theorem finrank_charEigenspace_units_eq_nrComplexPlaces_add [Fact p.Prime]
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hG : ¬ p ∣ finrank F L) {χ : Gal(L/F) →* kˣ} (hχ : χ ≠ 1)
    (hodd : ∀ w : InfinitePlace L, (w.comap (algebraMap F L)).IsReal →
      ¬ MulAction.stabilizer Gal(L/F) w ≤ χ.ker)
    [Decidable (χ = (Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow F))] :
    finrank k (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      nrComplexPlaces F +
        if χ = (Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow F)
          then 1 else 0 := by
  rw [finrank_charEigenspace_units_eq_add_of_isPrimitiveRoot hζ
      (by rwa [IsGalois.card_aut_eq_finrank]) χ hχ,
    finrank_charEigenspace_ofMulAction_infinitePlace_eq_nrComplexPlaces hodd]

/-- **The multiplicity of an odd character in the units modulo `p`, without `p`-th roots of unity.**
Let `L/F` be a finite Galois extension of number fields whose degree is prime to `p`, such that `L`
has no primitive `p`-th root of unity, and let `k` be a field of characteristic `p`. A nontrivial
character of `Gal(L/F)` with values in `k` that is not trivial on the stabilizer of any infinite
place above a real place of `F` has multiplicity `r₂(F)` in `k ⊗[ℤ] (𝓞 L)ˣ`. -/
theorem finrank_charEigenspace_units_eq_nrComplexPlaces_of_not_exists_isPrimitiveRoot
    (hp : p.Prime) (hroot : ¬ ∃ ζ : L, IsPrimitiveRoot ζ p) (hG : ¬ p ∣ finrank F L)
    {χ : Gal(L/F) →* kˣ} (hχ : χ ≠ 1)
    (hodd : ∀ w : InfinitePlace L, (w.comap (algebraMap F L)).IsReal →
      ¬ MulAction.stabilizer Gal(L/F) w ≤ χ.ker) :
    finrank k (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      nrComplexPlaces F := by
  rw [finrank_charEigenspace_units_of_not_exists_isPrimitiveRoot hp hroot
      (by rwa [IsGalois.card_aut_eq_finrank]) χ hχ,
    finrank_charEigenspace_ofMulAction_infinitePlace_eq_nrComplexPlaces hodd]

end Odd

end TauCeti.NumberField.Units

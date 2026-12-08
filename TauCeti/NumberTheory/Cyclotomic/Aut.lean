/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Order and cyclicity of a cyclotomic Galois group, and embeddings of cyclotomic extensions

For an `n`-th cyclotomic extension `L / K` whose cyclotomic polynomial `Φ_n` is irreducible over
`K`, the Galois group has exactly `φ n` elements. Over any base, the Galois group embeds in the unit
group `(ZMod n)ˣ` through the action on a primitive `n`-th root of unity, so it is cyclic whenever
`(ZMod n)ˣ` is — for instance whenever `n` is a power of an odd prime. When `Φ_n` is irreducible, a
primitive `n`-th root of unity in `L` is sent to any primitive `n`-th root of unity in a domain
containing `K` by exactly one `K`-algebra map.

## Main results

* `IsCyclotomicExtension.card_aut_eq_totient`: `#Gal(L / K) = φ n` when `Φ_n` is irreducible.
* `IsCyclotomicExtension.isCyclic_aut`: the group is cyclic when `(ZMod n)ˣ` is.
* `IsCyclotomicExtension.autEquivPow_symm_inv_unitOfCoprime_apply`: the inverse of the
  arithmetic Frobenius `x ↦ x ^ ℓ` raises `n`-th roots of unity to the power `(ℓ⁻¹ : ZMod n).val`.
* `IsCyclotomicExtension.neZero_of_nontrivial_aut`: a nontrivial Galois group forces `n ≠ 0`.
* `IsCyclotomicExtension.algebraMap_autEquivPow_symm_unitsMap_apply`: for `F ⊆ K ⊆ L` of levels
  `m ∣ n`, the automorphism of `L` given by `t ∈ (ZMod n)ˣ` restricts to the one of `K` given by
  `t` modulo `m`.
* `IsPrimitiveRoot.existsUnique_algHom_apply_eq`: exactly one `K`-algebra map sends a given
  primitive root to any other when `Φ_n` is irreducible.
* `IsPrimitiveRoot.autToPow_surjective`: when `Φ_n` is irreducible over `K`, the cyclotomic
  character of any normal extension of `K` containing a primitive `n`-th root of unity is
  surjective.

## Implementation notes

`Nat.card` is used rather than `Fintype.card` so that no finiteness instance is demanded of the
caller; the finiteness is supplied locally (irreducibility of `Φ_n` forces `n ≠ 0`).

## References

The Birkbeck--Brasca Chebotarev development,
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0),
performs the `φ n` count inline over `ℚ` on branch `development` at commit
`8575c9df1ae0a61120ab5c964c7911414254bec7`. In `CebotarevDensity/Main.lean` it sets
`E := IsCyclotomicExtension.autEquivPow L hirr` and rewrites with `Nat.card_congr E.toEquiv`,
`Nat.card_eq_fintype_card` and `ZMod.card_units_eq_totient`, as a step inside the consumer of
`chebotarev_cyclotomic` rather than as a named result. `card_aut_eq_totient` is that step named and
stated over an arbitrary base field. `isCyclic_aut` does not appear in the source.
-/

public section

open Polynomial

namespace IsCyclotomicExtension

/-- **A nontrivial cyclotomic Galois group has nonzero level.** At level `0` the algebra map
`A → B` is surjective, so the identity is the only `A`-algebra automorphism of `B`. -/
theorem neZero_of_nontrivial_aut {n : ℕ} (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [IsCyclotomicExtension {n} A B] [Nontrivial (B ≃ₐ[A] B)] : NeZero n := by
  refine ⟨?_⟩
  rintro rfl
  have : Subsingleton (Subalgebra A B) := subsingleton_of_bot_eq_top <|
    (Algebra.surjective_algebraMap_iff.mp
      (isCyclotomicExtension_zero_iff.mp ‹_›)).symm
  exact not_nontrivial (B ≃ₐ[A] B) ‹_›

variable {n : ℕ} (K : Type*) [Field K] (L : Type*) [CommRing L] [IsDomain L]
  [Algebra K L] [IsCyclotomicExtension {n} K L]

/-- **The order of a cyclotomic Galois group.** If `Φ_n` is irreducible over `K` then the Galois
group of an `n`-th cyclotomic extension of `K` has exactly `φ n` elements.

At a prime `q` this reads `q - 1`, via `Nat.totient_prime`. -/
theorem card_aut_eq_totient (h : Irreducible (cyclotomic n K)) :
    Nat.card Gal(L/K) = n.totient := by
  have : NeZero n := ⟨ne_zero_of_irreducible_cyclotomic h⟩
  rw [Nat.card_congr (autEquivPow L h).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-- The inverse of the arithmetic Frobenius `σ_ℓ : x ↦ x ^ ℓ`, the image of
`(ZMod.unitOfCoprime ℓ hcop)⁻¹` under `(autEquivPow L h).symm`, raises `n`-th roots of
unity to the power `(ℓ⁻¹ : ZMod n).val`. -/
theorem autEquivPow_symm_inv_unitOfCoprime_apply [NeZero n] (h : Irreducible (cyclotomic n K))
    {ℓ : ℕ} (hcop : ℓ.Coprime n) {x : L} (hx : x ^ n = 1) :
    (autEquivPow L h).symm (ZMod.unitOfCoprime ℓ hcop)⁻¹ x = x ^ ((ℓ : ZMod n)⁻¹).val := by
  rw [autEquivPow_apply_of_pow_eq_one L h _ hx, MulEquiv.apply_symm_apply, ← ZMod.inv_coe_unit,
    ZMod.coe_unitOfCoprime]

/-- **A cyclotomic Galois group is cyclic when the unit group is.** The hypothesis holds at every
power of an odd prime, where it is `ZMod.isCyclic_units_of_prime_pow`. -/
theorem isCyclic_aut [IsCyclic (ZMod n)ˣ] : IsCyclic Gal(L/K) := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- `L` is generated over `K` by `K` itself, so the Galois group is trivial
    have hsurj := isCyclotomicExtension_zero_iff.1 ‹IsCyclotomicExtension {0} K L›
    have : Subsingleton (Subalgebra K L) :=
      subsingleton_of_bot_eq_top (Algebra.surjective_algebraMap_iff.1 hsurj).symm
    infer_instance
  · have : NeZero n := ⟨hn⟩
    exact isCyclic_of_injective _ ((zeta_spec n K L).autToPow_injective K)

/-- **The Galois action on roots of unity is compatible with restriction.** Let `K ⊆ L` be `m`-th
and `n`-th cyclotomic extensions of `F` with `m ∣ n`, over which `Φ_m` and `Φ_n` are irreducible.
The automorphism of `L` acting on `n`-th roots of unity through `t ∈ (ZMod n)ˣ` restricts on `K`
to the automorphism acting on `m`-th roots of unity through the reduction of `t` modulo `m`. -/
theorem algebraMap_autEquivPow_symm_unitsMap_apply {F K L : Type*} [Field F] [CommRing K]
    [IsDomain K] [CommRing L] [IsDomain L] [Algebra F K] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {m n : ℕ} [NeZero m] [NeZero n] [IsCyclotomicExtension {m} F K]
    [IsCyclotomicExtension {n} F L] (hK : Irreducible (cyclotomic m F))
    (hL : Irreducible (cyclotomic n F)) (hmn : m ∣ n) (t : (ZMod n)ˣ) (x : K) :
    algebraMap K L ((autEquivPow K hK).symm (ZMod.unitsMap hmn t) x) =
      (autEquivPow L hL).symm t (algebraMap K L x) := by
  -- Both sides are `F`-algebra maps `K → L`, so it suffices to compare them on `m`-th roots of
  -- unity, which generate `K`.
  suffices h : (IsScalarTower.toAlgHom F K L).comp
      ((autEquivPow K hK).symm (ZMod.unitsMap hmn t)).toAlgHom =
      ((autEquivPow L hL).symm t).toAlgHom.comp (IsScalarTower.toAlgHom F K L) from
    AlgHom.congr_fun h x
  refine AlgHom.ext_of_adjoin_eq_top ((iff_adjoin_eq_top {m} F K).1 ‹_›).2 ?_
  rintro b ⟨k, hk, -, hb⟩
  rw [Set.mem_singleton_iff] at hk
  rw [hk] at hb
  have hbm : algebraMap K L b ^ m = 1 := by rw [← map_pow, hb, map_one]
  have hbn : algebraMap K L b ^ n = 1 := by
    obtain ⟨c, rfl⟩ := hmn
    rw [pow_mul, hbm, one_pow]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.coe_toAlgHom']
  rw [autEquivPow_apply_of_pow_eq_one K hK _ hb, autEquivPow_apply_of_pow_eq_one L hL _ hbn,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, map_pow]
  refine pow_eq_pow_of_modEq ?_ hbm
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_val, ZMod.unitsMap_val]

/-- A cyclotomic automorphism sends an `n`th root of unity to its `a`th power for any
integer representative `a` of the automorphism's residue class. -/
theorem autEquivPow_symm_apply_eq_zpow [NeZero n] {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsCyclotomicExtension {n} K L] (h : Irreducible (cyclotomic n K))
    {u : (ZMod n)ˣ} {a : ℤ} (hu : (u : ZMod n) = a) {ζ : L} (hζ : ζ ^ n = 1) :
    (autEquivPow L h).symm u ζ = ζ ^ a := by
  rw [autEquivPow_apply_of_pow_eq_one L h _ hζ, MulEquiv.apply_symm_apply, ← zpow_natCast]
  apply TauCeti.zpow_eq_zpow_of_modEq hζ
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hu

end IsCyclotomicExtension

namespace IsPrimitiveRoot

variable {n : ℕ} {K : Type*} [Field K] {L : Type*} [CommRing L] [IsDomain L]
  [Algebra K L] [IsCyclotomicExtension {n} K L] {ζ : L}

/-- If `Φ_n` is irreducible over `K`, a primitive `n`-th root of unity in an `n`-th cyclotomic
extension of `K` is sent to any given primitive `n`-th root of unity in a domain containing `K` by
exactly one `K`-algebra map. -/
theorem existsUnique_algHom_apply_eq (hζ : IsPrimitiveRoot ζ n)
    (hirr : Irreducible (cyclotomic n K)) {C : Type*} [CommRing C] [IsDomain C] [Algebra K C]
    {ω : C} (hω : IsPrimitiveRoot ω n) : ∃! ι : L →ₐ[K] C, ι ζ = ω := by
  have : NeZero n := ⟨ne_zero_of_irreducible_cyclotomic hirr⟩
  simpa only [Subtype.ext_iff, embeddingsEquivPrimitiveRoots_apply_coe] using
    (hζ.embeddingsEquivPrimitiveRoots C hirr).bijective.existsUnique
      ⟨ω, (mem_primitiveRoots (NeZero.pos n)).mpr hω⟩

open IntermediateField in
/-- **The cyclotomic character of a normal extension is surjective.** Let `M / K` be a normal
extension containing a primitive `n`-th root of unity `ζ`, with `Φ_n` irreducible over `K`. Then
every unit `u` modulo `n` is the cyclotomic character of some automorphism of `M / K`, which
raises `ζ` to the power `u`. The extension `M / K` need not be finite: over `ℚ` this applies to
an algebraic closure of `ℚ`. -/
theorem autToPow_surjective [NeZero n] {M : Type*} [Field M] [Algebra K M] [Normal K M]
    {ζ : M} (hζ : IsPrimitiveRoot ζ n) (hirr : Irreducible (cyclotomic n K)) :
    Function.Surjective (hζ.autToPow K) := by
  intro u
  -- Realise `u` on the cyclotomic subextension `K(ζ)`, then extend to `M` by normality.
  have : IsCyclotomicExtension {n} K K⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension K
  have : FiniteDimensional K K⟮ζ⟯ := IsCyclotomicExtension.finiteDimensional {n} K K⟮ζ⟯
  let ζ' : K⟮ζ⟯ := ⟨ζ, mem_adjoin_simple_self K ζ⟩
  have hζ' : IsPrimitiveRoot ζ' n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have hcard : Nat.card Gal(K⟮ζ⟯/K) = Nat.card (ZMod n)ˣ := by
    rw [IsCyclotomicExtension.card_aut_eq_totient K K⟮ζ⟯ hirr, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hζ'.autToPow_injective K, hcard⟩).surjective u
  refine ⟨g.liftNormal M, Units.ext ?_⟩
  rw [← ZMod.natCast_zmod_val (u : ZMod n), hζ.coe_autToPow_eq_natCast_iff, ← hg]
  have h := g.liftNormal_commutes M ζ'
  rw [← hζ'.autToPow_spec K g, map_pow] at h
  exact h

end IsPrimitiveRoot

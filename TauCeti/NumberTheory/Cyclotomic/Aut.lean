/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.NumberTheory.Cyclotomic.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# Order and cyclicity of a cyclotomic Galois group, and embeddings of cyclotomic extensions

For an `n`-th cyclotomic extension `L / K` whose cyclotomic polynomial `Φ_n` is irreducible over
`K`, the Galois group has exactly `φ n` elements. Over any base, the Galois group embeds in the unit
group `(ZMod n)ˣ` through the action on a primitive `n`-th root of unity, so it is cyclic whenever
`(ZMod n)ˣ` is — for instance whenever `n` is a power of an odd prime. When `Φ_n` is irreducible, a
primitive `n`-th root of unity in `L` is sent to any primitive `n`-th root of unity in a domain
containing `K` by exactly one `K`-algebra map. This and the resulting conjugacy of the primitive
`n`-th roots of unity need only a base ring `R` such that `Φ_n` is irreducible over an integrally
closed domain containing `R`, for example any subring `R` of `ℚ`, such as `ℤ[1/3]`.

At a two-power level `2 ^ ν` the image of the Galois group in `(ZMod (2 ^ ν))ˣ` is noncyclic
exactly when it contains `-1`, the class of the automorphisms inverting the roots of unity, and
has more than two elements. Cyclicity passes to lower levels and to larger base fields, so in
positive characteristic, where it holds over the prime field, every cyclotomic Galois group is
cyclic. Over a field `F`, an automorphism inverting the `n`-th roots of unity exists exactly when a
primitive `n`-th root of unity is conjugate over `F` to its inverse.

## Main results

* `IsCyclotomicExtension.card_aut_eq_totient`: `#Gal(L / K) = φ n` when `Φ_n` is irreducible.
* `IsCyclotomicExtension.finrank_dvd_totient`: `[L : K]` divides `φ n` over any base, and
  `IsCyclotomicExtension.not_dvd_finrank`: it is not divisible by `n` if `n > 1`.
* `IsCyclotomicExtension.isCyclic_aut`: the group is cyclic when `(ZMod n)ˣ` is.
* `IsCyclotomicExtension.autEquivPow_symm_inv_unitOfCoprime_apply`: the inverse of the
  arithmetic Frobenius `x ↦ x ^ ℓ` raises `n`-th roots of unity to the power `(ℓ⁻¹ : ZMod n).val`.
* `IsCyclotomicExtension.neZero_of_nontrivial_aut`: a nontrivial Galois group forces `n ≠ 0`.
* `IsCyclotomicExtension.algebraMap_autEquivPow_symm_unitsMap_apply`: for `F ⊆ K ⊆ L` of levels
  `m ∣ n`, the automorphism of `L` given by `t ∈ (ZMod n)ˣ` restricts to the one of `K` given by
  `t` modulo `m`.
* `IsPrimitiveRoot.existsUnique_algHom_apply_eq`: exactly one algebra map sends a given
  primitive root to any other when `Φ_n` is irreducible.
* `IsPrimitiveRoot.existsUnique_algEquiv_apply_eq`: between two `n`-th cyclotomic extensions,
  that map is an isomorphism. In particular the automorphisms act simply transitively on the
  primitive `n`-th roots of unity.
* `IsCyclotomicExtension.not_isCyclic_aut_two_pow_iff`: at level `2 ^ ν` the Galois group is
  noncyclic exactly when it inverts the roots of unity and has more than two elements.
* `IsCyclotomicExtension.isCyclic_aut_of_dvd`,
  `IsCyclotomicExtension.isCyclic_aut_of_isCyclic_aut`: cyclicity passes to lower levels and to
  extensions of the base.
* `IsCyclotomicExtension.exists_injective_monoidHom_aut`: for an extension `E / F`, the Galois group
  at level `n` over `E` embeds in the one over `F`.
* `IsCyclotomicExtension.isCyclic_aut_of_charP`: in positive characteristic every cyclotomic Galois
  group is cyclic.
* `IsCyclotomicExtension.exists_surjective_restrict_of_isPrimitiveRoot`: restriction maps the Galois
  group of a normal extension containing a primitive `n`-th root of unity onto that at level `n`.
* `IsCyclotomicExtension.zpow_apply_eq_self_of_exponent_aut_dvd`,
  `IsCyclotomicExtension.exponent_aut_dvd_iff`: the exponent of the Galois group at level `n`
  divides `i` exactly when the `i`-th powers of automorphisms fix the `n`-th roots of unity.
* `IsCyclotomicExtension.exists_surjective_restrict_of_dvd`: for `n ∣ m`, restriction maps the
  Galois group at level `m` onto that at level `n`.
* `IsCyclotomicExtension.exists_apply_eq_inv_of_dvd`: an automorphism inverting the `m`-th roots
  of unity gives one inverting the `n`-th roots of unity for every `n ∣ m`.
* `IsPrimitiveRoot.exists_apply_eq_inv_iff_aeval_inv`: some automorphism inverts the `n`-th roots of
  unity exactly when `ζ⁻¹` is a root of the minimal polynomial of a primitive `n`-th root `ζ`.
* `IsPrimitiveRoot.autToPow_surjective`: when `Φ_n` is irreducible over `K`, the cyclotomic
  character of any normal extension of `K` containing a primitive `n`-th root of unity is
  surjective.
* `IsPrimitiveRoot.span_range_autToPow_sub_one_eq_top`: if `1` is the only `n`-th root of unity in
  `K`, the differences `χ(σ) - 1`, for the cyclotomic character `χ`, generate the unit ideal;
  `IsPrimitiveRoot.span_range_inv_autToPow_sub_one_eq_top`: so do the differences `χ⁻¹(σ) - 1`.
* `IsPrimitiveRoot.nontrivial_aut_of_not_exists_isPrimitiveRoot`: a Galois extension that acquires
  a primitive `n`-th root of unity has a nontrivial Galois group.
* `IsCyclotomicExtension.nontrivial_aut_iff_not_exists_isPrimitiveRoot`: an `n`-th cyclotomic
  extension has a nontrivial Galois group exactly when the base has no primitive `n`-th root of
  unity.
* `IsPrimitiveRoot.inv_autToPow_eq_autToPow_iff`: for an `n`-th cyclotomic extension whose base has
  no primitive `n`-th root of unity, with `(ZMod n)ˣ` cyclic, the cyclotomic character is its own
  inverse exactly when the extension is quadratic.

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

/-- **The degree of an `n`-th cyclotomic extension divides `φ n`**, as its Galois group embeds in
`(ZMod n)ˣ`. -/
theorem finrank_dvd_totient (L : Type*) [Field L] [Algebra K L] [IsCyclotomicExtension {n} K L] :
    Module.finrank K L ∣ n.totient := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : NeZero n := ⟨hn⟩
  have : IsGalois K L := isGalois {n} K L
  have : FiniteDimensional K L := finiteDimensional {n} K L
  rw [← IsGalois.card_aut_eq_finrank, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_dvd_of_injective _ ((zeta_spec n K L).autToPow_injective K)

/-- **The degree of an `n`-th cyclotomic extension is not divisible by `n`** for `n > 1`, over any
base, as it divides `φ n < n`. In particular, for a prime `n` the degree is prime to `n`. -/
theorem not_dvd_finrank (hn : 1 < n) (L : Type*) [Field L] [Algebra K L]
    [IsCyclotomicExtension {n} K L] : ¬ n ∣ Module.finrank K L := fun h ↦
  Nat.not_dvd_of_pos_of_lt (Nat.totient_pos.2 (one_pos.trans hn)) (Nat.totient_lt n hn)
    (h.trans (finrank_dvd_totient K L))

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

section Conjugate

variable {n : ℕ} {R F L : Type*} [CommRing R] [CommRing F] [IsDomain F] [IsIntegrallyClosed F]
  [Algebra R F] [FaithfulSMul R F] [CommRing L] [IsDomain L] [Algebra R L] [FaithfulSMul R L]
  [IsCyclotomicExtension {n} R L] {ζ : L}

variable (R) in
/-- Let `Φ_n` be irreducible over an integrally closed domain `F` containing `R`, for example over
`R` itself if it is a field. Then a primitive `n`-th root of unity in an `n`-th cyclotomic extension
`L` of `R`, a domain containing `R`, is sent to any given primitive `n`-th root of unity in an
`R`-algebra that is a domain by exactly one `R`-algebra map. -/
theorem existsUnique_algHom_apply_eq (hζ : IsPrimitiveRoot ζ n)
    (hirr : Irreducible (cyclotomic n F)) {C : Type*} [CommRing C] [IsDomain C] [Algebra R C]
    {ω : C} (hω : IsPrimitiveRoot ω n) : ∃! ι : L →ₐ[R] C, ι ζ = ω := by
  have : NeZero n := ⟨ne_zero_of_irreducible_cyclotomic hirr⟩
  refine ⟨((AdjoinRoot.algHomEquiv C (cyclotomic n R)).symm ⟨ω, hω.aeval_cyclotomic⟩).comp
    (hζ.adjoinRootCyclotomicEquiv R hirr).symm.toAlgHom, by simp, fun ι hι ↦ ?_⟩
  refine AlgHom.ext_of_adjoin_eq_top
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := R) hζ) ?_
  simp [hι]

variable (R) in
/-- **The primitive `n`-th roots of unity are conjugate.** Let `Φ_n` be irreducible over an
integrally closed domain containing `R`, and let `L` and `L'` be `n`-th cyclotomic extensions of
`R`, domains containing `R`. For primitive `n`-th roots of unity `ζ ∈ L` and `ω ∈ L'`, exactly one
`R`-algebra isomorphism `L ≃ₐ[R] L'` sends `ζ` to `ω`. For `L = L'`, the `R`-algebra automorphisms
of `L` act simply transitively on the primitive `n`-th roots of unity. -/
theorem existsUnique_algEquiv_apply_eq (hζ : IsPrimitiveRoot ζ n)
    (hirr : Irreducible (cyclotomic n F)) {L' : Type*} [CommRing L'] [IsDomain L'] [Algebra R L']
    [FaithfulSMul R L'] [IsCyclotomicExtension {n} R L'] {ω : L'} (hω : IsPrimitiveRoot ω n) :
    ∃! σ : L ≃ₐ[R] L', σ ζ = ω := by
  let e := (hζ.adjoinRootCyclotomicEquiv R hirr).symm.trans
    (hω.adjoinRootCyclotomicEquiv R hirr)
  have he : e ζ = ω := by simp [e]
  exact ⟨e, he, fun σ hσ ↦ AlgEquiv.coe_toAlgHom_injective <|
    (hζ.existsUnique_algHom_apply_eq R hirr hω).unique hσ he⟩

end Conjugate

variable {n : ℕ} {K : Type*} [Field K]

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

/-- **The cyclotomic character modulo `n` when `K` has no roots of unity.** Let `M / K` be a Galois
extension containing a primitive `n`-th root of unity `ζ`, and suppose that `1` is the only `n`-th
root of unity in `K`. Then the differences `χ(σ) - 1`, for `χ` the character by which `Gal(M / K)`
acts on `ζ`, generate the unit ideal of `ZMod n`. There need not be a single `σ` with `χ(σ) - 1`
invertible: take `n = 105` and let `χ` have as image the four classes congruent to `±1` modulo `3`,
`5` and `7` with an even number of signs `-1`. -/
theorem span_range_autToPow_sub_one_eq_top [NeZero n] {M : Type*} [Field M] [Algebra K M]
    [IsGalois K M] {ζ : M} (hζ : IsPrimitiveRoot ζ n)
    (hF : ∀ a : K, a ^ n = 1 → a = 1) :
    Ideal.span (Set.range fun σ : Gal(M/K) => (hζ.autToPow K σ : ZMod n) - 1) = ⊤ := by
  have : IsPrincipalIdealRing (ZMod n) :=
    .of_surjective (Int.castRingHom (ZMod n)) ZMod.intCast_surjective
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal
    (Ideal.span (Set.range fun σ : Gal(M/K) => (hζ.autToPow K σ : ZMod n) - 1))
  -- `c = n / gcd(d, n)` kills the ideal, so `ζ ^ c` is fixed by the Galois group.
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right d.val n
  have hcd : (c : ZMod n) * d = 0 := by
    obtain ⟨e, he⟩ := Nat.gcd_dvd_left d.val n
    rw [← ZMod.natCast_zmod_val d, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, he]
    exact ⟨e, by rw [← mul_assoc, mul_comm c, ← hc]⟩
  have hfix (σ : Gal(M/K)) : σ (ζ ^ c) = ζ ^ c := by
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1
      (hd.le (Ideal.subset_span ⟨σ, rfl⟩))
    rw [map_pow, ← hζ.autToPow_spec K σ, ← pow_mul]
    refine pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_) hζ.pow_eq_one
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    linear_combination (-c : ZMod n) * he + e * hcd
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hfix
  have ha1 : a = 1 := hF a <| (algebraMap K M).injective <| by
    rw [map_pow, ha, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
  have hnc : n ∣ c := (hζ.pow_eq_one_iff_dvd c).1 <| by rw [← ha, ha1, map_one]
  have hc0 : c ≠ 0 := by rintro rfl; exact NeZero.ne n (by simpa using hc)
  have hgcd : d.val.gcd n = 1 := Nat.dvd_one.1 <| Nat.dvd_of_mul_dvd_mul_right
    (Nat.pos_of_ne_zero hc0) (by rwa [← hc, one_mul])
  rw [hd]
  exact Ideal.span_singleton_eq_top.2 <| by
    rw [← ZMod.natCast_zmod_val d]
    exact (ZMod.isUnit_iff_coprime _ _).2 hgcd

/-- **The inverse cyclotomic character of a field without `n`-th roots of unity.** Let `M / K` be a
Galois extension containing a primitive `n`-th root of unity `ζ`, and suppose that `1` is the only
`n`-th root of unity in `K`. Then the differences `χ⁻¹(σ) - 1`, for `σ ∈ Gal(M / K)` and `χ` the
character by which it acts on `ζ`, generate the unit ideal of `ZMod n`. -/
theorem span_range_inv_autToPow_sub_one_eq_top [NeZero n] {M : Type*} [Field M] [Algebra K M]
    [IsGalois K M] {ζ : M} (hζ : IsPrimitiveRoot ζ n)
    (hF : ∀ a : K, a ^ n = 1 → a = 1) :
    Ideal.span (Set.range fun σ : Gal(M/K) =>
      (((hζ.autToPow K)⁻¹ σ : (ZMod n)ˣ) : ZMod n) - 1) = ⊤ := by
  rw [← hζ.span_range_autToPow_sub_one_eq_top hF, ← (Equiv.inv Gal(M/K)).surjective.range_comp]
  simp [Function.comp_def]

end IsPrimitiveRoot

/-! ### Automorphisms inverting the roots of unity -/

namespace IsCyclotomicExtension

variable (F : Type*) [Field F]

/-- **Restriction to the roots of unity.** Let `K` be a normal extension of `F` containing a
primitive `n`-th root of unity. An `n`-th cyclotomic extension `L` of `F` embeds in `K`, and
restriction along the embedding maps `Gal(K / F)` onto `Gal(L / F)`. -/
theorem exists_surjective_restrict_of_isPrimitiveRoot {n : ℕ} {K : Type*} [Field K]
    [Algebra F K] [Normal F K] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (L : Type*) [Field L] [Algebra F L] [IsCyclotomicExtension {n} F L] :
    ∃ (ι : L →ₐ[F] K) (r : Gal(K/F) →* Gal(L/F)), Function.Surjective r ∧
      ∀ σ x, ι (r σ x) = σ (ι x) := by
  -- The `n`-th roots of unity of `K` generate a copy of `L` inside `K`; restrict along it.
  obtain ⟨e⟩ := nonempty_algEquiv_adjoin_of_exists_isPrimitiveRoot {n} F L K
    fun _ hm _ ↦ ⟨ζ, Set.mem_singleton_iff.1 hm ▸ hζ⟩
  have : IsGalois F L := isGalois {n} F L
  let ι : L →ₐ[F] K := (IntermediateField.val _).comp e.toAlgHom
  exact ⟨ι, ι.restrictNormalHom, ι.restrictNormalHom_surjective, ι.restrictNormalHom_commutes⟩

/-- **Restriction between levels.** For `n ∣ m`, an `n`-th cyclotomic extension `L` of `F` embeds
in an `m`-th one `L'`, and restriction along the embedding maps `Gal(L' / F)` onto `Gal(L / F)`. -/
theorem exists_surjective_restrict_of_dvd {n m : ℕ} [NeZero m] (hnm : n ∣ m)
    (L' : Type*) [Field L'] [Algebra F L'] [IsCyclotomicExtension {m} F L']
    (L : Type*) [Field L] [Algebra F L] [IsCyclotomicExtension {n} F L] :
    ∃ (ι : L →ₐ[F] L') (r : Gal(L'/F) →* Gal(L/F)), Function.Surjective r ∧
      ∀ σ x, ι (r σ x) = σ (ι x) := by
  obtain ⟨k, rfl⟩ := hnm
  have : IsGalois F L' := isGalois {n * k} F L'
  exact exists_surjective_restrict_of_isPrimitiveRoot F
    ((zeta_spec (n * k) F L').pow (NeZero.pos _) (mul_comm n k)) L

/-- Let `L` be an `n`-th cyclotomic extension of `F`. If the exponent of `Gal(L / F)` divides `i`,
then the `i`-th power of every automorphism of every extension `K` of `F` fixes the `n`-th roots of
unity of `K`. -/
theorem zpow_apply_eq_self_of_exponent_aut_dvd {n : ℕ} [NeZero n] (L : Type*) [Field L]
    [Algebra F L] [IsCyclotomicExtension {n} F L] {i : ℤ}
    (h : (Monoid.exponent Gal(L/F) : ℤ) ∣ i) {K : Type*} [Field K] [Algebra F K] (σ : Gal(K/F))
    {x : K} (hx : x ^ n = 1) : (σ ^ i) x = x := by
  have hn : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hx
  have : NeZero (orderOf x) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hn⟩
  -- The restriction of `σ` to `M = F(x)` lies in a quotient of `Gal(L / F)`.
  let M := IntermediateField.adjoin F {x}
  have : IsCyclotomicExtension {orderOf x} F M :=
    (IsPrimitiveRoot.orderOf x).intermediateField_adjoin_isCyclotomicExtension F
  have : IsGalois F M := isGalois {orderOf x} F M
  obtain ⟨-, r, hr, -⟩ := exists_surjective_restrict_of_dvd F hn L M
  obtain ⟨τ, hτ⟩ := hr (M.val.restrictNormalHom σ)
  have hσ := M.val.restrictNormalHom_commutes (σ ^ i)
    ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  rw [map_zpow, ← hτ, ← map_zpow, Group.exponent_dvd_iff_forall_zpow_eq_one.1 h, map_one] at hσ
  exact hσ.symm

/-- **The exponent of a cyclotomic Galois group.** Let `K` be a normal extension of `F` containing a
primitive `n`-th root of unity `ζ`, and let `L` be an `n`-th cyclotomic extension of `F`. The
exponent of `Gal(L / F)` divides `i` exactly when the `i`-th powers of the automorphisms of `K / F`
fix `ζ`. -/
theorem exponent_aut_dvd_iff {n : ℕ} [NeZero n] {K : Type*} [Field K] [Algebra F K] [Normal F K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (L : Type*) [Field L] [Algebra F L]
    [IsCyclotomicExtension {n} F L] {i : ℤ} :
    (Monoid.exponent Gal(L/F) : ℤ) ∣ i ↔ ∀ σ : Gal(K/F), (σ ^ i) ζ = ζ := by
  refine ⟨fun h σ ↦ zpow_apply_eq_self_of_exponent_aut_dvd F L h σ hζ.pow_eq_one, fun h ↦ ?_⟩
  obtain ⟨ι, r, hr, hι⟩ := exists_surjective_restrict_of_isPrimitiveRoot F hζ L
  rw [Group.exponent_dvd_iff_forall_zpow_eq_one, hr.forall]
  intro σ
  -- The image in `K` of a primitive `n`-th root of unity of `L` is a power of `ζ`.
  have hξ := zeta_spec n F L
  have hinj : Function.Injective ι := ι.injective
  obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one (hξ.map_of_injective hinj).pow_eq_one
  rw [← map_zpow, ← (hξ.autToPow_injective F).eq_iff, map_one, hξ.autToPow_eq_one_iff]
  exact hinj (by rw [hι, ← hk, map_pow, h σ])

/-- **Inversion descends in level.** For `n ∣ m`, if an automorphism of an `m`-th cyclotomic
extension of `F` inverts the `m`-th roots of unity, then some automorphism of any `n`-th cyclotomic
extension of `F` inverts the `n`-th roots of unity. For `n = m` this transfers the property between
two models of the same cyclotomic extension. -/
theorem exists_apply_eq_inv_of_dvd {n m : ℕ} [NeZero m] (hnm : n ∣ m)
    (L' : Type*) [Field L'] [Algebra F L'] [IsCyclotomicExtension {m} F L']
    (L : Type*) [Field L] [Algebra F L] [IsCyclotomicExtension {n} F L]
    (h : ∃ σ : Gal(L'/F), ∀ x : L', x ^ m = 1 → σ x = x⁻¹) :
    ∃ σ : Gal(L/F), ∀ x : L, x ^ n = 1 → σ x = x⁻¹ := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨ι, r, -, hr⟩ := exists_surjective_restrict_of_dvd F hnm L' L
  refine ⟨r σ, fun x hx ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hnm
  have h := hr σ x
  rw [hσ _ (by rw [pow_mul, ← map_pow, hx, map_one, one_pow]), ← map_inv₀] at h
  exact ι.toRingHom.injective h

/-- **Cyclicity descends in level.** For `n ∣ m`, the Galois group of an `n`-th cyclotomic
extension of `F` is a quotient of that of an `m`-th one, so it is cyclic when the latter is. -/
theorem isCyclic_aut_of_dvd {n m : ℕ} [NeZero m] (hnm : n ∣ m)
    (L' : Type*) [Field L'] [Algebra F L'] [IsCyclotomicExtension {m} F L']
    (L : Type*) [Field L] [Algebra F L] [IsCyclotomicExtension {n} F L]
    [IsCyclic Gal(L'/F)] : IsCyclic Gal(L/F) := by
  obtain ⟨-, r, hr, -⟩ := exists_surjective_restrict_of_dvd F hnm L' L
  exact isCyclic_of_surjective r hr

/-- **Noncyclic Galois groups at two-power levels.** The Galois group of a `2 ^ ν`-th cyclotomic
extension of `F` is noncyclic exactly when some automorphism inverts the `2 ^ ν`-th roots of unity
and the group has more than two elements. -/
theorem not_isCyclic_aut_two_pow_iff {ν : ℕ} (L : Type*) [Field L] [Algebra F L]
    [IsCyclotomicExtension {2 ^ ν} F L] :
    ¬ IsCyclic Gal(L/F) ↔ (∃ σ : Gal(L/F), ∀ x : L, x ^ 2 ^ ν = 1 → σ x = x⁻¹) ∧
      2 < Nat.card Gal(L/F) := by
  have hζ := zeta_spec (2 ^ ν) F L
  -- Through the action on `ζ`, the Galois group is a subgroup of `(ZMod (2 ^ ν))ˣ`.
  let e := MonoidHom.ofInjective (hζ.autToPow_injective F)
  have key : (∃ σ : Gal(L/F), ∀ x : L, x ^ 2 ^ ν = 1 → σ x = x⁻¹) ↔
      -1 ∈ (hζ.autToPow F).range := by
    simp only [hζ.forall_apply_eq_inv_iff, MonoidHom.mem_range, hζ.autToPow_eq_neg_one_iff]
  rw [key, e.isCyclic, Nat.card_congr e.toEquiv]
  exact ⟨fun h ↦ ⟨by_contra fun h1 ↦ h (TauCeti.ZMod.isCyclic_of_neg_one_notMem_units_two_pow h1),
    by_contra fun h2 ↦ h (TauCeti.isCyclic_of_natCard_le_two (not_lt.1 h2))⟩,
    fun ⟨h1, h2⟩ h ↦ (TauCeti.ZMod.natCard_le_two_of_neg_one_mem_units_two_pow h1).not_gt h2⟩

/-- **Cyclotomic Galois groups embed under extension of the base.** Let `E` be an extension of `F`.
The Galois group of an `n`-th cyclotomic extension of `E` embeds in that of an `n`-th cyclotomic
extension of `F`. -/
theorem exists_injective_monoidHom_aut {n : ℕ} (E : Type*) [Field E] [Algebra F E]
    (LE : Type*) [Field LE] [Algebra E LE] [IsCyclotomicExtension {n} E LE]
    (L : Type*) [Field L] [Algebra F L] [IsCyclotomicExtension {n} F L] :
    ∃ r : Gal(LE/E) →* Gal(L/F), Function.Injective r := by
  -- Restrict to the subfield of `LE` generated over `F` by the `n`-th roots of unity, a copy of
  -- `L`.
  let _ : Algebra F LE := ((algebraMap E LE).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E LE := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rcases subsingleton_or_nontrivial Gal(LE/E) with h | h
  · exact ⟨1, Function.injective_of_subsingleton _⟩
  have : NeZero n := neZero_of_nontrivial_aut E LE
  have hζ := zeta_spec n E LE
  let M := IntermediateField.adjoin F {zeta n E LE}
  have : IsCyclotomicExtension {n} F M := hζ.intermediateField_adjoin_isCyclotomicExtension F
  have : IsGalois F M := isGalois {n} F M
  let e := algEquiv {n} F M L
  refine ⟨(AlgEquiv.autCongr e).toMonoidHom.comp
    ((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom F)), ?_⟩
  rw [MonoidHom.coe_comp, MonoidHom.coe_comp]
  refine (AlgEquiv.autCongr e).injective.comp fun σ τ hστ ↦ ?_
  -- Automorphisms of `LE / E` agreeing on `ζ` are equal.
  refine algEquiv_eq_of_apply_eq (S := {n}) (H := ?_)
  rintro _ rfl -
  refine ⟨_, hζ, ?_⟩
  simpa [AlgEquiv.restrictNormalHom_apply] using congrArg (fun ρ : Gal(M/F) ↦
    (ρ ⟨_, IntermediateField.mem_adjoin_simple_self F _⟩ : LE)) hστ

/-- **Cyclicity passes to extensions of the base.** Let `E` be an extension of `F`. The Galois
group of an `n`-th cyclotomic extension of `E` is cyclic when that of an `n`-th cyclotomic extension
of `F` is. -/
theorem isCyclic_aut_of_isCyclic_aut {n : ℕ} (E : Type*) [Field E] [Algebra F E]
    (LE : Type*) [Field LE] [Algebra E LE] [IsCyclotomicExtension {n} E LE]
    (L : Type*) [Field L] [Algebra F L] [IsCyclotomicExtension {n} F L] [IsCyclic Gal(L/F)] :
    IsCyclic Gal(LE/E) :=
  let ⟨r, hr⟩ := exists_injective_monoidHom_aut (n := n) F E LE L
  isCyclic_of_injective r hr

/-- **Cyclotomic Galois groups are cyclic in positive characteristic.** Over a field of
characteristic `p > 0` the Galois group of a cyclotomic extension embeds in that of a cyclotomic
extension of `ZMod p`, an extension of finite fields. -/
theorem isCyclic_aut_of_charP (p : ℕ) [Fact p.Prime] [CharP F p] {n : ℕ} (L : Type*) [Field L]
    [Algebra F L] [IsCyclotomicExtension {n} F L] : IsCyclic Gal(L/F) := by
  rcases subsingleton_or_nontrivial Gal(L/F) with h | h
  · infer_instance
  have : NeZero n := neZero_of_nontrivial_aut F L
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  -- `n` is invertible in `F`, hence in `ZMod p`.
  have : NeZero ((n : ℕ) : ZMod p) :=
    ⟨fun h0 ↦ (IsCyclotomicExtension.neZero' (n := n) (A := F) (B := L)).out
      (by rw [← map_natCast (algebraMap (ZMod p) F), h0, map_zero])⟩
  have : Module.Finite (ZMod p) (CyclotomicField n (ZMod p)) :=
    finiteDimensional {n} (ZMod p) (CyclotomicField n (ZMod p))
  have : Finite (CyclotomicField n (ZMod p)) := Module.finite_of_finite (ZMod p)
  exact isCyclic_aut_of_isCyclic_aut (ZMod p) (n := n) F L (CyclotomicField n (ZMod p))

/-- A field over which some cyclotomic extension has a noncyclic Galois group has characteristic
zero. -/
theorem charZero_of_not_isCyclic_aut {n : ℕ} (L : Type*) [Field L] [Algebra F L]
    [IsCyclotomicExtension {n} F L] (h : ¬ IsCyclic Gal(L/F)) : CharZero F := by
  rcases CharP.exists' F with hF | ⟨p, _, _⟩
  · exact hF
  · exact absurd (isCyclic_aut_of_charP F p (n := n) L) h

end IsCyclotomicExtension

namespace IsPrimitiveRoot

variable {n : ℕ} {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E] {ζ : E}

/-- **Inversion and conjugacy in a normal extension.** Let `ζ` be a primitive `n`-th root of unity
in a normal extension `E` of `F`. Some automorphism of `E / F` inverts the `n`-th roots of unity
exactly when `ζ⁻¹` is a root of the minimal polynomial of `ζ` over `F`. -/
theorem exists_apply_eq_inv_iff_aeval_inv_of_normal [NeZero n] [Normal F E]
    (hζ : IsPrimitiveRoot ζ n) :
    (∃ σ : Gal(E/F), ∀ x : E, x ^ n = 1 → σ x = x⁻¹) ↔ aeval ζ⁻¹ (minpoly F ζ) = 0 := by
  have hint : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  simp only [hζ.forall_apply_eq_inv_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [← hσ, ← minpoly.algEquiv_eq σ ζ]
    exact minpoly.aeval F _
  · obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit E).1
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h (minpoly.monic hint)).symm
    exact ⟨σ, hσ⟩

/-- **Inversion and conjugacy.** Let `ζ` be a primitive `n`-th root of unity in an extension `E`
of `F`. Some automorphism of an `n`-th cyclotomic extension of `F` inverts the `n`-th roots of
unity exactly when `ζ⁻¹` is a root of the minimal polynomial of `ζ` over `F`. -/
theorem exists_apply_eq_inv_iff_aeval_inv [NeZero n] (hζ : IsPrimitiveRoot ζ n) (L : Type*)
    [Field L] [Algebra F L] [IsCyclotomicExtension {n} F L] :
    (∃ σ : Gal(L/F), ∀ x : L, x ^ n = 1 → σ x = x⁻¹) ↔ aeval ζ⁻¹ (minpoly F ζ) = 0 := by
  -- Work in the copy `M = F(ζ)` of `L` inside `E`, which is normal over `F`.
  let M := IntermediateField.adjoin F {ζ}
  have : IsCyclotomicExtension {n} F M := hζ.intermediateField_adjoin_isCyclotomicExtension F
  have : IsGalois F M := IsCyclotomicExtension.isGalois {n} F M
  let ζ' : M := ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩
  have hinv : (ζ⁻¹ : E) = ((ζ'⁻¹ : M) : E) := (IntermediateField.coe_inv M ζ').symm
  rw [← IntermediateField.minpoly_eq ζ', hinv, IntermediateField.aeval_coe,
    ZeroMemClass.coe_eq_zero,
    ← (IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ).exists_apply_eq_inv_iff_aeval_inv_of_normal]
  exact ⟨IsCyclotomicExtension.exists_apply_eq_inv_of_dvd F dvd_rfl L M,
    IsCyclotomicExtension.exists_apply_eq_inv_of_dvd F dvd_rfl M L⟩

/-- A Galois extension `E / F` with a primitive `n`-th root of unity in `E` but none in `F` has a
nontrivial Galois group. -/
theorem nontrivial_aut_of_not_exists_isPrimitiveRoot [IsGalois F E] (hζ : IsPrimitiveRoot ζ n)
    (hF : ¬ ∃ x : F, IsPrimitiveRoot x n) : Nontrivial Gal(E/F) := by
  refine not_subsingleton_iff_nontrivial.1 fun _ ↦ hF ?_
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) ζ).2 fun σ ↦ by
    rw [Subsingleton.elim σ 1, AlgEquiv.one_apply]
  exact ⟨x, .of_map_of_injective (hx ▸ hζ) (algebraMap F E).injective⟩

variable (n F E) in
/-- An `n`-th cyclotomic extension has a nontrivial Galois group exactly when the base has no
primitive `n`-th root of unity. -/
theorem _root_.IsCyclotomicExtension.nontrivial_aut_iff_not_exists_isPrimitiveRoot
    [IsCyclotomicExtension {n} F E] : Nontrivial Gal(E/F) ↔ ¬ ∃ x : F, IsPrimitiveRoot x n := by
  have : IsGalois F E := IsCyclotomicExtension.isGalois {n} F E
  rcases eq_or_ne n 0 with rfl | hn
  · -- a `0`-th cyclotomic extension is trivial, and `0` is a primitive `0`-th root of unity
    exact iff_of_false (fun _ ↦ (IsCyclotomicExtension.neZero_of_nontrivial_aut (n := 0) F E).out
      rfl) (not_not_intro ⟨0, .zero⟩)
  have : NeZero n := ⟨hn⟩
  have hζ := IsCyclotomicExtension.zeta_spec n F E
  refine ⟨fun h ⟨x, hx⟩ ↦ not_subsingleton Gal(E/F) ?_,
    hζ.nontrivial_aut_of_not_exists_isPrimitiveRoot⟩
  obtain ⟨i, -, hi⟩ := (hx.map_of_injective (algebraMap F E).injective).eq_pow_of_pow_eq_one
    hζ.pow_eq_one
  refine subsingleton_of_forall_eq 1 fun g ↦ (map_eq_one_iff _ (hζ.autToPow_injective F)).1 <|
    (hζ.autToPow_eq_one_iff g).2 <| by rw [← hi, map_pow, g.commutes]

/-- **When the cyclotomic character is its own inverse.** Let `E / F` be an `n`-th cyclotomic
extension, where `(ZMod n)ˣ` is cyclic, for instance `n` prime, and `F` has no primitive `n`-th root
of unity. The cyclotomic character of `E / F` is its own inverse exactly when `E / F` is
quadratic. -/
theorem inv_autToPow_eq_autToPow_iff [NeZero n] [IsCyclic (ZMod n)ˣ] [IsCyclotomicExtension {n} F E]
    (hζ : IsPrimitiveRoot ζ n) (hF : ¬ ∃ x : F, IsPrimitiveRoot x n) :
    (hζ.autToPow F)⁻¹ = hζ.autToPow F ↔ Module.finrank F E = 2 := by
  have : IsGalois F E := IsCyclotomicExtension.isGalois {n} F E
  have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {n} F E
  have : IsCyclic Gal(E/F) := IsCyclotomicExtension.isCyclic_aut (n := n) F E
  have : Nontrivial Gal(E/F) := hζ.nontrivial_aut_of_not_exists_isPrimitiveRoot hF
  have hiff : (hζ.autToPow F)⁻¹ = hζ.autToPow F ↔ ∀ g : Gal(E/F), g ^ 2 = 1 := by
    rw [MonoidHom.ext_iff]
    refine forall_congr' fun g ↦ ?_
    rw [inv_apply, inv_eq_iff_mul_eq_one, ← map_mul, ← sq,
      map_eq_one_iff _ (hζ.autToPow_injective F)]
  rw [hiff, ← Monoid.exponent_dvd_iff_forall_pow_eq_one, IsCyclic.exponent_eq_card,
    Nat.dvd_prime Nat.prime_two, ← IsGalois.card_aut_eq_finrank]
  exact or_iff_right Finite.one_lt_card.ne'

end IsPrimitiveRoot

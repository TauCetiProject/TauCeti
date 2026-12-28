/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.RingTheory.Cyclotomic.ComplexField
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
public import TauCeti.RingTheory.RootsOfUnity.Henselian

import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.NumberField.FinitePlace.IntoComplete

/-!
# Completions of a cyclotomic field at a place over `p`

Let `F = ℚ⟮complexRoot e⟯ ⊆ ℂ` (`TauCeti.Cyclotomic.complexField e`), and let `v` be a finite place
of `F` over the prime `p`, that is a height-one prime of `𝓞 F` containing `p`. Write `K = F_v` for
the completion, `O` for its valuation ring and `k` for the residue field of `O`. Then `(K, O, k)` is
a `p`-modular system: `O` is a complete discrete valuation ring (Mathlib's
`IsDiscreteValuationRing` instance and Tau Ceti's `IsAdicComplete` instance) with fraction field
`K`, which has characteristic zero, and `k` has characteristic `p`
(`IsDedekindDomain.HeightOneSpectrum.charP_residueField_adicCompletionIntegers`). The field `K`
contains the primitive `e`-th root of unity `complexRoot e`
(`TauCeti.Cyclotomic.isPrimitiveRoot_embedding_zeta`).

Let `e'` be the part of `e` prime to `p`. This file also proves that `k` is generated over its
prime field by the reduction of `complexRoot e'`
(`TauCeti.Cyclotomic.closure_residue_zetaInteger_pow_ordProj_eq_top`). The reduction of
`complexRoot e` generates `k` because `𝓞 F = ℤ[complexRoot e]`, and `complexRoot e'` is its
`p ^ a`-th power, where `p ^ a` is the `p`-part of `e`; the `p ^ a`-th power map is an
automorphism of the finite field `k`. Consequently, when the reduction of `complexRoot e'` lies
in the prime field, `k` has `p` elements
(`TauCeti.Cyclotomic.natCard_residueField_of_residue_zetaInteger_pow_ordProj_eq_natCast`).

Since `K` contains a primitive `e`-th root of unity, Mathlib's `rootsOfUnityEquivOfPrimitiveRoots`
applied to the canonical map `F → K` is an isomorphism from the `e`-th roots of unity of `F` onto
those of `K`. Reduction from the `e'`-th roots of unity of `O` onto those of `k` is the
isomorphism `TauCeti.rootsOfUnityEquivResidueField`, since `e'` is a unit of `O`
(`IsDedekindDomain.HeightOneSpectrum.isUnit_natCast_adicCompletionIntegers_iff`).

More generally, for `m ∣ e` outside `v`, composing the inverse of reduction with the map `O → K`
on `m`-th roots of unity gives `TauCeti.Cyclotomic.residueRootsOfUnityEquivAdicCompletion`, and
following it by the inverse of `F → K` gives the root bijection of the system
`TauCeti.Cyclotomic.residueRootsOfUnityEquivField`, from the `m`-th roots of unity of `k` onto
those of `F`, and `TauCeti.Cyclotomic.residueRootsOfUnityEquivComplex` reads it in `ℂ` through
`F ⊆ ℂ`. These send the reduction of an `m`-th root of unity `x` of `O`, respectively `𝓞 F`, to `x`
(`TauCeti.Cyclotomic.residueRootsOfUnityEquivAdicCompletion_residue`,
`TauCeti.Cyclotomic.residueRootsOfUnityEquivField_residue`,
`TauCeti.Cyclotomic.residueRootsOfUnityEquivComplex_residue`), and the bijection with values in `F`
read in `K` is the one with values in `K`
(`TauCeti.Cyclotomic.algebraMap_residueRootsOfUnityEquivField`).

When `p` does not divide `e`, the local degree `[K : ℚ_p]` is the order of `p` modulo `e`
(`TauCeti.Cyclotomic.finrank_adicCompletion_eq_orderOf`): `p` is unramified in `F` and its residue
degree is that order. In particular, when `p ≡ 1 mod e` the local degree is `1`
(`TauCeti.Cyclotomic.finrank_adicCompletion_eq_one`), the completion map from the `p`-adic
completion of `ℚ` to `K` is bijective (`TauCeti.Cyclotomic.adicCompletionExtension_bijective`), and
so `K ≃A[ℚ] ℚ_[p]` by `IsDedekindDomain.HeightOneSpectrum.adicCompletionEquivPadic`, which applies
to every number field of local degree `1`.

Conversely, a primitive `e`-th root in the characteristic-zero fraction field of a complete DVR
with positive residue characteristic `p` determines compatible maps from the cyclotomic completion
at a place above `p` and its valuation ring (`IsPrimitiveRoot.exists_modularSystemEmbedding`).

## References

* Peter Webb, *A Course in Finite Group Representation Theory*, Section 9.4, p. 148, for
  `p`-modular systems and splitting systems, and Lemma 10.1.1, p. 170, for the bijection of roots
  of unity.
-/

public section

noncomputable section

open IsDedekindDomain NumberField IsLocalRing HeightOneSpectrum
open scoped AdicCompletionExtension

namespace TauCeti.Cyclotomic

variable {e : ℕ} [NeZero e] (v : HeightOneSpectrum (𝓞 (complexField e)))

local notation "F" => complexField e
local notation "O" => v.adicCompletionIntegers (complexField e)

/-- The reduction of `complexRoot e` at `v`, an element of the residue field of `F_v`. -/
local notation "ρ" => residue O (algebraMap (𝓞 F) O (complexField.zetaInteger e))

/-- The completed integers `O` of `F_v` contain the primitive `e`-th root of unity
`complexRoot e`. -/
theorem isPrimitiveRoot_algebraMap_zetaInteger :
    IsPrimitiveRoot (algebraMap (𝓞 F) O (complexField.zetaInteger e)) e :=
  (complexField.isPrimitiveRoot_zetaInteger e).map_of_injective
    (FaithfulSMul.algebraMap_injective _ _)

/-- The completion `F_v` contains the primitive `e`-th root of unity `complexRoot e`. -/
theorem isPrimitiveRoot_embedding_zeta :
    IsPrimitiveRoot (FinitePlace.embedding (K := F) v (complexField.zeta e)) e :=
  (complexField.isPrimitiveRoot_zeta e).map_of_injective
    (FinitePlace.embedding (K := F) v).injective

/-- The residue field of `F_v` is generated by the reduction of `complexRoot e`: the ring of
integers of `F` is `ℤ[complexRoot e]`, and it maps onto the residue field. -/
theorem closure_residue_zetaInteger_eq_top : Subring.closure {ρ} = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  obtain ⟨a, rfl⟩ := v.residue_algebraMap_adicCompletionIntegers_surjective (K := F) y
  have ha : a ∈ Subring.closure {complexField.zetaInteger e} := by
    have h := IsCyclotomicExtension.Rat.adjoin_singleton_eq_top
      (complexField.isPrimitiveRoot_zeta e)
    rw [← complexField.zetaInteger_eq_toInteger] at h
    have : a ∈ Algebra.adjoin ℤ {complexField.zetaInteger e} := h ▸ Algebra.mem_top
    rwa [Algebra.adjoin_int] at this
  have : (residue O).comp (algebraMap (𝓞 F) O) a ∈
      (Subring.closure {complexField.zetaInteger e}).map ((residue O).comp (algebraMap (𝓞 F) O)) :=
    Subring.mem_map.2 ⟨a, ha, rfl⟩
  rwa [RingHom.map_closure, Set.image_singleton] at this

/-- **The residue field of `F_v` is generated by the reduction of `complexRoot e'`**, where `v`
lies over the prime `p` and `e'` is the part of `e` prime to `p`. Here `complexRoot e'` is the
algebraic integer `complexField.zetaInteger e ^ ordProj[p] e` (`complexRoot_pow_ordProj`;
`complexField.zetaInteger_pow_ordProj_eq_of_coe_eq` identifies any other algebraic integer with this
value). -/
theorem closure_residue_zetaInteger_pow_ordProj_eq_top (p : ℕ) [Fact p.Prime]
    (hp : (p : 𝓞 F) ∈ v.asIdeal) :
    Subring.closure
      {residue O (algebraMap (𝓞 F) O (complexField.zetaInteger e ^ ordProj[p] e))} = ⊤ := by
  have := v.charP_residueField_adicCompletionIntegers (K := F) p hp
  set φ := iterateFrobenius (ResidueField O) p (e.factorization p)
  have hφ : Function.Surjective φ := Finite.surjective_of_injective φ.injective
  simp only [map_pow, ← iterateFrobenius_def]
  calc Subring.closure {φ ρ} = (Subring.closure {ρ}).map φ := by
        rw [RingHom.map_closure, Set.image_singleton]
    _ = ⊤ := by
        rw [closure_residue_zetaInteger_eq_top, ← RingHom.range_eq_map, RingHom.range_eq_top.2 hφ]

/-- At a place over `p`, if the reduction of `complexRoot e'` is the image of a natural number,
where `e'` is the part of `e` prime to `p`, then the residue field of `F_v` is the prime field: it
has `p` elements. -/
theorem natCard_residueField_of_residue_zetaInteger_pow_ordProj_eq_natCast (p : ℕ)
    [Fact p.Prime] (hp : (p : 𝓞 F) ∈ v.asIdeal) {n : ℕ}
    (hn : residue O (algebraMap (𝓞 F) O (complexField.zetaInteger e ^ ordProj[p] e)) = n) :
    Nat.card (ResidueField O) = p := by
  have := v.charP_residueField_adicCompletionIntegers (K := F) p hp
  let χ := ZMod.castHom (dvd_refl p) (ResidueField O)
  have hχ : Function.Bijective χ := by
    refine ⟨χ.injective, RingHom.range_eq_top.1 (eq_top_iff.2 ?_)⟩
    rw [← closure_residue_zetaInteger_pow_ordProj_eq_top v p hp, Subring.closure_le,
      Set.singleton_subset_iff, hn]
    exact ⟨n, map_natCast χ n⟩
  rw [← Nat.card_eq_of_bijective χ hχ, Nat.card_zmod]

/-- When `e` is a power of `p`, so that `e' = 1`, the residue field of `F_v` at a place over `p`
is the prime field: it has `p` elements. -/
theorem natCard_residueField_of_ordCompl_eq_one (p : ℕ) [Fact p.Prime]
    (hp : (p : 𝓞 F) ∈ v.asIdeal) (he : ordCompl[p] e = 1) :
    Nat.card (ResidueField O) = p := by
  have hpe : ordProj[p] e = e := by
    simpa [he] using Nat.ordProj_mul_ordCompl_eq_self e p
  refine natCard_residueField_of_residue_zetaInteger_pow_ordProj_eq_natCast v p hp (n := 1) ?_
  rw [hpe, (complexField.isPrimitiveRoot_zetaInteger e).pow_eq_one, map_one, map_one, Nat.cast_one]

/-- **The local degree of `F` at an unramified prime.** If the prime `p` does not divide `e`, then
at each place `v` of `F` over `p` the degree `[F_v : ℚ_p]` is the order of `p` modulo `e`. -/
theorem finrank_adicCompletion_eq_orderOf (p : ℕ) [Fact p.Prime]
    [v.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).asIdeal]
    (hpe : ¬ p ∣ e) :
    Module.finrank
      (((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).adicCompletion ℚ)
      (v.adicCompletion F) = orderOf (p : ZMod e) := by
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm (R := ℤ) ⟨p, Fact.out⟩ ▸ inferInstance
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [finrank_adicCompletion, IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p F _ hpe,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p F _ hpe, one_mul]

/-- **The local degree of `F` at a prime `p ≡ 1 mod e` is `1`.** If `p ≡ 1 mod e`, then at each
place `v` of `F` over `p` the degree `[F_v : ℚ_p]` is `1`: `p` does not divide `e`, and the order of
`p` modulo `e` is `1`. -/
theorem finrank_adicCompletion_eq_one (p : ℕ) [Fact p.Prime]
    [v.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).asIdeal]
    (hp : (p : ZMod e) = 1) :
    Module.finrank
      (((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).adicCompletion ℚ)
      (v.adicCompletion F) = 1 := by
  rw [finrank_adicCompletion_eq_orderOf v p
    ((ZMod.isUnit_prime_iff_not_dvd Fact.out).1 (hp ▸ isUnit_one)), hp, orderOf_one]

/-- **The completion map at a prime `p ≡ 1 mod e` is bijective.** If `p ≡ 1 mod e`, then at each
place `v` of `F` over `p` the completion map from the `p`-adic completion of `ℚ` to `F_v` is
bijective. -/
theorem adicCompletionExtension_bijective (p : ℕ) [Fact p.Prime]
    [v.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).asIdeal]
    (hp : (p : ZMod e) = 1) :
    Function.Bijective (adicCompletionExtension ℚ F
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩) v) :=
  adicCompletionExtension_bijective_of_finrank_eq_one _ v (finrank_adicCompletion_eq_one v p hp)

section RootsOfUnity

variable {m : ℕ} [NeZero m]

local notation "Fv" => v.adicCompletion (complexField e)

/-- For `m ∣ e`, the valuation ring `O` of `F_v` has enough `m`-th roots of unity. -/
theorem hasEnoughRootsOfUnity_adicCompletionIntegers_of_dvd (hm : m ∣ e) :
    HasEnoughRootsOfUnity O m :=
  have := HasEnoughRootsOfUnity.of_dvd (𝓞 F) hm
  .of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) O)

/-- For `m ∣ e`, the field `F` has enough `m`-th roots of unity. -/
theorem hasEnoughRootsOfUnity_complexField_of_dvd (hm : m ∣ e) : HasEnoughRootsOfUnity F m :=
  have := HasEnoughRootsOfUnity.of_dvd (𝓞 F) hm
  .of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) F)

/-- **The root bijection of the system, with values in `F_v`.** For `m ∣ e` outside `v`, the
`m`-th roots of unity of the residue field `k` of `F_v` are identified with those of `F_v`: lift to
`O` by the inverse of reduction, and pass to `F_v`. -/
def residueRootsOfUnityEquivAdicCompletion (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal) :
    rootsOfUnity m (ResidueField O) ≃* rootsOfUnity m Fv :=
  have := hasEnoughRootsOfUnity_adicCompletionIntegers_of_dvd v hm
  (rootsOfUnityEquivResidueField
      ((v.isUnit_natCast_adicCompletionIntegers_iff m).2 hmv)).symm.trans <|
    rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective O Fv)
      (HasEnoughRootsOfUnity.primitiveRoots_nonempty O m)

/-- The root bijection with values in `F_v` sends the reduction of an `m`-th root of unity `x` of
`O` to `x`, read in `F_v`. -/
@[simp]
theorem residueRootsOfUnityEquivAdicCompletion_residue (hm : m ∣ e)
    (hmv : (m : 𝓞 F) ∉ v.asIdeal) {x : O} (hx : x ^ m = 1) :
    ((residueRootsOfUnityEquivAdicCompletion v hm hmv
        (rootsOfUnity.mkOfPowEq (residue O x) (by rw [← map_pow, hx, map_one])) : Fvˣ) : Fv) =
      algebraMap O Fv x := by
  simp only [residueRootsOfUnityEquivAdicCompletion, MulEquiv.trans_apply,
    rootsOfUnityEquivResidueField_symm_mkOfPowEq _ hx,
    val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe, rootsOfUnity.val_mkOfPowEq_coe]

/-- The inverse of the root bijection with values in `F_v` sends an `m`-th root of unity `x` of
`O`, read in `F_v`, to its reduction. -/
@[simp]
theorem residueRootsOfUnityEquivAdicCompletion_symm_apply (hm : m ∣ e)
    (hmv : (m : 𝓞 F) ∉ v.asIdeal) {x : O} (hx : x ^ m = 1) :
    (residueRootsOfUnityEquivAdicCompletion v hm hmv).symm
        (rootsOfUnity.mkOfPowEq (x : Fv) (by exact_mod_cast hx)) =
      rootsOfUnity.mkOfPowEq (residue O x) (by rw [← map_pow, hx, map_one]) := by
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext (Units.ext
    (by simp [residueRootsOfUnityEquivAdicCompletion_residue v hm hmv hx]))

/-- **The root bijection of the system, with values in `F`.** For `m ∣ e` outside `v`, the `m`-th
roots of unity of the residue field `k` of `F_v` are identified with those of `F`: apply the root
bijection with values in `F_v` (`TauCeti.Cyclotomic.residueRootsOfUnityEquivAdicCompletion`), and
take the root of unity of `F` with the same image in `F_v`. -/
def residueRootsOfUnityEquivField (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal) :
    rootsOfUnity m (ResidueField O) ≃* rootsOfUnity m F :=
  have := hasEnoughRootsOfUnity_complexField_of_dvd hm
  (residueRootsOfUnityEquivAdicCompletion v hm hmv).trans v.adicCompletionRootsOfUnityEquiv.symm

/-- Read in `F_v`, the root bijection with values in `F` is the root bijection with values in
`F_v`. -/
@[simp]
theorem algebraMap_residueRootsOfUnityEquivField (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal)
    (ζ : rootsOfUnity m (ResidueField O)) :
    algebraMap F Fv ((residueRootsOfUnityEquivField v hm hmv ζ : Fˣ) : F) =
      ((residueRootsOfUnityEquivAdicCompletion v hm hmv ζ : Fvˣ) : Fv) := by
  have := hasEnoughRootsOfUnity_complexField_of_dvd hm
  rw [← restrictRootsOfUnity_coe_apply, residueRootsOfUnityEquivField, MulEquiv.trans_apply,
    v.restrictRootsOfUnity_adicCompletionRootsOfUnityEquiv_symm_apply]

/-- **The root bijection on reductions.** For an `m`-th root of unity `x` of `𝓞 F`, the root
bijection with values in `F` sends the reduction of `x` to `x`. -/
@[simp]
theorem residueRootsOfUnityEquivField_residue (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal)
    {x : 𝓞 F} (hx : x ^ m = 1) :
    ((residueRootsOfUnityEquivField v hm hmv (rootsOfUnity.mkOfPowEq
        (residue O (algebraMap (𝓞 F) O x)) (by rw [← map_pow, ← map_pow, hx, map_one, map_one])) :
        Fˣ) : F) = x := by
  apply (algebraMap F Fv).injective
  rw [algebraMap_residueRootsOfUnityEquivField, residueRootsOfUnityEquivAdicCompletion_residue v hm
    hmv (by rw [← map_pow, hx, map_one]), RingOfIntegers.coe_eq_algebraMap,
    v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]

/-- The inverse of the root bijection with values in `F` sends an `m`-th root of unity `x` of
`𝓞 F`, read in `F`, to its reduction. -/
@[simp]
theorem residueRootsOfUnityEquivField_symm_apply (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal)
    {x : 𝓞 F} (hx : x ^ m = 1) :
    (residueRootsOfUnityEquivField v hm hmv).symm
        (rootsOfUnity.mkOfPowEq (x : F) (by exact_mod_cast hx)) =
      rootsOfUnity.mkOfPowEq (residue O (algebraMap (𝓞 F) O x))
        (by rw [← map_pow, ← map_pow, hx, map_one, map_one]) := by
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext (Units.ext (by simp [residueRootsOfUnityEquivField_residue v hm hmv hx]))

/-- **The root bijection of the system, read in `ℂ`.** For `m ∣ e` outside `v`, the `m`-th roots of
unity of the residue field `k` of `F_v` are identified with those of `ℂ`: apply the root bijection
with values in `F` (`TauCeti.Cyclotomic.residueRootsOfUnityEquivField`), and read the result in
`ℂ` through `F ⊆ ℂ`. -/
def residueRootsOfUnityEquivComplex (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal) :
    rootsOfUnity m (ResidueField O) ≃* rootsOfUnity m ℂ :=
  have := hasEnoughRootsOfUnity_complexField_of_dvd hm
  (residueRootsOfUnityEquivField v hm hmv).trans <|
    rootsOfUnityEquivOfPrimitiveRoots (complexField e).val.injective
      (HasEnoughRootsOfUnity.primitiveRoots_nonempty F m)

/-- The root bijection read in `ℂ` is the root bijection with values in `F`, read in `ℂ`. -/
@[simp]
theorem coe_residueRootsOfUnityEquivComplex (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal)
    (ζ : rootsOfUnity m (ResidueField O)) :
    ((residueRootsOfUnityEquivComplex v hm hmv ζ : ℂˣ) : ℂ) =
      ((residueRootsOfUnityEquivField v hm hmv ζ : Fˣ) : F) := by
  simp only [residueRootsOfUnityEquivComplex, MulEquiv.trans_apply,
    val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    IntermediateField.coe_val]

/-- **The root bijection on reductions, read in `ℂ`.** For an `m`-th root of unity `x` of `𝓞 F`,
the root bijection read in `ℂ` sends the reduction of `x` to `x`, read in `ℂ` through
`F ⊆ ℂ`. -/
theorem residueRootsOfUnityEquivComplex_residue (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal)
    {x : 𝓞 F} (hx : x ^ m = 1) :
    ((residueRootsOfUnityEquivComplex v hm hmv (rootsOfUnity.mkOfPowEq
        (residue O (algebraMap (𝓞 F) O x)) (by rw [← map_pow, ← map_pow, hx, map_one, map_one])) :
        ℂˣ) : ℂ) = ((x : F) : ℂ) := by
  rw [coe_residueRootsOfUnityEquivComplex, residueRootsOfUnityEquivField_residue v hm hmv hx]

/-- The inverse of the root bijection read in `ℂ` sends an `m`-th root of unity `x` of `𝓞 F`, read
in `ℂ` through `F ⊆ ℂ`, to its reduction. -/
@[simp]
theorem residueRootsOfUnityEquivComplex_symm_apply (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal)
    {x : 𝓞 F} (hx : x ^ m = 1) :
    (residueRootsOfUnityEquivComplex v hm hmv).symm
        (rootsOfUnity.mkOfPowEq ((x : F) : ℂ) (by exact_mod_cast hx)) =
      rootsOfUnity.mkOfPowEq (residue O (algebraMap (𝓞 F) O x))
        (by rw [← map_pow, ← map_pow, hx, map_one, map_one]) := by
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext (Units.ext (residueRootsOfUnityEquivComplex_residue v hm hmv hx).symm)

end RootsOfUnity

end TauCeti.Cyclotomic

namespace IsPrimitiveRoot

open TauCeti.Cyclotomic

variable {e : ℕ} [NeZero e] {O K : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]

local notation "F" => complexField e

/-- A primitive `e`-th root in the characteristic-zero fraction field of a complete DVR of residue
characteristic `p` determines a place of the `e`-th cyclotomic field above `p` and compatible maps
on the completed fields and their valuation rings. The integral map is local, so the induced
map on residue fields is injective. -/
theorem exists_modularSystemEmbedding {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]
    {ζ : K} (hζ : IsPrimitiveRoot ζ e) :
    ∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
      ∃ (f : v.adicCompletion F →+* K) (fO : v.adicCompletionIntegers F →+* O),
        IsLocalHom fO ∧ f (algebraMap F (v.adicCompletion F) (complexField.zeta e)) = ζ ∧
        (algebraMap O K).comp fO = f.comp (algebraMap (v.adicCompletionIntegers F) _) := by
  let : Algebra ℚ K := DivisionRing.toRatAlgebra
  obtain ⟨j, hj, -⟩ := (complexField.isPrimitiveRoot_zeta e).existsUnique_algHom_apply_eq ℚ
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos e)) hζ
  obtain ⟨v, hv, f, fO, hlocal, hf, hcompat⟩ :=
    j.toRingHom.exists_adicCompletionHom_of_residueChar (O := O) (p := p)
  exact ⟨v, hv, f, fO, hlocal, (DFunLike.congr_fun hf (complexField.zeta e)).trans hj, hcompat⟩

end IsPrimitiveRoot

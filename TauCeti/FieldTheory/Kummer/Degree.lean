/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.FieldTheory.KummerExtension
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.FieldTheory.Kummer.Character
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.PowFiber
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom

/-!
# The degree of a Kummer extension

Let `n ≠ 0`, let `K` be a field containing the `n`-th roots of unity, that is, with `n` distinct
`n`-th roots of unity (`HasEnoughRootsOfUnity K n`), and let `Δ` be a subgroup of `Kˣ`. Inside an
extension `E` of `K`, the **Kummer field** `K(Δ^{1/n})` is the subfield generated over `K` by every
`n`-th root of every element of `Δ` (`TauCeti.kummerField`). This file proves the main theorem of
Kummer theory for it:

* `K(Δ^{1/n})/K` is an abelian Galois extension (`TauCeti.isAbelianGalois_kummerField`), and it
  is finite when `Δ` has finite image in the power classes `Kˣ ⧸ (Kˣ)ⁿ`
  (`TauCeti.finiteDimensional_kummerField`);
* if every element of `Δ` has an `n`-th root in `E`, its degree is the index of `Δ ∩ (Kˣ)ⁿ` in
  `Δ`, that is, the order of the image of `Δ` in `Kˣ ⧸ (Kˣ)ⁿ`, when this index is finite
  (`TauCeti.finrank_kummerField`).

For instance, over a number field containing the `n`-th roots of unity, the `n`-th roots of the
`S`-units, for a finite set `S` of places, generate such an extension; extensions of this kind are
used in the proof of the second inequality of global class field theory.

The degree is computed with the Kummer pairing `⟨σ, a⟩ = σ α / α` (`TauCeti.kummerPairing`), for
`σ` an automorphism of `K(Δ^{1/n})` and `α` an `n`-th root of `a ∈ Δ`. Two roots of `a` differ by
an `n`-th root of unity, which lies in `K` (`TauCeti.exists_eq_algebraMap_mul_of_pow_eq`), so the
pairing does not depend on the choice of `α`, it is an `n`-th root of unity of `K`, and it is
bimultiplicative. It embeds the Galois group in the characters of `Δ` modulo `n`-th powers, and
`Δ` modulo `n`-th powers in the characters of the Galois group. Dedekind's bound on the number of
characters of a finite group (`TauCeti.natCard_monoidHom_le_of_injective`) turns these two
embeddings into the equality of orders.

The Kummer character `MonoidHom.kummerCharacter` of `TauCeti.FieldTheory.Kummer.Character` takes
its values in the roots of unity of a base field that is algebraically closed in the extension; the
base field here need not be, so the pairing below is built from the character
`TauCeti.baseKummerCharacterOfPowEq`, with values in the `n`-th roots of unity of `K`.

## Main definitions

* `TauCeti.kummerCharacterOfPowEq`: the character `σ ↦ σ y / y` for a nonzero radical `y`.
* `TauCeti.baseKummerCharacterOfPowEq`: the same character, with values in the `n`-th roots of
  unity of the base.
* `TauCeti.kummerField`: the subfield `K(Δ^{1/n})` of `E`.
* `TauCeti.kummerPairing`: the Kummer pairing `τ ↦ ⟨τ, ·⟩` from `Gal(K(Δ^{1/n})/K)` to the
  characters `Δ ⧸ (Δ ∩ (Kˣ)ⁿ) →* rootsOfUnity n K`, when every element of `Δ` has an `n`-th root
  in `E`.

## Main results

* `TauCeti.isAbelianGalois_kummerField`: `K(Δ^{1/n})/K` is abelian Galois.
* `TauCeti.exponent_algEquiv_kummerField_dvd`: its Galois group has exponent dividing `n`.
* `TauCeti.algEquiv_ext_of_apply_div_self_eq`: an element of its Galois group is determined by how
  it moves one chosen `n`-th root of each element of `Δ`.
* `TauCeti.algebraMap_kummerPairing_mk`, `TauCeti.apply_eq_algebraMap_kummerPairing_mul`: the
  value `⟨τ, a⟩` is `τ β / β` for every `n`-th root `β` of `a`, so `τ β = ⟨τ, a⟩ β`.
* `TauCeti.kummerPairing_injective`: an automorphism is determined by its Kummer character.
* `TauCeti.kummerPairing_flip_injective`: an element of `Δ` is determined modulo `n`-th powers by
  its pairing with the Galois group.
* `TauCeti.finiteDimensional_kummerField`: it is finite when `Δ ∩ (Kˣ)ⁿ` has finite index in `Δ`.
* `TauCeti.finrank_kummerField`: `[K(Δ^{1/n}) : K] = [Δ : Δ ∩ (Kˣ)ⁿ]`, when every element of `Δ`
  has an `n`-th root in `E` and this index is finite.
* `TauCeti.finrank_kummerField_le_relIndex_mul_finrank`: under the same two hypotheses, for a finite
  subextension `L` of `E`, `[K(Δ^{1/n}) : K] ≤ [Δ : Δ ∩ (Lˣ)ⁿ] · [L : K]`.
* `TauCeti.kummerField_le_iff_le_comap`: when the elements of `Δ` have `n`-th roots in `E`,
  `K(Δ^{1/n}) ≤ L` exactly when `Δ ≤ (Lˣ)ⁿ ∩ Kˣ`, that is, the elements of `Δ` are `n`-th powers
  in `L`; `IntermediateField.mem_comap_range_powMonoidHom_iff` describes `(Lˣ)ⁿ ∩ Kˣ` by roots.
* `TauCeti.exists_eq_algebraMap_mul_of_pow_eq`: over a domain containing the `n`-th roots of
  unity, two elements of a field extension with the same `n`-th power differ by a unit from the
  base; so if `a` has an `n`-th root in a `K`-algebra `R` mapping to `M`, every `n`-th root of
  `a` in `M` comes from `R` (`TauCeti.mem_range_algebraMap_of_pow_eq`).
* `TauCeti.exists_pow_eq_kummerField`, `TauCeti.exists_pow_eq_kummerField_range_units`:
  `K(Δ^{1/n})` contains `n`-th roots of the elements of `Δ` if `E` does, also when `Δ` is the image
  of the units of a ring over which `K` is an algebra.
* `TauCeti.adjoin_pow_eq_algebraMap_kummerField_eq_top`: `K(Δ^{1/n})` is generated over `K` by
  the `n`-th roots of elements of `Δ` that it contains.
* `AlgEquiv.exists_pow_eq_one_forall_pow_apply_eq`: the powers `σ ^ k` multiply an `n`-th root of an
  element of `K` by `w ^ k` for an `n`-th root of unity `w` in `K`.
* `AlgEquiv.apply_div_self_eq_of_pow_eq`, `AlgEquiv.apply_div_self_eq_mul_of_pow_eq`,
  `AlgEquiv.mul_apply_div_self_of_pow_eq`: the Kummer pairing `σ y / y` only depends on `y ^ n`,
  and it is multiplicative in `y ^ n` and in `σ`.
* `AlgEquiv.apply_eq_of_abelianization_of_eq`: so the action of `σ` on an `n`-th root of an
  element of `K` only depends on the class of `σ` in the abelianization.

## References

* S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer (2002), Chapter VI, §8,
  Theorem 8.1.
* J. S. Milne, *Class Field Theory*, Chapter VII, §6, before Lemma 6.2, where these extensions are
  used.
-/

public section

open Polynomial IntermediateField Module

namespace TauCeti

section RootsOfUnity

variable {K : Type*} [CommRing K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
  {F : Type*} [Field F] [Algebra K F] [FaithfulSMul K F]

/-- If the domain `K` contains the `n`-th roots of unity, then two elements of a field extension
of `K` with the same `n`-th power differ by a unit from `K`. -/
theorem exists_eq_algebraMap_mul_of_pow_eq {x y : F} (h : x ^ n = y ^ n) :
    ∃ z : Kˣ, x = algebraMap K F z * y := by
  have : IsDomain K := (FaithfulSMul.algebraMap_injective K F).isDomain _
  obtain ⟨ξ, rfl⟩ := (pow_eq_pow_iff_exists_rootsOfUnity_smul (NeZero.ne n)).1 h.symm
  refine ⟨((rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective K F)
    (HasEnoughRootsOfUnity.primitiveRoots_nonempty K n)).symm ξ : Kˣ), ?_⟩
  rw [rootsOfUnityEquivOfPrimitiveRoots_symm_apply, rootsOfUnity.smul_eq_mul]

/-- If the domain `K` contains the `n`-th roots of unity, a `K`-automorphism moves an
`n`-th root of an element of `K` by a unit from `K`. -/
theorem _root_.AlgEquiv.exists_apply_eq_algebraMap_mul_of_pow_eq (σ : F ≃ₐ[K] F) {y : F}
    {a : K} (hy : y ^ n = algebraMap K F a) : ∃ z : Kˣ, σ y = algebraMap K F z * y :=
  exists_eq_algebraMap_mul_of_pow_eq (by rw [← map_pow, hy, σ.commutes])

/-- If the domain `K` contains the `n`-th roots of unity, a `K`-automorphism `σ` multiplies an
`n`-th root of an element of `K` by an `n`-th root of unity `w` in `K`, and `σ ^ k` multiplies it by
`w ^ k`. -/
theorem _root_.AlgEquiv.exists_pow_eq_one_forall_pow_apply_eq (σ : F ≃ₐ[K] F) {y : F}
    {a : K} (hy : y ^ n = algebraMap K F a) :
    ∃ w : K, w ^ n = 1 ∧ ∀ k : ℕ, (σ ^ k) y = algebraMap K F (w ^ k) * y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨1, one_pow n, by simp⟩
  obtain ⟨w, hw⟩ := σ.exists_apply_eq_algebraMap_mul_of_pow_eq hy
  refine ⟨w, FaithfulSMul.algebraMap_injective K F <| mul_right_cancel₀ (pow_ne_zero n hy0) ?_,
    fun k ↦ ?_⟩
  · rw [map_pow, ← mul_pow, ← hw, ← map_pow, hy, σ.commutes, map_one, one_mul]
  · rw [map_pow, mul_comm, σ.pow_apply_eq_mul_pow (σ.commutes _) (by rw [hw, mul_comm]) k]

/-- If the domain `K` contains the `n`-th roots of unity, the ratio `σ y / y` of a
`K`-automorphism only depends on `y ^ n`, even when this power does not lie in `K`. -/
theorem _root_.AlgEquiv.apply_div_self_eq_of_pow_eq (σ : F ≃ₐ[K] F) {y y' : F}
    (h : y' ^ n = y ^ n) : σ y' / y' = σ y / y := by
  have : IsDomain K := (FaithfulSMul.algebraMap_injective K F).isDomain _
  obtain ⟨z, rfl⟩ := exists_eq_algebraMap_mul_of_pow_eq (K := K) h
  rw [map_mul, AlgEquiv.commutes, mul_div_mul_left _ _ (by simp)]

/-- If the domain `K` contains the `n`-th roots of unity, the Kummer pairing `σ y / y` is
trivial when `y ^ n` is the `n`-th power of a unit of `K`. -/
theorem _root_.AlgEquiv.apply_div_self_eq_one_of_pow_eq (σ : F ≃ₐ[K] F) {y : F} {c : Kˣ}
    (hy : y ^ n = algebraMap K F ((c : K) ^ n)) : σ y / y = 1 := by
  have : IsDomain K := (FaithfulSMul.algebraMap_injective K F).isDomain _
  rw [σ.apply_div_self_eq_of_pow_eq (n := n) (y := algebraMap K F c)
    (by rw [hy, map_pow]), AlgEquiv.commutes, div_self (by simp)]

/-- If the domain `K` contains the `n`-th roots of unity, the ratio `σ w / w` is the product
of `σ y / y` and `σ y' / y'` whenever `w ^ n = (y * y') ^ n`. -/
theorem _root_.AlgEquiv.apply_div_self_eq_mul_of_pow_eq (σ : F ≃ₐ[K] F) {y y' w : F}
    (hw : w ^ n = (y * y') ^ n) : σ w / w = σ y / y * (σ y' / y') := by
  rw [σ.apply_div_self_eq_of_pow_eq hw, map_mul, mul_div_mul_comm]

/-- If the domain `K` contains the `n`-th roots of unity, the Kummer pairing `σ y / y` at an
`n`-th root `y` of an element of `K` is multiplicative in `σ`. -/
theorem _root_.AlgEquiv.mul_apply_div_self_of_pow_eq (σ τ : F ≃ₐ[K] F) {y : F} {a : K}
    (hy : y ^ n = algebraMap K F a) : (σ * τ) y / y = σ y / y * (τ y / y) := by
  by_cases hy0 : y = 0
  · simp [hy0]
  obtain ⟨z, hz⟩ := τ.exists_apply_eq_algebraMap_mul_of_pow_eq hy
  rw [AlgEquiv.mul_apply, hz, map_mul, AlgEquiv.commutes,
    mul_div_cancel_right₀ _ hy0, mul_div_assoc, mul_comm]

/-- The Kummer character of a nonzero `n`-th root `y` of an element of `K`, with values in
the `n`-th roots of unity of the extension field `F`. -/
noncomputable def kummerCharacterOfPowEq {y : F} {a : K} (hy0 : y ≠ 0)
    (hy : y ^ n = algebraMap K F a) : (F ≃ₐ[K] F) →* rootsOfUnity n F :=
  MonoidHom.mk' (fun σ ↦ rootsOfUnity.mkOfPowEq (σ y / y)
    (apply_div_pow_eq_one hy0 (by rw [hy, AlgEquiv.commutes]))) (by
      intro σ τ
      ext
      simp only [rootsOfUnity.coe_mkOfPowEq, Subgroup.coe_mul, Units.val_mul]
      exact σ.mul_apply_div_self_of_pow_eq τ hy)

/-- The Kummer character records the ratio by which an automorphism moves the radical. -/
@[simp]
theorem coe_kummerCharacterOfPowEq_apply {y : F} {a : K} (hy0 : y ≠ 0)
    (hy : y ^ n = algebraMap K F a) (σ : F ≃ₐ[K] F) :
    ((kummerCharacterOfPowEq hy0 hy σ : Fˣ) : F) = σ y / y :=
  rootsOfUnity.coe_mkOfPowEq _

/-- The Kummer character `σ ↦ σ y / y` of a nonzero `n`-th root `y` of an element of `K`, with
values in the `n`-th roots of unity of the base `K`. It is `TauCeti.kummerCharacterOfPowEq` read
through the identification of the `n`-th roots of unity of `K` with those of `F`. -/
noncomputable def baseKummerCharacterOfPowEq {y : F} {a : K} (hy0 : y ≠ 0)
    (hy : y ^ n = algebraMap K F a) : (F ≃ₐ[K] F) →* rootsOfUnity n K :=
  have : IsDomain K := (FaithfulSMul.algebraMap_injective K F).isDomain _
  (rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective K F)
    (HasEnoughRootsOfUnity.primitiveRoots_nonempty K n)).symm.toMonoidHom.comp
      (kummerCharacterOfPowEq hy0 hy)

/-- The base-valued Kummer character, read in `F`, records the ratio by which an automorphism moves
the radical. -/
@[simp]
theorem algebraMap_baseKummerCharacterOfPowEq_apply {y : F} {a : K} (hy0 : y ≠ 0)
    (hy : y ^ n = algebraMap K F a) (σ : F ≃ₐ[K] F) :
    algebraMap K F ((baseKummerCharacterOfPowEq hy0 hy σ : Kˣ) : K) = σ y / y := by
  have : IsDomain K := (FaithfulSMul.algebraMap_injective K F).isDomain _
  rw [baseKummerCharacterOfPowEq, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    rootsOfUnityEquivOfPrimitiveRoots_symm_apply, coe_kummerCharacterOfPowEq_apply]

end RootsOfUnity

/-- An `n`-th root of a unit of `K` in a nontrivial `K`-algebra is nonzero. -/
theorem ne_zero_of_pow_eq_algebraMap {K F : Type*} [CommSemiring K] [Semiring F] [Nontrivial F]
    [Algebra K F] {n : ℕ} [NeZero n] {x : F} {a : Kˣ} (hx : x ^ n = algebraMap K F a) :
    x ≠ 0 := by
  rintro rfl
  rw [zero_pow (NeZero.ne n)] at hx
  exact (a.isUnit.map (algebraMap K F)).ne_zero hx.symm

/-- If the domain `K` contains the `n`-th roots of unity, the action of a `K`-automorphism on an
`n`-th root of an element of `K` only depends on its class in the abelianization, through the
Kummer character `σ ↦ σ y / y`. -/
theorem _root_.AlgEquiv.apply_eq_of_abelianization_of_eq {K F : Type*} [CommRing K] [Field F]
    [Algebra K F] [FaithfulSMul K F] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
    {σ σ' : F ≃ₐ[K] F} {y : F} {a : K} (hy : y ^ n = algebraMap K F a)
    (h : Group.Abelianization.of σ = Group.Abelianization.of σ') : σ y = σ' y := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have hχ := congrArg (Group.Abelianization.lift (kummerCharacterOfPowEq hy0 hy)) h
  rw [Group.Abelianization.lift_apply_of, Group.Abelianization.lift_apply_of] at hχ
  apply (div_left_inj₀ hy0).mp
  simpa only [coe_kummerCharacterOfPowEq_apply] using
    congrArg (fun ζ : rootsOfUnity n F ↦ ((ζ : Fˣ) : F)) hχ

/-- If the base field contains the `n`-th roots of unity, an intermediate field contains
an `n`-th root of `a` exactly when it contains any chosen `n`-th root of `a`. -/
theorem _root_.IntermediateField.exists_mem_pow_eq_iff_of_pow_eq
    {K M : Type*} [Field K] [Field M] [Algebra K M] {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity K n] (L : IntermediateField K M) {a α : M} (hα : α ^ n = a) :
    (∃ β ∈ L, β ^ n = a) ↔ α ∈ L := by
  refine ⟨fun ⟨β, hβL, hβ⟩ ↦ ?_, fun h ↦ ⟨α, h, hα⟩⟩
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_mul_of_pow_eq (K := K) (hα.trans hβ.symm)
  rw [hc]
  exact L.mul_mem (L.algebraMap_mem c) hβL

/-- A unit of `K` is an `n`-th power in the unit group of an intermediate field `L` exactly when it
has an `n`-th root in `L`. -/
theorem _root_.IntermediateField.mem_comap_range_powMonoidHom_iff {K M : Type*} [Field K]
    [Field M] [Algebra K M] {n : ℕ} {L : IntermediateField K M} {a : Kˣ} :
    a ∈ (powMonoidHom n : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L : K →* L)) ↔
      ∃ y ∈ L, y ^ n = algebraMap K M a := by
  rw [Subgroup.mem_comap, ← QuotientGroup.eq_one_iff,
    powMonoidHom_range_mk_eq_one_iff_exists_pow]
  simp [Subtype.ext_iff, Subtype.exists]

/-- If the base field contains the `n`-th roots of unity and `a` has an `n`-th root in a
`K`-algebra `R` mapping to `M`, then every `n`-th root of `a` in `M` comes from `R`. -/
theorem mem_range_algebraMap_of_pow_eq {K R M : Type*} [Field K] [CommRing R] [Field M]
    [Algebra K R] [Algebra K M] [Algebra R M] [IsScalarTower K R M] {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity K n] {a : K} {x : M} (hx : x ^ n = algebraMap K M a) {c : R}
    (hc : c ^ n = algebraMap K R a) :
    x ∈ (algebraMap R M).range := by
  obtain ⟨z, hz⟩ := exists_eq_algebraMap_mul_of_pow_eq (K := K) (x := x) (y := algebraMap R M c)
    (by rw [hx, ← map_pow, hc, ← IsScalarTower.algebraMap_apply])
  exact ⟨algebraMap K R z * c, by rw [map_mul, ← IsScalarTower.algebraMap_apply, hz]⟩

variable {K : Type*} [Field K] (E : Type*) [Field E] [Algebra K E] (n : ℕ)

/-- The **Kummer field** `K(Δ^{1/n})`: the subfield of `E` generated over `K` by the `n`-th roots
in `E` of the elements of the subgroup `Δ` of `Kˣ`. -/
def kummerField (Δ : Subgroup Kˣ) : IntermediateField K E :=
  adjoin K {x : E | ∃ a ∈ Δ, x ^ n = algebraMap K E a}

variable {E n} {Δ : Subgroup Kˣ}

/-- `K(Δ^{1/n})` is the subfield of `E` generated over `K` by the `n`-th roots of the elements of
`Δ`. -/
theorem kummerField_def :
    kummerField E n Δ = adjoin K {x : E | ∃ a ∈ Δ, x ^ n = algebraMap K E a} :=
  (rfl)

/-- An `n`-th root of an element of `Δ` lies in `K(Δ^{1/n})`. -/
theorem mem_kummerField_of_pow_eq {x : E} {a : Kˣ} (ha : a ∈ Δ)
    (hx : x ^ n = algebraMap K E a) : x ∈ kummerField E n Δ :=
  subset_adjoin _ _ ⟨a, ha, hx⟩

/-- If every element of `Δ` has an `n`-th root in `E`, then it has one in `K(Δ^{1/n})`. -/
theorem exists_pow_eq_kummerField (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    ∀ a ∈ Δ, ∃ y : kummerField E n Δ, y ^ n = algebraMap K (kummerField E n Δ) a := by
  intro a ha
  obtain ⟨x, hx⟩ := hroots a ha
  exact ⟨⟨x, mem_kummerField_of_pow_eq ha hx⟩, Subtype.ext (by simpa using hx)⟩

/-- Let `R → K` be a homomorphism. If every unit of `R` has an `n`-th root in `E`, then it has one
in the Kummer field of the image of `Rˣ` in `Kˣ`. -/
theorem exists_pow_eq_kummerField_range_units {R : Type*} [CommSemiring R] [Algebra R K]
    [Algebra R E] [IsScalarTower R K E]
    (hroots : ∀ a : R, IsUnit a → ∃ x : E, x ^ n = algebraMap R E a) (a : R) (ha : IsUnit a) :
    ∃ y : kummerField E n (Units.map (algebraMap R K : R →* K)).range,
      y ^ n = algebraMap R _ a := by
  have h := exists_pow_eq_kummerField (E := E) (n := n)
    (Δ := (Units.map (algebraMap R K : R →* K)).range) (by
      rintro _ ⟨u, rfl⟩
      simpa [← IsScalarTower.algebraMap_apply R K E] using hroots u u.isUnit)
  simpa [← IsScalarTower.algebraMap_apply R K] using h _ ⟨ha.unit, rfl⟩

/-- The Kummer field `K(Δ^{1/n})` is generated over `K` by the `n`-th roots of the elements of `Δ`
that it contains, viewed as elements of `K(Δ^{1/n})` itself. -/
theorem adjoin_pow_eq_algebraMap_kummerField_eq_top :
    adjoin K {y : kummerField E n Δ | ∃ a ∈ Δ, y ^ n = algebraMap K _ a} = ⊤ := by
  apply lift_injective
  rw [lift_adjoin, lift_top]
  refine Eq.trans ?_ kummerField_def.symm
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨a, ha, hy⟩, rfl⟩
    exact ⟨a, ha, by simpa using congrArg Subtype.val hy⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨⟨x, mem_kummerField_of_pow_eq ha hx⟩, ⟨a, ha, Subtype.ext (by simpa using hx)⟩, rfl⟩

/-- `K(Δ^{1/n})` is the smallest subfield containing the `n`-th roots of the elements of `Δ`. -/
theorem kummerField_le_iff {F : IntermediateField K E} :
    kummerField E n Δ ≤ F ↔ ∀ a ∈ Δ, ∀ x : E, x ^ n = algebraMap K E a → x ∈ F := by
  rw [kummerField_def, adjoin_le_iff]
  exact ⟨fun h a ha x hx ↦ h ⟨a, ha, hx⟩, fun h _ ⟨a, ha, hx⟩ ↦ h a ha _ hx⟩

/-- If `K` contains the `n`-th roots of unity and the elements of `Δ` have `n`-th roots in `E`,
then the Kummer field `K(Δ^{1/n})` lies in `L` exactly when the elements of `Δ` are `n`-th powers
in `L`. -/
theorem kummerField_le_iff_le_comap [NeZero n] [HasEnoughRootsOfUnity K n]
    {L : IntermediateField K E} (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    kummerField E n Δ ≤ L ↔
      Δ ≤ (powMonoidHom n : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L : K →* L)) := by
  refine kummerField_le_iff.trans ⟨fun h a ha ↦ ?_, fun h a ha x hx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hroots a ha
    exact mem_comap_range_powMonoidHom_iff.2 ⟨x, h a ha x hx, hx⟩
  · exact (L.exists_mem_pow_eq_iff_of_pow_eq hx).1 (mem_comap_range_powMonoidHom_iff.1 (h ha))

/-- `K(Δ^{1/n})` is monotone in `Δ`. -/
theorem kummerField_mono {Δ' : Subgroup Kˣ} (h : Δ ≤ Δ') :
    kummerField E n Δ ≤ kummerField E n Δ' :=
  kummerField_le_iff.2 fun _ ha _ hx ↦ mem_kummerField_of_pow_eq (h ha) hx

section Finite

variable [NeZero n]

/-- `K(Δ^{1/n})/K` is finite when `Δ ∩ (Kˣ)ⁿ` has finite index in `Δ`: it is generated by the
`n`-th roots of finitely many representatives of `Δ` modulo `n`-th powers. -/
instance finiteDimensional_kummerField
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ] :
    FiniteDimensional K (kummerField E n Δ) := by
  classical
  set P := (powMonoidHom n : Kˣ →* Kˣ).range
  have : (P.subgroupOf Δ).FiniteIndex := ⟨Subgroup.relIndex_ne_zero⟩
  -- The roots of `Xⁿ - b`, for `b` running over representatives of `Δ` modulo `n`-th powers.
  let S : Set E := ⋃ d : Δ ⧸ P.subgroupOf Δ, ((X : K[X]) ^ n - C ((d.out : Kˣ) : K)).rootSet E
  have : Finite S := (Set.finite_iUnion fun _ ↦ rootSet_finite _ _).to_subtype
  have : FiniteDimensional K (adjoin K S) := finiteDimensional_adjoin fun x hx ↦ by
    obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hx
    exact (isAlgebraic_of_mem_rootSet hd).isIntegral
  have hle : kummerField E n Δ ≤ adjoin K S := by
    refine kummerField_le_iff.2 fun a ha x hx ↦ ?_
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (P.subgroupOf Δ) ⟨a, ha⟩
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 h.property
    -- `x * c` is a root of `Xⁿ - b` for the representative `b = a * cⁿ` of the class of `a`.
    have hxc : x * algebraMap K E c ∈ S := Set.mem_iUnion.2 ⟨_, by
      rw [mem_rootSet_X_pow_sub_C (NeZero.ne n), hh, mul_pow, hx]
      simp [← hc]⟩
    rw [← mul_div_cancel_right₀ x (by simp : algebraMap K E c ≠ 0)]
    exact div_mem (subset_adjoin _ _ hxc) (IntermediateField.algebraMap_mem _ _)
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

end Finite

section Galois

variable [NeZero n] [HasEnoughRootsOfUnity K n]

/-- **`K(Δ^{1/n})/K` is an abelian Galois extension** when `K` contains the `n`-th roots of unity.
Each generator is a root of a separable binomial `Xⁿ - a` that splits in `K(Δ^{1/n})`, and each
automorphism multiplies each generator by a constant, so any two automorphisms commute. -/
instance isAbelianGalois_kummerField : IsAbelianGalois K (kummerField E n Δ) := by
  set M := kummerField E n Δ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have : NeZero (n : K) := hζ.neZero'
  have hdvd {x : E} {a : Kˣ} (hx : x ^ n = algebraMap K E a) :
      minpoly K x ∣ (X : K[X]) ^ n - C (a : K) :=
    minpoly.dvd K x (by rw [map_sub, map_pow, aeval_X, aeval_C, hx, sub_self])
  have hgen {x : E} {a : Kˣ} (ha : a ∈ Δ) (hx : x ^ n = algebraMap K E a) :
      (⟨x, mem_kummerField_of_pow_eq ha hx⟩ : M) ^ n = algebraMap K M a :=
    Subtype.ext (by simpa using hx)
  have : Algebra.IsSeparable K M := (isSeparable_adjoin_iff_isSeparable K E).2
    fun x ⟨a, _, hx⟩ ↦ (separable_X_pow_sub_C (a : K) (NeZero.ne _) a.ne_zero).of_dvd (hdvd hx)
  have : Normal K M := by
    refine ⟨fun y ↦ ?_⟩
    rw [IntermediateField.minpoly_eq]
    refine splits_of_mem_adjoin K E (S := {x : E | ∃ a ∈ Δ, x ^ n = algebraMap K E a})
      (fun x ⟨a, ha, hx⟩ ↦ ⟨⟨_, monic_X_pow_sub_C (a : K) (NeZero.ne n), by
        rw [eval₂_sub, eval₂_X_pow, eval₂_C, hx, sub_self]⟩, ?_⟩) y.property
    refine Splits.of_dvd ?_ (Polynomial.map_ne_zero (X_pow_sub_C_ne_zero (NeZero.pos n) _))
      (Polynomial.map_dvd _ (hdvd hx))
    simpa using X_pow_sub_C_splits_of_isPrimitiveRoot
      (hζ.map_of_injective (algebraMap K M).injective) (hgen ha hx)
  -- Two automorphisms commute on each generator, since both move it by a constant factor.
  have hcomm (σ τ : M ≃ₐ[K] M) (y : M) {a : Kˣ} (hy : y ^ n = algebraMap K M a) :
      (σ * τ) y = (τ * σ) y := by
    obtain ⟨z, hz⟩ := σ.exists_apply_eq_algebraMap_mul_of_pow_eq hy
    obtain ⟨w, hw⟩ := τ.exists_apply_eq_algebraMap_mul_of_pow_eq hy
    simp only [AlgEquiv.mul_apply, hz, hw, map_mul, AlgEquiv.commutes]
    ring
  exact { is_comm := ⟨fun σ τ ↦ AlgEquiv.coe_toAlgHom_injective <|
    algHom_ext_of_eq_adjoin K kummerField_def fun x ⟨a, ha, hx⟩ ↦ hcomm σ τ _ (hgen ha hx)⟩ }

omit [NeZero n] in
/-- **The Galois group of a Kummer extension has exponent dividing the radical exponent.**
Every `K`-automorphism of `K(Δ^{1/n})`, raised to the `n`-th power, fixes each radical generator.
-/
theorem exponent_algEquiv_kummerField_dvd :
    Monoid.exponent (kummerField E n Δ ≃ₐ[K] kummerField E n Δ) ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  have : NeZero n := ⟨hn⟩
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro σ
  apply AlgEquiv.coe_toAlgHom_injective
  refine algHom_ext_of_eq_adjoin K kummerField_def fun x ⟨a, ha, hx⟩ ↦ ?_
  let y : kummerField E n Δ := ⟨x, mem_kummerField_of_pow_eq ha hx⟩
  have hy : y ^ n = algebraMap K (kummerField E n Δ) a :=
    Subtype.ext (by simpa using hx)
  have hy0 : y ≠ 0 := ne_zero_of_pow_eq_algebraMap hy
  have hpow (k : ℕ) : (σ ^ k) y / y = (σ y / y) ^ k := by
    induction k with
    | zero => simp [hy0]
    | succ k ih => rw [pow_succ, AlgEquiv.mul_apply_div_self_of_pow_eq _ _ hy, ih, pow_succ]
  have hone : (σ y / y) ^ n = 1 := by
    rw [div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self (by simp)]
  rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.one_apply, ← div_eq_one_iff_eq hy0,
    hpow, hone]

/-- In the Galois group of `K(Δ^{1/n})/K`, an automorphism is determined by how it moves one
chosen `n`-th root `r a` of each `a ∈ Δ`. -/
theorem algEquiv_ext_of_apply_div_self_eq {r : Δ → kummerField E n Δ}
    (hr : ∀ a, r a ^ n = algebraMap K _ ((a : Kˣ) : K)) {σ τ : kummerField E n Δ ≃ₐ[K] _}
    (h : ∀ a, σ (r a) / r a = τ (r a) / r a) : σ = τ := by
  refine AlgEquiv.coe_toAlgHom_injective <|
    algHom_ext_of_eq_adjoin K kummerField_def fun x ⟨a, ha, hx⟩ ↦ ?_
  have hy : (⟨x, mem_kummerField_of_pow_eq ha hx⟩ : kummerField E n Δ) ^ n = algebraMap K _ a :=
    Subtype.ext (by simpa using hx)
  have hpow := hy.trans (hr ⟨a, ha⟩).symm
  have hσ := σ.apply_div_self_eq_of_pow_eq hpow
  have hτ := τ.apply_div_self_eq_of_pow_eq hpow
  rw [h, ← hτ, div_left_inj₀ (ne_zero_of_pow_eq_algebraMap hy)] at hσ
  exact hσ

/-- A chosen `n`-th root of `a ∈ Δ` in `K(Δ^{1/n})`. -/
private noncomputable def kummerRoot (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (a : Δ) : kummerField E n Δ :=
  (exists_pow_eq_kummerField hroots a a.property).choose

omit [NeZero n] [HasEnoughRootsOfUnity K n] in
private theorem kummerRoot_pow (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) (a : Δ) :
    kummerRoot hroots a ^ n = algebraMap K (kummerField E n Δ) ((a : Kˣ) : K) :=
  (exists_pow_eq_kummerField hroots a a.property).choose_spec

/-- The Kummer characters `τ ↦ τ β / β` of the elements `a ∈ Δ`, for a chosen `n`-th root `β` of
`a`, as a homomorphism in `a`. -/
private noncomputable def kummerCharacterHom
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Δ →* ((kummerField E n Δ ≃ₐ[K] kummerField E n Δ) →* rootsOfUnity n K) where
  toFun a := baseKummerCharacterOfPowEq (ne_zero_of_pow_eq_algebraMap (kummerRoot_pow hroots a))
    (kummerRoot_pow hroots a)
  map_one' := MonoidHom.ext fun σ ↦ restrictRootsOfUnity_injective
      (algebraMap K (kummerField E n Δ)) n (algebraMap K _).injective <|
      Subtype.ext <| Units.ext <| by
    rw [restrictRootsOfUnity_coe_apply, algebraMap_baseKummerCharacterOfPowEq_apply,
      σ.apply_div_self_eq_one_of_pow_eq (n := n) (c := 1) (by simp [kummerRoot_pow])]
    simp
  map_mul' a b := MonoidHom.ext fun σ ↦ restrictRootsOfUnity_injective
      (algebraMap K (kummerField E n Δ)) n (algebraMap K _).injective <|
      Subtype.ext <| Units.ext <| by
    simp only [restrictRootsOfUnity_coe_apply, mul_apply, Subgroup.coe_mul, Units.val_mul, map_mul,
      algebraMap_baseKummerCharacterOfPowEq_apply]
    exact σ.apply_div_self_eq_mul_of_pow_eq (n := n) (by simp [mul_pow, kummerRoot_pow])

private theorem algebraMap_kummerCharacterHom_apply
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) (a : Δ)
    (σ : kummerField E n Δ ≃ₐ[K] kummerField E n Δ) :
    algebraMap K _ ((kummerCharacterHom hroots a σ : Kˣ) : K) =
      σ (kummerRoot hroots a) / kummerRoot hroots a :=
  algebraMap_baseKummerCharacterOfPowEq_apply _ _ σ

/-- The Kummer character of an element of `Δ` that is an `n`-th power in `K` is trivial. -/
private theorem le_ker_kummerCharacterHom
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ ≤ (kummerCharacterHom hroots).ker := by
  intro a ha
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 ha
  refine MonoidHom.mem_ker.2 <| MonoidHom.ext fun σ ↦ restrictRootsOfUnity_injective
    (algebraMap K (kummerField E n Δ)) n (algebraMap K _).injective <|
    Subtype.ext <| Units.ext ?_
  rw [restrictRootsOfUnity_coe_apply, algebraMap_kummerCharacterHom_apply,
    σ.apply_div_self_eq_one_of_pow_eq (n := n) (c := c) (by simp [kummerRoot_pow, ← hc])]
  simp

/-- **The Kummer pairing.** Let `K` contain the `n`-th roots of unity and let every element of `Δ`
have an `n`-th root in `E`. For `τ` in the Galois group of `K(Δ^{1/n})/K`, `⟨τ, a⟩ = τ β / β`,
for any `n`-th root `β` of `a ∈ Δ`, is an `n`-th root of unity of `K` which only depends on the
class of `a` modulo `n`-th powers; this is the homomorphism `τ ↦ ⟨τ, ·⟩` into the characters of
`Δ ⧸ (Δ ∩ (Kˣ)ⁿ)`. Its values are characterized by `TauCeti.algebraMap_kummerPairing_mk`. -/
noncomputable def kummerPairing (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    (kummerField E n Δ ≃ₐ[K] kummerField E n Δ) →*
      (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K) :=
  (QuotientGroup.lift _ (kummerCharacterHom hroots) (le_ker_kummerCharacterHom hroots)).flip

/-- **The value of the Kummer pairing**, read in `K(Δ^{1/n})`: `⟨τ, a⟩ = τ β / β` for every
`n`-th root `β` of `a ∈ Δ`. -/
theorem algebraMap_kummerPairing_mk (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (τ : kummerField E n Δ ≃ₐ[K] kummerField E n Δ) (a : Δ) {β : kummerField E n Δ}
    (hβ : β ^ n = algebraMap K _ ((a : Kˣ) : K)) :
    algebraMap K _ ((kummerPairing hroots τ (QuotientGroup.mk a) : Kˣ) : K) = τ β / β := by
  rw [kummerPairing, MonoidHom.flip_apply, QuotientGroup.lift_mk,
    algebraMap_kummerCharacterHom_apply, τ.apply_div_self_eq_of_pow_eq
    (hβ.trans (kummerRoot_pow hroots a).symm)]

/-- **An automorphism moves an `n`-th root by the Kummer pairing**: `τ β = ⟨τ, a⟩ β` for every
`n`-th root `β` of `a ∈ Δ`. -/
theorem apply_eq_algebraMap_kummerPairing_mul
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (τ : kummerField E n Δ ≃ₐ[K] kummerField E n Δ) (a : Δ) {β : kummerField E n Δ}
    (hβ : β ^ n = algebraMap K _ ((a : Kˣ) : K)) :
    τ β = algebraMap K _ ((kummerPairing hroots τ (QuotientGroup.mk a) : Kˣ) : K) * β := by
  rw [algebraMap_kummerPairing_mk hroots τ a hβ,
    div_mul_cancel₀ _ (ne_zero_of_pow_eq_algebraMap hβ)]

/-- **An automorphism of `K(Δ^{1/n})/K` is determined by its Kummer character**, since the `n`-th
roots of the elements of `Δ` generate `K(Δ^{1/n})`. No finiteness is needed. -/
theorem kummerPairing_injective (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Function.Injective (kummerPairing hroots) := by
  refine fun σ τ h ↦ algEquiv_ext_of_apply_div_self_eq (kummerRoot_pow hroots) fun a ↦ ?_
  rw [← algebraMap_kummerPairing_mk hroots σ a (kummerRoot_pow hroots a),
    ← algebraMap_kummerPairing_mk hroots τ a (kummerRoot_pow hroots a), h]

/-- **An element of `Δ` is determined modulo `n`-th powers by its pairing with the Galois group
of `K(Δ^{1/n})/K`**: if `a ∈ Δ` pairs trivially with every automorphism, its `n`-th roots are fixed
by the Galois group, hence lie in `K`, and `a` is an `n`-th power in `K`. No finiteness is needed.
-/
theorem kummerPairing_flip_injective (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Function.Injective (kummerPairing hroots).flip := by
  set r := kummerRoot hroots
  have hr0 (a : Δ) : r a ≠ 0 := ne_zero_of_pow_eq_algebraMap (kummerRoot_pow hroots a)
  intro d₁ d₂ h
  induction d₁ using QuotientGroup.induction_on with | H a => ?_
  induction d₂ using QuotientGroup.induction_on with | H b => ?_
  refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
  have hfix (σ : kummerField E n Δ ≃ₐ[K] _) : σ (r (a⁻¹ * b)) = r (a⁻¹ * b) := by
    have h' : kummerPairing hroots σ (QuotientGroup.mk a) =
        kummerPairing hroots σ (QuotientGroup.mk b) := DFunLike.congr_fun h σ
    rw [← div_eq_one_iff_eq (hr0 _),
      ← algebraMap_kummerPairing_mk hroots σ _ (kummerRoot_pow hroots _), QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, map_mul, map_inv, h', inv_mul_cancel]
    simp
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hfix
  have hc0 : c ≠ 0 := by rintro rfl; exact hr0 _ (by rw [← hc, map_zero])
  refine ⟨Units.mk0 c hc0, Units.ext ((algebraMap K (kummerField E n Δ)).injective ?_)⟩
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hc, kummerRoot_pow]

/-- **The Galois group of `K(Δ^{1/n})/K` embeds in the characters of `Δ` modulo `n`-th powers**,
by the Kummer pairing; so its order is at most `[Δ : Δ ∩ (Kˣ)ⁿ]`. -/
private theorem natCard_algEquiv_kummerField_le
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Nat.card (kummerField E n Δ ≃ₐ[K] kummerField E n Δ) ≤
      (powMonoidHom n : Kˣ →* Kˣ).range.relIndex Δ := by
  have : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex :=
    ⟨Subgroup.relIndex_ne_zero⟩
  have hι : Function.Injective ((Units.coeHom K).comp (rootsOfUnity n K).subtype) :=
    Units.val_injective.comp Subtype.val_injective
  have := finite_monoidHom_of_injective
    (G := Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) hι
  exact (Nat.card_le_card_of_injective _ (kummerPairing_injective hroots)).trans
    (natCard_monoidHom_le_of_injective hι)

/-- **`Δ` modulo `n`-th powers embeds in the characters of the Galois group of `K(Δ^{1/n})/K`**,
by the Kummer pairing; so `[Δ : Δ ∩ (Kˣ)ⁿ]` is at most the order of the Galois group. -/
private theorem relIndex_le_natCard_algEquiv_kummerField
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    (powMonoidHom n : Kˣ →* Kˣ).range.relIndex Δ ≤
      Nat.card (kummerField E n Δ ≃ₐ[K] kummerField E n Δ) := by
  have hι : Function.Injective ((Units.coeHom K).comp (rootsOfUnity n K).subtype) :=
    Units.val_injective.comp Subtype.val_injective
  have := finite_monoidHom_of_injective (G := kummerField E n Δ ≃ₐ[K] kummerField E n Δ) hι
  exact (Nat.card_le_card_of_injective _ (kummerPairing_flip_injective hroots)).trans
    (natCard_monoidHom_le_of_injective hι)

/-- **The degree of a Kummer extension.** If `K` contains the `n`-th roots of unity and every
element of `Δ` has an `n`-th root in `E`, then `[K(Δ^{1/n}) : K] = [Δ : Δ ∩ (Kˣ)ⁿ]`, the order of
the image of `Δ` in `Kˣ ⧸ (Kˣ)ⁿ`, as soon as this index is finite. -/
theorem finrank_kummerField [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    finrank K (kummerField E n Δ) = (powMonoidHom n : Kˣ →* Kˣ).range.relIndex Δ := by
  rw [← IsGalois.card_aut_eq_finrank]
  exact le_antisymm (natCard_algEquiv_kummerField_le hroots)
    (relIndex_le_natCard_algEquiv_kummerField hroots)

/-- **The elements of `Δ` that become `n`-th powers in a subfield `L`.** If `K` contains the `n`-th
roots of unity, every element of `Δ` has an `n`-th root in `E`, `[Δ : Δ ∩ (Kˣ)ⁿ]` is finite and `L`
is a finite subextension of `E`, then `[K(Δ^{1/n}) : K] ≤ [Δ : Δ ∩ (Lˣ)ⁿ] · [L : K]`, where
`Δ ∩ (Lˣ)ⁿ` consists of the elements of `Δ` that are `n`-th powers in `L`. -/
theorem finrank_kummerField_le_relIndex_mul_finrank
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) (L : IntermediateField K E)
    [FiniteDimensional K L] :
    finrank K (kummerField E n Δ) ≤
      ((powMonoidHom n : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L).toMonoidHom)).relIndex
        Δ * finrank K L := by
  set P := (powMonoidHom n : Kˣ →* Kˣ).range
  set D := (powMonoidHom n : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L).toMonoidHom)
  have hPD : P ≤ D := by
    rintro _ ⟨c, rfl⟩
    exact ⟨Units.map (algebraMap K L).toMonoidHom c, by simp⟩
  -- `[Δ : Δ ∩ (Kˣ)ⁿ] = [Δ ∩ (Lˣ)ⁿ : Δ ∩ (Kˣ)ⁿ] · [Δ : Δ ∩ (Lˣ)ⁿ]`.
  have hidx : P.relIndex (D ⊓ Δ) * D.relIndex Δ = P.relIndex Δ := by
    rw [Subgroup.relIndex_inf_mul_relIndex, inf_eq_left.mpr hPD]
  have : P.IsFiniteRelIndex (D ⊓ Δ) :=
    ⟨left_ne_zero_of_mul (hidx.trans_ne Subgroup.IsFiniteRelIndex.relIndex_ne_zero)⟩
  -- The `n`-th roots of the elements of `Δ ∩ (Lˣ)ⁿ` lie in `L`.
  have hle : kummerField E n (D ⊓ Δ) ≤ L :=
    (kummerField_le_iff_le_comap fun a ha ↦ hroots a (Subgroup.mem_inf.mp ha).2).2 inf_le_left
  calc finrank K (kummerField E n Δ) = P.relIndex (D ⊓ Δ) * D.relIndex Δ := by
        rw [finrank_kummerField hroots, hidx]
    _ = finrank K (kummerField E n (D ⊓ Δ)) * D.relIndex Δ := by
        rw [finrank_kummerField fun a ha ↦ hroots a (Subgroup.mem_inf.mp ha).2]
    _ ≤ finrank K L * D.relIndex Δ :=
        Nat.mul_le_mul_right _ (IntermediateField.finrank_le_of_le_right hle)
    _ = D.relIndex Δ * finrank K L := mul_comm _ _

end Galois

end TauCeti

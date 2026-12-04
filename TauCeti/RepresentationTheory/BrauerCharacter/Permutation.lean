/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
import Mathlib.GroupTheory.GroupAction.Period
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.LinearAlgebra.Charpoly.Degree
import TauCeti.RepresentationTheory.OfMulAction.Charpoly
public import TauCeti.RepresentationTheory.Augmentation.Basic

/-!
# Brauer characters of permutation modules

Let `k` be a field containing a primitive `m`-th root of unity, `τ : rootsOfUnity m k ≃*
rootsOfUnity m L` with `L` a domain, and `G` a group acting on a finite set `Ω`. At an element `g`
of order prime to `p` and dividing `m`, the Brauer character of the permutation module `k[Ω]` is
the number of fixed points of `g` on `Ω` (`Representation.brauerCharacter_ofMulAction`).

The characteristic polynomial of `g` on `k[Ω]` is `∏ (X ^ d - 1)` over the cycle lengths `d` of
`g` on `Ω` (`Representation.charpoly_ofMulAction`). Each `d` divides `m`, so the roots of
`X ^ d - 1` in `k` are the powers of a primitive `d`-th root of unity, and their lifts along `τ`
are the powers of a primitive `d`-th root of unity of `L`: they sum to `0` unless `d = 1`
(`TauCeti.sum_map_rootsOfUnityLift_nthRoots_one`).

For `Ω = G ⧸ H` this gives the induction formula for the trivial module, the permutation module
on `G ⧸ H` being the module induced from the trivial module of `H`:
`|H| φ(g) = #{x ∈ G | x⁻¹ g x ∈ H}` (`Representation.natCard_mul_brauerCharacter_ofMulAction`).

The augmentation subrepresentation of `k[Ω]`, the vectors whose coefficients sum to zero, has the
trivial quotient `k`, so at a `p`-regular element its Brauer character is that of `k[Ω]` less `1`
(`Representation.brauerCharacter_augmentationSubrepresentation`), in every characteristic.

The scalar extension `K ⊗ k[Ω]` is `K[Ω]`, and the characteristic polynomial of the augmentation
subrepresentation does not depend on the field beyond the change of coefficients. So for every
field `k`, which need not contain a primitive `m`-th root of unity, and every extension `K` of `k`,
the scalar extensions `K ⊗ k[Ω]` and `K ⊗ ker(sum)` have the Brauer characters, computed over `K`,
of `K[Ω]` and of its augmentation subrepresentation
(`Representation.brauerCharacter_baseChange_ofMulAction`,
`Representation.brauerCharacter_baseChange_augmentationSubrepresentation`). When `K` contains a
primitive `m`-th root of unity, the results above evaluate them.

## Main results

* `Representation.brauerCharacter_ofMulAction`: the Brauer character of a permutation module
  counts fixed points.
* `Representation.natCard_mul_brauerCharacter_ofMulAction`: the induction formula for the
  trivial module.
* `Representation.brauerCharacter_augmentationSubrepresentation`: the Brauer character of the
  augmentation subrepresentation is that of `k[Ω]` less `1`.
* `Representation.brauerCharacter_baseChange_ofMulAction`,
  `Representation.brauerCharacter_baseChange_augmentationSubrepresentation`: for every field `k`,
  which need not contain a primitive `m`-th root of unity, the scalar extensions of `k[Ω]` and of
  its augmentation subrepresentation to `K` have the Brauer characters of `K[Ω]` and of its
  augmentation subrepresentation.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, 2016, §10.1, p. 170, and
  Proposition 10.1.3, pp. 170–171.
-/

public section

open Module Polynomial

namespace Representation

open TauCeti

variable {k L G Ω : Type*} [Field k] [CommRing L] [IsDomain L] {m : ℕ} [NeZero m]
  [Group G] [MulAction G Ω] [Finite Ω] (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)

/-- **The Brauer character of a permutation module counts fixed points.** Let `G` act on a finite
set `Ω`, and let `k` contain a primitive `m`-th root of unity. At an element `g` of order prime to
`p` and dividing `m`, the Brauer character of the permutation module `k[Ω]` is the number of
points of `Ω` fixed by `g`. -/
theorem brauerCharacter_ofMulAction [HasEnoughRootsOfUnity k m] {g : G}
    (hg : p.Coprime (orderOf g)) (hgm : orderOf g ∣ m) :
    (ofMulAction k G Ω).brauerCharacter p τ g = Nat.card (MulAction.fixedBy Ω g) := by
  classical
  let := Fintype.ofFinite Ω
  let π : Equiv.Perm Ω := MulAction.toPerm g
  have hπ : ⇑π = (g • ·) := funext (MulAction.toPerm_apply g)
  have hdvd {d : ℕ} (hd : d ∈ π.fullCycleType) : d ∣ m := by
    obtain ⟨x, rfl⟩ := Equiv.Perm.mem_fullCycleType_iff.1 hd
    rw [hπ, ← MulAction.period_eq_minimalPeriod]
    exact (MulAction.period_dvd_orderOf g x).trans hgm
  rw [brauerCharacter_of_coprime p τ _ hg, charpoly_ofMulAction,
    roots_multiset_prod _ (by
      simp only [Multiset.mem_map, not_exists, not_and]
      intro d hd h
      exact X_pow_sub_C_ne_zero (Equiv.Perm.pos_of_mem_fullCycleType hd) (1 : k)
        (by simpa using h)),
    Multiset.bind_map, Multiset.map_bind, Multiset.sum_bind]
  have hsum : (π.fullCycleType.map fun d ↦ ((X ^ d - 1 : k[X]).roots.map
      (rootsOfUnityLift τ)).sum) = π.fullCycleType.map fun d ↦ if d = 1 then (1 : L) else 0 :=
    Multiset.map_congr rfl fun d hd ↦ by
      have h : (X ^ d - 1 : k[X]).roots = nthRoots d 1 := by simp [nthRoots]
      rw [h, sum_map_rootsOfUnityLift_nthRoots_one τ (hdvd hd)]
  rw [hsum, Multiset.sum_map_eq_nsmul_single 1 fun d hd _ ↦ ite_eq_right hd, ite_eq_left rfl,
    nsmul_one, Equiv.Perm.count_one_fullCycleType_eq_card_filter, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp [hπ, MulAction.mem_fixedBy]

/-- **The induction formula for the trivial module.** The permutation module `k[G ⧸ H]` is the
module induced from the trivial module of `H`, and at an element `g` of order prime to `p` and
dividing `m` its Brauer character satisfies `|H| φ(g) = #{x ∈ G | x⁻¹ g x ∈ H}`. -/
theorem natCard_mul_brauerCharacter_ofMulAction [HasEnoughRootsOfUnity k m] (H : Subgroup G)
    [Finite (G ⧸ H)] {g : G} (hg : p.Coprime (orderOf g)) (hgm : orderOf g ∣ m) :
    Nat.card H * (ofMulAction k G (G ⧸ H)).brauerCharacter p τ g =
      Nat.card {x : G // x⁻¹ * g * x ∈ H} := by
  rw [brauerCharacter_ofMulAction p τ hg hgm, ← Nat.cast_mul, H.natCard_mul_natCard_fixedBy]

omit [IsDomain L] in
/-- **The Brauer character of the augmentation subrepresentation** of `k[Ω]` is the Brauer
character of `k[Ω]` less `1` at every `p`-regular element: the quotient by it is the trivial
module `k`. No hypothesis on `|Ω|` in `k` is needed. -/
theorem brauerCharacter_augmentationSubrepresentation [Nonempty Ω] {g : G}
    (hg : p.Coprime (orderOf g)) :
    (augmentationSubrepresentation k G Ω).toRepresentation.brauerCharacter p τ g =
      (ofMulAction k G Ω).brauerCharacter p τ g - 1 := by
  have : Module.Finite k (MonoidAlgebra k Ω) := Module.Finite.of_basis (MonoidAlgebra.basis Ω k)
  rw [brauerCharacter_of_coprime p τ _ hg, brauerCharacter_of_coprime p τ _ hg,
    ← charpoly_augmentationSubrepresentation_mul_X_sub_one, ← C_1,
    roots_mul ((LinearMap.charpoly_monic _).mul (monic_X_sub_C 1)).ne_zero,
    roots_X_sub_C, Multiset.map_add, Multiset.sum_add]
  simp [rootsOfUnityLift_one]

/-- At an element of order prime to `p` and dividing `m`, the Brauer character of the
augmentation subrepresentation of `k[Ω]` is the number of fixed points less `1`. -/
theorem brauerCharacter_augmentationSubrepresentation_eq_natCard_sub_one
    [HasEnoughRootsOfUnity k m] [Nonempty Ω] {g : G} (hg : p.Coprime (orderOf g))
    (hgm : orderOf g ∣ m) :
    (augmentationSubrepresentation k G Ω).toRepresentation.brauerCharacter p τ g =
      Nat.card (MulAction.fixedBy Ω g) - 1 := by
  rw [brauerCharacter_augmentationSubrepresentation p τ hg, brauerCharacter_ofMulAction p τ hg hgm]

section BaseChange

variable {K : Type*} [Field K] [Algebra k K]

/-- The characteristic polynomial of `g` on the augmentation subrepresentation of `k[Ω]`, mapped
to an extension `K` of `k`, is its characteristic polynomial on the augmentation
subrepresentation of `K[Ω]`. -/
theorem charpoly_augmentationSubrepresentation_map (g : G) :
    ((augmentationSubrepresentation k G Ω).toRepresentation g).charpoly.map (algebraMap k K) =
      ((augmentationSubrepresentation K G Ω).toRepresentation g).charpoly := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · -- `k[Ω]` and `K[Ω]` are zero modules, so both characteristic polynomials are `1`.
    have : Subsingleton (augmentationSubrepresentation k G Ω).toSubmodule :=
      ⟨fun v w => Subtype.ext (MonoidAlgebra.coeff_inj.mp (Finsupp.ext fun x => hΩ.elim x))⟩
    have : Subsingleton (augmentationSubrepresentation K G Ω).toSubmodule :=
      ⟨fun v w => Subtype.ext (MonoidAlgebra.coeff_inj.mp (Finsupp.ext fun x => hΩ.elim x))⟩
    rw [LinearMap.charpoly_eq_one_of_subsingleton, LinearMap.charpoly_eq_one_of_subsingleton,
      Polynomial.map_one]
  have h := congrArg (Polynomial.map (algebraMap k K))
    (charpoly_augmentationSubrepresentation_mul_X_sub_one (k := k) (X := Ω) g)
  rw [Polynomial.map_mul, charpoly_ofMulAction_map,
    ← charpoly_augmentationSubrepresentation_mul_X_sub_one (k := K) (X := Ω) g] at h
  simpa using mul_right_cancel₀ (X_sub_C_ne_zero (1 : K)) (by simpa using h)

omit [IsDomain L] in
/-- **The Brauer character of `K ⊗ k[Ω]`** is that of the permutation module `K[Ω]`, at every
element, for every field extension `K` of `k`: `k` need not contain any root of unity. -/
theorem brauerCharacter_baseChange_ofMulAction (τ' : rootsOfUnity m K ≃* rootsOfUnity m L)
    (g : G) :
    ((ofMulAction k G Ω).baseChange K).brauerCharacter p τ' g =
      (ofMulAction K G Ω).brauerCharacter p τ' g :=
  congrFun (Equiv.brauerCharacter_eq p τ' (baseChangeOfMulActionEquiv k K G Ω)) g

omit [IsDomain L] in
/-- **The Brauer character of the scalar extension of the augmentation subrepresentation** of
`k[Ω]` to a field extension `K` of `k` is that of the augmentation subrepresentation of `K[Ω]`,
at every element: `k` need not contain any root of unity. -/
theorem brauerCharacter_baseChange_augmentationSubrepresentation
    (τ' : rootsOfUnity m K ≃* rootsOfUnity m L) (g : G) :
    ((augmentationSubrepresentation k G Ω).toRepresentation.baseChange K).brauerCharacter p τ' g =
      (augmentationSubrepresentation K G Ω).toRepresentation.brauerCharacter p τ' g :=
  brauerCharacter_baseChange_eq_of_charpoly p _ K _ τ'
    (charpoly_augmentationSubrepresentation_map g).symm

end BaseChange

end Representation

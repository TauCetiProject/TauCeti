/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.LinearAlgebra.Charpoly.Permutation

/-!
# Brauer characters of permutation modules

Let `k` be a field containing a primitive `m`-th root of unity, `τ : rootsOfUnity m k ≃*
rootsOfUnity m L` with `L` a domain, and `G` a group acting on a finite set `X`. At an element `g`
of order prime to `p` and dividing `m`, the Brauer character of the permutation module `k[X]` is
the number of fixed points of `g` on `X` (`Representation.brauerCharacter_ofMulAction`).

The characteristic polynomial of a permutation is `∏ (X ^ d - 1)` over its cycle lengths `d`
(`Equiv.Perm.charpoly_lmapDomain`). Each `d` divides `m`, so the roots of `X ^ d - 1` in `k` are
the powers of a primitive `d`-th root of unity, and their lifts along `τ` are the powers of a
primitive `d`-th root of unity of `L`: they sum to `0` unless `d = 1`
(`TauCeti.sum_map_rootsOfUnityLift_nthRoots_one`).

For `X = G ⧸ H` this is the induction formula of ModularCharactersAndBlocks §2.1 for the trivial
module, the permutation module on `G ⧸ H` being the module induced from the trivial module of `H`:
`|H| φ(g) = #{x ∈ G | x⁻¹ g x ∈ H}` (`Representation.natCard_mul_brauerCharacter_ofMulAction`).

## Main results

* `TauCeti.sum_map_rootsOfUnityLift_nthRoots_one`: the lifts of the `d`-th roots of unity of `k`
  sum to `1` if `d = 1` and to `0` otherwise, for `d ∣ m`.
* `Representation.brauerCharacter_ofMulAction`: the Brauer character of a permutation module
  counts fixed points.
* `Representation.natCard_mul_brauerCharacter_ofMulAction`: the induction formula for the
  trivial module.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, 2016, §10.1, p. 170, and
  Proposition 10.1.3, pp. 170–171.
-/

public section

open Module Polynomial

namespace TauCeti

variable {k L : Type*} [Field k] [CommRing L] [IsDomain L] {m : ℕ} [NeZero m]
  (τ : rootsOfUnity m k ≃* rootsOfUnity m L)

/-- **The lifts of the `d`-th roots of unity sum to `0` unless `d = 1`.** If `k` contains a
primitive `m`-th root of unity and `d ∣ m`, the roots of `X ^ d - 1` in `k` are the powers of a
primitive `d`-th root of unity `ζ`; their lifts along `τ` are the powers of the primitive `d`-th
root of unity `τ(ζ)` of `L`, which sum to `0` for `d > 1`. -/
theorem sum_map_rootsOfUnityLift_nthRoots_one [HasEnoughRootsOfUnity k m] {d : ℕ} (hd : d ∣ m) :
    ((nthRoots d (1 : k)).map (rootsOfUnityLift τ)).sum = if d = 1 then 1 else 0 := by
  have : NeZero d := ⟨fun h ↦ NeZero.ne m (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  have := HasEnoughRootsOfUnity.of_dvd k hd
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k d
  have hζm : ζ ^ m = 1 := by
    obtain ⟨c, rfl⟩ := hd
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  let u : rootsOfUnity m k := rootsOfUnity.mkOfPowEq ζ hζm
  have hu : IsPrimitiveRoot u d := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff, ← IsPrimitiveRoot.coe_units_iff]
    simpa [u] using hζ
  have hη : IsPrimitiveRoot ((τ u : Lˣ) : L) d := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.coe_submonoidClass_iff]
    exact hu.map_of_injective τ.injective
  have hlift (i : ℕ) : rootsOfUnityLift τ (ζ ^ i * 1) = ((τ u : Lˣ) : L) ^ i := by
    have h : ζ ^ i * 1 = (((u ^ i : rootsOfUnity m k) : kˣ) : k) := by simp [u]
    rw [h, rootsOfUnityLift_coe, map_pow]
    simp
  rw [hζ.nthRoots_eq (one_pow d), Multiset.map_map, Function.comp_def]
  simp_rw [hlift]
  rw [← Finset.range_val, ← Finset.sum_eq_multiset_sum]
  split_ifs with h1
  · subst h1
    simp
  · exact hη.geom_sum_eq_zero (lt_of_le_of_ne (NeZero.one_le) (Ne.symm h1))

end TauCeti

namespace Representation

open TauCeti

variable {k L G Ω : Type*} [Field k] [CommRing L] [IsDomain L] {m : ℕ} [NeZero m]
  [Group G] [MulAction G Ω] [Finite Ω] (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)

/-- **The Brauer character of a permutation module counts fixed points.** Let `G` act on a finite
set `X`, and let `k` contain a primitive `m`-th root of unity. At an element `g` of order prime to
`p` and dividing `m`, the Brauer character of the permutation module `k[X]` is the number of
points of `X` fixed by `g`. -/
theorem brauerCharacter_ofMulAction [HasEnoughRootsOfUnity k m] {g : G}
    (hg : p.Coprime (orderOf g)) (hgm : orderOf g ∣ m) :
    (ofMulAction k G Ω).brauerCharacter p τ g = Nat.card (MulAction.fixedBy Ω g) := by
  classical
  let := Fintype.ofFinite Ω
  let π : Equiv.Perm Ω := MulAction.toPerm g
  have hchar : (ofMulAction k G Ω g).charpoly = (Finsupp.lmapDomain k k π).charpoly := by
    rw [ofMulAction_def]
    exact ((MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := Ω)).symm.charpoly_conj
      (Finsupp.lmapDomain k k π))
  have hdvd {d : ℕ} (hd : d ∈ π.fullCycleType) : d ∣ m := by
    obtain ⟨x, rfl⟩ := Equiv.Perm.mem_fullCycleType_iff.1 hd
    refine dvd_trans (Function.IsPeriodicPt.minimalPeriod_dvd ?_) hgm
    change ((MulAction.toPermHom G Ω) g ^ orderOf g) x = x
    rw [← map_pow, pow_orderOf_eq_one, map_one, Equiv.Perm.one_apply]
  rw [brauerCharacter_of_coprime p τ _ hg, hchar, Equiv.Perm.charpoly_lmapDomain,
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
  have hcount (s : Multiset ℕ) :
      (s.map fun d ↦ if d = 1 then (1 : L) else 0).sum = s.count 1 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      by_cases ha : a = 1
      · simp [ha, ih, add_comm]
      · simp [ha, ih, Ne.symm ha]
  rw [hsum, hcount, Equiv.Perm.count_one_fullCycleType_eq_card_filter,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- **The induction formula for the trivial module.** The permutation module `k[G ⧸ H]` is the
module induced from the trivial module of `H`, and at an element `g` of order prime to `p` and
dividing `m` its Brauer character satisfies `|H| φ(g) = #{x ∈ G | x⁻¹ g x ∈ H}`. -/
theorem natCard_mul_brauerCharacter_ofMulAction [HasEnoughRootsOfUnity k m] (H : Subgroup G)
    [Finite (G ⧸ H)] {g : G} (hg : p.Coprime (orderOf g)) (hgm : orderOf g ∣ m) :
    Nat.card H * (ofMulAction k G (G ⧸ H)).brauerCharacter p τ g =
      Nat.card {x : G // x⁻¹ * g * x ∈ H} := by
  rw [brauerCharacter_ofMulAction p τ hg hgm, ← Nat.cast_mul, H.natCard_mul_natCard_fixedBy]

end Representation

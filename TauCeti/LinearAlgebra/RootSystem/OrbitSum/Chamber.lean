/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Orthogonal
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# Folded simple coroots and the folded dominant chamber

Let `b` be a base of a finite crystallographic root pairing `P` over a linearly ordered commutative
ring, let `σ` be an automorphism of `P` permuting the simple roots, and let `F` be any orbit-sum
realization of `(P, b, σ)`. For a simple orbit `O` write `β_O = ∑_{j ∈ O} αⱼ`. This file computes
the folded coroot of `β_O` on `σ`-fixed weights, for every simple orbit, without classifying `σ`.

The integer `s = ⟨β_O, αᵢ∨⟩` (`i ∈ O`) is `1` or `2`
(`RootPairing.coroot'_orbitSum_self_eq_one_or_two`). It is positive because
`2 (β_O, β_O) = (∑_{j ∈ O} (αⱼ, αⱼ)) ⟨β_O, αᵢ∨⟩` for the canonical root form
(`RootPairing.zero_lt_coroot'_orbitSum_self`), and it is at most `2` because distinct simple roots
pair nonpositively. When `s = 2` the orbit is pairwise orthogonal. When `s = 1` each simple root of
`O` is joined to exactly one other, so `O` is a disjoint union of pairs `{αⱼ, αⱼ'}` spanning copies
of `A₂`. The roots `αⱼ + αⱼ'` are then pairwise orthogonal, and the product of their reflections
commutes with `σ` and acts on fixed weights by `x ↦ x - 2 ⟨x, αᵢ∨⟩ β_O`
(`RootPairing.exists_weylGroup_commute_smul_eq_of_coroot'_orbitSum_self_eq_one`). By uniqueness of
coroots (`RootPairing.OrbitSumRealization.coroot_eq_of_commute`), the folded coroot of `β_O` is
`(2 / s) αᵢ∨` on fixed weights
(`RootPairing.OrbitSumRealization.coroot'_orbitSum_self_mul_coroot'_orbitSum`). So the folded
simple coroot values of a fixed weight are its original values `dₒ` on orthogonal orbits and
`2 dₒ` on orbits of adjacent pairs, as in the reversal of `A₂ₙ`.

Consequently a fixed weight is dominant for `b` exactly when it is dominant for the folded base
`F.base`, for the closed and the open chamber alike, and integral original simple coroot values give
integral folded simple coroot values. The converse of the last statement fails: under the reversal
of `A₂`, the fixed weight `(α₁ + α₂) / 2` has folded value `1` and original values `1 / 2`.

## Main results

* `RootPairing.zero_lt_coroot'_orbitSum_self`: a nonzero orbit sum pairs positively with the
  coroot of each root in its orbit.
* `RootPairing.coroot'_orbitSum_self_eq_one_or_two`: for a simple root `αᵢ`, `⟨β_O, αᵢ∨⟩` is `1`
  or `2`.
* `RootPairing.pairwise_isOrthogonal_orbitIndices_of_coroot'_orbitSum_self_eq_two`: a simple orbit
  with `⟨β_O, αᵢ∨⟩ = 2` is pairwise orthogonal.
* `RootPairing.exists_weylGroup_commute_smul_eq_of_coroot'_orbitSum_self_eq_one`: on a simple orbit
  of adjacent pairs, a Weyl group element commuting with `σ` reflects fixed weights in `β_O`.
* `RootPairing.OrbitSumRealization.coroot'_orbitSum_self_mul_coroot'_orbitSum`: the folded coroot
  of `β_O` is `(2 / ⟨β_O, αᵢ∨⟩) αᵢ∨` on fixed weights.
* `RootPairing.OrbitSumRealization.coe_mem_dominantChamber_iff`,
  `RootPairing.OrbitSumRealization.coe_mem_openDominantChamber_iff`: a fixed weight is dominant for
  `b` exactly when it is dominant for `F.base`.
* `RootPairing.OrbitSumRealization.exists_intCast_coroot'_of_mem_support`: integral original simple
  coroot values give integral folded simple coroot values.

## References

* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, equation (2), p. 1.
-/

public section

namespace RootPairing

open Finset Set

variable {ι R M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-! ### Positivity of an orbit sum against its coroots -/

section Positivity

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Module R M] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] {σ : P.Aut} {i : ι}

/-- A nonzero orbit sum pairs positively with the coroot of each root in its orbit: for the
canonical root form, `2 (β, β)` is `⟨β, αᵢ∨⟩` times the sum of the squared lengths of the roots in
the orbit. -/
theorem zero_lt_coroot'_orbitSum_self (h : P.orbitSum σ i ≠ 0) :
    0 < P.coroot' i (P.orbitSum σ i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  set x := P.orbitSum σ i
  have hx : x ∈ LinearMap.fixedSubmodule σ.weightMap := P.orbitSum_mem_fixedSubmodule σ i
  have hform (k : ι) : P.RootForm (P.root k) (P.root k) * P.coroot' k x =
      2 * P.RootForm (P.root k) x := by
    have h := congrArg (P.toLinearMap x) (P.rootForm_self_smul_coroot k)
    rwa [map_smul, map_nsmul, toLinearMap_apply_apply_Polarization, ← LinearMap.flip_apply,
      smul_eq_mul, two_nsmul, ← two_mul] at h
  have hexp := congrArg (fun y ↦ P.RootForm y x) (P.orbitSum_def σ i)
  simp only [map_sum, LinearMap.sum_apply] at hexp
  have hsum : 2 * P.RootForm x x =
      (∑ k ∈ P.orbitIndices σ i, P.RootForm (P.root k) (P.root k)) * P.coroot' i x := by
    rw [hexp, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [← hform k, coroot'_eq_of_mem_orbitIndices hk hx]
  have hpos : 0 < P.RootForm x x :=
    P.rootForm_pos_of_ne_zero (P.orbitSum_mem fun j ↦ Submodule.subset_span ⟨j, rfl⟩) h
  have hlen : 0 < ∑ k ∈ P.orbitIndices σ i, P.RootForm (P.root k) (P.root k) :=
    Finset.sum_pos (fun k _ ↦ P.rootForm_pos_of_ne_zero (Submodule.subset_span ⟨k, rfl⟩)
      (P.ne_zero k)) (orbitIndices_nonempty P σ i)
  exact pos_of_mul_pos_right (hsum ▸ mul_pos two_pos hpos) hlen.le

end Positivity

/-! ### Simple orbits: orthogonal orbits and adjacent pairs -/

section SimpleOrbit

variable [CommRing R] [Module R M] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  [P.IsCrystallographic] {b : P.Base} {σ : P.Aut} {i : ι}

/-- The coroot value `⟨β_O, αᵢ∨⟩` is the sum over the orbit of the Cartan entries at `i`. -/
theorem coroot'_orbitSum_self_eq_sum :
    P.coroot' i (P.orbitSum σ i) =
      algebraMap ℤ R (∑ k ∈ P.orbitIndices σ i, P.pairingIn ℤ k i) := by
  rw [orbitSum_def, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [root_coroot'_eq_pairing, algebraMap_pairingIn]

/-- Within a simple orbit, the integer `⟨β_O, αₐ∨⟩` does not depend on the member `a`. -/
private theorem sum_pairingIn_orbitIndices_eq [CharZero R] {a : ι} (ha : a ∈ P.orbitIndices σ i) :
    ∑ k ∈ P.orbitIndices σ i, P.pairingIn ℤ k a =
      ∑ k ∈ P.orbitIndices σ i, P.pairingIn ℤ k i := by
  refine (FaithfulSMul.algebraMap_injective ℤ R) ?_
  rw [← orbitIndices_eq_of_mem ha, ← coroot'_orbitSum_self_eq_sum, orbitIndices_eq_of_mem ha,
    ← coroot'_orbitSum_self_eq_sum, orbitSum_eq_of_mem ha,
    coroot'_eq_of_mem_orbitIndices ha (P.orbitSum_mem_fixedSubmodule σ i)]

/-- The integer `⟨β_O, αₐ∨⟩` is `2` plus the Cartan entries at `a` of the other members of `O`,
which are nonpositive. -/
private theorem sum_pairingIn_orbitIndices_erase [IsDomain R] [CharZero R] [DecidableEq ι]
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) (hi : i ∈ b.support) {a : ι}
    (ha : a ∈ P.orbitIndices σ i) :
    ∑ k ∈ P.orbitIndices σ i, P.pairingIn ℤ k a =
        2 + ∑ k ∈ (P.orbitIndices σ i).erase a, P.pairingIn ℤ k a ∧
      ∀ k ∈ (P.orbitIndices σ i).erase a, P.pairingIn ℤ k a ≤ 0 := by
  refine ⟨by rw [← Finset.add_sum_erase _ _ ha, pairingIn_same], fun k hk ↦ ?_⟩
  obtain ⟨hka, hk⟩ := Finset.mem_erase.mp hk
  exact b.pairingIn_le_zero_of_ne hka (b.orbitIndices_subset_support hσ hi hk)
    (b.orbitIndices_subset_support hσ hi ha)

end SimpleOrbit

section OneOrTwo

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Module R M] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] {b : P.Base} {σ : P.Aut} {i : ι}

/-- For a simple root `αᵢ`, the integer `⟨β_O, αᵢ∨⟩` is positive and at most `2`. -/
private theorem sum_pairingIn_orbitIndices_eq_one_or_two
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) (hi : i ∈ b.support) :
    ∑ k ∈ P.orbitIndices σ i, P.pairingIn ℤ k i = 1 ∨
      ∑ k ∈ P.orbitIndices σ i, P.pairingIn ℤ k i = 2 := by
  classical
  have hpos : 0 < ∑ k ∈ P.orbitIndices σ i, P.pairingIn ℤ k i := by
    have h := zero_lt_coroot'_orbitSum_self (orbitSum_ne_zero (P := P) hσ i)
    rwa [coroot'_orbitSum_self_eq_sum, algebraMap_int_eq, eq_intCast, Int.cast_pos] at h
  obtain ⟨hsum, hle⟩ := sum_pairingIn_orbitIndices_erase hσ hi (self_mem_orbitIndices P σ i)
  have := Finset.sum_nonpos hle
  omega

/-- For a simple root `αᵢ`, the coroot value `⟨β_O, αᵢ∨⟩` is `1` or `2`: it is positive by
`RootPairing.zero_lt_coroot'_orbitSum_self`, and at most `2` since distinct simple roots pair
nonpositively. -/
theorem coroot'_orbitSum_self_eq_one_or_two (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support)
    (hi : i ∈ b.support) :
    P.coroot' i (P.orbitSum σ i) = 1 ∨ P.coroot' i (P.orbitSum σ i) = 2 := by
  rw [coroot'_orbitSum_self_eq_sum]
  rcases sum_pairingIn_orbitIndices_eq_one_or_two hσ hi with h | h <;> rw [h] <;> simp

end OneOrTwo

/-! ### Orthogonal simple orbits -/

section Orthogonal

variable [CommRing R] [IsDomain R] [CharZero R] [Module R M] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] {b : P.Base} {σ : P.Aut} {i : ι}

/-- A simple orbit with `⟨β_O, αᵢ∨⟩ = 2` is pairwise orthogonal. The converse is
`RootPairing.coroot'_orbitSum_self_of_pairwise`. -/
theorem pairwise_isOrthogonal_orbitIndices_of_coroot'_orbitSum_self_eq_two
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) (hi : i ∈ b.support)
    (h2 : P.coroot' i (P.orbitSum σ i) = 2) :
    (P.orbitIndices σ i : Set ι).Pairwise P.IsOrthogonal := by
  classical
  refine P.pairwise_isOrthogonal_orbitIndices_of_pairing_eq_zero σ fun j hj hij ↦ ?_
  obtain ⟨hsum, hle⟩ := sum_pairingIn_orbitIndices_erase hσ hi (self_mem_orbitIndices P σ i)
  have h2' : ∑ k ∈ P.orbitIndices σ i, P.pairingIn ℤ k i = 2 :=
    FaithfulSMul.algebraMap_injective ℤ R (by rw [← coroot'_orbitSum_self_eq_sum, h2]; simp)
  have hji : P.pairingIn ℤ j i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos hle).mp (by omega) j (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)
  rw [pairing_eq_zero_iff', ← P.algebraMap_pairingIn ℤ, hji, map_zero]

end Orthogonal

/-! ### Simple orbits of adjacent pairs -/

section AdjacentPairs

variable [CommRing R] [Module R M] [Module R N] {P : RootPairing ι R M N} {σ : P.Aut} {i : ι}
  {q : Equiv.Perm ι}

/-- If `⟨α_{q a}, αₐ∨⟩ = -1`, the reflection of `α_{q a}` in `αₐ` is `αₐ + α_{q a}`. -/
private theorem root_reflectionPerm_partner {a : ι} (h : P.pairing (q a) a = -1) :
    P.root (P.reflectionPerm a (q a)) = P.root (q a) + P.root a := by
  rw [root_reflectionPerm, reflection_apply_root, h, neg_one_smul, sub_neg_eq_add]

/-- If `⟨αₐ, α_{q a}∨⟩ = -1`, the coroot of `αₐ + α_{q a}` is `αₐ∨ + α_{q a}∨`. -/
private theorem coroot'_reflectionPerm_partner {a : ι} (h : P.pairing a (q a) = -1) (x : M) :
    P.coroot' (P.reflectionPerm a (q a)) x = P.coroot' (q a) x + P.coroot' a x := by
  rw [coroot'_reflectionPerm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reflection_apply,
    map_sub, map_smul, root_coroot'_eq_pairing, h, smul_eq_mul, mul_neg_one, sub_neg_eq_add]

variable [Finite ι] (hqO : ∀ a ∈ P.orbitIndices σ i, q a ∈ P.orbitIndices σ i)
  (hqq : ∀ a ∈ P.orbitIndices σ i, q (q a) = a)
  (hneg : ∀ a ∈ P.orbitIndices σ i, P.pairing (q a) a = -1)
  (hzero : ∀ a ∈ P.orbitIndices σ i, ∀ k ∈ P.orbitIndices σ i, k ≠ a → k ≠ q a →
    P.pairing k a = 0)

include hqO hqq hneg in
private theorem pairing_partner {a : ι} (ha : a ∈ P.orbitIndices σ i) :
    P.pairing a (q a) = -1 := by
  simpa [hqq a ha] using hneg (q a) (hqO a ha)

include hneg in
private theorem partner_ne [CharZero R] {a : ι} (ha : a ∈ P.orbitIndices σ i) : q a ≠ a := by
  intro h
  have h' := hneg a ha
  rw [h, pairing_same] at h'
  norm_num at h'

include hqO hqq hneg in
private theorem reflectionPerm_partner_partner {a : ι} (ha : a ∈ P.orbitIndices σ i) :
    P.reflectionPerm (q a) (q (q a)) = P.reflectionPerm a (q a) :=
  P.root.injective <| by
    rw [root_reflectionPerm_partner (hneg (q a) (hqO a ha)), root_reflectionPerm_partner
      (hneg a ha), hqq a ha, add_comm]

include hqO hqq hneg hzero in
/-- Two members `a`, `c` of the orbit give the same root `αₐ + α_{q a}` only if `a ∈ {c, q c}`. -/
private theorem eq_or_eq_partner_of_reflectionPerm_eq [CharZero R] {a c : ι}
    (ha : a ∈ P.orbitIndices σ i) (hc : c ∈ P.orbitIndices σ i)
    (h : P.reflectionPerm a (q a) = P.reflectionPerm c (q c)) : a = c ∨ a = q c := by
  by_contra! hne
  obtain ⟨hac, haqc⟩ := hne
  have hca : c ≠ q a := fun h' ↦ haqc (by rw [h', hqq a ha])
  have hqca : q c ≠ q a := fun h' ↦ hac (q.injective h').symm
  have h1 := congrArg (P.coroot' a) (congrArg P.root h)
  simp only [root_reflectionPerm_partner (hneg a ha), root_reflectionPerm_partner (hneg c hc),
    map_add, root_coroot'_eq_pairing] at h1
  rw [hneg a ha, pairing_same, hzero a ha c hc (Ne.symm hac) hca,
    hzero a ha (q c) (hqO c hc) (Ne.symm haqc) hqca] at h1
  norm_num at h1

include hqO hqq hneg hzero in
/-- The roots `αₐ + α_{q a}` and `α_c + α_{q c}` are orthogonal unless they coincide. -/
private theorem pairing_reflectionPerm_partner_eq_zero {a c : ι} (ha : a ∈ P.orbitIndices σ i)
    (hc : c ∈ P.orbitIndices σ i) (h : P.reflectionPerm a (q a) ≠ P.reflectionPerm c (q c)) :
    P.pairing (P.reflectionPerm a (q a)) (P.reflectionPerm c (q c)) = 0 := by
  have hac : a ≠ c := fun h' ↦ h (h' ▸ rfl)
  have haqc : a ≠ q c := fun h' ↦ h (by rw [h', reflectionPerm_partner_partner hqO hqq hneg hc])
  have hqac : q a ≠ c := fun h' ↦ haqc (by rw [← h', hqq a ha])
  have hqaqc : q a ≠ q c := fun h' ↦ hac (q.injective h')
  rw [← root_coroot'_eq_pairing, coroot'_reflectionPerm_partner (pairing_partner hqO hqq hneg hc),
    root_reflectionPerm_partner (hneg a ha)]
  simp only [map_add, root_coroot'_eq_pairing]
  rw [hzero (q c) (hqO c hc) (q a) (hqO a ha) hqaqc (by rwa [hqq c hc]),
    hzero (q c) (hqO c hc) a ha haqc (by rwa [hqq c hc]), hzero c hc (q a) (hqO a ha) hqac hqaqc,
    hzero c hc a ha hac haqc]
  simp

include hqO hqq hneg hzero in
/-- The roots `αₐ + α_{q a}` for `a` in the orbit are pairwise orthogonal. -/
private theorem pairwise_isOrthogonal_image_reflectionPerm_partner [DecidableEq ι] :
    (((P.orbitIndices σ i).image fun a ↦ P.reflectionPerm a (q a) : Finset ι) : Set ι).Pairwise
      P.IsOrthogonal := by
  intro u hu v hv huv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  exact ⟨pairing_reflectionPerm_partner_eq_zero hqO hqq hneg hzero ha hc huv,
    pairing_reflectionPerm_partner_eq_zero hqO hqq hneg hzero hc ha (Ne.symm huv)⟩

include hqO hqq hneg hzero in
/-- The roots `αₐ + α_{q a}`, one for each pair `{a, q a}`, sum to the orbit sum. It is stated
after multiplying by `2`, since summing over all members `a` of the orbit counts each pair twice. -/
private theorem two_smul_sum_image_reflectionPerm_partner [CharZero R] [DecidableEq ι] :
    (2 : R) • ∑ u ∈ (P.orbitIndices σ i).image (fun a ↦ P.reflectionPerm a (q a)), P.root u =
      (2 : R) • P.orbitSum σ i := by
  rw [Finset.smul_sum, Finset.sum_image' (fun a ↦ P.root (P.reflectionPerm a (q a)))]
  · rw [Finset.sum_congr rfl fun a ha ↦ root_reflectionPerm_partner (hneg a ha),
      Finset.sum_add_distrib, two_smul, orbitSum_def]
    exact congrArg (· + _) (Finset.sum_nbij' q q hqO hqO hqq hqq fun _ _ ↦ rfl)
  · intro c hc
    have hfib : {a ∈ P.orbitIndices σ i | P.reflectionPerm a (q a) = P.reflectionPerm c (q c)} =
        {c, q c} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨ha, h⟩ ↦ eq_or_eq_partner_of_reflectionPerm_eq hqO hqq hneg hzero ha hc h, ?_⟩
      rintro (h | h) <;> rw [h]
      · exact ⟨hc, rfl⟩
      · exact ⟨hqO c hc, reflectionPerm_partner_partner hqO hqq hneg hc⟩
    rw [hfib, Finset.sum_pair (partner_ne hneg hc).symm,
      reflectionPerm_partner_partner hqO hqq hneg hc, two_smul]

end AdjacentPairs

section BlockReflection

variable [CommRing R] [IsDomain R] [CharZero R] [Module R M] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] {b : P.Base} {σ : P.Aut} {i : ι}

omit [IsDomain R] [CharZero R] [Finite ι] [P.IsCrystallographic] in
/-- The iterates of `σ` preserve Cartan entries. -/
private theorem pairing_pow_apply (n : ℕ) (a c : ι) :
    P.pairing ((σ.indexEquiv ^ n) a) ((σ.indexEquiv ^ n) c) = P.pairing a c := by
  induction n generalizing a c with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, σ.toHom.pairing, ih]

/-- If `⟨β_O, αᵢ∨⟩ = 1`, some power `q` of `σ` pairs each member `a` of `O` with the unique other
member `q a` not orthogonal to it, and `⟨α_{q a}, αₐ∨⟩ = -1`. -/
private theorem exists_pow_partner (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support)
    (hi : i ∈ b.support) (h1 : ∑ k ∈ P.orbitIndices σ i, P.pairingIn ℤ k i = 1) :
    ∃ m : ℕ, ∀ a ∈ P.orbitIndices σ i, P.pairingIn ℤ ((σ.indexEquiv ^ m) a) a = -1 ∧
      ∀ k ∈ P.orbitIndices σ i, k ≠ a → k ≠ (σ.indexEquiv ^ m) a → P.pairingIn ℤ k a = 0 := by
  classical
  obtain ⟨hsum, hle⟩ := sum_pairingIn_orbitIndices_erase hσ hi (self_mem_orbitIndices P σ i)
  obtain ⟨j, hj, hji⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := (P.orbitIndices σ i).erase i)
    (f := fun k ↦ P.pairingIn ℤ k i) (by omega)
  have hj1 : P.pairingIn ℤ j i ≤ -1 := by have := hle j hj; omega
  obtain ⟨m, hm⟩ := mem_orbitIndices_iff_exists_pow.mp (Finset.mem_of_mem_erase hj)
  refine ⟨m, fun a ha ↦ ?_⟩
  have hval : P.pairingIn ℤ ((σ.indexEquiv ^ m) a) a = P.pairingIn ℤ j i := by
    obtain ⟨n, rfl⟩ := mem_orbitIndices_iff_exists_pow.mp ha
    refine FaithfulSMul.algebraMap_injective ℤ R ?_
    rw [algebraMap_pairingIn, algebraMap_pairingIn, ← Equiv.Perm.mul_apply, ← pow_add, add_comm,
      pow_add, Equiv.Perm.mul_apply, hm, pairing_pow_apply]
  have hqa : (σ.indexEquiv ^ m) a ∈ (P.orbitIndices σ i).erase a := by
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, mem_orbitIndices.mpr
      (Equiv.Perm.sameCycle_pow_right.mpr (mem_orbitIndices.mp ha))⟩
    rw [h, pairingIn_same] at hval
    omega
  obtain ⟨hsa, hlea⟩ := sum_pairingIn_orbitIndices_erase hσ hi ha
  rw [sum_pairingIn_orbitIndices_eq ha, h1, ← Finset.add_sum_erase _ _ hqa] at hsa
  have hrest := Finset.sum_nonpos (s := ((P.orbitIndices σ i).erase a).erase ((σ.indexEquiv ^ m) a))
    (f := fun k ↦ P.pairingIn ℤ k a) fun k hk ↦ hlea k (Finset.mem_of_mem_erase hk)
  refine ⟨by omega, fun k hk hka hkq ↦ ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonpos fun k hk ↦ hlea k (Finset.mem_of_mem_erase hk)).mp
    (by omega) k (Finset.mem_erase.mpr ⟨hkq, Finset.mem_erase.mpr ⟨hka, hk⟩⟩)

/-- **Block reflection of a simple orbit of adjacent pairs.** If `⟨β_O, αᵢ∨⟩ = 1` for a simple
root `αᵢ`, the orbit `O` of `i` is a disjoint union of pairs `{αⱼ, αⱼ'}` with `⟨αⱼ, αⱼ'∨⟩ = -1`,
and the product of the commuting reflections in the roots `αⱼ + αⱼ'` is a Weyl group element
commuting with `σ` that acts on `σ`-fixed weights by `x ↦ x - 2 ⟨x, αᵢ∨⟩ β_O`. -/
theorem exists_weylGroup_commute_smul_eq_of_coroot'_orbitSum_self_eq_one
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) (hi : i ∈ b.support)
    (h1 : P.coroot' i (P.orbitSum σ i) = 1) :
    ∃ w : P.weylGroup, (w : P.Aut) * σ = σ * w ∧ ∀ x ∈ LinearMap.fixedSubmodule σ.weightMap,
      w • x = x - (2 * P.coroot' i x) • P.orbitSum σ i := by
  classical
  obtain ⟨m, hm⟩ := exists_pow_partner hσ hi
    (FaithfulSMul.algebraMap_injective ℤ R (by rw [← coroot'_orbitSum_self_eq_sum, h1, map_one]))
  set q := σ.indexEquiv ^ m
  have hcast {k a : ι} {z : ℤ} (h : P.pairingIn ℤ k a = z) : P.pairing k a = z := by
    rw [← P.algebraMap_pairingIn ℤ, h, algebraMap_int_eq, eq_intCast]
  have hqO (a) (ha : a ∈ P.orbitIndices σ i) : q a ∈ P.orbitIndices σ i :=
    mem_orbitIndices.mpr (Equiv.Perm.sameCycle_pow_right.mpr (mem_orbitIndices.mp ha))
  have hneg (a) (ha : a ∈ P.orbitIndices σ i) : P.pairing (q a) a = -1 := by
    simpa using hcast (hm a ha).1
  have hzero (a) (ha : a ∈ P.orbitIndices σ i) (k) (hk : k ∈ P.orbitIndices σ i) (hka : k ≠ a)
      (hkq : k ≠ q a) : P.pairing k a = 0 := by
    simpa using hcast ((hm a ha).2 k hk hka hkq)
  have hqq (a) (ha : a ∈ P.orbitIndices σ i) : q (q a) = a := by
    by_contra hne
    have h0 := hzero (q a) (hqO a ha) a ha (partner_ne hneg ha).symm (Ne.symm hne)
    rw [pairing_eq_zero_iff', hneg a ha] at h0
    norm_num at h0
  have hcomm (a : ι) : q (σ.indexEquiv a) = σ.indexEquiv (q a) := by
    simp only [q, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
  set T := (P.orbitIndices σ i).image fun a ↦ P.reflectionPerm a (q a)
  have hT := pairwise_isOrthogonal_image_reflectionPerm_partner hqO hqq hneg hzero
  refine ⟨P.orthogonalProd T hT, P.orthogonalProd_comm_aut T hT σ fun u hu ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    refine Finset.mem_image.mpr ⟨σ.indexEquiv a, indexEquiv_mem_orbitIndices_iff.mpr ha, ?_⟩
    rw [hcomm, Hom.indexEquiv_reflectionPerm]
  · have hterm (u) (hu : u ∈ T) : P.coroot' u x • P.root u = (2 * P.coroot' i x) • P.root u := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      rw [coroot'_reflectionPerm_partner (pairing_partner hqO hqq hneg ha),
        coroot'_eq_of_mem_orbitIndices (hqO a ha) hx, coroot'_eq_of_mem_orbitIndices ha hx,
        two_mul]
    rw [orthogonalProd_smul, Finset.sum_congr rfl hterm, ← Finset.smul_sum, mul_comm, mul_smul,
      two_smul_sum_image_reflectionPerm_partner hqO hqq hneg hzero, ← mul_smul]

end BlockReflection

/-! ### Folded simple coroots -/

namespace OrbitSumRealization

section Coroot

variable [CommRing R] [IsDomain R] [CharZero R] [Module R M] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] {b : P.Base} {σ : P.Aut} (F : P.OrbitSumRealization b σ)

variable [P.IsCrystallographic] {i : ι}

/-- On a simple orbit of adjacent pairs (`⟨β_O, αᵢ∨⟩ = 1`), the folded coroot of `β_O` is
`2 αᵢ∨` on `σ`-fixed weights. -/
theorem coroot'_orbitSum_of_coroot'_orbitSum_self_eq_one
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) (hi : i ∈ b.support)
    (h1 : P.coroot' i (P.orbitSum σ i) = 1) (x : LinearMap.fixedSubmodule σ.weightMap) :
    F.pairing.coroot' ⟨P.orbitSum σ i, P.orbitSum_mem_foldedIndices σ i⟩ x =
      2 * P.coroot' i (x : M) := by
  obtain ⟨w, hw, hwx⟩ := P.exists_weylGroup_commute_smul_eq_of_coroot'_orbitSum_self_eq_one hσ hi h1
  rw [F.coroot'_apply, F.coroot_eq_of_commute _ hw
    (φ := (2 : R) • (P.coroot' i).comp (LinearMap.fixedSubmodule σ.weightMap).subtype)
    (by simp [h1]) fun y ↦ (hwx y y.property).trans (by simp)]
  simp

end Coroot

section Chamber

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Module R M] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] {b : P.Base} {σ : P.Aut}
  (F : P.OrbitSumRealization b σ) {i : ι}

/-- **Folded simple coroots.** For a simple root `αᵢ` with orbit sum `β_O`, the folded coroot of
`β_O` is `(2 / ⟨β_O, αᵢ∨⟩) αᵢ∨` on `σ`-fixed weights, where `⟨β_O, αᵢ∨⟩` is `2` on an
orthogonal orbit and `1` on an orbit of adjacent pairs. -/
theorem coroot'_orbitSum_self_mul_coroot'_orbitSum
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) (hi : i ∈ b.support)
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    P.coroot' i (P.orbitSum σ i) *
        F.pairing.coroot' ⟨P.orbitSum σ i, P.orbitSum_mem_foldedIndices σ i⟩ x =
      2 * P.coroot' i (x : M) := by
  rcases P.coroot'_orbitSum_self_eq_one_or_two hσ hi with h | h
  · rw [h, one_mul, F.coroot'_orbitSum_of_coroot'_orbitSum_self_eq_one hσ hi h]
  · rw [h, F.coroot'_orbitSum_of_pairwise
      (P.pairwise_isOrthogonal_orbitIndices_of_coroot'_orbitSum_self_eq_two hσ hi h)]

/-- The folded simple coroot at `β_O` and the original simple coroot at any `i ∈ O` have the same
sign on a `σ`-fixed weight. -/
private theorem sign_coroot'_orbitSum (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support)
    (hi : i ∈ b.support) (x : LinearMap.fixedSubmodule σ.weightMap) :
    (0 ≤ F.pairing.coroot' ⟨P.orbitSum σ i, P.orbitSum_mem_foldedIndices σ i⟩ x ↔
        0 ≤ P.coroot' i (x : M)) ∧
      (0 < F.pairing.coroot' ⟨P.orbitSum σ i, P.orbitSum_mem_foldedIndices σ i⟩ x ↔
        0 < P.coroot' i (x : M)) := by
  have hs := zero_lt_coroot'_orbitSum_self (orbitSum_ne_zero (P := P) hσ i)
  have h := F.coroot'_orbitSum_self_mul_coroot'_orbitSum hσ hi x
  exact ⟨by rw [← mul_nonneg_iff_of_pos_left hs, h, mul_nonneg_iff_of_pos_left two_pos],
    by rw [← mul_pos_iff_of_pos_left hs, h, mul_pos_iff_of_pos_left two_pos]⟩

/-- **The folded dominant chamber.** A `σ`-fixed weight lies in the closed dominant chamber of `b`
exactly when it lies in the closed dominant chamber of the folded base `F.base`. -/
theorem coe_mem_dominantChamber_iff (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support)
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    (x : M) ∈ dominantChamber P b ↔ x ∈ dominantChamber F.pairing F.base := by
  simp only [mem_dominantChamber]
  refine ⟨fun h u hu ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨j, hj, hju⟩ := F.mem_support_base_iff.mp hu
    obtain rfl : u = ⟨P.orbitSum σ j, P.orbitSum_mem_foldedIndices σ j⟩ := Subtype.ext hju.symm
    exact ((F.sign_coroot'_orbitSum hσ hj x).1).mpr (h j hj)
  · exact ((F.sign_coroot'_orbitSum hσ hj x).1).mp (h _ (F.orbitSum_mem_support_base hj))

/-- A `σ`-fixed weight lies in the open dominant chamber of `b` exactly when it lies in the open
dominant chamber of the folded base `F.base`. -/
theorem coe_mem_openDominantChamber_iff (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support)
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    (x : M) ∈ openDominantChamber P b ↔ x ∈ openDominantChamber F.pairing F.base := by
  simp only [mem_openDominantChamber]
  refine ⟨fun h u hu ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨j, hj, hju⟩ := F.mem_support_base_iff.mp hu
    obtain rfl : u = ⟨P.orbitSum σ j, P.orbitSum_mem_foldedIndices σ j⟩ := Subtype.ext hju.symm
    exact ((F.sign_coroot'_orbitSum hσ hj x).2).mpr (h j hj)
  · exact ((F.sign_coroot'_orbitSum hσ hj x).2).mp (h _ (F.orbitSum_mem_support_base hj))

/-- **Folded integrality.** If every simple coroot of `b` takes an integral value on a `σ`-fixed
weight `x`, so does every simple coroot of the folded base `F.base`. The converse fails: under the
reversal of `A₂`, the fixed weight `(α₁ + α₂) / 2` has folded value `1` and original values
`1 / 2`. -/
theorem exists_intCast_coroot'_of_mem_support (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support)
    {x : LinearMap.fixedSubmodule σ.weightMap}
    (hx : ∀ j ∈ b.support, ∃ z : ℤ, P.coroot' j (x : M) = z) {u : P.foldedIndices σ}
    (hu : u ∈ F.base.support) : ∃ z : ℤ, F.pairing.coroot' u x = z := by
  obtain ⟨j, hj, hju⟩ := F.mem_support_base_iff.mp hu
  obtain rfl : u = ⟨P.orbitSum σ j, P.orbitSum_mem_foldedIndices σ j⟩ := Subtype.ext hju.symm
  obtain ⟨d, hd⟩ := hx j hj
  have h := F.coroot'_orbitSum_self_mul_coroot'_orbitSum hσ hj x
  rcases P.coroot'_orbitSum_self_eq_one_or_two hσ hj with hs | hs
  · exact ⟨2 * d, by rw [hs, one_mul, hd] at h; push_cast; exact h⟩
  · exact ⟨d, by rw [hs, hd] at h; exact mul_left_cancel₀ two_ne_zero h⟩

end Chamber

end OrbitSumRealization

end RootPairing

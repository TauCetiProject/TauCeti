/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Transfer
public import TauCeti.GroupTheory.PiCore
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Subgroup
public import TauCeti.GroupTheory.TrivialIntersection

/-!
# The order-four subgroup of a generalized quaternion Sylow `2`-subgroup

Let `P` be a subgroup of a group `G` together with an isomorphism `e : P ≃* QuaternionGroup m`,
`m` even and nonzero, so that `P` is generalized quaternion of order `4 * m`. The rotation
`a (m / 2)` has order four and generates the unique subgroup of order four of the rotation
subgroup `X = TauCeti.quaternionRotations m`. Its image `u = MulEquiv.quaternionQuarterTurn e`
in `G` generates `U = ⟨u⟩`, and this file studies the centralizer `C = C_G(U)` and the normalizer
`H = N_G(U)`. This is the local configuration on which the character-theoretic proof of the
Brauer–Suzuki theorem rests: a finite group with generalized quaternion Sylow `2`-subgroups has
its involution central modulo the largest normal subgroup of odd order.

## Main results

For an arbitrary subgroup `P ≃* QuaternionGroup m`, transporting the structure of
`QuaternionGroup m`:

* `MulEquiv.orderOf_quaternionQuarterTurn`, `MulEquiv.quaternionQuarterTurn_sq`: `u` has order
  four and `u ^ 2` is the image of the involution `a m`.
* `MulEquiv.le_normalizer_zpowers_quaternionQuarterTurn`: `P ≤ H`.
* `MulEquiv.inf_centralizer_zpowers_quaternionQuarterTurn`: `P ⊓ C` is the image of the rotation
  subgroup; it has index two in `P` (`MulEquiv.relIndex_centralizer_zpowers_quaternionQuarterTurn`),
  so `P` does not centralize `U`.
* `MulEquiv.zpowers_eq_zpowers_quaternionQuarterTurn`: every element of order four of `P ⊓ C`
  generates `U`.
* `MulEquiv.relIndex_centralizer_normalizer_zpowers_quaternionQuarterTurn`: `[H : C] = 2`, since
  `H ⧸ C` embeds in the automorphism group of `U`, of order two. (`C` is normal in `H` by
  Mathlib's `Subgroup.normal_subgroupOf_centralizer_normalizer`.)

When `G` is finite and `P = S` is a Sylow `2`-subgroup:

* `MulEquiv.not_two_dvd_relIndex_centralizer_zpowers_quaternionQuarterTurn`: `S ⊓ C` is a Sylow
  `2`-subgroup of `C`; otherwise a Sylow `2`-subgroup of `G` would centralize `U`, which is
  impossible since the centre of a generalized quaternion group has order two.
* `MulEquiv.isComplement'_piCore_centralizer_zpowers_quaternionQuarterTurn`: `C` has the normal
  `2`-complement `O(C) = O_{2'}(C)`, by Burnside's transfer theorem for the cyclic Sylow
  subgroup `S ⊓ C`; so `C = O(C) ⋊ (S ⊓ C)`.
* `MulEquiv.isComplement'_piCore_normalizer_zpowers_quaternionQuarterTurn`,
  `MulEquiv.map_piCore_normalizer_zpowers_quaternionQuarterTurn`: `H = O(H) ⋊ S` with
  `O(H) = O(C)`, so `H ⧸ O(C) ≅ S`. The proof uses that `O(C)` is normal in `H`
  (`TauCeti.normal_map_piCore_centralizer_subgroupOf_normalizer`).
* `MulEquiv.zpowers_quaternionQuarterTurn_le_zpowers`: every `k ∈ C` of order divisible by four
  has `U ≤ ⟨k⟩`, hence `C_G(k) ≤ C`
  (`MulEquiv.centralizer_le_centralizer_zpowers_quaternionQuarterTurn`).
* `MulEquiv.isTISet_setOf_mem_centralizer_zpowers_quaternionQuarterTurn_and_four_dvd_orderOf`:
  the set `K` of elements of `C` of order divisible by four is a trivial-intersection set for
  `H`: if `k` and `g k g⁻¹` both lie in `K`, then `U` and `g U g⁻¹` are subgroups of order four of
  the cyclic group `⟨g k g⁻¹⟩`, hence equal, and `g ∈ H`.

The trivial-intersection set `K`, together with `C_G(k) ≤ H` for `k ∈ K`, is the input to the
comparison of the Dade isometry with ordinary induction from `H`.

## References

* R. Brauer and M. Suzuki, *On finite groups of even order whose 2-Sylow group is a quaternion
  group*, Proc. Nat. Acad. Sci. U.S.A. 45 (1959), 1757–1759.
* M. Suzuki, *Group Theory II*, Springer, 1986, Chapter VI, §2.2, Example 3.
-/

public section

open Subgroup TauCeti

namespace MulEquiv

variable {G : Type*} [Group G] {P : Subgroup G} {m : ℕ}

/-- For an isomorphism `e : P ≃* QuaternionGroup m` from a subgroup `P` of `G`, the element of `G`
corresponding to the rotation `a (m / 2)`, a quarter turn of the rotation subgroup of order
`2 * m`. For even nonzero `m` it has order four (`MulEquiv.orderOf_quaternionQuarterTurn`) and
generates the unique subgroup of order four of the image of the rotation subgroup
(`MulEquiv.zpowers_eq_zpowers_quaternionQuarterTurn`). -/
def quaternionQuarterTurn (e : P ≃* QuaternionGroup m) : G :=
  e.symm (.a ((m / 2 : ℕ) : ZMod (2 * m)))

variable (e : P ≃* QuaternionGroup m)

/-- `MulEquiv.quaternionQuarterTurn e` is the image of `a (m / 2)` under `e.symm`. -/
theorem quaternionQuarterTurn_def :
    e.quaternionQuarterTurn = e.symm (.a ((m / 2 : ℕ) : ZMod (2 * m))) := (rfl)

/-- The quarter turn lies in `P`. -/
@[simp]
theorem quaternionQuarterTurn_mem : e.quaternionQuarterTurn ∈ P :=
  (e.symm _).property

/-- For even nonzero `m`, the quarter turn has order four. -/
theorem orderOf_quaternionQuarterTurn [NeZero m] (hm : Even m) :
    orderOf e.quaternionQuarterTurn = 4 := by
  rw [quaternionQuarterTurn_def, orderOf_coe, e.symm.orderOf_eq,
    orderOf_quaternionGroup_a_div_two hm]

/-- For even `m`, the square of the quarter turn is the image of the involution `a m`, which
generates the centre of `QuaternionGroup m`. -/
theorem quaternionQuarterTurn_sq (hm : Even m) :
    e.quaternionQuarterTurn ^ 2 = e.symm (.a m) := by
  rw [quaternionQuarterTurn_def, ← coe_pow, ← map_pow, quaternionGroup_a_div_two_sq hm]

/-- The subgroup `U` generated by the quarter turn is the image of the subgroup generated by
`a (m / 2)`. -/
theorem zpowers_quaternionQuarterTurn :
    zpowers e.quaternionQuarterTurn =
      (zpowers (.a ((m / 2 : ℕ) : ZMod (2 * m)))).map (P.subtype.comp e.symm.toMonoidHom) := by
  rw [MonoidHom.map_zpowers, quaternionQuarterTurn_def]
  simp

/-- `P` normalizes the subgroup `U` generated by the quarter turn: every subgroup of the rotation
subgroup of `QuaternionGroup m` is normal. -/
theorem le_normalizer_zpowers_quaternionQuarterTurn :
    P ≤ normalizer (zpowers e.quaternionQuarterTurn : Set G) := by
  have := normal_of_le_quaternionRotations
    (zpowers_le.mpr (a_mem_quaternionRotations ((m / 2 : ℕ) : ZMod (2 * m))))
  intro x hx
  rw [zpowers_quaternionQuarterTurn]
  refine le_normalizer_map _ ⟨e ⟨x, hx⟩, ?_, by simp⟩
  rw [normalizer_eq_top]
  trivial

/-- For even nonzero `m`, an element `x` of `P` centralizes `U` exactly when `e x` is a
rotation. -/
theorem mem_centralizer_zpowers_quaternionQuarterTurn_iff [NeZero m] (hm : Even m) (x : P) :
    (x : G) ∈ centralizer (zpowers e.quaternionQuarterTurn : Set G) ↔
      e x ∈ quaternionRotations m := by
  simp only [← centralizer_zpowers_quaternionGroup_a_div_two hm, zpowers_eq_closure,
    centralizer_closure, mem_centralizer_singleton_iff, quaternionQuarterTurn_def,
    Submonoid.commute_coe_coe]
  rw [← commute_map_iff e.injective, apply_symm_apply]

/-- For even nonzero `m`, the centralizer `C_P(U)` of `U` in `P` is the image `X` of the rotation
subgroup of `QuaternionGroup m`. -/
theorem inf_centralizer_zpowers_quaternionQuarterTurn [NeZero m] (hm : Even m) :
    P ⊓ centralizer (zpowers e.quaternionQuarterTurn : Set G) =
      (quaternionRotations m).map (P.subtype.comp e.symm.toMonoidHom) := by
  ext x
  constructor
  · rintro ⟨hxP, hxC⟩
    refine ⟨e ⟨x, hxP⟩, (e.mem_centralizer_zpowers_quaternionQuarterTurn_iff hm ⟨x, hxP⟩).mp hxC,
      by simp⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(e.symm q).property, (e.mem_centralizer_zpowers_quaternionQuarterTurn_iff hm _).mpr ?_⟩
    simpa using hq

/-- For even nonzero `m`, the centralizer `C_P(U)` has index two in `P`. -/
theorem relIndex_centralizer_zpowers_quaternionQuarterTurn [NeZero m] (hm : Even m) :
    (centralizer (zpowers e.quaternionQuarterTurn : Set G)).relIndex P = 2 := by
  have h : (centralizer (zpowers e.quaternionQuarterTurn : Set G)).subgroupOf P =
      (quaternionRotations m).comap e.toMonoidHom := by
    ext x
    rw [mem_subgroupOf, e.mem_centralizer_zpowers_quaternionQuarterTurn_iff hm, mem_comap,
      coe_toMonoidHom]
  rw [relIndex, h, index_comap_of_surjective _ e.surjective, index_quaternionRotations]

/-- The order of `P` is twice that of `C_P(U)`. -/
private theorem natCard_eq_two_mul_natCard_centralizer_inf [NeZero m] (hm : Even m) :
    Nat.card P = 2 * Nat.card (centralizer (zpowers e.quaternionQuarterTurn : Set G) ⊓ P :) := by
  rw [← e.relIndex_centralizer_zpowers_quaternionQuarterTurn hm, relIndex_mul_card]

/-- For even nonzero `m`, `P` does not centralize `U`. -/
theorem not_le_centralizer_zpowers_quaternionQuarterTurn [NeZero m] (hm : Even m) :
    ¬ P ≤ centralizer (zpowers e.quaternionQuarterTurn : Set G) := by
  rw [← relIndex_eq_one, e.relIndex_centralizer_zpowers_quaternionQuarterTurn hm]
  decide

/-- For even nonzero `m`, the centralizer `C_G(U)` has index two in the normalizer `N_G(U)`. -/
theorem relIndex_centralizer_normalizer_zpowers_quaternionQuarterTurn [NeZero m] (hm : Even m) :
    (centralizer (zpowers e.quaternionQuarterTurn : Set G)).relIndex
      (normalizer (zpowers e.quaternionQuarterTurn : Set G)) = 2 := by
  set U := zpowers e.quaternionQuarterTurn
  have hU : Nat.card U = 4 := by rw [Nat.card_zpowers, e.orderOf_quaternionQuarterTurn hm]
  have : Finite U := Nat.finite_of_card_ne_zero (by rw [hU]; decide)
  -- `N_G(U) / C_G(U)` embeds in `Aut(U)`, of order `φ(4) = 2`.
  have key := card_dvd_of_injective _ (QuotientGroup.kerLift_injective U.normalizerMonoidHom)
  rw [normalizerMonoidHom_ker, ← index, ← relIndex, IsCyclic.card_mulAut, hU] at key
  refine (Nat.dvd_prime Nat.prime_two).mp key |>.resolve_left fun h ↦ ?_
  exact e.not_le_centralizer_zpowers_quaternionQuarterTurn hm
    ((e.le_normalizer_zpowers_quaternionQuarterTurn).trans (relIndex_eq_one.mp h))

/-- The quarter turn centralizes the cyclic subgroup `U` it generates. -/
@[simp]
theorem quaternionQuarterTurn_mem_centralizer :
    e.quaternionQuarterTurn ∈ centralizer (zpowers e.quaternionQuarterTurn : Set G) := by
  rw [mem_centralizer_iff]
  rintro _ ⟨k, rfl⟩
  exact ((Commute.refl _).zpow_left k).eq

/-- For even nonzero `m`, every element of order four of `C_P(U)` generates `U`: the rotation
subgroup of `QuaternionGroup m` has a unique subgroup of order four. -/
theorem zpowers_eq_zpowers_quaternionQuarterTurn [NeZero m] (hm : Even m) {y : G} (hyP : y ∈ P)
    (hyC : y ∈ centralizer (zpowers e.quaternionQuarterTurn : Set G)) (hy : orderOf y = 4) :
    zpowers y = zpowers e.quaternionQuarterTurn := by
  have hq := (e.mem_centralizer_zpowers_quaternionQuarterTurn_iff hm ⟨y, hyP⟩).mp hyC
  have hcard : Nat.card (zpowers (e ⟨y, hyP⟩)) = 4 := by
    rw [Nat.card_zpowers, e.orderOf_eq, orderOf_mk, hy]
  have h := eq_zpowers_quaternionGroup_a_div_two (zpowers_le.mpr hq) hcard
  rw [zpowers_quaternionQuarterTurn, ← h, MonoidHom.map_zpowers]
  simp

section Sylow

variable [Finite G] {S : Sylow 2 G} (e : (S : Subgroup G) ≃* QuaternionGroup m)

/-- A finite generalized quaternion group `QuaternionGroup m` has `m ≠ 0`. -/
private theorem neZero_of_finite (f : P ≃* QuaternionGroup m) : NeZero m :=
  ⟨by
    rintro rfl
    have h := Nat.card_congr f.toEquiv
    rw [natCard_quaternionGroup, mul_zero] at h
    exact Nat.card_pos.ne' h⟩

/-- For a generalized quaternion Sylow `2`-subgroup `S` (`m` even), the index of `S ⊓ C_G(U)` in
`C_G(U)` is odd: `S ⊓ C_G(U)` is a Sylow `2`-subgroup of `C_G(U)`. -/
theorem not_two_dvd_relIndex_centralizer_zpowers_quaternionQuarterTurn (hm : Even m) :
    ¬ 2 ∣ (S : Subgroup G).relIndex (centralizer (zpowers e.quaternionQuarterTurn : Set G)) := by
  have := e.neZero_of_finite
  set u := e.quaternionQuarterTurn
  set C := centralizer (zpowers u : Set G)
  intro h2
  -- `X = S ⊓ C` has index two in `S`.
  have hSC := e.natCard_eq_two_mul_natCard_centralizer_inf hm
  obtain ⟨k, hk⟩ := (S.isPGroup.to_le (inf_le_left : (S : Subgroup G) ⊓ C ≤ S)).exists_card_eq
  -- If `2` divides `[C : X]`, then `X` lies in a `2`-subgroup `T` of `C` of order `2 * |X| = |S|`.
  have hdvd : 2 ^ (k + 1) ∣ Nat.card C := by
    rw [← relIndex_mul_card (S : Subgroup G) C, hk, pow_succ']
    exact mul_dvd_mul h2 dvd_rfl
  have hX : Nat.card (((S : Subgroup G) ⊓ C).subgroupOf C) = 2 ^ k := by
    rw [← hk]
    exact Nat.card_congr (subgroupOfEquivOfLe inf_le_right).toEquiv
  obtain ⟨T, hT, hXT⟩ := Sylow.exists_subgroup_card_pow_succ hdvd hX
  have hTcard : Nat.card (T.map C.subtype) = 2 ^ (Nat.card G).factorization 2 := by
    rw [card_map_of_injective C.subtype_injective, hT, ← S.card_eq_multiplicity, hSC, inf_comm,
      hk, pow_succ']
  -- So `T` is a Sylow `2`-subgroup of `G` centralizing `U = ⟨u⟩ ≤ T`.
  let T' := Sylow.ofCard _ hTcard
  have hT' : (T' : Subgroup G) = T.map C.subtype := Sylow.coe_ofCard _ _
  have huT : u ∈ (T' : Subgroup G) :=
    hT' ▸ mem_map.mpr ⟨⟨u, e.quaternionQuarterTurn_mem_centralizer⟩, hXT
      (mem_subgroupOf.mpr ⟨e.quaternionQuarterTurn_mem, e.quaternionQuarterTurn_mem_centralizer⟩),
      rfl⟩
  have hcen : zpowers (⟨u, huT⟩ : (T' : Subgroup G)) ≤ center T' := by
    rw [zpowers_le, mem_center_iff]
    rintro ⟨_, hg⟩
    obtain ⟨g, -, rfl⟩ := mem_map.mp (hT' ▸ hg)
    exact Subtype.ext (mem_centralizer_iff.mp g.property u (mem_zpowers u)).symm
  -- But the centre of `T ≅ S ≅ QuaternionGroup m` has order two, while `U` has order four.
  have h := card_dvd_of_le hcen
  rw [Nat.card_zpowers, orderOf_mk, e.orderOf_quaternionQuarterTurn hm,
    Nat.card_congr (centerCongr ((Sylow.equiv T' S).trans e)).toEquiv,
    natCard_center_quaternionGroup (by rintro rfl; exact Nat.not_even_one hm)] at h
  exact absurd h (by decide)

/-- For a generalized quaternion Sylow `2`-subgroup `S` (`m` even), the `2'`-core `O(C)` of
`C = C_G(U)` is a normal complement of the Sylow `2`-subgroup `S ⊓ C` of `C`. -/
theorem isComplement'_piCore_centralizer_zpowers_quaternionQuarterTurn (hm : Even m) :
    (piCore {2}ᶜ (centralizer (zpowers e.quaternionQuarterTurn : Set G))).IsComplement'
      ((S : Subgroup G).subgroupOf (centralizer (zpowers e.quaternionQuarterTurn : Set G))) := by
  have := e.neZero_of_finite
  set C := centralizer (zpowers e.quaternionQuarterTurn : Set G)
  -- `X = S ⊓ C` is a cyclic Sylow `2`-subgroup of `C`.
  let X : Sylow 2 C := (S.isPGroup.comap_subtype (K := C)).toSylow
    (e.not_two_dvd_relIndex_centralizer_zpowers_quaternionQuarterTurn hm)
  have hX : IsCyclic X := by
    refine (((S : Subgroup G).subgroupOf C).equivMapOfInjective _
      C.subtype_injective).isCyclic.mpr ?_
    rw [subgroupOf_map_subtype, e.inf_centralizer_zpowers_quaternionQuarterTurn hm]
    exact ((quaternionRotations m).equivMapOfInjective _
      ((S : Subgroup G).subtype_injective.comp e.symm.injective)).isCyclic.mp inferInstance
  -- `2` divides `|C|` since `u ∈ C` has order four, so Burnside's transfer theorem applies.
  have hmin : (Nat.card C).minFac = 2 := by
    rw [Nat.minFac_eq_two_iff]
    have h := orderOf_dvd_natCard (⟨_, e.quaternionQuarterTurn_mem_centralizer⟩ : C)
    rw [orderOf_mk, e.orderOf_quaternionQuarterTurn hm] at h
    exact dvd_trans ⟨2, rfl⟩ h
  have h := IsCyclic.isComplement' hmin hX
  rwa [← h.piCore_compl_singleton_eq] at h

/-- The `2'`-core `O(C)` of `C = C_G(U)` is a complement of `S` in `H = N_G(U)`; it is normal in
`H` by `TauCeti.normal_map_piCore_centralizer_subgroupOf_normalizer`. -/
private theorem isComplement'_map_piCore_centralizer (hm : Even m) :
    (((piCore {2}ᶜ (centralizer (zpowers e.quaternionQuarterTurn : Set G))).map
        (centralizer (zpowers e.quaternionQuarterTurn : Set G)).subtype).subgroupOf
        (normalizer (zpowers e.quaternionQuarterTurn : Set G))).IsComplement'
      ((S : Subgroup G).subgroupOf (normalizer (zpowers e.quaternionQuarterTurn : Set G))) := by
  have := e.neZero_of_finite
  set C := centralizer (zpowers e.quaternionQuarterTurn : Set G)
  set N := normalizer (zpowers e.quaternionQuarterTurn : Set G)
  set O := piCore {2}ᶜ C
  have hCN : C ≤ N := centralizer_le_normalizer _
  have hSN : (S : Subgroup G) ≤ N := e.le_normalizer_zpowers_quaternionQuarterTurn
  -- Orders: `|N| = 2 |C|`, `|C| = |O| |S ⊓ C|` and `|S| = 2 |S ⊓ C|`.
  have hN : Nat.card N = 2 * Nat.card C := by
    rw [← e.relIndex_centralizer_normalizer_zpowers_quaternionQuarterTurn hm, ← relIndex_mul_card,
      inf_of_le_left hCN]
  have hC : Nat.card C = Nat.card O * Nat.card (C ⊓ S : Subgroup G) := by
    rw [← (e.isComplement'_piCore_centralizer_zpowers_quaternionQuarterTurn hm).card_mul_card,
      Nat.card_congr (((S : Subgroup G).subgroupOf C).equivMapOfInjective _
        C.subtype_injective).toEquiv, subgroupOf_map_subtype, inf_comm]
  have hS := e.natCard_eq_two_mul_natCard_centralizer_inf hm
  have hO : Nat.card ((O.map C.subtype).subgroupOf N) = Nat.card O := by
    rw [Nat.card_congr (subgroupOfEquivOfLe ((map_subtype_le O).trans hCN)).toEquiv,
      card_map_of_injective C.subtype_injective]
  refine isComplement'_of_coprime ?_ ?_
  · rw [hO, Nat.card_congr (subgroupOfEquivOfLe hSN).toEquiv, hN, hC, hS]
    ring
  · -- `|O|` is odd and `|S|` is a power of two.
    obtain ⟨k, hk⟩ := S.isPGroup.exists_card_eq
    rw [hO, Nat.card_congr (subgroupOfEquivOfLe hSN).toEquiv, hk]
    exact (Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (not_dvd_card_piCore_compl_singleton Nat.prime_two)).symm)

/-- For a generalized quaternion Sylow `2`-subgroup `S` (`m` even), the `2'`-cores of
`H = N_G(U)` and of `C = C_G(U)` coincide: `O(H) = O(C)`. -/
theorem map_piCore_normalizer_zpowers_quaternionQuarterTurn (hm : Even m) :
    (piCore {2}ᶜ (normalizer (zpowers e.quaternionQuarterTurn : Set G))).map
        (normalizer (zpowers e.quaternionQuarterTurn : Set G)).subtype =
      (piCore {2}ᶜ (centralizer (zpowers e.quaternionQuarterTurn : Set G))).map
        (centralizer (zpowers e.quaternionQuarterTurn : Set G)).subtype := by
  have hSN := e.le_normalizer_zpowers_quaternionQuarterTurn
  have h := e.isComplement'_map_piCore_centralizer hm
  rw [← S.coe_subtype hSN] at h
  rw [h.piCore_compl_singleton_eq, subgroupOf_map_subtype, inf_of_le_left]
  exact (map_subtype_le _).trans (centralizer_le_normalizer _)

/-- For a generalized quaternion Sylow `2`-subgroup `S` (`m` even), the `2'`-core `O(H)` of
`H = N_G(U)` is a normal complement of `S` in `H`. So `H = O(H) ⋊ S`, `H ⧸ O(H) ≅ S`, and
`O(H) = O(C_G(U))` (`MulEquiv.map_piCore_normalizer_zpowers_quaternionQuarterTurn`). -/
theorem isComplement'_piCore_normalizer_zpowers_quaternionQuarterTurn (hm : Even m) :
    (piCore {2}ᶜ (normalizer (zpowers e.quaternionQuarterTurn : Set G))).IsComplement'
      ((S : Subgroup G).subgroupOf (normalizer (zpowers e.quaternionQuarterTurn : Set G))) := by
  have hSN := e.le_normalizer_zpowers_quaternionQuarterTurn
  have h := e.isComplement'_map_piCore_centralizer hm
  rw [← S.coe_subtype hSN] at h ⊢
  rwa [h.piCore_compl_singleton_eq]

/-- Every element of order four of `C_G(U)` is conjugate in `C_G(U)` into `S`. -/
private theorem exists_conj_mem_of_orderOf_eq_four (hm : Even m) {w : G}
    (hwC : w ∈ centralizer (zpowers e.quaternionQuarterTurn : Set G)) (hw : orderOf w = 4) :
    ∃ c ∈ centralizer (zpowers e.quaternionQuarterTurn : Set G),
      c⁻¹ * w * c ∈ (S : Subgroup G) := by
  set C := centralizer (zpowers e.quaternionQuarterTurn : Set G)
  let X : Sylow 2 C := (S.isPGroup.comap_subtype (K := C)).toSylow
    (e.not_two_dvd_relIndex_centralizer_zpowers_quaternionQuarterTurn hm)
  have hW : IsPGroup 2 (zpowers (⟨w, hwC⟩ : C)) :=
    IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, orderOf_mk, hw]; rfl)
  obtain ⟨P', hP'⟩ := hW.exists_le_sylow
  obtain ⟨c, rfl⟩ := MulAction.exists_smul_eq C X P'
  refine ⟨c, c.property, ?_⟩
  have h := hP' (mem_zpowers _)
  rw [Sylow.coe_subgroup_smul, mem_pointwise_smul_iff_inv_smul_mem] at h
  simpa [mul_assoc, X, mem_subgroupOf] using h

/-- For a generalized quaternion Sylow `2`-subgroup `S` (`m` even), every element `k` of
`C_G(U)` of order divisible by four has `U ≤ ⟨k⟩`. -/
theorem zpowers_quaternionQuarterTurn_le_zpowers (hm : Even m) {k : G}
    (hk : k ∈ centralizer (zpowers e.quaternionQuarterTurn : Set G)) (h4 : 4 ∣ orderOf k) :
    zpowers e.quaternionQuarterTurn ≤ zpowers k := by
  have := e.neZero_of_finite
  set u := e.quaternionQuarterTurn
  -- `w = k ^ (o(k) / 4)` has order four; a conjugate `c⁻¹ w c` with `c ∈ C` lies in `S ⊓ C`.
  have hw : orderOf (k ^ (orderOf k / 4)) = 4 :=
    orderOf_pow_orderOf_div (orderOf_pos k).ne' h4
  have hwC : k ^ (orderOf k / 4) ∈ centralizer (zpowers u : Set G) := pow_mem hk _
  obtain ⟨c, hc, hcS⟩ := e.exists_conj_mem_of_orderOf_eq_four hm hwC hw
  have hcC : c⁻¹ * k ^ (orderOf k / 4) * c ∈ centralizer (zpowers u : Set G) :=
    mul_mem (mul_mem (inv_mem hc) hwC) hc
  have hU := e.zpowers_eq_zpowers_quaternionQuarterTurn hm hcS hcC <| by
    have h := (MulAut.conj c⁻¹).orderOf_eq (k ^ (orderOf k / 4))
    rwa [MulAut.conj_apply, inv_inv, hw] at h
  -- Hence `u = (c⁻¹ w c) ^ j = c⁻¹ w ^ j c`, and `u = c u c⁻¹ = w ^ j ∈ ⟨k⟩` since `c ∈ C`.
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (hU ▸ mem_zpowers u : u ∈ zpowers _)
  rw [zpowers_le]
  have huc : c * u * c⁻¹ = u := by
    rw [mul_inv_eq_iff_eq_mul]
    exact (mem_centralizer_iff.mp hc u (mem_zpowers u)).symm
  rw [← huc, ← hj, ← conj_zpow]
  simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  exact zpow_mem (pow_mem (mem_zpowers k) _) j

/-- For a generalized quaternion Sylow `2`-subgroup `S` (`m` even), the centralizer of an element
`k ∈ C_G(U)` of order divisible by four lies in `C_G(U)`. -/
theorem centralizer_le_centralizer_zpowers_quaternionQuarterTurn (hm : Even m) {k : G}
    (hk : k ∈ centralizer (zpowers e.quaternionQuarterTurn : Set G)) (h4 : 4 ∣ orderOf k) :
    centralizer {k} ≤ centralizer (zpowers e.quaternionQuarterTurn : Set G) := by
  rw [← centralizer_closure, ← zpowers_eq_closure]
  exact centralizer_le (e.zpowers_quaternionQuarterTurn_le_zpowers hm hk h4)

/-- For a generalized quaternion Sylow `2`-subgroup `S` (`m` even), the elements of `C_G(U)` of
order divisible by four form a trivial-intersection set for `N_G(U)`. -/
theorem isTISet_setOf_mem_centralizer_zpowers_quaternionQuarterTurn_and_four_dvd_orderOf
    (hm : Even m) :
    IsTISet {k | k ∈ centralizer (zpowers e.quaternionQuarterTurn : Set G) ∧ 4 ∣ orderOf k}
      (normalizer (zpowers e.quaternionQuarterTurn : Set G)) where
  subset _ hk := centralizer_le_normalizer _ hk.1
  conj_mem h hh k hk := by
    refine ⟨(normal_subgroupOf_iff (centralizer_le_normalizer _)).mp inferInstance k h hk.1 hh, ?_⟩
    rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]
    exact hk.2
  disjoint_conj g hg k hk hgk := by
    set U := zpowers e.quaternionQuarterTurn
    -- Both `U` and `g U g⁻¹` are subgroups of order four of the cyclic group `⟨g k g⁻¹⟩`.
    have h1 : U ≤ zpowers (g * k * g⁻¹) :=
      e.zpowers_quaternionQuarterTurn_le_zpowers hm hgk.1 hgk.2
    have h2 : U.map (MulAut.conj g).toMonoidHom ≤ zpowers (g * k * g⁻¹) := by
      have h := map_mono (f := (MulAut.conj g).toMonoidHom)
        (e.zpowers_quaternionQuarterTurn_le_zpowers hm hk.1 hk.2)
      rwa [MonoidHom.map_zpowers _ k, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h
    have hcard : Nat.card (U.map (MulAut.conj g).toMonoidHom) = Nat.card U :=
      card_map_of_injective (MulAut.conj g).injective
    have heq : U.subgroupOf (zpowers (g * k * g⁻¹)) =
        (U.map (MulAut.conj g).toMonoidHom).subgroupOf (zpowers (g * k * g⁻¹)) := by
      rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_congr (subgroupOfEquivOfLe h1).toEquiv,
        Nat.card_congr (subgroupOfEquivOfLe h2).toEquiv, hcard]
    rw [subgroupOf_inj, inf_of_le_left h1, inf_of_le_left h2] at heq
    exact hg (mem_normalizer_iff_map_conj_eq.mpr heq.symm)

end Sylow

end MulEquiv

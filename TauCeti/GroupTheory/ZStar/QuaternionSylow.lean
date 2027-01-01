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
import TauCeti.GroupTheory.Hall.Basic
import TauCeti.GroupTheory.Sylow.Basic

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

When `G` is finite:

* `MulEquiv.map_piCore_normalizer_zpowers_quaternionQuarterTurn`: `O(H) = O(C)` for the `2'`-cores
  `O(-) = O_{2'}(-)`, since `C` is normal in `H` of index two
  (`TauCeti.map_subtype_piCore_eq_piCore`).

When moreover `P = S` is a Sylow `2`-subgroup:

* `MulEquiv.not_two_dvd_relIndex_centralizer_zpowers_quaternionQuarterTurn`: `S ⊓ C` is a Sylow
  `2`-subgroup of `C`, since `S` normalizes `C` (`Sylow.not_dvd_relIndex_of_le_normalizer`).
* `MulEquiv.isComplement'_piCore_centralizer_zpowers_quaternionQuarterTurn`: `C` has the normal
  `2`-complement `O(C) = O_{2'}(C)`, by Burnside's transfer theorem for the cyclic Sylow
  subgroup `S ⊓ C`; so `C = O(C) ⋊ (S ⊓ C)`.
* `MulEquiv.isComplement'_piCore_normalizer_zpowers_quaternionQuarterTurn`: `H = O(H) ⋊ S`, so
  `H ⧸ O(C) ≅ S`, because `C` is normal in `H` of index two (`TauCeti.isHallFor_piCore_iff`).
* `MulEquiv.zpowers_quaternionQuarterTurn_le_zpowers`: every `k ∈ C` of order divisible by four
  has `U ≤ ⟨k⟩`, hence `C_G(k) ≤ C`
  (`MulEquiv.centralizer_le_centralizer_zpowers_quaternionQuarterTurn`).
* `MulEquiv.isTISet_setOf_mem_centralizer_zpowers_quaternionQuarterTurn_and_four_dvd_orderOf`:
  the set `K` of elements of `C` of order divisible by four is a trivial-intersection set for
  `H`, by `TauCeti.isTISet_normalizer_of_le_zpowers`.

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
    e.quaternionQuarterTurn ∈ centralizer (zpowers e.quaternionQuarterTurn : Set G) :=
  le_centralizer (zpowers e.quaternionQuarterTurn) (mem_zpowers _)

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

section Finite

variable [Finite G]

/-- For even `m`, no odd prime divides the index two of `C_G(U)` in `N_G(U)`. -/
private theorem notMem_compl_singleton_two_of_dvd_index (hm : Even m) (q : ℕ) (hq : q.Prime)
    (h : q ∣ ((centralizer (zpowers e.quaternionQuarterTurn : Set G)).subgroupOf
      (normalizer (zpowers e.quaternionQuarterTurn : Set G))).index) : q ∉ ({2}ᶜ : Set ℕ) := by
  have := Finite.of_equiv _ e.toEquiv
  have := neZero_of_finite_quaternionGroup m
  rw [← relIndex, e.relIndex_centralizer_normalizer_zpowers_quaternionQuarterTurn hm,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_two] at h
  simpa using h

/-- For a generalized quaternion subgroup `P` of a finite group (`m` even), the `2'`-cores of
`H = N_G(U)` and of `C = C_G(U)` coincide: `O(H) = O(C)`. -/
theorem map_piCore_normalizer_zpowers_quaternionQuarterTurn (hm : Even m) :
    (piCore {2}ᶜ (normalizer (zpowers e.quaternionQuarterTurn : Set G))).map
        (normalizer (zpowers e.quaternionQuarterTurn : Set G)).subtype =
      (piCore {2}ᶜ (centralizer (zpowers e.quaternionQuarterTurn : Set G))).map
        (centralizer (zpowers e.quaternionQuarterTurn : Set G)).subtype := by
  -- `C` is normal in `H` of index two; transport from `C.subgroupOf H` to `C`.
  rw [← map_subtype_piCore_eq_piCore _ (e.notMem_compl_singleton_two_of_dvd_index hm),
    ← map_piCore_mulEquiv (subgroupOfEquivOfLe (centralizer_le_normalizer _)), map_map, map_map]
  -- Both sides are now the image of the core of `C.subgroupOf H` under the inclusion into `G`.
  rfl

end Finite

section Sylow

variable [Finite G] {S : Sylow 2 G} (e : (S : Subgroup G) ≃* QuaternionGroup m)

/-- For a Sylow `2`-subgroup `S ≃* QuaternionGroup m`, the index of `S ⊓ C_G(U)` in `C_G(U)` is
odd: `S ⊓ C_G(U)` is a Sylow `2`-subgroup of `C_G(U)`, since `S` normalizes `C_G(U)`. -/
theorem not_two_dvd_relIndex_centralizer_zpowers_quaternionQuarterTurn :
    ¬ 2 ∣ (S : Subgroup G).relIndex (centralizer (zpowers e.quaternionQuarterTurn : Set G)) :=
  S.not_dvd_relIndex_of_le_normalizer <| e.le_normalizer_zpowers_quaternionQuarterTurn.trans <|
    (normal_subgroupOf_iff_le_normalizer (centralizer_le_normalizer _)).mp inferInstance

/-- For a generalized quaternion Sylow `2`-subgroup `S` (`m` even), the `2'`-core `O(C)` of
`C = C_G(U)` is a normal complement of the Sylow `2`-subgroup `S ⊓ C` of `C`. -/
theorem isComplement'_piCore_centralizer_zpowers_quaternionQuarterTurn (hm : Even m) :
    (piCore {2}ᶜ (centralizer (zpowers e.quaternionQuarterTurn : Set G))).IsComplement'
      ((S : Subgroup G).subgroupOf (centralizer (zpowers e.quaternionQuarterTurn : Set G))) := by
  have := Finite.of_equiv _ e.toEquiv
  have := neZero_of_finite_quaternionGroup m
  set C := centralizer (zpowers e.quaternionQuarterTurn : Set G)
  -- `X = S ⊓ C` is a cyclic Sylow `2`-subgroup of `C`.
  let X : Sylow 2 C := (S.isPGroup.comap_subtype (K := C)).toSylow
    e.not_two_dvd_relIndex_centralizer_zpowers_quaternionQuarterTurn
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

/-- For a generalized quaternion Sylow `2`-subgroup `S` (`m` even), the `2'`-core `O(H)` of
`H = N_G(U)` is a normal complement of `S` in `H`. So `H = O(H) ⋊ S`, `H ⧸ O(H) ≅ S`, and
`O(H) = O(C_G(U))` (`MulEquiv.map_piCore_normalizer_zpowers_quaternionQuarterTurn`). -/
theorem isComplement'_piCore_normalizer_zpowers_quaternionQuarterTurn (hm : Even m) :
    (piCore {2}ᶜ (normalizer (zpowers e.quaternionQuarterTurn : Set G))).IsComplement'
      ((S : Subgroup G).subgroupOf (normalizer (zpowers e.quaternionQuarterTurn : Set G))) := by
  set C := centralizer (zpowers e.quaternionQuarterTurn : Set G)
  -- `O(C)` is a Hall `2'`-subgroup of `C`, hence `O(H)` is one of `H`.
  let X : Sylow 2 C := (S.isPGroup.comap_subtype (K := C)).toSylow
    e.not_two_dvd_relIndex_centralizer_zpowers_quaternionQuarterTurn
  have hC : IsHallFor {2}ᶜ (piCore {2}ᶜ C) := X.isHallFor.isComplement'_iff.mp
    (e.isComplement'_piCore_centralizer_zpowers_quaternionQuarterTurn hm).symm
  rw [← S.coe_subtype e.le_normalizer_zpowers_quaternionQuarterTurn]
  refine ((S.subtype _).isHallFor.isComplement'_iff.mpr ?_).symm
  let f := (subgroupOfEquivOfLe
    (centralizer_le_normalizer (zpowers e.quaternionQuarterTurn : Set G))).symm
  rw [← isHallFor_piCore_iff _ (e.notMem_compl_singleton_two_of_dvd_index hm),
    ← map_piCore_mulEquiv f]
  exact hC.map (f := f.toMonoidHom) f.surjective

/-- Every element of order four of `C_G(U)` is conjugate in `C_G(U)` into `S`. -/
private theorem exists_conj_mem_of_orderOf_eq_four {w : G}
    (hwC : w ∈ centralizer (zpowers e.quaternionQuarterTurn : Set G)) (hw : orderOf w = 4) :
    ∃ c ∈ centralizer (zpowers e.quaternionQuarterTurn : Set G),
      c⁻¹ * w * c ∈ (S : Subgroup G) := by
  set C := centralizer (zpowers e.quaternionQuarterTurn : Set G)
  let X : Sylow 2 C := (S.isPGroup.comap_subtype (K := C)).toSylow
    e.not_two_dvd_relIndex_centralizer_zpowers_quaternionQuarterTurn
  obtain ⟨x, hx⟩ := X.exists_isConj_of_orderOf_dvd_pow (g := ⟨w, hwC⟩) (n := 2) (by simp [hw])
  obtain ⟨c, hc⟩ := isConj_iff.mp hx
  refine ⟨c, c.property, ?_⟩
  have h : (c : G) * (x : C) * (c : G)⁻¹ = w := congrArg Subtype.val hc
  rw [← h]
  simpa [mul_assoc] using mem_subgroupOf.mp x.property

/-- For a generalized quaternion Sylow `2`-subgroup `S` (`m` even), every element `k` of
`C_G(U)` of order divisible by four has `U ≤ ⟨k⟩`. -/
theorem zpowers_quaternionQuarterTurn_le_zpowers (hm : Even m) {k : G}
    (hk : k ∈ centralizer (zpowers e.quaternionQuarterTurn : Set G)) (h4 : 4 ∣ orderOf k) :
    zpowers e.quaternionQuarterTurn ≤ zpowers k := by
  have := Finite.of_equiv _ e.toEquiv
  have := neZero_of_finite_quaternionGroup m
  set u := e.quaternionQuarterTurn
  -- `w = k ^ (o(k) / 4)` has order four; a conjugate `c⁻¹ w c` with `c ∈ C` lies in `S ⊓ C`.
  have hw : orderOf (k ^ (orderOf k / 4)) = 4 :=
    orderOf_pow_orderOf_div (orderOf_pos k).ne' h4
  have hwC : k ^ (orderOf k / 4) ∈ centralizer (zpowers u : Set G) := pow_mem hk _
  obtain ⟨c, hc, hcS⟩ := e.exists_conj_mem_of_orderOf_eq_four hwC hw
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
      (normalizer (zpowers e.quaternionQuarterTurn : Set G)) := by
  refine isTISet_normalizer_of_le_zpowers (fun h hh k hk ↦ ⟨?_, ?_⟩)
    fun k hk ↦ e.zpowers_quaternionQuarterTurn_le_zpowers hm hk.1 hk.2
  · exact (normal_subgroupOf_iff (centralizer_le_normalizer _)).mp inferInstance k h hk.1 hh
  · rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]
    exact hk.2

end Sylow

end MulEquiv

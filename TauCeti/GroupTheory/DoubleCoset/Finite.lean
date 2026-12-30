/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.Group.Subgroup.Pointwise
public import TauCeti.GroupTheory.DoubleCoset.Orbits
public import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.DoubleCoset.Fiber
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.QuotientGroup.Index

/-!
# Finiteness of the double-coset quotient

A double coset `HgK` is a union of left cosets of `K`, so the double cosets `H \ G / K` are a
quotient of `G ⧸ K`: the map `gK ↦ HgK` is well defined and surjective
(`TauCeti.doubleCosetMk_out_mk` is the well-definedness, in the form the surjection uses).
Consequently `H \ G / K` is finite as soon as `K` has finite index, with no finiteness assumption
on `G` itself.

This is the instance that lets a sum be taken over `H \ G / K`; the Mackey decomposition
(`TauCeti.RepresentationTheory.Induction.Mackey.Basic`) uses it, where the index of the subgroup
being induced from is the only finiteness available.

The double cosets partition `G`, so their sizes add up to the order of `G`
(`Subgroup.sum_card_quotToDoubleCoset`). The size of a single double coset `KsH` is given by the
classical formula `|KsH| · |K ⊓ sHs⁻¹| = |K| · |H|`
(`TauCeti.card_doubleCoset_mul_card_inf_conj_smul`), which holds without finiteness hypotheses
for `Nat.card`.

The orbits of a subgroup `Γ` on a `G`-set are counted by the same double cosets. Inside one
`G`-orbit they are `Γ \ G / stabilizer G x`, so a level `K` with `Γ \ G / K` finite, in which the
stabiliser has finite relative index, bounds their number. Over all `G`-orbits one fixed level `K`
suffices, up to a conjugation for each orbit.

## Main statements

* `TauCeti.finite_doubleCosetQuotient`: `H \ G / K` is finite when `K` has finite index in `G`.
* `TauCeti.finite_doubleCosetQuotient_of_finiteIndex_left`: the same when `H` has finite index.
* `Subgroup.finite_doubleCosetQuotient_of_finiteIndex_sup`: for normal `H`, it suffices that `H ⊔ K`
  has finite index.
* `Subgroup.finite_doubleCosetQuotient_of_isFiniteRelIndex`: if `J` has finite relative index in
  `K`, then `Γ \ G / J` is finite when `Γ \ G / K` is. The inclusion `J ≤ K` is not needed.
* `Subgroup.natCard_doubleCosetQuotient_le_mul_relIndex`: if `J ≤ K` and `J.IsFiniteRelIndex K`,
  the count of `Γ \ G / J` is at most the count of `Γ \ G / K` times `J.relIndex K`.
* `Subgroup.natCard_doubleCosetQuotient_le_mul_relIndex_of_finite`: the same bound assumes
  `J.IsFiniteRelIndex K` and finite `Γ \ G / K`, without requiring `J ≤ K`.
* `Subgroup.finite_orbitRelQuotient_orbit` and
  `Subgroup.natCard_orbitRelQuotient_orbit_le_mul_relIndex`: if `Γ \ G / K` is finite and
  `(stabilizer G x).IsFiniteRelIndex K`, the `Γ`-orbits in `orbit G x` are finite in number.
  Their count is at most the double-coset count times `(stabilizer G x).relIndex K`.
  `Subgroup.finite_orbitRelQuotient_orbit_of_conj` and
  `Subgroup.natCard_orbitRelQuotient_orbit_le_mul_relIndex_conj` use the stabilizer's finite
  relative index in `a⁻¹Ka` instead, with the same finite double-coset quotient.
* `Subgroup.finite_orbitRelQuotient_of_forall_isFiniteRelIndex`: if `Γ \ G / K` and the set of
  `G`-orbits are finite, there are finitely many `Γ`-orbits provided each `G`-orbit contains
  a point whose stabilizer has finite relative index in some conjugate of `K`.
* `Subgroup.natCard_orbitRelQuotient_le_natCard_mul_of_forall_relIndex_le`: if `Γ \ G / K` is
  finite and each `G`-orbit admits such a point and conjugate with relative index at most
  a common `C`, the `Nat.card` of the `Γ`-orbits is at most the product of the `Nat.card`
  of the `G`-orbits, the double-coset count and `C`.
* `TauCeti.card_doubleCoset_mul_card_inf_conj_smul`: the double-coset size formula
  `|KsH| · |K ⊓ sHs⁻¹| = |K| · |H|`.
* `TauCeti.card_mul_mul_card_inf`: its case `s = 1`, `|HK| · |H ⊓ K| = |H| · |K|`.
* `TauCeti.card_doubleCoset_eq_card_mul_relIndex`: the same formula as an index,
  `|KsH| = |K| · [sHs⁻¹ : K ⊓ sHs⁻¹]`.
* `Subgroup.sum_card_quotToDoubleCoset`: the sizes of the double cosets add up to `|G|`.
* `Subgroup.sum_card_quotToDoubleCoset_div_card_eq_index`: the numbers `|HgK| / |H|` add up
  to the index of `H`.
* `Subgroup.natCard_doubleCosetQuotient_bot`: `H \ G / ⊥` has as many elements as the index
  of `H`.
* `Subgroup.card_filter_mul_eq_natCard_inf`: each fibre of `(h, k) ↦ h * k` on `H × K` over its
  image has `|H ⊓ K|` elements.
* `Subgroup.sum_sum_mul_eq_natCard_inf_nsmul_sum`: the weighted form of the size formula for the
  product set `HK`: summing `f (h * k)` over `H × K` counts every element of `HK` exactly
  `|H ⊓ K|` times.
-/

public section

open MulAction
open scoped Pointwise

namespace TauCeti

variable {G : Type*} [Group G]

/-- Replacing an element by the chosen representative of its left `K`-coset does not change its
double coset. -/
theorem doubleCosetMk_out_mk (H K : Subgroup G) (g : G) :
    DoubleCoset.mk H K (QuotientGroup.mk g : G ⧸ K).out = DoubleCoset.mk H K g := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [hk, DoubleCoset.mk_mul_mem]

/-- **The double cosets `H \ G / K` are finite when `K` has finite index**: they are the image of
the finite set `G ⧸ K` under `gK ↦ HgK`. -/
instance finite_doubleCosetQuotient (H K : Subgroup G) [K.FiniteIndex] :
    Finite (DoubleCoset.Quotient (H : Set G) (K : Set G)) :=
  Finite.of_surjective (fun t : G ⧸ K => DoubleCoset.mk H K t.out) fun d =>
    ⟨QuotientGroup.mk d.out, (doubleCosetMk_out_mk H K d.out).trans (DoubleCoset.out_eq' d)⟩

/-- **The double cosets `H \ G / K` are finite when `H` has finite index**: inversion
(`DoubleCoset.quotientInvEquiv`) identifies them with `K \ G / H`, which is finite by
`TauCeti.finite_doubleCosetQuotient`. -/
instance finite_doubleCosetQuotient_of_finiteIndex_left (H K : Subgroup G) [H.FiniteIndex] :
    Finite (DoubleCoset.Quotient (H : Set G) (K : Set G)) :=
  Finite.of_equiv _ (DoubleCoset.quotientInvEquiv K H)

/-- **The double-coset size formula**: `|KsH| · |K ⊓ sHs⁻¹| = |K| · |H|`.

With `Nat.card`'s convention that an infinite type has cardinality `0`, this holds without any
finiteness hypothesis. -/
theorem card_doubleCoset_mul_card_inf_conj_smul (s : G) (H K : Subgroup G) :
    Nat.card (DoubleCoset.doubleCoset s (K : Set G) (H : Set G)) *
        Nat.card (K ⊓ MulAut.conj s • H : Subgroup G) = Nat.card K * Nat.card H := by
  -- The double coset is `(Ks)H`, so `Subgroup.card_mul_eq_card_subgroup_mul_card_quotient` counts
  -- it as `|H|` times the size of the image of `Ks` in `G ⧸ H`, and that image is the orbit.
  have himg : (QuotientGroup.mk : G → G ⧸ H) '' ((K : Set G) * {s}) = orbit K ((s : G ⧸ H)) :=
    QuotientGroup.mk_surjective.preimage_injective <| by
      rw [QuotientGroup.preimage_image_mk_eq_mul, preimage_orbit_eq_doubleCoset,
        DoubleCoset.doubleCoset]
  have hdc : Nat.card (DoubleCoset.doubleCoset s (K : Set G) (H : Set G))
      = Nat.card H * Nat.card (orbit K ((s : G ⧸ H))) := by
    rw [DoubleCoset.doubleCoset, Subgroup.card_mul_eq_card_subgroup_mul_card_quotient, himg]
  have hK : Nat.card (K ⊓ MulAut.conj s • H : Subgroup G) *
      (K ⊓ MulAut.conj s • H : Subgroup G).relIndex K = Nat.card K := by
    rw [Subgroup.relIndex,
      ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (inf_le_left : K ⊓ MulAut.conj s • H ≤ K)).toEquiv]
    exact Subgroup.card_mul_index _
  rw [hdc, Subgroup.card_orbit_quotientGroup_mk_eq_relIndex_inf, mul_assoc,
    mul_comm ((K ⊓ MulAut.conj s • H : Subgroup G).relIndex K), hK, mul_comm]

/-- **The product-set size formula**: `|HK| · |H ⊓ K| = |H| · |K|`, the double-coset size formula
`TauCeti.card_doubleCoset_mul_card_inf_conj_smul` at `s = 1`. -/
theorem card_mul_mul_card_inf (H K : Subgroup G) :
    Nat.card ((H : Set G) * (K : Set G)) * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
  simpa [DoubleCoset.doubleCoset] using card_doubleCoset_mul_card_inf_conj_smul 1 K H

/-- **The double-coset size formula, as an index**: `|KsH| = |K| · [sHs⁻¹ : K ⊓ sHs⁻¹]`.

With `Nat.card`'s convention that an infinite type has cardinality `0` and the relative index
being `0` when it is infinite, this holds without any finiteness hypothesis: if `H` is infinite,
both sides are `0`. -/
theorem card_doubleCoset_eq_card_mul_relIndex (s : G) (H K : Subgroup G) :
    Nat.card (DoubleCoset.doubleCoset s (K : Set G) (H : Set G)) =
      Nat.card K * K.relIndex (MulAut.conj s • H) := by
  by_cases hH : Finite H
  · -- `[sHs⁻¹ : K ⊓ sHs⁻¹] · |K ⊓ sHs⁻¹| = |sHs⁻¹| = |H|`.
    have hrel : K.relIndex (MulAut.conj s • H) * Nat.card (K ⊓ MulAut.conj s • H : Subgroup G) =
        Nat.card H := by
      rw [Subgroup.relIndex_mul_card]
      exact card_conj_smul_eq s H
    have hpos : 0 < Nat.card (K ⊓ MulAut.conj s • H : Subgroup G) :=
      Nat.pos_of_ne_zero fun h => Nat.card_pos.ne' (by rw [← hrel, h, mul_zero])
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    rw [card_doubleCoset_mul_card_inf_conj_smul, mul_assoc, hrel]
  · -- `H` is infinite: the double coset contains a translate of `H`, so both sides vanish.
    have hHinf : Infinite H := not_finite_iff_infinite.1 hH
    have hdc : Nat.card (DoubleCoset.doubleCoset s (K : Set G) (H : Set G)) = 0 := by
      have : Infinite (DoubleCoset.doubleCoset s (K : Set G) (H : Set G)) :=
        Infinite.of_injective
          (fun h : H => (⟨s * h, DoubleCoset.mem_doubleCoset.2 ⟨1, K.one_mem, h, h.property,
              by simp⟩⟩ :
            DoubleCoset.doubleCoset s (K : Set G) (H : Set G)))
          fun a b hab => Subtype.ext (mul_left_cancel (congrArg Subtype.val hab))
      exact Nat.card_eq_zero_of_infinite
    rw [hdc]
    by_cases hK : Finite K
    · -- `K ⊓ sHs⁻¹` is finite and nonempty while `|sHs⁻¹| = |H| = 0`, so the index is `0`.
      have hrel := Subgroup.relIndex_mul_card K (MulAut.conj s • H)
      have hconj : Nat.card (MulAut.conj s • H : Subgroup G) = 0 :=
        (card_conj_smul_eq s H).trans Nat.card_eq_zero_of_infinite
      have hfin : Finite (K ⊓ MulAut.conj s • H : Subgroup G) :=
        Finite.of_injective (Subgroup.inclusion (inf_le_left : K ⊓ MulAut.conj s • H ≤ K))
          (Subgroup.inclusion_injective _)
      rw [hconj] at hrel
      rw [(mul_eq_zero.1 hrel).resolve_right Nat.card_pos.ne', mul_zero]
    · have : Infinite K := not_finite_iff_infinite.1 hK
      rw [Nat.card_eq_zero_of_infinite (α := K), zero_mul]

/-- `Γ \ G / J` is finite when `J` has finite relative index in `K` and `Γ \ G / K` is finite. The
inclusion `J ≤ K` is not needed. -/
theorem _root_.Subgroup.finite_doubleCosetQuotient_of_isFiniteRelIndex (Γ J K : Subgroup G)
    [J.IsFiniteRelIndex K] [Finite (DoubleCoset.Quotient (Γ : Set G) K)] :
    Finite (DoubleCoset.Quotient (Γ : Set G) J) := by
  have : Finite (orbitRel.Quotient K (G ⧸ Γ)) :=
    .of_equiv _ (doubleCosetQuotientEquivOrbitRelQuotient Γ K)
  have := J.finite_orbitRelQuotient_of_isFiniteRelIndex (X := G ⧸ Γ) K
  exact .of_equiv _ (doubleCosetQuotientEquivOrbitRelQuotient Γ J).symm

end TauCeti

namespace Subgroup

variable {G : Type*} [Group G]

/-- If `H` is normal, for example if `G` is commutative, then the double cosets `H \ G / K` are the
cosets of `H ⊔ K`, so they are finite in number when `H ⊔ K` has finite index. -/
theorem finite_doubleCosetQuotient_of_finiteIndex_sup (H K : Subgroup G) [H.Normal]
    [(H ⊔ K).FiniteIndex] : Finite (DoubleCoset.Quotient (H : Set G) (K : Set G)) := by
  -- The projection `G → G ⧸ H` embeds `H \ G / K` into `⊥ \ (G ⧸ H) / K'`, `K'` the image of `K`.
  have : (K.map (QuotientGroup.mk' H)).FiniteIndex :=
    ⟨by rw [index_map_mk'_eq_index_sup, sup_comm]; exact FiniteIndex.index_ne_zero⟩
  exact .of_injective _ <| DoubleCoset.quotientMap_injective (φ := QuotientGroup.mk' H) (H' := ⊥)
    (by rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']) rfl

/-- Shrinking the right-hand level multiplies the double-coset count by at most `[K : J]`. -/
theorem natCard_doubleCosetQuotient_le_mul_relIndex (Γ : Subgroup G)
    {J K : Subgroup G} (hJK : J ≤ K) [J.IsFiniteRelIndex K] :
    Nat.card (DoubleCoset.Quotient (Γ : Set G) J) ≤
      Nat.card (DoubleCoset.Quotient (Γ : Set G) K) * J.relIndex K := by
  rw [Nat.card_congr (TauCeti.doubleCosetQuotientEquivOrbitRelQuotient Γ J),
    Nat.card_congr (TauCeti.doubleCosetQuotientEquivOrbitRelQuotient Γ K)]
  exact TauCeti.natCard_orbitRelQuotient_le_mul_relIndex (X := G ⧸ Γ) hJK

/-- The count of `Γ \ G / J` is at most the count of `Γ \ G / K` times the relative index of `J`
in `K`, when `J` has finite relative index in `K` and `Γ \ G / K` is finite. The inclusion `J ≤ K`
is not needed. -/
theorem natCard_doubleCosetQuotient_le_mul_relIndex_of_finite (Γ J K : Subgroup G)
    [J.IsFiniteRelIndex K] [Finite (DoubleCoset.Quotient (Γ : Set G) K)] :
    Nat.card (DoubleCoset.Quotient (Γ : Set G) J) ≤
      Nat.card (DoubleCoset.Quotient (Γ : Set G) K) * J.relIndex K := by
  have : Finite (orbitRel.Quotient K (G ⧸ Γ)) :=
    .of_equiv _ (TauCeti.doubleCosetQuotientEquivOrbitRelQuotient Γ K)
  rw [Nat.card_congr (TauCeti.doubleCosetQuotientEquivOrbitRelQuotient Γ J),
    Nat.card_congr (TauCeti.doubleCosetQuotientEquivOrbitRelQuotient Γ K)]
  exact Subgroup.natCard_orbitRelQuotient_le_mul_relIndex_of_finite (X := G ⧸ Γ) J K

/-- **The double cosets partition the group**: the sizes of the double cosets `HgK` add up to the
order of `G`. If `H` or `K` is infinite, every double coset is infinite and `G` is infinite, so
both sides are `0`; otherwise every double coset is finite. -/
theorem sum_card_quotToDoubleCoset (H K : Subgroup G)
    [Fintype (DoubleCoset.Quotient (H : Set G) (K : Set G))] :
    ∑ q, Nat.card (DoubleCoset.quotToDoubleCoset H K q) = Nat.card G := by
  -- each double coset is the image of `H × K` under `(h, k) ↦ h * q.out * k`
  have hdc (q : DoubleCoset.Quotient (H : Set G) (K : Set G)) :
      DoubleCoset.quotToDoubleCoset H K q = Set.image2 (· * q.out * ·) (H : Set G) K := by
    rw [DoubleCoset.quotToDoubleCoset, DoubleCoset.doubleCoset_eq_image2]
  by_cases hHK : Finite H ∧ Finite K
  · -- every double coset is finite, so the sizes of the fibres of `DoubleCoset.mk H K` add up
    obtain ⟨hH, hK⟩ := hHK
    have (q : DoubleCoset.Quotient (H : Set G) (K : Set G)) :
        Finite {a // DoubleCoset.mk H K a = q} := by
      have : (DoubleCoset.quotToDoubleCoset H K q).Finite := by
        rw [hdc]
        exact (Set.toFinite (H : Set G)).image2 _ (Set.toFinite (K : Set G))
      have := this.to_subtype
      exact Finite.of_equiv _
        (Equiv.subtypeEquivRight fun a => DoubleCoset.mem_quotToDoubleCoset_iff q a)
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (DoubleCoset.mk H K)), Nat.card_sigma]
    exact Fintype.sum_congr _ _ fun q =>
      Nat.card_congr (Equiv.subtypeEquivRight fun a => DoubleCoset.mem_quotToDoubleCoset_iff q a)
  · -- some factor is infinite, hence so is `G` and every double coset
    rw [not_and_or, not_finite_iff_infinite, not_finite_iff_infinite] at hHK
    have hGi : Infinite G := by
      rcases hHK with hH | hK
      · exact Infinite.of_injective ((↑) : H → G) Subtype.val_injective
      · exact Infinite.of_injective ((↑) : K → G) Subtype.val_injective
    rw [Nat.card_eq_zero_of_infinite]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have : (DoubleCoset.quotToDoubleCoset H K q).Infinite := by
      rw [hdc]
      rcases hHK with hH | hK
      · -- right multiplication by `q.out * 1` is injective on the infinite factor `H`
        exact (Set.infinite_coe_iff.1 hH).image2_left K.one_mem
          fun _ _ _ _ h ↦ mul_right_cancel (mul_right_cancel h)
      · -- left multiplication by `1 * q.out` is injective on the infinite factor `K`
        exact (Set.infinite_coe_iff.1 hK).image2_right H.one_mem
          fun _ _ _ _ h ↦ mul_left_cancel h
    have := this.to_subtype
    exact Nat.card_eq_zero_of_infinite

/-- **The double cosets count the right cosets**: each double coset `HsK` of a finite group is a
union of `|HsK| / |H|` right cosets of `H`, and these numbers add up, over `H \ G / K`, to the
index of `H`. -/
theorem sum_card_quotToDoubleCoset_div_card_eq_index [Finite G] (H K : Subgroup G)
    [Fintype (DoubleCoset.Quotient (H : Set G) (K : Set G))] :
    ∑ q, Nat.card (DoubleCoset.quotToDoubleCoset H K q) / Nat.card H = H.index := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H)) ?_
  rw [Finset.sum_mul, Subgroup.index_mul_card, ← sum_card_quotToDoubleCoset H K]
  refine Finset.sum_congr rfl fun q _ => Nat.div_mul_cancel ?_
  -- Inversion turns right cosets of `H` into left cosets, counted by Mathlib's formula.
  rw [DoubleCoset.quotToDoubleCoset, DoubleCoset.doubleCoset,
    ← Nat.card_image_of_injective inv_injective, Set.image_inv_eq_inv]
  simp only [mul_inv_rev, inv_coe_set, ← mul_assoc]
  rw [Subgroup.card_mul_eq_card_subgroup_mul_card_quotient]
  exact dvd_mul_right _ _

/-- **Double cosets with a trivial right subgroup are right cosets**: the double cosets
`H \ G / ⊥` are the right cosets of `H`, so there are as many as the index of `H`. -/
theorem natCard_doubleCosetQuotient_bot (H : Subgroup G) :
    Nat.card (DoubleCoset.Quotient (H : Set G) ((⊥ : Subgroup G) : Set G)) = H.index := by
  rw [DoubleCoset.right_bot_eq_right_quot, Subgroup.index,
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)]

/-- **Fibres of multiplication on a product of two subgroups.** The pairs `(h, k) ∈ H × K` with
`h * k = h₀ * k₀` are the `(h₀ * c, c⁻¹ * k₀)` with `c ∈ H ⊓ K`, so there are `|H ⊓ K|` of
them. -/
theorem card_filter_mul_eq_natCard_inf {H K : Subgroup G} [Fintype H] [Fintype K] [DecidableEq G]
    (h₀ : H) (k₀ : K) :
    (Finset.univ.filter fun p : H × K ↦ (p.1 : G) * p.2 = h₀ * k₀).card =
      Nat.card (H ⊓ K : Subgroup G) := by
  classical
  have := Fintype.ofInjective _ (Subgroup.inclusion_injective (inf_le_left : H ⊓ K ≤ H))
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij' (fun c _ ↦ (⟨h₀ * c, H.mul_mem h₀.property (mem_inf.mp c.property).1⟩,
      ⟨c⁻¹ * k₀, K.mul_mem (K.inv_mem (mem_inf.mp c.property).2) k₀.property⟩))
    (fun p hp ↦ ⟨(h₀ : G)⁻¹ * p.1,
      mem_inf.mpr ⟨H.mul_mem (H.inv_mem h₀.property) p.1.property, ?_⟩⟩)
    ?_ ?_ ?_ ?_
  · -- `h₀⁻¹ * h = k₀ * k⁻¹` lies in `K`
    have hp' : (h₀ : G)⁻¹ * p.1 = k₀ * (p.2 : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
      exact (Finset.mem_filter.mp hp).2
    rw [hp']
    exact K.mul_mem k₀.property (K.inv_mem p.2.property)
  · intro c _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, coe_inv, mul_assoc,
      mul_inv_cancel_left]
  · intro p _
    exact Finset.mem_univ _
  · intro c _
    ext
    simp
  · rintro ⟨h, k⟩ hp
    have hhk : (h : G) * k = h₀ * k₀ := (Finset.mem_filter.mp hp).2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp
    · simp only [coe_inv, mul_inv_rev, inv_inv]
      rw [mul_assoc, ← hhk, inv_mul_cancel_left]

/-- **Sums over a product of two subgroups.** Let `H` and `K` be subgroups of a finite group `G`
and `f` a function on `G` that vanishes off the product set `H * K`. Then summing `f (h * k)`
over the pairs `(h, k) ∈ H × K` counts every element of `G` exactly `|H ⊓ K|` times. -/
theorem sum_sum_mul_eq_natCard_inf_nsmul_sum [Fintype G] (H K : Subgroup G) [Fintype H] [Fintype K]
    {M : Type*}
    [AddCommMonoid M] (f : G → M) (hf : ∀ g, f g ≠ 0 → g ∈ (H : Set G) * K) :
    ∑ h : H, ∑ k : K, f (h * k) = Nat.card (H ⊓ K : Subgroup G) • ∑ g, f g := by
  classical
  set μ : H × K → G := fun p ↦ p.1 * p.2
  rw [← Fintype.sum_prod_type', Finset.sum_comp f μ, ← Finset.sum_nsmul]
  -- the elements of `G` off the image of `μ` do not contribute
  refine (Finset.sum_congr rfl fun g hg ↦ ?_).trans
    (Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_)
  · obtain ⟨⟨h₀, k₀⟩, -, rfl⟩ := Finset.mem_image.mp hg
    rw [card_filter_mul_eq_natCard_inf h₀ k₀]
  · by_contra hne
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp (hf g fun h0 ↦ hne (by rw [h0, smul_zero]))
    exact hg (Finset.mem_image.mpr ⟨(⟨h, hh⟩, ⟨k, hk⟩), Finset.mem_univ _, rfl⟩)

end Subgroup

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X]

/-- A subgroup `Γ` has finitely many orbits on the `G`-orbit of `x` when the stabiliser of `x`
has finite relative index in a subgroup `K` with `Γ \ G / K` finite. -/
theorem finite_orbitRelQuotient_orbit (Γ K : Subgroup G) (x : X)
    [(stabilizer G x).IsFiniteRelIndex K] [Finite (DoubleCoset.Quotient (Γ : Set G) K)] :
    Finite (orbitRel.Quotient Γ (orbit G x)) :=
  have := finite_doubleCosetQuotient_of_isFiniteRelIndex Γ (stabilizer G x) K
  .of_equiv _ (doubleCosetStabilizerEquivOrbitRelQuotient Γ x)

/-- The number of orbits of `Γ` on the `G`-orbit of `x` is at most the number of double cosets
`Γ \ G / K` times the relative index of the stabiliser of `x` in `K`, when this index is finite
and `Γ \ G / K` is finite. -/
theorem natCard_orbitRelQuotient_orbit_le_mul_relIndex (Γ K : Subgroup G) (x : X)
    [(stabilizer G x).IsFiniteRelIndex K] [Finite (DoubleCoset.Quotient (Γ : Set G) K)] :
    Nat.card (orbitRel.Quotient Γ (orbit G x)) ≤
      Nat.card (DoubleCoset.Quotient (Γ : Set G) K) * (stabilizer G x).relIndex K := by
  rw [← Nat.card_congr (doubleCosetStabilizerEquivOrbitRelQuotient Γ x)]
  exact Subgroup.natCard_doubleCosetQuotient_le_mul_relIndex_of_finite Γ (stabilizer G x) K

/-- The form of `Subgroup.finite_orbitRelQuotient_orbit` for a conjugate level: `Γ` has finitely
many orbits on the `G`-orbit of `x` when `Γ \ G / K` is finite and the stabiliser of `x` has finite
relative index in `a⁻¹Ka`. -/
theorem finite_orbitRelQuotient_orbit_of_conj (Γ K : Subgroup G) (x : X) (a : G)
    [(stabilizer G x).IsFiniteRelIndex (K.map ((MulAut.conj a).symm : G →* G))]
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)] :
    Finite (orbitRel.Quotient Γ (orbit G x)) :=
  have := Finite.of_equiv _ (DoubleCoset.quotientConjRight Γ K a)
  finite_orbitRelQuotient_orbit Γ (K.map ((MulAut.conj a).symm : G →* G)) x

/-- The form of `Subgroup.natCard_orbitRelQuotient_orbit_le_mul_relIndex` for a conjugate level: the
number of orbits of `Γ` on the `G`-orbit of `x` is at most the number of double cosets `Γ \ G / K`
times the relative index of the stabiliser of `x` in `a⁻¹Ka`, when both are finite. -/
theorem natCard_orbitRelQuotient_orbit_le_mul_relIndex_conj (Γ K : Subgroup G) (x : X) (a : G)
    [(stabilizer G x).IsFiniteRelIndex (K.map ((MulAut.conj a).symm : G →* G))]
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)] :
    Nat.card (orbitRel.Quotient Γ (orbit G x)) ≤ Nat.card (DoubleCoset.Quotient (Γ : Set G) K) *
      (stabilizer G x).relIndex (K.map ((MulAut.conj a).symm : G →* G)) := by
  have e := DoubleCoset.quotientConjRight Γ K a
  have := Finite.of_equiv _ e
  rw [Nat.card_congr e]
  exact natCard_orbitRelQuotient_orbit_le_mul_relIndex Γ (K.map ((MulAut.conj a).symm : G →* G)) x

/-- A subgroup `Γ` has finitely many orbits on `X` when `X` has finitely many `G`-orbits,
`Γ \ G / K` is finite, and each `G`-orbit has a point whose stabiliser has finite relative index
in some conjugate `a⁻¹Ka`. -/
theorem finite_orbitRelQuotient_of_forall_isFiniteRelIndex (Γ K : Subgroup G)
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)] [Finite (orbitRel.Quotient G X)]
    (h : ∀ ω : orbitRel.Quotient G X, ∃ x ∈ ω.orbit, ∃ a : G,
      (stabilizer G x).IsFiniteRelIndex (K.map ((MulAut.conj a).symm : G →* G))) :
    Finite (orbitRel.Quotient Γ X) := by
  have (ω : orbitRel.Quotient G X) : Finite (orbitRel.Quotient Γ ω.orbit) := by
    obtain ⟨x, hx, a, _⟩ := h ω
    obtain rfl := orbitRel.Quotient.mem_orbit.mp hx
    exact finite_orbitRelQuotient_orbit_of_conj Γ K x a
  exact .of_equiv _ (equivSubgroupOrbits X Γ).symm

/-- If `Γ \ G / K` is finite and each `G`-orbit of `X` has a point whose stabiliser has finite
relative index at most `C` in some conjugate `a⁻¹Ka`, then the number of `Γ`-orbits on `X` is at
most the number of `G`-orbits times `#(Γ \ G / K) * C`. When `X` has infinitely many `G`-orbits,
both sides are zero; finiteness is
`Subgroup.finite_orbitRelQuotient_of_forall_isFiniteRelIndex`. -/
theorem natCard_orbitRelQuotient_le_natCard_mul_of_forall_relIndex_le (Γ K : Subgroup G)
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)] (C : ℕ)
    (h : ∀ ω : orbitRel.Quotient G X, ∃ x ∈ ω.orbit, ∃ a : G,
      (stabilizer G x).IsFiniteRelIndex (K.map ((MulAut.conj a).symm : G →* G)) ∧
        (stabilizer G x).relIndex (K.map ((MulAut.conj a).symm : G →* G)) ≤ C) :
    Nat.card (orbitRel.Quotient Γ X) ≤
      Nat.card (orbitRel.Quotient G X) * (Nat.card (DoubleCoset.Quotient (Γ : Set G) K) * C) := by
  cases finite_or_infinite (orbitRel.Quotient G X)
  swap
  · have : Infinite (orbitRel.Quotient Γ X) :=
      .of_surjective _ (Setoid.map_of_le_surjective (orbitRel_subgroup_le Γ))
    simp
  have key (ω : orbitRel.Quotient G X) : Finite (orbitRel.Quotient Γ ω.orbit) ∧
      Nat.card (orbitRel.Quotient Γ ω.orbit) ≤
        Nat.card (DoubleCoset.Quotient (Γ : Set G) K) * C := by
    obtain ⟨x, hx, a, _, hC⟩ := h ω
    obtain rfl := orbitRel.Quotient.mem_orbit.mp hx
    exact ⟨finite_orbitRelQuotient_orbit_of_conj Γ K x a,
      (natCard_orbitRelQuotient_orbit_le_mul_relIndex_conj Γ K x a).trans
        (Nat.mul_le_mul_left _ hC)⟩
  have := fun ω ↦ (key ω).1
  have := Fintype.ofFinite (orbitRel.Quotient G X)
  rw [Nat.card_congr (equivSubgroupOrbits X Γ), Nat.card_sigma]
  exact (Finset.sum_le_card_nsmul _ _ _ fun ω _ ↦ (key ω).2).trans_eq
    (by simp [Nat.card_eq_fintype_card])

end Subgroup

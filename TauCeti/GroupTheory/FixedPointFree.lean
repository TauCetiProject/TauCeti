/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Exponent
import Mathlib.Order.Minimal
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# Involutions acting without fixed points on a normal subgroup

Let `N` be a normal subgroup of a group `G` and `z` an element of `G`. Conjugation by `z` is an
automorphism of `N`, and it is fixed-point-free exactly when `N` meets the centralizer of `z`
trivially (`Subgroup.fixedPointFree_conjNormal_iff`). This file records what that forces when `N`
is finite and `z` is an involution.

* Conjugation by `z` inverts every element of `N`
  (`Subgroup.conj_eq_inv_of_disjoint_centralizer`). By Mathlib's
  `MonoidHom.FixedPointFree.commute_all_of_involutive` and
  `MonoidHom.FixedPointFree.odd_card_of_involutive`, applied through
  `Subgroup.fixedPointFree_conjNormal_iff`, the subgroup `N` is then abelian of odd order.
* No nontrivial `N` admits a four-group of such involutions: if `x` and `y` are involutions and
  `N` meets the centralizers of `x`, of `y` and of `x * y` trivially, then `N` is trivial
  (`Subgroup.eq_bot_of_disjoint_centralizer`). Indeed `x` and `y` both invert `N`, so `x * y`
  centralizes it.
* In particular, if `z` is an involution, the product of two conjugates of `z` is again a
  conjugate of `z`, and `N` meets the centralizer of `z` trivially, then `N` is trivial
  (`Subgroup.eq_bot_of_disjoint_centralizer_of_isConj`).

* The four-group statement needs only that the two involutions normalize `N`
  (`Subgroup.eq_bot_of_disjoint_centralizer_of_mem_normalizer`).
* More generally, let `E` be a subgroup of exponent two normalizing a nontrivial finite subgroup
  `N`. Then some subgroup `F` of `E`, equal to `E` or of index two in it, centralizes a nontrivial
  element of `N` (`Subgroup.exists_le_and_not_disjoint_centralizer_and_relIndex_dvd_two`):
  otherwise some four-group in `E` would act on a nontrivial subgroup of `N` with all three
  involutions fixed-point-free.

The third statement is the step of the proof that the Monster is simple which shows that a
nontrivial normal subgroup meets the centralizer of a `2B` involution: there the three involutions
of a four-group are permuted cyclically by the triality element.

Finiteness of `N` cannot be dropped: exchanging the two generators of a free group of rank two is
an involutive automorphism without nontrivial fixed points, and it is not inversion.

## Main results

* `Subgroup.fixedPointFree_conjNormal_iff`: conjugation by `g` on a normal subgroup `N` is
  fixed-point-free if and only if `N` and the centralizer of `g` are disjoint.
* `Subgroup.conj_eq_inv_of_disjoint_centralizer`: an involution whose centralizer meets a finite
  normal subgroup trivially inverts that subgroup.
* `Subgroup.eq_bot_of_disjoint_centralizer`: a finite normal subgroup meeting trivially the
  centralizers of two involutions and of their product is trivial.
* `Subgroup.eq_bot_of_disjoint_centralizer_of_isConj`: the same for three conjugates of one
  involution.
* `Subgroup.eq_bot_of_disjoint_centralizer_of_mem_normalizer`: the four-group statement for a
  finite subgroup normalized by the two involutions.
* `Subgroup.exists_le_and_not_disjoint_centralizer_and_relIndex_dvd_two`: some subgroup of index
  at most two of a group of exponent two centralizes a nontrivial element of a nontrivial finite
  subgroup that the group normalizes.

## References

* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  Lemmas 5.3 and 5.4.
* S. Carnahan, *Why do the symmetries of the monster vertex algebra form a finite simple group?*,
  arXiv:2206.15391, Lemma 4.8.
* D. Gorenstein, *Finite Groups*, Chapter 10, §1 (involutions acting without fixed points).
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]

/-- Conjugation by `g` on a normal subgroup `N` is fixed-point-free if and only if `N` meets the
centralizer of `g` trivially. -/
theorem fixedPointFree_conjNormal_iff {g : G} :
    MonoidHom.FixedPointFree (MulAut.conjNormal g : MulAut N) ↔ Disjoint N (centralizer {g}) := by
  have key (n : N) : MulAut.conjNormal g n = n ↔ (n : G) ∈ centralizer {g} := by
    rw [Subtype.ext_iff, MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul,
      mem_centralizer_singleton_iff, commute_iff_eq, eq_comm]
  rw [disjoint_def]
  exact ⟨fun h n hn hng ↦ congrArg Subtype.val (h ⟨n, hn⟩ ((key _).mpr hng)),
    fun h n hn ↦ Subtype.ext (h n.property ((key n).mp hn))⟩

/-- If the centralizer of `z` meets a normal subgroup `N` trivially, so does the centralizer of
every conjugate of `z`. -/
theorem disjoint_centralizer_of_isConj {z w : G} (h : IsConj z w)
    (hN : Disjoint N (centralizer {z})) : Disjoint N (centralizer {w}) := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  have h := disjoint_map (f := (MulAut.conj c : G →* G)) (MulAut.conj c).injective hN
  rwa [‹N.Normal›.map_conj_eq, MulEquiv.map_centralizer, Set.image_singleton,
    MulAut.conj_apply] at h

variable [Finite N]

/-- **A fixed-point-free involution acts by inversion.** If `z` is an involution of a group whose
centralizer meets a finite normal subgroup `N` trivially, then conjugation by `z` inverts every
element of `N`. -/
theorem conj_eq_inv_of_disjoint_centralizer {z : G} (hz : z ^ 2 = 1)
    (hN : Disjoint N (centralizer {z})) {n : G} (hn : n ∈ N) : z * n * z⁻¹ = n⁻¹ := by
  have h2 : Function.Involutive (MulAut.conjNormal z : MulAut N) := fun a ↦ by
    rw [← MulAut.mul_apply, ← map_mul, ← sq, hz, map_one, MulAut.one_apply]
  have h := congrFun ((fixedPointFree_conjNormal_iff.mpr hN).coe_eq_inv_of_involutive h2) ⟨n, hn⟩
  simpa only [MulAut.conjNormal_apply, coe_inv] using congrArg Subtype.val h

/-- **No four-group of fixed-point-free involutions.** Let `x` and `y` be involutions of a group.
A finite normal subgroup that meets the centralizers of `x`, of `y` and of `x * y` trivially is
trivial: `x` and `y` both invert it, so `x * y` centralizes it. -/
theorem eq_bot_of_disjoint_centralizer {x y : G} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hNx : Disjoint N (centralizer {x})) (hNy : Disjoint N (centralizer {y}))
    (hNxy : Disjoint N (centralizer {x * y})) : N = ⊥ := by
  refine (eq_bot_iff_forall N).mpr fun n hn ↦ disjoint_def.mp hNxy hn ?_
  have h1 := conj_eq_inv_of_disjoint_centralizer hy hNy hn
  have h2 := conj_eq_inv_of_disjoint_centralizer hx hNx (N.inv_mem hn)
  rw [mem_centralizer_singleton_iff, commute_iff_eq]
  calc n * (x * y) = x * n⁻¹ * x⁻¹ * x * y := by rw [h2, inv_inv, mul_assoc]
    _ = x * (y * n * y⁻¹) * y := by rw [h1]; group
    _ = x * y * n := by group

/-- **A normal subgroup avoiding the centralizer of an involution of a four-group.** Let `z` be
an involution of a group, and let `x` and `y` be conjugates of `z` whose product `x * y` is also a
conjugate of `z`. A finite normal subgroup that meets the centralizer of `z` trivially is
trivial. -/
theorem eq_bot_of_disjoint_centralizer_of_isConj {z x y : G} (hz : z ^ 2 = 1) (hx : IsConj z x)
    (hy : IsConj z y) (hxy : IsConj z (x * y)) (hN : Disjoint N (centralizer {z})) : N = ⊥ := by
  have hsq : ∀ {w : G}, IsConj z w → w ^ 2 = 1 := fun {w} hw ↦ by
    obtain ⟨c, rfl⟩ := isConj_iff.mp hw
    rw [conj_pow, hz, mul_one, mul_inv_cancel]
  exact eq_bot_of_disjoint_centralizer (hsq hx) (hsq hy) (disjoint_centralizer_of_isConj hx hN)
    (disjoint_centralizer_of_isConj hy hN) (disjoint_centralizer_of_isConj hxy hN)

/-- **No four-group of fixed-point-free involutions on a subgroup they normalize.** Let `x` and
`y` be involutions of a group that normalize a finite subgroup `M`. If `M` meets the centralizers
of `x`, of `y` and of `x * y` trivially, then `M` is trivial. This is
`Subgroup.eq_bot_of_disjoint_centralizer` inside the normalizer of `M`. -/
theorem eq_bot_of_disjoint_centralizer_of_mem_normalizer {M : Subgroup G} [Finite M] {x y : G}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hxM : x ∈ normalizer (M : Set G))
    (hyM : y ∈ normalizer (M : Set G)) (hMx : Disjoint M (centralizer {x}))
    (hMy : Disjoint M (centralizer {y})) (hMxy : Disjoint M (centralizer {x * y})) : M = ⊥ := by
  -- Inside its normalizer `H`, the subgroup `M` is normal and `x`, `y` are elements.
  have : Finite (M.subgroupOf (normalizer (M : Set G))) :=
    .of_equiv _ (subgroupOfEquivOfLe le_normalizer).symm.toEquiv
  have key {z : G} (hz : z ∈ normalizer (M : Set G)) (hMz : Disjoint M (centralizer {z})) :
      Disjoint (M.subgroupOf (normalizer (M : Set G)))
        (centralizer {(⟨z, hz⟩ : normalizer (M : Set G))}) := by
    rw [← comap_centralizer_image_of_injective (subtype_injective _), Set.image_singleton]
    exact disjoint_def.mpr fun hn hnz ↦
      Subtype.ext (disjoint_def.mp hMz (mem_subgroupOf.mp hn) (mem_comap.mp hnz))
  have h := eq_bot_of_disjoint_centralizer (N := M.subgroupOf (normalizer (M : Set G)))
    (x := ⟨x, hxM⟩) (y := ⟨y, hyM⟩) (Subtype.ext hx) (Subtype.ext hy) (key hxM hMx)
    (key hyM hMy) (key (mul_mem hxM hyM) hMxy)
  exact (subgroupOf_eq_bot.mp h).eq_bot_of_le le_normalizer

omit [N.Normal] in
/-- Among the subsets `s` of a subgroup `E` whose centralizer `C = N ⊓ C(s)` in a nontrivial finite
subgroup `N` is nontrivial, one for which `C` has as few elements as possible: an element of `E`
that does not centralize `C` centralizes no nontrivial element of `C`. -/
private theorem exists_subset_forall_disjoint_inf_centralizer (E : Subgroup G) (hN : N ≠ ⊥) :
    ∃ s : Set G, s ⊆ E ∧ ¬Disjoint N (centralizer s) ∧ ∀ c ∈ E,
      c ∉ centralizer ((N ⊓ centralizer s : Subgroup G) : Set G) →
        Disjoint (N ⊓ centralizer s) (centralizer {c}) := by
  obtain ⟨s, hs⟩ := exists_minimalFor_of_wellFoundedLT
    (fun s : Set G ↦ s ⊆ E ∧ ¬Disjoint N (centralizer s))
    (fun s ↦ Nat.card ↥(N ⊓ centralizer s)) ⟨∅, Set.empty_subset _, by
      rwa [centralizer_eq_top_iff_subset.mpr (Set.empty_subset _), disjoint_top]⟩
  refine ⟨s, hs.prop.1, hs.prop.2, fun c hc hcC ↦ ?_⟩
  have : Finite ↥(N ⊓ centralizer s) :=
    Finite.of_injective _ (inclusion_injective (inf_le_left : N ⊓ centralizer s ≤ N))
  -- Otherwise the centralizer of `insert c s` in `N` is nontrivial, hence all of `C`.
  by_contra hdis
  have hdis' : ¬Disjoint N (centralizer (insert c s)) := fun h ↦
    hdis (disjoint_def.mpr fun hn hnc ↦ disjoint_def.mp h hn.1 (mem_centralizer_iff.mpr
      (Set.forall_mem_insert.mpr ⟨mem_centralizer_iff.mp hnc c rfl,
        mem_centralizer_iff.mp hn.2⟩)))
  have heq := eq_of_le_of_card_ge
    (inf_le_inf_left N (centralizer_le (Set.subset_insert c s)))
    (hs.le ⟨Set.insert_subset hc hs.prop.1, hdis'⟩)
  refine hcC (mem_centralizer_iff.mpr fun y hy ↦ ?_)
  have hy' : y ∈ N ⊓ centralizer (insert c s) := heq ▸ hy
  exact (mem_centralizer_iff.mp hy'.2 c (Set.mem_insert c s)).symm

omit [N.Normal] in
/-- **A group of exponent two acting on a finite subgroup.** Let `E` be a subgroup of a group
such that every element of `E` squares to `1`, and let `N` be a nontrivial finite subgroup
normalized by `E`. Then some subgroup `F` of `E`, equal to `E` or of index two in it, centralizes
a nontrivial element of `N`. -/
theorem exists_le_and_not_disjoint_centralizer_and_relIndex_dvd_two {E : Subgroup G}
    (hE : ∀ a ∈ E, a ^ 2 = 1) (hEN : E ≤ normalizer (N : Set G)) (hN : N ≠ ⊥) :
    ∃ F ≤ E, ¬Disjoint N (centralizer (F : Set G)) ∧ F.relIndex E ∣ 2 := by
  -- A group of exponent two is commutative.
  have hcomm {a b : G} (ha : a ∈ E) (hb : b ∈ E) : a * b = b * a :=
    congrArg Subtype.val (Commute.of_orderOf_dvd_two (G := E)
      (fun c ↦ orderOf_dvd_of_pow_eq_one (Subtype.ext (hE c c.property))) ⟨a, ha⟩ ⟨b, hb⟩).eq
  -- Among the nontrivial centralizers `N ⊓ C(s)` in `N` of subsets `s` of `E`, let `C` be one
  -- with as few elements as possible, and let `F` consist of the elements of `E` centralizing `C`.
  obtain ⟨s, hsE, hsN, step⟩ := exists_subset_forall_disjoint_inf_centralizer E hN
  have : Finite ↥(N ⊓ centralizer s) :=
    Finite.of_injective _ (inclusion_injective (inf_le_left : N ⊓ centralizer s ≤ N))
  -- Every element of `E` normalizes `N` and centralizes `s`, so it normalizes `C`.
  have hnorm {c : G} (hc : c ∈ E) :
      c ∈ normalizer ((N ⊓ centralizer s : Subgroup G) : Set G) :=
    inf_normalizer_le_normalizer_inf ⟨hEN hc, le_normalizer
      (mem_centralizer_iff.mpr fun h hh ↦ hcomm (hsE hh) hc)⟩
  -- The subgroup `C` is nontrivial and centralizes `F`.
  refine ⟨E ⊓ centralizer ((N ⊓ centralizer s : Subgroup G) : Set G), inf_le_left, fun hF ↦
    hsN (disjoint_iff.mpr (le_bot_iff.mp ((le_inf inf_le_left
      (le_centralizer_iff.mp inf_le_right)).trans hF.le_bot))), ?_⟩
  by_cases hEF : E ≤ E ⊓ centralizer ((N ⊓ centralizer s : Subgroup G) : Set G)
  · exact (relIndex_eq_one.mpr hEF).dvd.trans (one_dvd 2)
  -- If `a`, `b` and `b * a` lay in `E` outside `F`, they would span a four-group of involutions
  -- acting on `C` without fixed points.
  obtain ⟨a, ha, haF⟩ := not_le_iff_exists_mem_notMem.mp hEF
  refine relIndex_dvd_two_iff.mpr ⟨a, ha, fun b hb ↦ ?_⟩
  by_contra hb'
  rw [not_or] at hb'
  exact hsN (disjoint_iff.mpr (eq_bot_of_disjoint_centralizer_of_mem_normalizer (hE b hb)
    (hE a ha) (hnorm hb) (hnorm ha) (step b hb fun h ↦ hb'.2 ⟨hb, h⟩)
    (step a ha fun h ↦ haF ⟨ha, h⟩) (step _ (mul_mem hb ha) fun h ↦ hb'.1 ⟨mul_mem hb ha, h⟩)))

end Subgroup

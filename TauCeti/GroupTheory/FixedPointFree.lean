/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Exponent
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

* More generally, let `E` be a subgroup of exponent two and `N` nontrivial. Then a subgroup of
  `E` of index at most two centralizes a nontrivial element of `N`
  (`Subgroup.exists_le_not_disjoint_centralizer`): otherwise some four-group in `E` would act on
  a nontrivial subgroup of `N` with all three involutions fixed-point-free
  (`Subgroup.disjoint_centralizer_of_disjoint_centralizer_insert`).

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
* `Subgroup.disjoint_centralizer_of_disjoint_centralizer_insert`: the four-group statement inside
  the centralizer of a set.
* `Subgroup.exists_le_not_disjoint_centralizer`: a subgroup of index at most two of a group of
  exponent two centralizes a nontrivial element of a nontrivial finite normal subgroup.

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

/-- **No four-group of fixed-point-free involutions, relative to a centralizer.** Let `x` and `y`
be involutions of a group centralizing a set `s`. A finite normal subgroup `N` whose elements
centralizing `s` and one of `x`, `y` and `x * y` are all trivial has no nontrivial element
centralizing `s`. For empty `s` this is `Subgroup.eq_bot_of_disjoint_centralizer`. -/
theorem disjoint_centralizer_of_disjoint_centralizer_insert {s : Set G} {x y : G}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hxs : x ∈ centralizer s) (hys : y ∈ centralizer s)
    (hNx : Disjoint N (centralizer (insert x s))) (hNy : Disjoint N (centralizer (insert y s)))
    (hNxy : Disjoint N (centralizer (insert (x * y) s))) : Disjoint N (centralizer s) := by
  -- Inside the centralizer `C` of `s`, the subgroup `N ∩ C` is normal and `x`, `y` are elements.
  have : Finite (N.subgroupOf (centralizer s)) :=
    Finite.of_injective (fun n ↦ (⟨n.val, mem_subgroupOf.mp n.property⟩ : N)) fun m n h ↦
      Subtype.ext (Subtype.ext (congrArg (fun k : N ↦ (k : G)) h))
  have key {z : G} (hzs : z ∈ centralizer s) (hNz : Disjoint N (centralizer (insert z s))) :
      Disjoint (N.subgroupOf (centralizer s)) (centralizer {(⟨z, hzs⟩ : centralizer s)}) := by
    refine disjoint_def.mpr fun {n} hn hnz ↦ Subtype.ext (disjoint_def.mp hNz hn ?_)
    rw [mem_centralizer_singleton_iff, commute_iff_eq, Subtype.ext_iff] at hnz
    refine mem_centralizer_iff.mpr fun h hh ↦ ?_
    rcases Set.mem_insert_iff.mp hh with rfl | hh
    · exact hnz.symm
    · exact mem_centralizer_iff.mp n.property h hh
  rw [← subgroupOf_eq_bot]
  exact eq_bot_of_disjoint_centralizer (x := ⟨x, hxs⟩) (y := ⟨y, hys⟩) (Subtype.ext hx)
    (Subtype.ext hy) (key hxs hNx) (key hys hNy) (key (mul_mem hxs hys) hNxy)

/-- **A group of exponent two acting on a finite normal subgroup.** Let `E` be a subgroup of a
group all of whose elements square to `1`, and let `N` be a nontrivial finite normal subgroup.
Then some subgroup `F` of `E`, equal to `E` or of index two in it (the product of two elements of
`E` outside `F` lies in `F`), centralizes a nontrivial element of `N`.

Among the subgroups of `N` centralized by a subset of `E`, let `C` be a nontrivial one with as few
elements as possible, and let `F` consist of the elements of `E` centralizing `C`. An element of
`E` outside `F` centralizes no nontrivial element of `N` centralized by `F`, by the choice of `C`.
So if `a`, `b` and `a * b` lay in `E` outside `F`, they would contradict
`Subgroup.disjoint_centralizer_of_disjoint_centralizer_insert`. -/
theorem exists_le_not_disjoint_centralizer {E : Subgroup G} (hE : ∀ a ∈ E, a ^ 2 = 1)
    (hN : N ≠ ⊥) :
    ∃ F ≤ E, ¬Disjoint N (centralizer (F : Set G)) ∧
      ∀ a ∈ E, ∀ b ∈ E, a ∉ F → b ∉ F → a * b ∈ F := by
  -- A group of exponent two is commutative.
  have hcomm {a b : G} (ha : a ∈ E) (hb : b ∈ E) : a * b = b * a :=
    congrArg Subtype.val (Commute.of_orderOf_dvd_two (G := E)
      (fun c ↦ orderOf_dvd_of_pow_eq_one (Subtype.ext (hE c c.property))) ⟨a, ha⟩ ⟨b, hb⟩).eq
  -- Choose a subset `s` of `E` whose centralizer in `N` is nontrivial and as small as possible.
  have hex : ∃ n, ∃ s : Set G, s ⊆ E ∧ ¬Disjoint N (centralizer s) ∧
      Nat.card ↥(N ⊓ centralizer s) = n :=
    ⟨_, ∅, Set.empty_subset _, by
      rwa [centralizer_eq_top_iff_subset.mpr (Set.empty_subset _), disjoint_top], rfl⟩
  classical
  obtain ⟨s, hsE, hs, hcard⟩ := Nat.find_spec hex
  have hmin {t : Set G} (htE : t ⊆ E) (ht : ¬Disjoint N (centralizer t)) :
      Nat.card ↥(N ⊓ centralizer s) ≤ Nat.card ↥(N ⊓ centralizer t) :=
    hcard ▸ Nat.find_min' hex ⟨t, htE, ht, rfl⟩
  -- Let `F` consist of the elements of `E` centralizing that centralizer.
  let F : Subgroup G := E ⊓ centralizer ((N ⊓ centralizer s : Subgroup G) : Set G)
  have hsF : s ⊆ F := fun x hx ↦
    ⟨hsE hx, mem_centralizer_iff.mpr fun y hy ↦ (mem_centralizer_iff.mp hy.2 x hx).symm⟩
  have hCF : N ⊓ centralizer (F : Set G) = N ⊓ centralizer s :=
    le_antisymm (inf_le_inf_left _ (centralizer_le hsF))
      (le_inf inf_le_left (le_centralizer_iff.mp inf_le_right))
  have hF : ¬Disjoint N (centralizer (F : Set G)) := by rwa [disjoint_iff, hCF, ← disjoint_iff]
  -- Enlarging `F` by an element of `E` outside it loses every nontrivial element of `N`.
  have step {c : G} (hc : c ∈ E) (hcF : c ∉ F) :
      Disjoint N (centralizer (insert c (F : Set G))) := by
    by_contra hdis
    have hle : N ⊓ centralizer (insert c (F : Set G)) ≤ N ⊓ centralizer s :=
      hCF ▸ inf_le_inf_left _ (centralizer_le (Set.subset_insert c F))
    have : Finite ↥(N ⊓ centralizer s) :=
      Finite.of_injective _ (inclusion_injective (inf_le_left : N ⊓ centralizer s ≤ N))
    have heq := eq_of_le_of_card_ge hle (hmin (Set.insert_subset hc inf_le_left) hdis)
    refine hcF ⟨hc, mem_centralizer_iff.mpr fun y hy ↦ ?_⟩
    have hy' : y ∈ N ⊓ centralizer (insert c (F : Set G)) := heq ▸ hy
    exact (mem_centralizer_iff.mp hy'.2 c (Set.mem_insert c F)).symm
  have hcent {c : G} (hc : c ∈ E) : c ∈ centralizer (F : Set G) :=
    mem_centralizer_iff.mpr fun h hh ↦ hcomm hh.1 hc
  refine ⟨F, inf_le_left, hF, fun a ha b hb haF hbF ↦ ?_⟩
  by_contra habF
  exact hF (disjoint_centralizer_of_disjoint_centralizer_insert (hE a ha) (hE b hb)
    (hcent ha) (hcent hb) (step ha haF) (step hb hbF) (step (mul_mem ha hb) habF))

end Subgroup

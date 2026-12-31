/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Card
public import TauCeti.GroupTheory.DoubleCoset.Basic
public import TauCeti.GroupTheory.DoubleCoset.Identity
public import TauCeti.NumberTheory.HeckeRing.Basic

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.Group
import TauCeti.Data.List.ProdOfFn
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.DoubleCoset.Map

/-!
# Coset systems of a double coset

Let `H` and `K` be subgroups of a group `G` and `g : G`. The double coset `HgK` is a union of left
cosets `xK`, and a *coset system* for `HgK` is an indexed family `reps : ι → G` naming each of
these left cosets exactly once:

* every `reps i` lies in `HgK`;
* the cosets `reps i • K` cover `HgK`;
* the map `i ↦ reps i • K` (that is, `i ↦ (reps i : G ⧸ K)`) is injective.

Equivalently, `HgK = ⊔ᵢ reps i • K` is a disjoint union (`Subgroup.isCosetSystem_iff`), or the
classes `(reps i : G ⧸ K)` enumerate the image of `HgK` in `G ⧸ K` without repetition
(`Subgroup.isCosetSystem_iff_injective_and_range_eq`). The predicate depends only on the classes
of the representatives modulo `K` and on the double coset, not on the chosen `g`, and it is
stable under reindexing. Any two coset systems are matched by a bijection of their index types,
so their number of members is the relative index `[H : H ∩ gKg⁻¹]`
(`Subgroup.IsCosetSystem.natCard_eq_relIndex`). In particular this index depends only on the double
coset (`Subgroup.relIndex_conjAct_smul_eq_of_mem_doubleCoset`).

The decomposition `HgK = ⋃ᵢ σᵢ g K` over representatives `σᵢ` of `H ⧸ (H ∩ gKg⁻¹)`
(`DoubleCoset.doubleCoset_eq_iUnion_leftCosets`) is a coset system
(`Subgroup.isCosetSystem_out_mul`), so coset systems always exist. When `HgK` contains only finitely
many left cosets of `K` there is one indexed by a `Fin`; for a Hecke triple `(H, Δ, K)` this holds
for every double coset `D`, with exactly `D.degree` members.

Let `a : G₀ →* G` be a homomorphism of groups with a retraction `r : G →* G₀`, `r ∘ a = id`, and
let `L₀ ≤ G₀`, `L ≤ G` be subgroups with `a(L₀) ⊆ L` and `r(L) ⊆ L₀`. If conjugation by `a x` maps
the elements of `L` killed by `r` into `L`, then `a` carries a coset system of `L₀ x L₀` to a
coset system of `L a(x) L`: every `k ∈ L` is `a(r k)` times an element of `L ∩ ker r`, which moves
past `a x` at the cost of a factor in `L`, so every left coset of `L` in `L a(x) L` is the image
`a(h) L` of a left coset `h L₀` of `L₀` in `L₀ x L₀`, and `r` tells these images apart. Left
multiplication by an element `c` normalizing `H` carries a coset system of `HgK` to one of
`H(cg)K = c • HgK`. The coset function `xK ↦ #{i : reps i K = x K}` of a finite coset system of
`HgK`, the image of `∑ᵢ [reps i]` in the functions on `G ⧸ K`, is the indicator of the image of
`HgK` in `G ⧸ K`.

Coset systems index the sums `a ↦ ∑ᵢ ρ(reps i) a` defining Hecke operators on `K`-invariant
vectors of a representation `ρ`, and they compute the measure of a double coset for a
left-invariant measure (`TauCeti.NumberTheory.HeckeRing.CosetSystem.Volume`).

## Main definitions

* `Subgroup.IsCosetSystem H K g reps`: `reps` names each left coset of `K` in `HgK` exactly once.
* `Subgroup.IsCosetSystem.equivCosets`: the bijection between the index type of a coset system
  and the set of left cosets of `K` contained in `HgK`.

## Main results

* `Subgroup.isCosetSystem_iff`: the disjoint-union characterization.
* `Subgroup.IsCosetSystem.iUnion_prod_smul_eq_doubleCoset_pow`: for a coset system `b` of
  `K g K / K` and `m ≠ 0`, `⋃ c : Fin m → κ, (List.ofFn (b ∘ c)).prod • K = (K g K) ^ m`.
* `Subgroup.isCosetSystem_iff_injective_and_range_eq`: the characterization by the classes in
  `G ⧸ K`.
* `Subgroup.IsCosetSystem.finite_support_indicator`: a finite coset system bounds the support
  of a double coset indicator on the left coset quotient.
* `HeckeCosetModule.finite_support_sum_mul_indicator_doubleCoset_on_quotient`: the function
  `∑_D f(D) 1_D` on `G` of `f ∈ HeckeCosetModule Δ H K R` is supported on finitely many left cosets
  of `K` when each double coset in the support of `f` is a finite union of such cosets.
* `Subgroup.isCosetSystem_congr`, `Subgroup.IsCosetSystem.mul_right`: changing representatives
  within their cosets; `Subgroup.isCosetSystem_comp_equiv_iff`: reindexing;
  `Subgroup.isCosetSystem_congr_of_mem`: changing the representative `g` of the double coset.
* `Subgroup.isCosetSystem_out_mul`, `Subgroup.isCosetSystem_mul_of_section`: coset systems
  indexed by `H ⧸ (H ∩ gKg⁻¹)`, using the canonical or an arbitrary choice of representatives.
* `Subgroup.IsCosetSystem.natCard_eq_relIndex`: a coset system has `[H : H ∩ gKg⁻¹]` members.
* `Subgroup.IsCosetSystem.of_le`: a coset system of `HgK` is one of `PgQ` for `H ≤ P` and `K ≤ Q`
  with `PgQ = HgQ` and `H ∩ gQg⁻¹ ⊆ gKg⁻¹`.
* `Subgroup.IsCosetSystem.mul`: products of coset systems of `NgN` and `Ng'N` form one of
  `N(gg')N` when `g` and `g'` conjugate `N` into itself.
* `Subgroup.IsCosetSystem.natCard_setOf_mem`: the members of a coset system lying in a union `S`
  of left cosets of `K` are counted by the left cosets of `K` in `HgK ∩ S`.
* `Subgroup.isCosetSystem_inv_of_rightCosets`: inverting representatives of a decomposition of
  `HgK` into right cosets of `H` gives a coset system for `K g⁻¹ H`.
* `Subgroup.IsCosetSystem.doubleCoset_inv_eq_iUnion_op_inv_smul`,
  `Subgroup.IsCosetSystem.injective_op_inv_smul`: conversely, inverting a coset system of `HgK`
  decomposes `K g⁻¹ H` into the distinct right cosets `K (reps i)⁻¹`.
* `Subgroup.exists_isCosetSystem_subtype_iff`, `Subgroup.exists_isCosetSystem_fin_subtype_iff`:
  coset systems with representatives in a prescribed set and a given index type.
* `Subgroup.exists_isCosetSystem_fin_of_finite`, `HeckeCoset.exists_isCosetSystem_fin_degree`:
  existence of finite coset systems, in particular for a Hecke triple, where
  `Subgroup.IsCosetSystem.natCard_eq_degree` counts the members by the degree.
* `Subgroup.IsCosetSystem.map_of_retraction`: the image of a coset system along a group
  homomorphism with a retraction.
* `Subgroup.IsCosetSystem.mul_left_of_mem_normalizer`: left translation of a coset system by an
  element normalizing the left subgroup.
* `Subgroup.IsCosetSystem.mul_left_of_mem`, `Subgroup.IsCosetSystem.sum_mul_left`: left translation
  by an element of `H` carries a coset system of `HgK` to another one, so sums over a coset system
  are invariant under it.
* `Subgroup.IsCosetSystem.coe_mapDomain_sum_single`: the coset function of a finite coset system
  of `HgK` is the indicator of the image of `HgK` in `G ⧸ K`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.

## Attribution

The retraction argument is the coset form of the proof that the Hecke sum at a split place lies in
the Hecke algebra, `New.Variety.heckeSum_mem_heckeAlgebra` in
`src/Lib/Shimura/HeckeTower/Model.lean` of the Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

open scoped Pointwise

open DoubleCoset Function

variable {G : Type*} [Group G]

namespace Subgroup

variable {H K : Subgroup G} {g : G} {ι ι' : Type*} {reps : ι → G}

/-- A **coset system** for the double coset `HgK`: a family `reps : ι → G` naming each left coset
`xK` contained in `HgK` exactly once. Each `reps i` lies in `HgK`, the cosets `reps i • K` cover
`HgK`, and distinct indices give distinct cosets. -/
structure IsCosetSystem (H K : Subgroup G) (g : G) (reps : ι → G) : Prop where
  /-- Each representative lies in the double coset `HgK`. -/
  mem_doubleCoset (i : ι) : reps i ∈ doubleCoset g H K
  /-- The left cosets `reps i • K` cover the double coset `HgK`. -/
  doubleCoset_subset_iUnion : doubleCoset g H K ⊆ ⋃ i, reps i • (K : Set G)
  /-- Distinct indices name distinct left cosets of `K`. -/
  injective : Function.Injective fun i ↦ (reps i : G ⧸ K)

namespace IsCosetSystem

/-- The left cosets of a coset system lie in the double coset. -/
theorem smul_subset (h : IsCosetSystem H K g reps) (i : ι) :
    reps i • (K : Set G) ⊆ doubleCoset g H K := by
  rintro _ ⟨k, hk, rfl⟩
  exact mul_mem_doubleCoset_of_mem_right (h.mem_doubleCoset i) hk

/-- A coset system decomposes the double coset: `HgK = ⋃ᵢ reps i • K`. -/
theorem iUnion_smul_eq (h : IsCosetSystem H K g reps) :
    ⋃ i, reps i • (K : Set G) = doubleCoset g H K :=
  (Set.iUnion_subset h.smul_subset).antisymm h.doubleCoset_subset_iUnion

/-- For a coset system `b : κ → G` of `K g K / K` and `m ≠ 0`, the union of the left cosets
`(b (c 0) * ⋯ * b (c (m - 1))) K` is the `m`-fold pointwise product `(K g K) ^ m`.

Adapted from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic PBC), `Lib/Adelic/TraceFormula/LineStabiliser.lean` (`New.lineHecke_pow_mem_spanOn`). -/
theorem iUnion_prod_smul_eq_doubleCoset_pow {κ : Type*} {b : κ → G}
    (hb : IsCosetSystem K K g b) {m : ℕ} (hm : m ≠ 0) :
    (⋃ c : Fin m → κ, (List.ofFn (b ∘ c)).prod • (K : Set G)) =
      (doubleCoset g (K : Set G) K) ^ m := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ n =>
    clear hm
    induction n with
    | zero =>
      rw [pow_one, ← hb.iUnion_smul_eq]
      refine Set.ext fun x ↦ ?_
      simp only [Set.mem_iUnion, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, Function.comp_apply]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, hc⟩, fun ⟨i, hi⟩ ↦ ⟨fun _ ↦ i, hi⟩⟩
    | succ n ih =>
      rw [pow_succ']
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨c, hc⟩
        rw [List.prod_ofFn_succ, Function.comp_apply, mul_smul] at hc
        obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hc
        exact Set.mul_mem_mul (hb.mem_doubleCoset (c 0))
          (ih ▸ Set.mem_iUnion.mpr ⟨c ∘ Fin.succ, hy⟩)
      · intro hx
        obtain ⟨u, hu, y, hy, rfl⟩ := Set.mem_mul.mp hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hb.doubleCoset_subset_iUnion hu)
        obtain ⟨k, hk, rfl⟩ := Set.mem_smul_set.mp hi
        have hky : k * y ∈ (doubleCoset g (K : Set G) K) ^ (n + 1) := by
          rw [pow_succ'] at hy ⊢
          obtain ⟨v, hv, z, hz, rfl⟩ := Set.mem_mul.mp hy
          exact ⟨k * v, (mul_mem_doubleCoset_iff hk).mpr hv, z, hz, mul_assoc _ _ _⟩
        obtain ⟨c', hc'⟩ := Set.mem_iUnion.mp (ih.symm ▸ hky)
        refine ⟨Fin.cons i c', ?_⟩
        rw [Fin.comp_cons, List.prod_ofFn_cons, mul_smul]
        exact Set.mem_smul_set.mpr ⟨k * y, hc', (mul_assoc _ _ _).symm⟩

/-- The left cosets of a coset system are pairwise disjoint. -/
theorem pairwise_disjoint (h : IsCosetSystem H K g reps) :
    Pairwise (Disjoint on fun i ↦ reps i • (K : Set G)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ hij (h.injective ?_)
  rw [mem_leftCoset_iff] at hxi hxj
  have hK : (reps i)⁻¹ * x * ((reps j)⁻¹ * x)⁻¹ ∈ K := K.mul_mem hxi (K.inv_mem hxj)
  exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using hK)

end IsCosetSystem

/-- **The disjoint-union characterization of a coset system**: `reps` is a coset system for `HgK`
exactly when `HgK` is the disjoint union of the left cosets `reps i • K`. -/
theorem isCosetSystem_iff :
    IsCosetSystem H K g reps ↔
      ⋃ i, reps i • (K : Set G) = doubleCoset g H K ∧
        Pairwise (Disjoint on fun i ↦ reps i • (K : Set G)) := by
  refine ⟨fun h ↦ ⟨h.iUnion_smul_eq, h.pairwise_disjoint⟩, fun ⟨hU, hD⟩ ↦ ⟨fun i ↦ ?_, hU.ge, ?_⟩⟩
  · exact hU ▸ Set.mem_iUnion_of_mem i (mem_leftCoset_iff _ |>.mpr (by simp))
  · intro i j hij
    by_contra hne
    have hi : reps i ∈ reps i • (K : Set G) := (mem_leftCoset_iff _).mpr (by simp)
    exact Set.disjoint_left.mp (hD hne) hi
      ((mem_leftCoset_iff _).mpr (QuotientGroup.eq.mp hij.symm))

/-- **The quotient characterization of a coset system**: `reps` is a coset system for `HgK`
exactly when the classes `(reps i : G ⧸ K)` are pairwise distinct and are precisely the left
cosets of `K` contained in `HgK`. -/
theorem isCosetSystem_iff_injective_and_range_eq :
    IsCosetSystem H K g reps ↔
      Function.Injective (fun i ↦ (reps i : G ⧸ K)) ∧
        Set.range (fun i ↦ (reps i : G ⧸ K)) = QuotientGroup.mk '' doubleCoset g H K := by
  have hmul : ∀ x ∈ doubleCoset g H K, ∀ k ∈ K, x * k ∈ doubleCoset g H K :=
    fun _ hx _ hk ↦ mul_mem_doubleCoset_of_mem_right hx hk
  refine ⟨fun h ↦ ⟨h.injective, ?_⟩, fun ⟨hinj, hrange⟩ ↦ ⟨fun i ↦ ?_, fun x hx ↦ ?_, hinj⟩⟩
  · ext q
    induction q using QuotientGroup.induction_on with | H x => ?_
    rw [mk_mem_image_iff_of_forall_mul_mem hmul]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨i, hi⟩
      rw [← mk_mem_image_iff_of_forall_mul_mem hmul, ← hi]
      exact ⟨reps i, h.mem_doubleCoset i, rfl⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion hx)
      exact ⟨i, (QuotientGroup.eq.mpr ((mem_leftCoset_iff _).mp hi))⟩
  · exact (mk_mem_image_iff_of_forall_mul_mem hmul).mp
      (hrange ▸ Set.mem_range_self i)
  · obtain ⟨i, hi⟩ := hrange.ge ⟨x, hx, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, (mem_leftCoset_iff _).mpr (QuotientGroup.eq.mp hi)⟩

/-- **Changing representatives within their cosets.** A coset system depends only on the classes
of its members modulo `K`. -/
theorem isCosetSystem_congr {reps' : ι → G} (h : ∀ i, (reps' i : G ⧸ K) = reps i) :
    IsCosetSystem H K g reps' ↔ IsCosetSystem H K g reps := by
  have hfun : (fun i ↦ (reps' i : G ⧸ K)) = fun i ↦ (reps i : G ⧸ K) := funext h
  simp only [isCosetSystem_iff_injective_and_range_eq, hfun]

/-- Multiplying each member of a coset system on the right by an element of `K` gives another
coset system. -/
theorem IsCosetSystem.mul_right (h : IsCosetSystem H K g reps) {k : ι → G} (hk : ∀ i, k i ∈ K) :
    IsCosetSystem H K g fun i ↦ reps i * k i :=
  (isCosetSystem_congr fun i ↦ (QuotientGroup.mk_mul_of_mem _ (hk i))).mpr h

/-- **Reindexing a coset system** along an equivalence of index types. -/
theorem isCosetSystem_comp_equiv_iff (e : ι' ≃ ι) :
    IsCosetSystem H K g (reps ∘ e) ↔ IsCosetSystem H K g reps := by
  simp only [isCosetSystem_iff_injective_and_range_eq]
  exact and_congr (e.injective_comp fun i ↦ (reps i : G ⧸ K))
    (Iff.of_eq (congrArg (· = _) (e.surjective.range_comp fun i ↦ (reps i : G ⧸ K))))

/-- A coset system reindexed along an equivalence is a coset system. -/
theorem IsCosetSystem.comp_equiv (h : IsCosetSystem H K g reps) (e : ι' ≃ ι) :
    IsCosetSystem H K g (reps ∘ e) :=
  (isCosetSystem_comp_equiv_iff e).mpr h

/-- **Changing the representative of the double coset.** If `g' ∈ HgK`, then `Hg'K = HgK` has the
same coset systems. -/
theorem isCosetSystem_congr_of_mem {g' : G} (hg' : g' ∈ doubleCoset g H K) :
    IsCosetSystem H K g' reps ↔ IsCosetSystem H K g reps := by
  simp only [isCosetSystem_iff, doubleCoset_eq_of_mem hg']

/-- The identity double coset `H1H = H` has the singleton coset system `{1}`. -/
theorem isCosetSystem_one (H : Subgroup G) : IsCosetSystem H H 1 fun _ : Unit ↦ (1 : G) := by
  rw [isCosetSystem_iff, TauCeti.doubleCoset_one_self]
  exact ⟨by simp only [one_smul, Set.iUnion_const], Subsingleton.pairwise⟩

/-- **The canonical coset system.** For representatives `σᵢ` of `H ⧸ (H ∩ gKg⁻¹)`, the elements
`σᵢ g` form a coset system for `HgK`. -/
theorem isCosetSystem_out_mul (H K : Subgroup G) (g : G) :
    IsCosetSystem H K g fun i : DecompQuotient H K g ↦ (i.out : G) * g where
  mem_doubleCoset i := mem_doubleCoset.mpr ⟨i.out, i.out.property, 1, K.one_mem, by simp⟩
  doubleCoset_subset_iUnion := (doubleCoset_eq_iUnion_leftCosets H K g).le
  injective := mk_out_mul_injective H K g

/-- Any choice of representatives of `H ⧸ (H ∩ gKg⁻¹)`, multiplied on the right by `g`,
forms a coset system for `HgK`. -/
theorem isCosetSystem_mul_of_section {s : DecompQuotient H K g → H}
    (hs : ∀ q, QuotientGroup.mk (s q) = q) :
    IsCosetSystem H K g fun q ↦ (s q : G) * g := by
  refine (isCosetSystem_congr (fun q ↦ QuotientGroup.eq.mpr ?_)).mpr
    (isCosetSystem_out_mul H K g)
  -- Equal decomposition classes give equal left cosets after right multiplication by `g`.
  simpa only [_root_.mul_inv_rev, mul_assoc] using
    conj_mem_of_mk_eq g ((hs _).trans (QuotientGroup.out_eq' _).symm)

/-- **Coset systems at a larger level.** Let `H ≤ P` and `K ≤ Q` with `PgQ ⊆ HgQ`, and suppose
that every `h ∈ H` with `g⁻¹ h g ∈ Q` has `g⁻¹ h g ∈ K`. Then a coset system for `HgK` is one for
`PgQ`: the left cosets of `Q` in `PgQ` are the `x Q` for the left cosets `x K` of `K` in `HgK`, and
distinct cosets of `K` give distinct cosets of `Q`. -/
theorem IsCosetSystem.of_le {P Q : Subgroup G} (hHP : H ≤ P) (hKQ : K ≤ Q)
    (hcover : doubleCoset g P Q ⊆ doubleCoset g H Q)
    (hconj : ∀ x ∈ H, g⁻¹ * x * g ∈ Q → g⁻¹ * x * g ∈ K) (h : IsCosetSystem H K g reps) :
    IsCosetSystem P Q g reps where
  mem_doubleCoset i := by
    obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.mp (h.mem_doubleCoset i)
    exact DoubleCoset.mem_doubleCoset.mpr ⟨x, hHP hx, y, hKQ hy, hxy⟩
  doubleCoset_subset_iUnion x hx := by
    -- `x = n g q`, and `n g` lies in some `reps i • K`
    obtain ⟨n, hn, q, hq, rfl⟩ := DoubleCoset.mem_doubleCoset.mp (hcover hx)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion
      (DoubleCoset.mem_doubleCoset.mpr ⟨n, hn, 1, K.one_mem, (mul_one _).symm⟩))
    rw [mem_leftCoset_iff] at hi
    refine Set.mem_iUnion.mpr ⟨i, (mem_leftCoset_iff _).mpr ?_⟩
    simpa only [mul_assoc, SetLike.mem_coe] using Q.mul_mem (hKQ hi) hq
  injective i j hij := h.injective <| QuotientGroup.eq.mpr <| by
    -- with `reps i = x g y` and `reps j = x' g y'`, conjugating `x⁻¹ x'` by `g` lands in `Q`
    obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.mp (h.mem_doubleCoset i)
    obtain ⟨x', hx', y', hy', hxy'⟩ := DoubleCoset.mem_doubleCoset.mp (h.mem_doubleCoset j)
    have hc : g⁻¹ * (x⁻¹ * x') * g = y * ((reps i)⁻¹ * reps j) * y'⁻¹ := by
      rw [hxy, hxy']
      group
    have hK := hconj _ (H.mul_mem (H.inv_mem hx) hx') (hc ▸ Q.mul_mem
      (Q.mul_mem (hKQ hy) (QuotientGroup.eq.mp hij)) (Q.inv_mem (hKQ hy')))
    rw [hc] at hK
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
      K.mul_mem (K.mul_mem (K.inv_mem hy) hK) hy'

/-- **Products of coset systems.** If conjugation by `g` and by `g'` maps `N` into itself, then
for coset systems `reps` of `NgN` and `reps'` of `Ng'N`, the products `reps i * reps' j` form a
coset system of `N(gg')N`. The hypothesis on `g'` is needed for distinct pairs to give distinct
cosets. -/
theorem IsCosetSystem.mul {N : Subgroup G} {g' : G} {κ : Type*} {reps' : κ → G}
    (hg : ∀ n ∈ N, g * n * g⁻¹ ∈ N) (hg' : ∀ n ∈ N, g' * n * g'⁻¹ ∈ N)
    (h : IsCosetSystem N N g reps) (h' : IsCosetSystem N N g' reps') :
    IsCosetSystem N N (g * g') fun p : ι × κ ↦ reps p.1 * reps' p.2 := by
  -- every member of a coset system of `N x N`, for `x` conjugating `N` into itself, is `n x`
  have hrep {x : G} (hx : ∀ n ∈ N, x * n * x⁻¹ ∈ N) {y : G} (hy : y ∈ doubleCoset x N N) :
      ∃ n ∈ N, y = n * x := by
    obtain ⟨m, hm, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    exact ⟨m * (x * k * x⁻¹), N.mul_mem hm (hx k hk), by group⟩
  refine ⟨fun p ↦ ?_, fun x hx ↦ ?_, fun p q hpq ↦ ?_⟩
  · obtain ⟨n, hn, hn'⟩ := hrep hg (h.mem_doubleCoset p.1)
    obtain ⟨m, hm, hm'⟩ := hrep hg' (h'.mem_doubleCoset p.2)
    refine DoubleCoset.mem_doubleCoset.mpr ⟨n * (g * m * g⁻¹), N.mul_mem hn (hg m hm), 1,
      N.one_mem, ?_⟩
    simp only [hn', hm']
    group
  · -- `x = m g g' k`: first `m g ∈ reps i • N`, then the remaining factor times `g'`
    obtain ⟨m, hm, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion
      (DoubleCoset.mem_doubleCoset.mpr ⟨m, hm, 1, N.one_mem, (mul_one _).symm⟩))
    rw [mem_leftCoset_iff] at hi
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (h'.doubleCoset_subset_iUnion
      (DoubleCoset.mem_doubleCoset.mpr ⟨_, hi, 1, N.one_mem, (mul_one _).symm⟩))
    rw [mem_leftCoset_iff] at hj
    refine Set.mem_iUnion.mpr ⟨(i, j), (mem_leftCoset_iff _).mpr ?_⟩
    rw [SetLike.mem_coe]
    convert N.mul_mem hj hk using 1
    group
  · -- write `reps = n g` and `reps' = n' g'`; equal cosets force equal first factors
    obtain ⟨n₁, -, e₁⟩ := hrep hg (h.mem_doubleCoset p.1)
    obtain ⟨n₂, -, e₂⟩ := hrep hg (h.mem_doubleCoset q.1)
    obtain ⟨m₁, hm₁, f₁⟩ := hrep hg' (h'.mem_doubleCoset p.2)
    obtain ⟨m₂, hm₂, f₂⟩ := hrep hg' (h'.mem_doubleCoset q.2)
    have hpq' := QuotientGroup.eq.mp hpq
    have hN := hpq'
    simp only [e₁, e₂, f₁, f₂] at hN
    -- `c = g⁻¹ n₁⁻¹ n₂ g` satisfies `m₁⁻¹ c m₂ ∈ g' N g'⁻¹ ⊆ N`, hence `c ∈ N`
    have hc : m₁⁻¹ * (g⁻¹ * (n₁⁻¹ * n₂) * g) * m₂ ∈ N := by
      convert hg' _ hN using 1
      group
    have hc' : g⁻¹ * (n₁⁻¹ * n₂) * g ∈ N := by
      convert N.mul_mem (N.mul_mem hm₁ hc) (N.inv_mem hm₂) using 1
      group
    have h₁ : p.1 = q.1 := h.injective <| QuotientGroup.eq.mpr <| by
      rw [e₁, e₂]
      convert hc' using 1
      group
    have h₂ : p.2 = q.2 := h'.injective <| QuotientGroup.eq.mpr <| by
      rw [h₁] at hpq'
      simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hpq'
    exact Prod.ext h₁ h₂

/-- **A right-coset decomposition inverts to a coset system.** If the right cosets `H aᵢ` are
pairwise distinct and cover `HgK`, then the inverses `aᵢ⁻¹` form a coset system for
`(HgK)⁻¹ = K g⁻¹ H`: inversion carries the right coset `H aᵢ` to the left coset `aᵢ⁻¹ H`. -/
theorem isCosetSystem_inv_of_rightCosets {a : ι → G}
    (hcover : doubleCoset g H K = ⋃ i, MulOpposite.op (a i) • (H : Set G))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (H : Set G)) :
    IsCosetSystem K H g⁻¹ fun i ↦ (a i)⁻¹ where
  mem_doubleCoset i := inv_mem_doubleCoset_inv_iff.mpr
    (hcover ▸ Set.mem_iUnion_of_mem i (mem_own_rightCoset H.toSubmonoid (a i)))
  doubleCoset_subset_iUnion x hx := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
      (hcover ▸ inv_mem_doubleCoset_inv_iff.mp ((inv_inv x).symm ▸ hx))
    refine Set.mem_iUnion.mpr ⟨i, (mem_leftCoset_iff _).mpr ?_⟩
    simpa using H.inv_mem ((mem_rightCoset_iff _).mp hi)
  injective i j hij := hinj <| (rightCoset_eq_iff H).mpr <| by
    simpa using H.inv_mem (QuotientGroup.eq.mp hij)

/-- **A coset system inverts to a right-coset decomposition**, the converse of
`Subgroup.isCosetSystem_inv_of_rightCosets`: if the left cosets `reps i • K` decompose `HgK`, then
the right cosets `K (reps i)⁻¹` cover `(HgK)⁻¹ = K g⁻¹ H`. -/
theorem IsCosetSystem.doubleCoset_inv_eq_iUnion_op_inv_smul (h : IsCosetSystem H K g reps) :
    doubleCoset g⁻¹ (K : Set G) H = ⋃ i, MulOpposite.op (reps i)⁻¹ • (K : Set G) := by
  rw [← doubleCoset_inv, ← h.iUnion_smul_eq, Set.iUnion_inv]
  simp only [Set.inv_smul_set_distrib, inv_coe_set]

/-- The right cosets `K (reps i)⁻¹` of a coset system are pairwise distinct. -/
theorem IsCosetSystem.injective_op_inv_smul (h : IsCosetSystem H K g reps) :
    Injective fun i ↦ MulOpposite.op (reps i)⁻¹ • (K : Set G) := fun i j hij ↦
  h.injective <| QuotientGroup.eq.mpr <| by
    simpa using K.inv_mem ((rightCoset_eq_iff K).mp hij)

namespace IsCosetSystem

/-- The index type of a coset system is in bijection with the set of left cosets of `K` contained
in `HgK`, by `i ↦ reps i • K`. -/
noncomputable def equivCosets (h : IsCosetSystem H K g reps) :
    ι ≃ (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)) :=
  (Equiv.ofInjective _ h.injective).trans
    (Set.equivOfEq (isCosetSystem_iff_injective_and_range_eq.mp h).2)

@[simp]
theorem coe_equivCosets_apply (h : IsCosetSystem H K g reps) (i : ι) :
    (h.equivCosets i : G ⧸ K) = reps i := by
  simp [equivCosets]

/-- **Coset systems of the same double coset are matched by a bijection** `e` of their index types
with `reps' (e i) • K = reps i • K`. -/
theorem exists_equiv {reps' : ι' → G} (h : IsCosetSystem H K g reps)
    (h' : IsCosetSystem H K g reps') :
    ∃ e : ι ≃ ι', ∀ i, (reps' (e i) : G ⧸ K) = reps i :=
  ⟨h.equivCosets.trans h'.equivCosets.symm, fun i ↦ by
    rw [← h'.coe_equivCosets_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
      coe_equivCosets_apply]⟩

/-- A coset system has as many members as there are left cosets of `K` in `HgK`. -/
theorem natCard_eq (h : IsCosetSystem H K g reps) :
    Nat.card ι = Nat.card (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)) :=
  Nat.card_congr h.equivCosets

/-- **The number of members of a coset system** is the relative index `[H : H ∩ gKg⁻¹]`. Both
sides are `0` when there are infinitely many left cosets of `K` in `HgK`. -/
theorem natCard_eq_relIndex (h : IsCosetSystem H K g reps) :
    Nat.card ι = (ConjAct.toConjAct g • K).relIndex H := by
  obtain ⟨e, -⟩ := h.exists_equiv (isCosetSystem_out_mul H K g)
  rw [Nat.card_congr e, relIndex, index_eq_card]

/-- The relative index `[H : H ∩ gKg⁻¹]` depends only on the double coset `HgK`. -/
theorem _root_.Subgroup.relIndex_conjAct_smul_eq_of_mem_doubleCoset {g' : G}
    (hg' : g' ∈ doubleCoset g H K) :
    (ConjAct.toConjAct g' • K).relIndex H = (ConjAct.toConjAct g • K).relIndex H := by
  have h := isCosetSystem_out_mul H K g'
  rw [← h.natCard_eq_relIndex, ← ((isCosetSystem_congr_of_mem hg').1 h).natCard_eq_relIndex]

/-- A coset system for `HgK` is finite whenever `[H : H ∩ gKg⁻¹]` is finite. -/
theorem finite_of_isFiniteRelIndex [(ConjAct.toConjAct g • K).IsFiniteRelIndex H]
    (h : IsCosetSystem H K g reps) : Finite ι :=
  Nat.finite_of_card_ne_zero (h.natCard_eq_relIndex ▸ relIndex_ne_zero)

/-- A finite coset system in `HgK` gives finite index of `H ∩ gKg⁻¹` in `H`. -/
theorem isFiniteRelIndex [Finite ι] (h : IsCosetSystem H K g reps) :
    (ConjAct.toConjAct g • K).IsFiniteRelIndex H := by
  obtain ⟨e, _⟩ := h.exists_equiv (isCosetSystem_out_mul H K g)
  rw [isFiniteRelIndex_iff_finiteIndex, finiteIndex_iff_finite_quotient]
  exact e.finite_iff.mp inferInstance

/-- A coset system is finite exactly when `HgK` contains finitely many left cosets of `K`. -/
theorem finite_iff (h : IsCosetSystem H K g reps) :
    Finite ι ↔ (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)).Finite := by
  rw [Set.finite_coe_iff.symm]
  exact h.equivCosets.finite_iff

/-- Restricting a function `f` to a double coset with a finite coset system `reps` gives
finite support on the left coset quotient, evaluated at `Quotient.out`. -/
theorem finite_support_indicator [Finite ι] (h : IsCosetSystem H K g reps)
    {M : Type*} [Zero M] (f : G → M) :
    (Function.support fun q : G ⧸ K ↦ (doubleCoset g H K).indicator f q.out).Finite := by
  have hfinite : (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)).Finite :=
    h.finite_iff.mp inferInstance
  exact hfinite.subset fun q hq ↦
    ⟨q.out, Set.mem_of_indicator_ne_zero hq, QuotientGroup.out_eq' q⟩

/-- **Counting the members of a coset system that lie in a union of cosets.** If `S` is a union
of left cosets of `K`, the members of a coset system of `HgK` lying in `S` are as many as the left
cosets of `K` in `HgK ∩ S`. -/
theorem natCard_setOf_mem (h : IsCosetSystem H K g reps) {S : Set G}
    (hS : ∀ x ∈ S, ∀ k ∈ K, x * k ∈ S) :
    Nat.card {i | reps i ∈ S} =
      Nat.card (QuotientGroup.mk '' (doubleCoset g H K ∩ S) : Set (G ⧸ K)) := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun i ↦ ⟨(reps i : G ⧸ K), reps i, ⟨h.mem_doubleCoset i, i.property⟩, rfl⟩) ⟨?_, ?_⟩)
  · exact fun i j hij ↦ Subtype.ext (h.injective (congrArg Subtype.val hij))
  · rintro ⟨_, x, ⟨hx, hxS⟩, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion hx)
    rw [mem_leftCoset_iff] at hi
    -- `reps i = x * ((reps i)⁻¹ * x)⁻¹` is `x` moved within its left coset of `K`
    refine ⟨⟨i, by simpa using hS x hxS _ (K.inv_mem hi)⟩, Subtype.ext ?_⟩
    exact QuotientGroup.eq.mpr hi

end IsCosetSystem

/-- **Existence of finite coset systems.** If the double coset `HgK` contains only finitely many
left cosets of `K`, it has a coset system indexed by `Fin n` for `n` the number of these
cosets. -/
theorem exists_isCosetSystem_fin_of_finite
    (hfin : (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)).Finite) :
    ∃ reps : Fin (Nat.card (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K))) → G,
      IsCosetSystem H K g reps := by
  have h := isCosetSystem_out_mul H K g
  have : Finite (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)) := hfin.to_subtype
  exact ⟨_, h.comp_equiv (h.equivCosets.trans (Finite.equivFin _)).symm⟩

/-- Representatives of the left cosets of `K` in `HgK` can be chosen in `s` with index
type `ι` exactly when the index type has the right cardinality and `s` meets each coset.
For instance, an Iwasawa decomposition `G = B K` allows representatives in `B`. -/
theorem exists_isCosetSystem_subtype_iff (H K : Subgroup G) (g : G) (ι : Type*) (s : Set G) :
    (∃ b : ι → s, H.IsCosetSystem K g fun i ↦ (b i).val) ↔
      Nonempty (ι ≃ DecompQuotient H K g) ∧ doubleCoset g H K ⊆ s * (K : Set G) := by
  have h := isCosetSystem_out_mul H K g
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨e, _⟩ := hb.exists_equiv h
    exact ⟨⟨e⟩, hb.doubleCoset_subset_iUnion.trans
      (Set.iUnion_subset fun i ↦ Set.smul_set_subset_mul (b i).property)⟩
  · rintro ⟨⟨e⟩, hs⟩
    rw [← QuotientGroup.preimage_image_mk_eq_mul] at hs
    choose b hb he using fun i ↦ hs (h.mem_doubleCoset (e i))
    exact ⟨fun i ↦ ⟨b i, hb i⟩, (isCosetSystem_congr he).mpr (h.comp_equiv e)⟩

/-- In the finite case the relative index gives the size of a system with
representatives in `s`. No finiteness assumption on the ambient group is needed. -/
theorem exists_isCosetSystem_fin_subtype_iff (H K : Subgroup G) (g : G) (s : Set G) :
    (∃ b : Fin ((ConjAct.toConjAct g • K).relIndex H) → s,
      H.IsCosetSystem K g fun i ↦ (b i).val) ↔
      Finite (DecompQuotient H K g) ∧ doubleCoset g H K ⊆ s * (K : Set G) := by
  rw [exists_isCosetSystem_subtype_iff]
  refine and_congr ⟨fun ⟨e⟩ ↦ e.finite_iff.mp inferInstance, fun h ↦ ?_⟩ Iff.rfl
  rw [← (isCosetSystem_out_mul H K g).natCard_eq_relIndex]
  exact ⟨(Finite.equivFin _).symm⟩

end Subgroup

namespace HeckeCoset

open Subgroup

variable {Δ : Submonoid G} {H K : Subgroup G}

/-- **Coset systems of a Hecke double coset.** For a Hecke triple `(H, Δ, K)`, every double coset
`D = HδK` has a coset system with exactly `D.degree` members. -/
theorem exists_isCosetSystem_fin_degree [IsHeckeTriple Δ H K] (D : HeckeCoset Δ H K) :
    ∃ reps : Fin D.degree → G, IsCosetSystem H K (D.rep : G) reps := by
  have h := isCosetSystem_out_mul H K (D.rep : G)
  exact ⟨_, h.comp_equiv
    (Fintype.equivFinOfCardEq (degree_eq_card_decompQuotient D).symm).symm⟩

/-- A coset system of a Hecke double coset `D` has `D.degree` members. -/
theorem _root_.Subgroup.IsCosetSystem.natCard_eq_degree {ι : Type*} {reps : ι → G}
    {D : HeckeCoset Δ H K} (h : IsCosetSystem H K (D.rep : G) reps) : Nat.card ι = D.degree :=
  h.natCard_eq_relIndex.trans (degree_eq_relIndex D).symm

end HeckeCoset

namespace HeckeCosetModule

variable {R : Type*} [Semiring R] {Δ : Submonoid G} {H K : Subgroup G}

/-- An element `f` of the Hecke coset module, read as the function `∑_D f(D) 1_D` on `G`, is
supported on finitely many left cosets of `K` when each double coset in the support of `f` is a
finite union of such cosets. -/
theorem finite_support_sum_mul_indicator_doubleCoset_on_quotient (f : HeckeCosetModule Δ H K R)
    (hf : ∀ D ∈ f.support, Finite (DecompQuotient H K (D.rep : G))) :
    (Function.support fun q : G ⧸ K ↦
      ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H K).indicator 1 (q.out : G)).Finite := by
  refine Function.HasFiniteSupport.sum (fun D ↦ ?_) f.support
  by_cases hD : D ∈ f.support
  · have := hf D hD
    exact Function.HasFiniteSupport.mul_right (fun _ ↦ f D)
      ((Subgroup.isCosetSystem_out_mul H K (D.rep : G)).finite_support_indicator (1 : G → R))
  · simp [notMem_support_iff.mp hD, Function.HasFiniteSupport]

end HeckeCosetModule

/-! ### Coset systems along a retraction, under translation, and their coset functions -/

namespace Subgroup.IsCosetSystem

variable {G₀ : Type*} [Group G₀] {ι : Type*}

/-- **Coset systems along a retraction.** Let `r ∘ a = id` for `a : G₀ →* G` and `r : G →* G₀`, and
`L₀ ≤ G₀`, `L ≤ G` with `a(L₀) ⊆ L` and `r(L) ⊆ L₀`. If conjugation by `a x` maps `L ∩ ker r`
into `L`, then the image under `a` of a coset system of `L₀ x L₀` is a coset system of
`L a(x) L`. -/
theorem map_of_retraction {a : G₀ →* G} {r : G →* G₀} (hr : ∀ h, r (a h) = h) {L : Subgroup G}
    {L₀ : Subgroup G₀} (hL₀ : L₀ ≤ L.comap a) (hL : L ≤ L₀.comap r) {x : G₀}
    (hconj : ∀ k ∈ r.ker ⊓ L, (a x)⁻¹ * k * a x ∈ L) {reps : ι → G₀}
    (h : IsCosetSystem L₀ L₀ x reps) : IsCosetSystem L L (a x) fun i ↦ a (reps i) where
  mem_doubleCoset i :=
    map_mem_doubleCoset a (fun _ hk ↦ hL₀ hk) (fun _ hk ↦ hL₀ hk) (h.mem_doubleCoset i)
  doubleCoset_subset_iUnion y hy := by
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    -- `k₁ = a (r k₁) m` with `m ∈ L ∩ ker r`, and `(a x)⁻¹ m (a x) ∈ L`
    set m := (a (r k₁))⁻¹ * k₁ with hm_def
    have hm : m ∈ r.ker ⊓ L :=
      mem_inf.mpr ⟨by rw [MonoidHom.mem_ker, hm_def, map_mul, map_inv, hr, inv_mul_cancel],
        L.mul_mem (L.inv_mem (hL₀ (hL hk₁))) hk₁⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion
      (DoubleCoset.mem_doubleCoset.mpr ⟨r k₁, hL hk₁, 1, L₀.one_mem, (mul_one _).symm⟩))
    refine Set.mem_iUnion.mpr ⟨i, (mem_leftCoset_iff _).mpr ?_⟩
    have hi' : a ((reps i)⁻¹ * (r k₁ * x)) ∈ L := hL₀ ((mem_leftCoset_iff _).mp hi)
    have hk : (a (reps i))⁻¹ * (k₁ * a x * k₂) =
        a ((reps i)⁻¹ * (r k₁ * x)) * ((a x)⁻¹ * m * a x) * k₂ := by
      simp only [hm_def, map_mul, map_inv]
      group
    rw [hk]
    exact L.mul_mem (L.mul_mem hi' (hconj m hm)) hk₂
  injective i j hij := h.injective (QuotientGroup.eq.mpr (by
    simpa only [Subgroup.mem_comap, map_mul, map_inv, hr] using hL (QuotientGroup.eq.mp hij)))

/-- **Left translation of a coset system.** If `c` normalizes `K`, then left multiplication by `c`
carries a coset system of `KgL` to a coset system of `K(cg)L`, as `K(cg)L = c • KgL`. -/
theorem mul_left_of_mem_normalizer {K L : Subgroup G} {g c : G}
    (hc : c ∈ normalizer (K : Set G)) {reps : ι → G} (h : IsCosetSystem K L g reps) :
    IsCosetSystem K L (c * g) fun i ↦ c * reps i := by
  -- `K (c g) L = c • K g L`, as `c K = K c`
  have hD : doubleCoset (c * g) K L = c • doubleCoset g K L := by
    have hcK := set_mul_normalizer_comm {c} K (Set.singleton_subset_iff.mpr hc)
    rw [doubleCoset, doubleCoset, ← Set.singleton_mul_singleton, ← mul_assoc, ← hcK,
      mul_assoc, mul_assoc, Set.singleton_mul, ← mul_assoc]
    exact Set.image_smul (a := c)
  rw [isCosetSystem_iff, hD, ← h.iUnion_smul_eq, Set.smul_set_iUnion]
  refine ⟨by simp only [mul_smul], fun i j hij ↦ ?_⟩
  simpa only [Function.onFun, mul_smul] using
    (Set.disjoint_smul_set (a := c)).mpr (h.pairwise_disjoint hij)

/-- **Left translation of a coset system by an element of `H`.** If `κ ∈ H`, then left
multiplication by `κ` carries a coset system of `HgK` to another coset system of `HgK`. -/
theorem mul_left_of_mem {H K : Subgroup G} {g κ : G} (hκ : κ ∈ H) {reps : ι → G}
    (h : IsCosetSystem H K g reps) : IsCosetSystem H K g fun i ↦ κ * reps i :=
  (isCosetSystem_congr_of_mem (DoubleCoset.mem_doubleCoset.mpr ⟨κ, hκ, 1, K.one_mem, by simp⟩)).mp
    (h.mul_left_of_mem_normalizer (le_normalizer hκ))

/-- **Sums over a coset system are invariant under left translation by `H`.** For `κ ∈ H` and a
finite coset system `reps` of `HgK`, `∑ᵢ φ(κ reps i K) = ∑ᵢ φ(reps i K)`. -/
theorem sum_mul_left {M : Type*} [AddCommMonoid M] [Fintype ι] {H K : Subgroup G} {g κ : G}
    (hκ : κ ∈ H) {reps : ι → G} (h : IsCosetSystem H K g reps) (φ : G ⧸ K → M) :
    ∑ i, φ ((κ * reps i : G) : G ⧸ K) = ∑ i, φ (reps i : G ⧸ K) := by
  obtain ⟨e, he⟩ := (h.mul_left_of_mem hκ).exists_equiv h
  exact Fintype.sum_equiv e _ _ fun i ↦ congrArg φ (he i).symm

/-- **The coset function of a coset system.** For a finite coset system `reps` of `KgL`, the image
of `∑ᵢ [reps i]` under `G → G ⧸ L` is the indicator of the image of `KgL` in `G ⧸ L`. -/
theorem coe_mapDomain_sum_single {S : Type*} [AddCommMonoid S] [One S] {K L : Subgroup G}
    {g : G} [Fintype ι] {reps : ι → G} (h : IsCosetSystem K L g reps) :
    ⇑(Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ L) (∑ i, Finsupp.single (reps i) (1 : S))) =
      ((QuotientGroup.mk : G → G ⧸ L) '' doubleCoset g K L).indicator 1 := by
  classical
  -- the classes `reps i L` are distinct and fill the image of `KgL`
  obtain ⟨hinj, hrange⟩ := isCosetSystem_iff_injective_and_range_eq.mp h
  funext q
  simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, sum_apply,
    Finsupp.single_apply, ← hrange]
  by_cases hq : q ∈ Set.range fun i ↦ (reps i : G ⧸ L)
  · obtain ⟨i, rfl⟩ := hq
    rw [Set.indicator_of_mem (Set.mem_range_self i), Pi.one_apply,
      Finset.sum_eq_single i (fun _ _ hne ↦ ite_eq_right fun he ↦ hne (hinj he).symm) (by simp),
      ite_eq_left rfl]
  · rw [Set.indicator_of_notMem hq]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun he ↦ hq ⟨i, he.symm⟩

end Subgroup.IsCosetSystem

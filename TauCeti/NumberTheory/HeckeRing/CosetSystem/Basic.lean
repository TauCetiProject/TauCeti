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
(`Subgroup.IsCosetSystem.natCard_eq_relIndex`).

The decomposition `HgK = ⋃ᵢ σᵢ g K` over representatives `σᵢ` of `H ⧸ (H ∩ gKg⁻¹)`
(`DoubleCoset.doubleCoset_eq_iUnion_leftCosets`) is a coset system
(`Subgroup.isCosetSystem_out_mul`), so coset systems always exist. When `HgK` contains only finitely
many left cosets of `K` there is one indexed by a `Fin`; for a Hecke triple `(H, Δ, K)` this holds
for every double coset `D`, with exactly `D.degree` members.

Let `a : G₀ →* G` be a homomorphism of groups with a retraction `r : G →* G₀`, `r ∘ a = id`, and
let `L₀ ≤ G₀`, `L ≤ G` be subgroups with `a(L₀) ⊆ L` and `r(L) ⊆ L₀`. If `a x` commutes with every
element of `L` killed by `r`, then `a` carries a coset system of `L₀ x L₀` to a coset system of
`L a(x) L`: every `k ∈ L` is `a(r k)` times an element of `L ∩ ker r`, which moves past `a x`, so
the induced map on left cosets, `h L₀ ↦ a(h) L`, is a bijection from the left cosets of `L₀` in
`L₀ x L₀` onto those of `L` in `L a(x) L`, and `r` tells them apart. Left multiplication by an
element `c` commuting with a subgroup `H` carries a coset system of `HgK` to one of `H(cg)K`. The
coset function `x ↦ #{i : reps i K = x K}` of a finite coset system of `HgK`, the image of
`∑ᵢ [reps i]` in the functions on `G ⧸ K`, is the indicator of `HgK`.

Coset systems index the sums `a ↦ ∑ᵢ ρ(reps i) a` defining Hecke operators on `K`-invariant
vectors of a representation `ρ`, and they compute the measure of a double coset for a
left-invariant measure (`TauCeti.NumberTheory.HeckeRing.CosetSystem.Volume`).

## Main definitions

* `Subgroup.IsCosetSystem H K g reps`: `reps` names each left coset of `K` in `HgK` exactly once.
* `Subgroup.IsCosetSystem.equivCosets`: the bijection between the index type of a coset system
  and the set of left cosets of `K` contained in `HgK`.

## Main results

* `Subgroup.isCosetSystem_iff`: the disjoint-union characterization.
* `Subgroup.isCosetSystem_iff_injective_and_range_eq`: the characterization by the classes in
  `G ⧸ K`.
* `Subgroup.IsCosetSystem.finite_support_indicator`: a finite coset system bounds the support
  of a double coset indicator on the left coset quotient.
* `Subgroup.isCosetSystem_congr`, `Subgroup.IsCosetSystem.mul_right`: changing representatives
  within their cosets; `Subgroup.isCosetSystem_comp_equiv_iff`: reindexing;
  `Subgroup.isCosetSystem_congr_of_mem`: changing the representative `g` of the double coset.
* `Subgroup.isCosetSystem_out_mul`, `Subgroup.isCosetSystem_mul_of_section`: coset systems
  indexed by `H ⧸ (H ∩ gKg⁻¹)`, using the canonical or an arbitrary choice of representatives.
* `Subgroup.IsCosetSystem.natCard_eq_relIndex`: a coset system has `[H : H ∩ gKg⁻¹]` members.
* `Subgroup.exists_isCosetSystem_fin_of_finite`, `HeckeCoset.exists_isCosetSystem_fin_degree`:
  existence of finite coset systems, in particular for a Hecke triple, where
  `Subgroup.IsCosetSystem.natCard_eq_degree` counts the members by the degree.
* `Subgroup.IsCosetSystem.map_of_retraction`: the image of a coset system along a group
  homomorphism with a retraction.
* `Subgroup.IsCosetSystem.mul_left_of_commute`: left translation of a coset system by an element
  commuting with the left subgroup.
* `Subgroup.IsCosetSystem.mapDomain_sum_single_apply`: the coset function of a finite coset system
  of `HgK` is the indicator of `HgK`.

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

/-! ### Coset systems along a retraction, under translation, and their coset functions -/

namespace Subgroup.IsCosetSystem

variable {G₀ : Type*} [Group G₀] {ι : Type*}

/-- **Coset systems along a retraction.** Let `r ∘ a = id` for `a : G₀ →* G` and `r : G →* G₀`, and
`L₀ ≤ G₀`, `L ≤ G` with `a(L₀) ⊆ L` and `r(L) ⊆ L₀`. If `a x` commutes with `L ∩ ker r`, then the
image under `a` of a coset system of `L₀ x L₀` is a coset system of `L a(x) L`. -/
theorem map_of_retraction {a : G₀ →* G} {r : G →* G₀} (hr : ∀ h, r (a h) = h) {L : Subgroup G}
    {L₀ : Subgroup G₀} (hL₀ : L₀ ≤ L.comap a) (hL : L ≤ L₀.comap r) {x : G₀}
    (hcomm : ∀ k ∈ r.ker ⊓ L, Commute (a x) k) {reps : ι → G₀}
    (h : IsCosetSystem L₀ L₀ x reps) : IsCosetSystem L L (a x) fun i ↦ a (reps i) where
  mem_doubleCoset i := by
    obtain ⟨h₁, hh₁, h₂, hh₂, he⟩ := DoubleCoset.mem_doubleCoset.mp (h.mem_doubleCoset i)
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨a h₁, hL₀ hh₁, a h₂, hL₀ hh₂, by rw [he, map_mul, map_mul]⟩
  doubleCoset_subset_iUnion y hy := by
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    -- `k₁ = a (r k₁) m` with `m ∈ L ∩ ker r`, and `m` commutes with `a x`
    have hm : (a (r k₁))⁻¹ * k₁ ∈ r.ker ⊓ L :=
      Subgroup.mem_inf.mpr ⟨by rw [MonoidHom.mem_ker, map_mul, map_inv, hr, inv_mul_cancel],
        L.mul_mem (L.inv_mem (hL₀ (hL hk₁))) hk₁⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion
      (DoubleCoset.mem_doubleCoset.mpr ⟨r k₁, hL hk₁, 1, L₀.one_mem, (mul_one _).symm⟩))
    refine Set.mem_iUnion.mpr ⟨i, (mem_leftCoset_iff _).mpr ?_⟩
    have hi' : a ((reps i)⁻¹ * (r k₁ * x)) ∈ L := hL₀ ((mem_leftCoset_iff _).mp hi)
    have hk : k₁ * a x * k₂ = a (r k₁ * x) * ((a (r k₁))⁻¹ * k₁) * k₂ := by
      rw [map_mul, mul_assoc (a (r k₁)), (hcomm _ hm).eq, ← mul_assoc, mul_inv_cancel_left]
    rw [hk, ← mul_assoc, ← mul_assoc, ← map_inv, ← map_mul]
    exact L.mul_mem (L.mul_mem hi' hm.2) hk₂
  injective i j hij := h.injective (QuotientGroup.eq.mpr (by
    simpa only [Subgroup.mem_comap, map_mul, map_inv, hr] using hL (QuotientGroup.eq.mp hij)))

/-- **Left translation of a coset system.** If `c` commutes with every element of `K`, then left
multiplication by `c` carries a coset system of `KgL` to a coset system of `K(cg)L`. -/
theorem mul_left_of_commute {K L : Subgroup G} {g c : G} (hc : ∀ k ∈ K, Commute c k)
    {reps : ι → G} (h : IsCosetSystem K L g reps) :
    IsCosetSystem K L (c * g) fun i ↦ c * reps i where
  mem_doubleCoset i := by
    obtain ⟨k₁, hk₁, k₂, hk₂, he⟩ := DoubleCoset.mem_doubleCoset.mp (h.mem_doubleCoset i)
    refine DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, ?_⟩
    rw [he, ← mul_assoc, ← mul_assoc, ← mul_assoc, (hc k₁ hk₁).eq]
  doubleCoset_subset_iUnion y hy := by
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion
      (DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, rfl⟩))
    refine Set.mem_iUnion.mpr ⟨i, (mem_leftCoset_iff _).mpr ?_⟩
    rw [← mul_assoc k₁, ← (hc k₁ hk₁).eq]
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using (mem_leftCoset_iff _).mp hi
  injective i j hij := h.injective (QuotientGroup.eq.mpr (by
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using QuotientGroup.eq.mp hij))

/-- **The coset function of a coset system.** For a finite coset system `reps` of `KgL`, the image
of `∑ᵢ [reps i]` under `G → G ⧸ L`, evaluated at the coset of `x`, is `1` for `x ∈ KgL` and `0`
otherwise. -/
theorem mapDomain_sum_single_apply {S : Type*} [AddCommMonoid S] [One S] {K L : Subgroup G}
    {g : G} [Fintype ι] {reps : ι → G} (h : IsCosetSystem K L g reps) (x : G) :
    Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ L) (∑ i, Finsupp.single (reps i) (1 : S)) x =
      (doubleCoset g K L).indicator 1 x := by
  classical
  simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply]
  by_cases hx : x ∈ doubleCoset g K L
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion hx)
    have hi' : (reps i : G ⧸ L) = x := QuotientGroup.eq.mpr ((mem_leftCoset_iff _).mp hi)
    rw [Set.indicator_of_mem hx, Pi.one_apply, Finset.sum_eq_single i (fun i' _ hne ↦
      ite_eq_right_iff.mpr fun he ↦ absurd (h.injective (he.trans hi'.symm)) hne) (by simp),
      ite_eq_left hi']
  · rw [Set.indicator_of_notMem hx]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun he ↦ absurd (h.smul_subset i ?_) hx
    exact (mem_leftCoset_iff _).mpr (QuotientGroup.eq.mp he)

end Subgroup.IsCosetSystem

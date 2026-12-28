/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.NormalSubgroup.Lattice
public import Mathlib.GroupTheory.Nilpotent
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Normal
import TauCeti.GroupTheory.Subgroup.CyclicExtension

/-!
# Supersolvable groups

A group `G` is **supersolvable** if it has a finite chain of subgroups from `⊥` to `⊤`, each of
them normal in `G` itself, whose successive quotients are cyclic. No finiteness is assumed: the
infinite cyclic group is supersolvable. Asking for normality in `G`, and not only in the next term,
is what separates supersolvable from polycyclic groups; the alternating group on four letters is
solvable, and finite, but not supersolvable.

## Main definitions

* `TauCeti.IsSupersolvable G`: the group `G` is supersolvable.

## Main results

* `TauCeti.isSupersolvable_iff_exists_sup_zpowers`: the same chains, described by one generator at
  a time: each term is the join of the previous one with a cyclic subgroup.
* `TauCeti.IsSupersolvable.of_isCyclic_ker`: a group with a homomorphism with cyclic kernel to a
  supersolvable group is supersolvable. This contains closure under subgroups
  (`TauCeti.IsSupersolvable.of_injective`) and under extensions by a cyclic normal subgroup
  (`TauCeti.IsSupersolvable.of_isCyclic_normal`).
* `TauCeti.IsSupersolvable.of_surjective`, and instances for quotients, binary products and finite
  products.
* `TauCeti.IsSupersolvable.isSolvable`: supersolvable groups are solvable.
* `TauCeti.IsSupersolvable.of_isNilpotent`: finite nilpotent groups are supersolvable.
* `TauCeti.IsSupersolvable.prime_card_of_isMinimalNormal`,
  `TauCeti.IsSupersolvable.prime_card_quotient_of_covBy`: the minimal normal subgroups and the chief
  factors of a supersolvable group have prime order.
* `TauCeti.IsSupersolvable.isNilpotent_commutator`: the commutator subgroup of a supersolvable
  group is nilpotent.

## References

* B. Huppert, *Normalteiler und maximale Untergruppen endlicher Gruppen*, Math. Z. 60 (1954),
  409–434.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics 80,
  Springer, 1996, §5.4.
-/

public section

namespace TauCeti

open Subgroup
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

variable (G) in
/-- A group `G` is **supersolvable** if there is a chain `⊥ = N 0 ≤ N 1 ≤ ⋯ ≤ N n = ⊤` of subgroups
that are normal in `G`, all of whose successive quotients `N (i + 1) ⧸ N i` are cyclic. The chain is
indexed by `ℕ`; it is constantly `⊤` from `n` on. -/
class IsSupersolvable : Prop where
  /-- A chain of normal subgroups from `⊥` to `⊤` with cyclic successive quotients. -/
  exists_series : ∃ (n : ℕ) (N : ℕ → Subgroup G) (_ : ∀ i, (N i).Normal), Monotone N ∧
    N 0 = ⊥ ∧ N n = ⊤ ∧ ∀ i, IsCyclic (N (i + 1) ⧸ (N i).subgroupOf (N (i + 1)))

/-- A group is supersolvable exactly when it has a finite chain of normal subgroups from `⊥` to `⊤`
each of which is the join of the previous one with a cyclic subgroup. -/
theorem isSupersolvable_iff_exists_sup_zpowers :
    IsSupersolvable G ↔ ∃ (n : ℕ) (N : ℕ → Subgroup G), (∀ i, (N i).Normal) ∧
      N 0 = ⊥ ∧ N n = ⊤ ∧ ∀ i, ∃ g, N (i + 1) = N i ⊔ zpowers g := by
  refine ⟨fun ⟨n, N, hN, hmono, h0, hn, hcyc⟩ ↦ ⟨n, N, hN, h0, hn, fun i ↦
    (isCyclic_quotient_subgroupOf_iff (hmono i.le_succ)).mp (hcyc i)⟩,
    fun ⟨n, N, hN, h0, hn, hgen⟩ ↦ ?_⟩
  have hle (i : ℕ) : N i ≤ N (i + 1) := by
    obtain ⟨g, hg⟩ := hgen i
    exact hg ▸ le_sup_left
  exact ⟨n, N, hN, monotone_nat_of_le_succ hle, h0, hn, fun i ↦
    (isCyclic_quotient_subgroupOf_iff (hle i)).mpr (hgen i)⟩

namespace IsSupersolvable

/-! ### Closure properties -/

/-- The image of a supersolvable group is supersolvable. -/
theorem of_surjective [IsSupersolvable G] {f : G →* H} (hf : Function.Surjective f) :
    IsSupersolvable H := by
  obtain ⟨n, N, hN, h0, hn, hgen⟩ := isSupersolvable_iff_exists_sup_zpowers.mp ‹IsSupersolvable G›
  refine isSupersolvable_iff_exists_sup_zpowers.mpr
    ⟨n, fun i ↦ (N i).map f, fun i ↦ (hN i).map f hf, ?_, ?_, fun i ↦ ?_⟩
  · simp only [h0, Subgroup.map_bot]
  · simp only [hn, map_top_of_surjective f hf]
  · obtain ⟨g, hg⟩ := hgen i
    exact ⟨f g, by simp only [hg, Subgroup.map_sup, MonoidHom.map_zpowers]⟩

instance quotient [IsSupersolvable G] (N : Subgroup G) [N.Normal] : IsSupersolvable (G ⧸ N) :=
  of_surjective (QuotientGroup.mk'_surjective N)

/-- Pulling back a cyclic quotient `B ⧸ A` along a homomorphism gives a cyclic quotient. -/
private theorem exists_comap_eq_sup_zpowers (f : G →* H) {A B : Subgroup H} [A.Normal]
    (h : ∃ g, B = A ⊔ zpowers g) : ∃ g, B.comap f = A.comap f ⊔ zpowers g := by
  have hAB : A ≤ B := by
    obtain ⟨g, hg⟩ := h
    exact hg ▸ le_sup_left
  have := (isCyclic_quotient_subgroupOf_iff hAB).mpr h
  refine (isCyclic_quotient_subgroupOf_iff (comap_mono hAB)).mp ?_
  let φ : B.comap f →* B ⧸ A.subgroupOf B :=
    (QuotientGroup.mk' (A.subgroupOf B)).comp (f.subgroupComap B)
  have hφ : φ.ker = (A.comap f).subgroupOf (B.comap f) := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, mem_subgroupOf, mem_subgroupOf, mem_comap]
    rfl
  have := isCyclic_of_injective (QuotientGroup.kerLift φ) (QuotientGroup.kerLift_injective φ)
  exact (QuotientGroup.quotientMulEquivOfEq hφ).isCyclic.mp this

/-- A group with a homomorphism with cyclic kernel to a supersolvable group is supersolvable. -/
theorem of_isCyclic_ker [IsSupersolvable H] (f : G →* H) [IsCyclic f.ker] :
    IsSupersolvable G := by
  obtain ⟨n, N, hN, h0, hn, hgen⟩ := isSupersolvable_iff_exists_sup_zpowers.mp ‹IsSupersolvable H›
  refine isSupersolvable_iff_exists_sup_zpowers.mpr
    ⟨n + 1, fun | 0 => ⊥ | i + 1 => (N i).comap f, ?_, rfl, ?_, ?_⟩
  · rintro (_ | i)
    exacts [normal_bot, (hN i).comap f]
  · simp only [hn, comap_top]
  · rintro (_ | i)
    · obtain ⟨g, hg⟩ := f.ker.isCyclic_iff_exists_zpowers_eq.mp inferInstance
      exact ⟨g, by simp only [h0, bot_sup_eq, hg, MonoidHom.comap_bot]⟩
    · exact exists_comap_eq_sup_zpowers f (hgen i)

/-- A group that embeds in a supersolvable group is supersolvable. -/
theorem of_injective [IsSupersolvable H] {f : G →* H} (hf : Function.Injective f) :
    IsSupersolvable G := by
  have : IsCyclic f.ker := (f.ker_eq_bot hf) ▸ inferInstance
  exact of_isCyclic_ker f

instance subgroup [IsSupersolvable G] (K : Subgroup G) : IsSupersolvable K :=
  of_injective K.subtype_injective

/-- A group with a cyclic normal subgroup and supersolvable quotient is supersolvable. For a
normal subgroup that is merely supersolvable this fails, already for the alternating group on four
letters. -/
theorem of_isCyclic_normal (N : Subgroup G) [N.Normal] [IsCyclic N] [IsSupersolvable (G ⧸ N)] :
    IsSupersolvable G := by
  have : IsCyclic (QuotientGroup.mk' N).ker := (QuotientGroup.ker_mk' N).symm ▸ ‹IsCyclic N›
  exact of_isCyclic_ker (QuotientGroup.mk' N)

/-- Cyclic groups, in particular trivial groups, are supersolvable. -/
instance (priority := 100) of_isCyclic [IsCyclic G] : IsSupersolvable G := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  refine isSupersolvable_iff_exists_sup_zpowers.mpr
    ⟨1, fun | 0 => ⊥ | _ + 1 => ⊤, ?_, rfl, rfl, ?_⟩
  · rintro (_ | _)
    exacts [normal_bot, normal_top]
  · rintro (_ | _)
    · exact ⟨g, by simp only [hg, sup_top_eq]⟩
    · exact ⟨1, by simp only [top_sup_eq]⟩

private theorem zpowers_prod_bot (g : G) :
    zpowers ((g, 1) : G × H) = (zpowers g).prod ⊥ := by
  rw [← Subgroup.map_inl, MonoidHom.map_zpowers, MonoidHom.inl_apply]

private theorem bot_prod_zpowers (h : H) :
    zpowers ((1, h) : G × H) = (⊥ : Subgroup G).prod (zpowers h) := by
  rw [← Subgroup.map_inr, MonoidHom.map_zpowers, MonoidHom.inr_apply]

instance prod [IsSupersolvable G] [IsSupersolvable H] : IsSupersolvable (G × H) := by
  obtain ⟨m, M, hM, hM0, hm, hMgen⟩ :=
    isSupersolvable_iff_exists_sup_zpowers.mp ‹IsSupersolvable G›
  obtain ⟨n, N, hN, hN0, hn, hNgen⟩ :=
    isSupersolvable_iff_exists_sup_zpowers.mp ‹IsSupersolvable H›
  -- First climb up `G × 1`, then climb up the second factor.
  refine isSupersolvable_iff_exists_sup_zpowers.mpr ⟨m + n,
    fun i ↦ (M (min i m)).prod (N (i - m)), fun i ↦ inferInstance, ?_, ?_, fun i ↦ ?_⟩
  · simp [hM0, hN0]
  · simp [hm, hn]
  · obtain him | him := lt_or_ge i m
    · obtain ⟨g, hg⟩ := hMgen i
      refine ⟨(g, 1), ?_⟩
      have h₁ : min (i + 1) m = i + 1 := by lia
      have h₂ : min i m = i := by lia
      have h₃ : i + 1 - m = i - m := by lia
      simp only [h₁, h₂, h₃, hg, zpowers_prod_bot, prod_sup_prod, sup_bot_eq]
    · obtain ⟨g, hg⟩ := hNgen (i - m)
      refine ⟨(1, g), ?_⟩
      have h₁ : min (i + 1) m = min i m := by lia
      have h₃ : i + 1 - m = i - m + 1 := by lia
      simp only [h₁, h₃, hg, bot_prod_zpowers, prod_sup_prod, sup_bot_eq]

end IsSupersolvable

/-- Supersolvability is invariant under isomorphism. -/
theorem _root_.MulEquiv.isSupersolvable_iff (e : G ≃* H) :
    IsSupersolvable G ↔ IsSupersolvable H :=
  ⟨fun _ ↦ .of_surjective (f := e.toMonoidHom) e.surjective,
    fun _ ↦ .of_injective (f := e.toMonoidHom) e.injective⟩

namespace IsSupersolvable

/-- If two disjoint normal subgroups have supersolvable quotients, then the group is supersolvable:
it embeds in the product of the quotients. -/
theorem of_disjoint {M N : Subgroup G} [M.Normal] [N.Normal] [IsSupersolvable (G ⧸ M)]
    [IsSupersolvable (G ⧸ N)] (h : Disjoint M N) : IsSupersolvable G := by
  refine of_injective (f := (QuotientGroup.mk' M).prod (QuotientGroup.mk' N))
    ((MonoidHom.ker_eq_bot_iff _).mp ?_)
  rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk', h.eq_bot]

instance pi {ι : Type*} [Finite ι] {F : ι → Type*} [∀ i, Group (F i)]
    [∀ i, IsSupersolvable (F i)] : IsSupersolvable (∀ i, F i) := by
  revert F
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro F _ _
    have := ih (F := fun i ↦ F (e i))
    refine of_injective (f := MonoidHom.mk' (fun x i ↦ x (e i)) fun _ _ ↦ rfl) fun x y h ↦ ?_
    exact funext (e.surjective.forall.mpr (congrFun h))
  | h_empty => intros; infer_instance
  | h_option ih =>
    intro F _ _
    have := ih (F := fun i ↦ F (some i))
    refine of_injective
      (f := MonoidHom.mk' (fun x ↦ (x none, fun i ↦ x (some i))) fun _ _ ↦ rfl) fun x y h ↦ ?_
    exact funext (Option.forall.mpr ⟨congr(($h).1), congrFun congr(($h).2)⟩)

/-! ### Relation to solvable and nilpotent groups -/

/-- Supersolvable groups are solvable. -/
theorem isSolvable [IsSupersolvable G] : Group.IsSolvable G := by
  obtain ⟨n, N, hN, hmono, h0, hn, hcyc⟩ := ‹IsSupersolvable G›
  suffices h : ∀ i, Group.IsSolvable (N i) by
    have := h n
    rw [hn] at this
    exact topEquiv.isSolvable_congr.mp this
  intro i
  induction i with
  | zero => rw [h0]; infer_instance
  | succ i ih =>
    have : Group.IsSolvable ((N i).subgroupOf (N (i + 1))) :=
      (subgroupOfEquivOfLe (hmono i.le_succ)).isSolvable_congr.mpr ih
    have := hcyc i
    have := IsCyclic.commGroup (α := N (i + 1) ⧸ (N i).subgroupOf (N (i + 1)))
    exact Group.isSolvable_of_subgroup_quotient ((N i).subgroupOf (N (i + 1)))

/-- Finite nilpotent groups, in particular finite `p`-groups, are supersolvable. -/
theorem of_isNilpotent [Finite G] [Group.IsNilpotent G] : IsSupersolvable G := by
  induction h : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  obtain _ | _ := subsingleton_or_nontrivial G
  · infer_instance
  -- Divide by a cyclic subgroup of the centre.
  obtain ⟨z, hz, hz1⟩ :=
    (center G).bot_or_exists_ne_one.resolve_left (Group.IsNilpotent.center_ne_bot G)
  have : (zpowers z).Normal := normal_of_le_center (zpowers_le.mpr hz)
  have hlt := card_quotient_lt_card_of_ne_bot (zpowers z) (zpowers_ne_bot.mpr hz1)
  have := ih _ (h ▸ hlt) (G := G ⧸ zpowers z) rfl
  exact of_isCyclic_normal (zpowers z)

/-! ### Minimal normal subgroups and chief factors -/

/-- A nontrivial normal subgroup of a supersolvable group contains a nontrivial cyclic normal
subgroup of the whole group. -/
theorem exists_isCyclic_normal_le [IsSupersolvable G] {N : Subgroup G} [hN : N.Normal]
    (hbot : N ≠ ⊥) : ∃ C ≤ N, C.Normal ∧ IsCyclic C ∧ C ≠ ⊥ := by
  classical
  obtain ⟨n, M, hM, -, h0, hn, hcyc⟩ := ‹IsSupersolvable G›
  have hex : ∃ i, N ⊓ M i ≠ ⊥ := ⟨n, by rwa [hn, inf_top_eq]⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h ↦ Nat.find_spec hex ?_
    rw [h, h0, inf_bot_eq]
  have hlt : N ⊓ M i = ⊥ := not_not.mp (Nat.find_min hex (hi ▸ i.lt_succ_self))
  refine ⟨N ⊓ M (i + 1), inf_le_left, normal_inf_normal _ _, ?_, hi ▸ Nat.find_spec hex⟩
  -- `N ⊓ M (i + 1)` meets `M i` trivially, so it embeds in the cyclic group `M (i + 1) ⧸ M i`.
  have := hcyc i
  refine isCyclic_of_injective ((QuotientGroup.mk' ((M i).subgroupOf (M (i + 1)))).comp
    (inclusion inf_le_right)) ((injective_iff_map_eq_one _).mpr fun x hx ↦ ?_)
  have hx' : (x : G) ∈ M i := by simpa [mem_subgroupOf] using hx
  exact Subtype.ext (mem_bot.mp (hlt ▸ mem_inf.mpr ⟨(mem_inf.mp x.property).1, hx'⟩))

/-- A minimal normal subgroup of a supersolvable group has prime order. -/
theorem prime_card_of_isMinimalNormal [IsSupersolvable G] {N : Subgroup G}
    (hN : N.IsMinimalNormal) : (Nat.card N).Prime := by
  have := hN.normal
  obtain ⟨C, hCN, hC, hCcyc, hCbot⟩ := exists_isCyclic_normal_le hN.ne_bot
  obtain rfl := (hN.eq_bot_or_eq hC hCN).resolve_left hCbot
  have : Nontrivial C := (nontrivial_iff_ne_bot C).mpr hCbot
  -- Every subgroup of `C` is normal in `G`, so `C` is simple.
  have : IsSimpleGroup C := ⟨fun L _ ↦ by
    have hL : (L.map C.subtype).Normal := normal_of_le_of_isCyclic (map_subtype_le L)
    refine (hN.eq_bot_or_eq hL (map_subtype_le L)).imp (fun h ↦ ?_) fun h ↦ ?_
    · exact (map_eq_bot_iff_of_injective L C.subtype_injective).mp h
    · exact map_injective C.subtype_injective (by rw [h, ← MonoidHom.range_eq_map, range_subtype])⟩
  exact Group.is_simple_iff_prime_card.mp this

/-- The chief factors of a supersolvable group have prime order. -/
theorem prime_card_quotient_of_covBy [IsSupersolvable G] {M N : NormalSubgroup G} (h : M ⋖ N) :
    (Nat.card (N ⧸ (M : Subgroup G).subgroupOf N)).Prime := by
  have := prime_card_of_isMinimalNormal (NormalSubgroup.isMinimalNormal_map_mk'_of_covBy h)
  rwa [← relIndex_ker, QuotientGroup.ker_mk'] at this

/-! ### The commutator subgroup -/

/-- The commutator subgroup of a supersolvable group is nilpotent. -/
theorem isNilpotent_commutator [IsSupersolvable G] : Group.IsNilpotent (commutator G) := by
  obtain ⟨n, N, hN, h0, hn, hgen⟩ := isSupersolvable_iff_exists_sup_zpowers.mp ‹IsSupersolvable G›
  refine (nilpotent_iff_finite_ascending_central_series _).mpr
    ⟨n, fun i ↦ (N i).subgroupOf (commutator G), ⟨?_, fun x i hx g ↦ ?_⟩, ?_⟩
  · simp [h0]
  · -- In `G ⧸ N i` the image of `N (i + 1)` is cyclic and normal, hence centralized by commutators.
    let π := QuotientGroup.mk' (N i)
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
    obtain ⟨c, hc⟩ := hgen i
    have hmap := map_mk'_eq_zpowers_of_eq_sup_zpowers hc
    have := (hN (i + 1)).map π hπ
    have : IsCyclic ((N (i + 1)).map π) := hmap ▸ inferInstance
    have hg : π g ∈ centralizer ((N (i + 1)).map π : Set (G ⧸ N i)) := by
      refine commutator_le_centralizer_of_isCyclic _ ?_
      exact map_commutator_of_surjective hπ ▸ mem_map_of_mem π g.property
    have hcomm := mem_centralizer_iff.mp hg (π x) (mem_map_of_mem π hx)
    have h1 : π ⁅(x : G), (g : G)⁆ = 1 := by
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm
    exact mem_subgroupOf.mpr ((QuotientGroup.eq_one_iff ⁅(x : G), (g : G)⁆).mp h1)
  · simp only [hn, top_subgroupOf]

end IsSupersolvable

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Supersolvable.Basic
public import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.CoprimeAction.FixedPoints
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.NormalSubgroup.FinitePower
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import TauCeti.GroupTheory.NormalSubgroup.PrimeOrder
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Normal
import TauCeti.GroupTheory.Subgroup.CyclicExtension
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Huppert's criterion for supersolvability

A finite group is supersolvable if and only if each of its maximal subgroups has prime index.
One direction holds for every supersolvable group, finite or not. The other is a theorem of Huppert.

## Main results

* `TauCeti.IsSupersolvable.prime_index_of_isCoatom`: maximal subgroups of a supersolvable group
  have prime index. The group may be infinite.
* `TauCeti.isSupersolvable_iff_forall_isCoatom_index_prime`: **Huppert's criterion**, a finite group
  is supersolvable if and only if all of its maximal subgroups have prime index.
* `TauCeti.IsSupersolvable.normal_sylow`: the Sylow subgroup of a finite supersolvable group for the
  largest prime divisor of the order is normal.

## Proof of the criterion

Let `G` be finite with all maximal subgroups of prime index, and argue by induction on the order;
the hypothesis passes to quotients. Counting Sylow subgroups shows that the Sylow `p`-subgroup `P`
is normal for the largest prime divisor `p` of the order. If `G` has two distinct minimal normal
subgroups, then it embeds in the product of the two quotients. Otherwise the unique minimal normal
subgroup `N` is a central subgroup of `P` of exponent `p`, and `G ⧸ N` is supersolvable. If some
maximal subgroup does not contain `N`, it complements `N`, so `N` has prime order. If all of them
contain `N`, let `K` be a complement of `P`. The elements of `K` that centralize `P ⧸ N` form a
subgroup `K₀`, and coprime action gives `P = C_P(K₀) N`; this forces `C_P(K₀)` to be a nontrivial
normal subgroup of `G`, so that `K₀` centralizes `N`. As `K` acts on the chief factors of `P ⧸ N`
through groups of order dividing `p - 1`, the commutators and the `(p - 1)`-st powers of elements of
`K` lie in `K₀`. Hence `G` acts on `N` through a commutative group of exponent dividing `p - 1`, and
`N` again has prime order.

## References

* B. Huppert, *Normalteiler und maximale Untergruppen endlicher Gruppen*, Math. Z. 60 (1954),
  409–434, Satz 9.
* B. Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften 134, Springer,
  1967, Kapitel VI, Hauptsatz 9.5.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics 80,
  Springer, 1996, §5.4.
-/

public section

namespace TauCeti

open _root_.Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ### Maximal subgroups of supersolvable groups -/

/-- A maximal subgroup has the same index in a normal subgroup that it does not contain as in the
whole group. -/
private theorem relIndex_eq_index_of_isCoatom_of_not_le {M C : Subgroup G} (hM : IsCoatom M)
    [C.Normal] (hCM : ¬ C ≤ M) : M.relIndex C = M.index :=
  relIndex_eq_index_of_mul_eq_univ (by
    rw [← normal_mul, (hM.not_le_iff_codisjoint.mp hCM).symm.eq_top, coe_top])

/-- A maximal subgroup complements every nilpotent minimal normal subgroup that it does not contain,
so its index is the order of that subgroup. -/
private theorem natCard_eq_index_of_isCoatom_of_not_le {M N : Subgroup G} (hN : N.IsMinimalNormal)
    [Group.IsNilpotent N] (hM : IsCoatom M) (hNM : ¬ N ≤ M) : Nat.card N = M.index := by
  have := hN.normal
  -- `N` is commutative, so `N ⊓ M` is normalized by `N` and by `M`.
  have hbot : N ⊓ M = ⊥ := by
    refine (hN.eq_bot_or_eq ⟨fun x hx g ↦ ?_⟩ inf_le_left).resolve_right
      fun h ↦ hNM (inf_eq_left.mp h)
    obtain ⟨m, hm, y, hy, rfl⟩ := mem_sup_of_normal_right.mp
      ((hM.not_le_iff_codisjoint.mp hNM).eq_top ▸ mem_top g)
    have hcomm := mem_centralizer_iff.mp (hN.le_centralizer_of_isNilpotent hy) _ (mem_inf.mp hx).1
    rw [mul_inv_rev, show m * y * x * (y⁻¹ * m⁻¹) = m * x * m⁻¹ by
      rw [mul_assoc m y x, ← hcomm]; group]
    exact mem_inf.mpr ⟨hN.normal.conj_mem x (mem_inf.mp hx).1 m,
      mul_mem (mul_mem hm (mem_inf.mp hx).2) (inv_mem hm)⟩
  rw [← relIndex_eq_index_of_isCoatom_of_not_le hM hNM, ← inf_relIndex_right, inf_comm, hbot,
    relIndex_bot_left]

/-- A maximal subgroup that does not contain a given cyclic normal subgroup has prime index. -/
private theorem prime_index_of_isCoatom_of_not_le {M C : Subgroup G} (hM : IsCoatom M) [C.Normal]
    [IsCyclic C] (hCM : ¬ C ≤ M) : M.index.Prime := by
  have hind := relIndex_eq_index_of_isCoatom_of_not_le hM hCM
  -- A subgroup of `C` that strictly contains `C ⊓ M` is all of `C`.
  have hcoatom : IsCoatom (M.subgroupOf C) := by
    refine ⟨fun h ↦ hCM (subgroupOf_eq_top.mp h), fun L hL ↦ ?_⟩
    have hLC : L.map C.subtype ≤ C := map_subtype_le L
    have : (L.map C.subtype).Normal := normal_of_le_of_isCyclic hLC
    have hLM : ¬ L.map C.subtype ≤ M := fun h ↦ hL.not_ge fun x hx ↦
      mem_subgroupOf.mpr (h (mem_map_of_mem _ hx))
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨m, hm, l, hl, hml⟩ := mem_sup_of_normal_right.mp
      ((hM.not_le_iff_codisjoint.mp hLM).eq_top ▸ mem_top (x : G))
    obtain ⟨l', hl', rfl⟩ := mem_map.mp hl
    have hmC : m ∈ C := by
      rw [eq_mul_inv_of_mul_eq hml]
      exact mul_mem x.property (inv_mem l'.property)
    have hx : x = ⟨m, hmC⟩ * l' := Subtype.ext hml.symm
    rw [hx]
    exact mul_mem (hL.le (mem_subgroupOf.mpr hm)) hl'
  have := Group.isSimpleGroup_of_isCoatom hcoatom
  rw [← hind, relIndex, index_eq_card]
  exact Group.is_simple_iff_prime_card.mp this

/-- Maximal subgroups of a supersolvable group, finite or not, have prime index. -/
theorem IsSupersolvable.prime_index_of_isCoatom [IsSupersolvable G] {M : Subgroup G}
    (hM : IsCoatom M) : M.index.Prime := by
  classical
  obtain ⟨n, N, hN, h0, hn, hgen⟩ := isSupersolvable_iff_exists_sup_zpowers.mp ‹IsSupersolvable G›
  have hex : ∃ i, ¬ N i ≤ M := ⟨n, fun h ↦ hM.1 (top_le_iff.mp (hn ▸ h))⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h ↦ Nat.find_spec hex (by rw [h, h0]; exact bot_le)
  have hle : N i ≤ M := not_not.mp (Nat.find_min hex (hi ▸ i.lt_succ_self))
  have hnle : ¬ N (i + 1) ≤ M := hi ▸ Nat.find_spec hex
  -- Divide by `N i`: the image of `N (i + 1)` is cyclic and not contained in that of `M`.
  let π := QuotientGroup.mk' (N i)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hcomap : (M.map π).comap π = M := by
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hle]
  have hMπ : IsCoatom (M.map π) := by
    refine ⟨fun h ↦ hM.1 (by rw [← hcomap, h, comap_top]), fun L hL ↦ comap_injective hπ ?_⟩
    have hlt := (comap_lt_comap_of_surjective hπ).mpr hL
    rw [hcomap] at hlt
    rw [hM.2 _ hlt, comap_top]
  obtain ⟨c, hc⟩ := hgen i
  have hmap := map_mk'_eq_zpowers_of_eq_sup_zpowers hc
  have := (hN (i + 1)).map π hπ
  have : IsCyclic ((N (i + 1)).map π) := hmap ▸ inferInstance
  have := prime_index_of_isCoatom_of_not_le hMπ (C := (N (i + 1)).map π) fun h ↦
    hnle (hcomap ▸ map_le_iff_le_comap.mp h)
  rwa [← index_comap_of_surjective _ hπ, hcomap] at this

/-! ### The Sylow subgroup for the largest prime -/

/-- If all maximal subgroups of a finite group have prime index, then the Sylow subgroup for the
largest prime divisor of the order is normal. -/
private theorem normal_sylow_of_forall_isCoatom [Finite G]
    (h : ∀ M : Subgroup G, IsCoatom M → M.index.Prime) {p : ℕ} [Fact p.Prime]
    (hp : ∀ q, q.Prime → q ∣ Nat.card G → q ≤ p) (P : Sylow p G) : (P : Subgroup G).Normal := by
  by_contra hP
  obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom (normalizer (P : Set G))).resolve_left
    (mt normalizer_eq_top_iff.mp hP)
  have hPM : (P : Subgroup G) ≤ M := le_normalizer.trans hle
  -- The numbers of Sylow subgroups of `G` and of `M` are `1` modulo `p`, hence so is `M.index`.
  have hG : (normalizer (P : Set G)).index ≡ 1 [MOD p] :=
    P.card_eq_index_normalizer ▸ card_sylow_modEq_one p G
  have hM' : (normalizer (P : Set G)).relIndex M ≡ 1 [MOD p] := by
    have := (P.subtype hPM).card_eq_index_normalizer ▸ card_sylow_modEq_one p M
    rwa [← Sylow.coe_coe, P.coe_subtype, ← subgroupOf_normalizer_eq hPM] at this
  have hq := h M hM
  have hq1 : M.index ≡ 1 [MOD p] := by
    rw [← relIndex_mul_index hle] at hG
    simpa using (hM'.symm.mul_right M.index).trans hG
  have hqp := hp _ hq M.index_dvd_card
  obtain hlt | heq := hqp.lt_or_eq
  · exact hq.ne_one (hq1.eq_of_lt_of_lt hlt (Fact.out : p.Prime).one_lt)
  · rw [heq] at hq1
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp
      ((Nat.modEq_zero_iff_dvd.mp (hq1.symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)))))

/-- The Sylow subgroup of a finite supersolvable group for the largest prime divisor of the order
is normal. -/
theorem IsSupersolvable.normal_sylow [Finite G] [IsSupersolvable G] {p : ℕ} [Fact p.Prime]
    (hp : ∀ q, q.Prime → q ∣ Nat.card G → q ≤ p) (P : Sylow p G) : (P : Subgroup G).Normal :=
  normal_sylow_of_forall_isCoatom (fun _ hM ↦ prime_index_of_isCoatom hM) hp P

/-! ### Huppert's criterion -/

/-- In a finite supersolvable group, let `k` be a commutator or a `(p - 1)`-st power. If the order
of `k` is prime to `p`, then `k` centralizes every normal `p`-subgroup. Indeed `k` centralizes the
chief factors of order `p`. -/
private theorem commute_of_coprime_orderOf {p : ℕ} (hp : p.Prime) {H : Type*} [Group H] [Finite H]
    [IsSupersolvable H] {Q : Subgroup H} [hQn : Q.Normal] (hQ : IsPGroup p Q) {k : H}
    (hk : (orderOf k).Coprime p) (hk' : k ∈ commutator H ∨ ∃ a, k = a ^ (p - 1)) {x : H}
    (hx : x ∈ Q) : Commute k x := by
  have := Fact.mk hp
  induction h : Nat.card H using Nat.strong_induction_on generalizing H with
  | _ n ih =>
  obtain rfl | hbot := eq_or_ne Q ⊥
  · rw [mem_bot.mp hx]
    exact .one_right k
  obtain ⟨L, hL, hLQ⟩ := exists_isMinimalNormal_le hbot
  have := hL.normal
  have hLcard : Nat.card L = p := by
    have hprime := IsSupersolvable.prime_card_of_isMinimalNormal hL
    exact ((Nat.prime_dvd_prime_iff_eq hp hprime).mp
      ((hQ.to_le hLQ).card_eq_or_dvd.resolve_left hprime.ne_one)).symm
  have hLcyc : IsCyclic L := isCyclic_of_prime_card hLcard
  have hkL : k ∈ centralizer (L : Set H) := by
    obtain hk' | ⟨a, rfl⟩ := hk'
    · exact commutator_le_centralizer_of_isCyclic L hk'
    · have := L.pow_card_mulAut_mem_centralizer a
      rwa [IsCyclic.card_mulAut, hLcard, Nat.totient_prime hp] at this
  -- By induction `k` centralizes `Q ⧸ L`.
  let π := QuotientGroup.mk' L
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have := hQn.map π hπ
  have hcomm : Commute (π k) (π x) := by
    refine ih _ (h ▸ card_quotient_lt_card_of_ne_bot L hL.ne_bot) (hQ.map π)
      (hk.coprime_dvd_left (orderOf_map_dvd π k)) ?_ (mem_map_of_mem π hx) rfl
    exact hk'.imp (fun h ↦ map_commutator_of_surjective hπ ▸ mem_map_of_mem π h)
      fun ⟨a, ha⟩ ↦ ⟨π a, by rw [ha, map_pow]⟩
  have hmem : ⁅k, x⁆ ∈ L := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement] at hcomm
    exact (QuotientGroup.eq_one_iff _).mp hcomm
  refine .of_commute_commutatorElement_of_coprime (mem_centralizer_iff.mp hkL _ hmem).symm
    (hk.coprime_dvd_right (hLcard ▸ ?_))
  exact orderOf_dvd_natCard L hmem

/-- A step of Huppert's theorem. Let `P` be a normal `p`-subgroup with complement `K`, and `N ≤ P` a
normal subgroup, centralized by `P`, that lies in all maximal subgroups and in all nontrivial normal
subgroups of `G`. A normal subgroup of `K` that centralizes `P ⧸ N` also centralizes `N`. -/
private theorem le_centralizer_of_forall_commutator_mem [Finite G] {p : ℕ} [Fact p.Prime]
    {P N K K₀ : Subgroup G} [hPn : P.Normal] [hNn : N.Normal] (hP : IsPGroup p P)
    (hcop : (Nat.card K).Coprime p) (hPK : IsComplement' P K) (hNP : N ≤ P) (hN : N ≠ ⊥)
    (hPN : P ≤ centralizer (N : Set G))
    (hmax : ∀ M : Subgroup G, IsCoatom M → N ≤ M)
    (hmin : ∀ D : Subgroup G, D.Normal → D ≠ ⊥ → N ≤ D) (hK₀ : K₀ ≤ K)
    (hK₀n : ∀ k ∈ K, ∀ x ∈ K₀, k * x * k⁻¹ ∈ K₀) (hcomm : ∀ k ∈ K₀, ∀ x ∈ P, ⁅k, x⁆ ∈ N) :
    K₀ ≤ centralizer (N : Set G) := by
  have hNp : IsPGroup p N := hP.to_le hNP
  have : Group.IsNilpotent N := hNp.isNilpotent
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hNp
  have hcop₀ : (Nat.card K₀).Coprime (Nat.card N) :=
    hn ▸ (hcop.coprime_dvd_left (card_dvd_of_le hK₀)).pow_right n
  -- By coprime action the centralizer `D` of `K₀` in `P` satisfies `P = D N`.
  let D : Subgroup G := P ⊓ centralizer (K₀ : Set G)
  have hcover {x : G} (hx : x ∈ P) : ∃ c ∈ D, x⁻¹ * c ∈ N := by
    obtain ⟨c, hc, hxc⟩ := exists_mem_centralizer_inv_mul_mem_of_coprime hcop₀ (.inr inferInstance)
      (g := x) fun k hk ↦ by
        have := hNn.conj_mem _ (hcomm k hk x hx) x⁻¹
        rwa [show x⁻¹ * ⁅k, x⁆ * x⁻¹⁻¹ = x⁻¹ * (k * x * k⁻¹) by
          rw [commutatorElement_def]; group] at this
    refine ⟨c, mem_inf.mpr ⟨?_, hc⟩, hxc⟩
    rw [← mul_inv_cancel_left x c]
    exact mul_mem hx (hNP hxc)
  have hDK {k d : G} (hk : k ∈ K) (hd : d ∈ D) : k * d * k⁻¹ ∈ D := by
    refine mem_inf.mpr ⟨hPn.conj_mem d (mem_inf.mp hd).1 k, mem_centralizer_iff.mpr fun x hx ↦ ?_⟩
    have hx' : k⁻¹ * x * k ∈ K₀ := by simpa using hK₀n k⁻¹ (inv_mem hk) x hx
    have h := mem_centralizer_iff.mp (mem_inf.mp hd).2 _ hx'
    calc x * (k * d * k⁻¹) = k * (k⁻¹ * x * k * d) * k⁻¹ := by group
      _ = k * d * k⁻¹ * x := by rw [h]; group
  -- As `N` is central in `P`, the subgroup `D` is normal in `G = P K`.
  have hDn : D.Normal := by
    refine ⟨fun d hd g ↦ ?_⟩
    obtain ⟨x, hx, k, hk, rfl⟩ := mem_sup_of_normal_left.mp (hPK.sup_eq_top ▸ mem_top g)
    obtain ⟨c, hc, hxc⟩ := hcover hx
    have hd' := hDK hk hd
    have h := mem_centralizer_iff.mp (hPN (mem_inf.mp hd').1) _ hxc
    have : x * k * d * (x * k)⁻¹ = c * (k * d * k⁻¹) * c⁻¹ := by
      calc x * k * d * (x * k)⁻¹
          = x * (k * d * k⁻¹ * (x⁻¹ * c)) * c⁻¹ := by group
        _ = c * (k * d * k⁻¹) * c⁻¹ := by rw [← h]; group
    rw [this]
    exact mul_mem (mul_mem hc hd') (inv_mem hc)
  have hD : D ≠ ⊥ := by
    -- Otherwise `P = N`, and a maximal subgroup containing `K` contains `P K = G`.
    intro hD
    have hPN' : P ≤ N := fun x hx ↦ by
      obtain ⟨c, hc, hxc⟩ := hcover hx
      have hc1 : c = 1 := mem_bot.mp (hD ▸ hc)
      rw [hc1, mul_one] at hxc
      exact inv_mem_iff.mp hxc
    have hK : K ≠ ⊤ := fun hK ↦ hN (eq_bot_iff.mpr
      (hNP.trans (disjoint_top.mp (hK ▸ hPK.disjoint)).le))
    obtain ⟨M, hM, hKM⟩ := (eq_top_or_exists_le_coatom K).resolve_left hK
    exact hM.1 (top_le_iff.mp (hPK.sup_eq_top ▸ sup_le (hPN'.trans (hmax M hM)) hKM))
  exact le_centralizer_iff.mp ((hmin D hDn hD).trans inf_le_right)

/-- Let `G = P K` with `P` normal, and let `N` be a finite minimal normal `p`-subgroup centralized
by `P`. If the commutators and the `(p - 1)`-st powers of elements of `K` centralize `N`, then `N`
has order `p`. -/
private theorem natCard_eq_of_sup_eq_top {p : ℕ} [Fact p.Prime] {P K N : Subgroup G} [P.Normal]
    [Finite N] (hN : N.IsMinimalNormal) (hNp : IsPGroup p N) (hPK : P ⊔ K = ⊤)
    (hPN : P ≤ centralizer (N : Set G))
    (hcomm : ∀ a ∈ K, ∀ b ∈ K, ⁅a, b⁆ ∈ centralizer (N : Set G))
    (hpow : ∀ a ∈ K, a ^ (p - 1) ∈ centralizer (N : Set G)) : Nat.card N = p := by
  have := hN.normal
  -- Modulo the centralizer of `N`, every element of `G` is represented by one of `K`.
  let q := QuotientGroup.mk' (centralizer (N : Set G))
  have hq {x : G} : q x = 1 ↔ x ∈ centralizer (N : Set G) := QuotientGroup.eq_one_iff x
  have hrep (g : G) : ∃ k ∈ K, q g = q k := by
    obtain ⟨x, hx, k, hk, rfl⟩ := mem_sup_of_normal_left.mp (hPK ▸ mem_top g)
    exact ⟨k, hk, by rw [map_mul, hq.mpr (hPN hx), one_mul]⟩
  refine hN.natCard_eq_prime_of_le_centralizer hNp ?_ fun g ↦ ?_
  · rw [_root_.commutator_def, commutator_le]
    intro g _ h _
    obtain ⟨a, ha, hga⟩ := hrep g
    obtain ⟨b, hb, hhb⟩ := hrep h
    rw [← hq, map_commutatorElement, hga, hhb, ← map_commutatorElement, hq]
    exact hcomm a ha b hb
  · obtain ⟨a, ha, hga⟩ := hrep g
    rw [← hq, map_pow, hga, ← map_pow, hq]
    exact hpow a ha

/-- A step of Huppert's theorem. If the finite group `G` has a normal Sylow `p`-subgroup `P`, and a
minimal normal subgroup `N ≤ P` that lies in all maximal subgroups and in all nontrivial normal
subgroups of `G`, and for which `G ⧸ N` is supersolvable, then `N` has order `p`. -/
private theorem natCard_eq_of_forall_isCoatom_le [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) [hPn : (P : Subgroup G).Normal] {N : Subgroup G} [N.Normal]
    [IsSupersolvable (G ⧸ N)] (hN : N.IsMinimalNormal) (hNP : N ≤ P)
    (hmax : ∀ M : Subgroup G, IsCoatom M → N ≤ M)
    (hmin : ∀ D : Subgroup G, D.Normal → D ≠ ⊥ → N ≤ D) : Nat.card N = p := by
  have : Group.IsNilpotent P := P.isPGroup.isNilpotent
  have hPN : (P : Subgroup G) ≤ centralizer (N : Set G) := hN.le_centralizer_of_isNilpotent
  obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime P.card_coprime_index
  have hcop : (Nat.card K).Coprime p := by
    rw [← hK.symm.index_eq_card]
    exact ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr P.not_dvd_index).symm
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have := hPn.map π hπ
  -- `K₀` consists of the elements of `K` that centralize `P ⧸ N`.
  let K₀ : Subgroup G := K ⊓ (centralizer ((P : Subgroup G).map π : Set (G ⧸ N))).comap π
  have hK₀ : K₀ ≤ centralizer (N : Set G) := by
    refine le_centralizer_of_forall_commutator_mem P.isPGroup hcop hK hNP hN.ne_bot hPN hmax hmin
      inf_le_left (fun k hk x hx ↦ ?_) fun k hk x hx ↦ ?_
    · exact mem_inf.mpr ⟨mul_mem (mul_mem hk (mem_inf.mp hx).1) (inv_mem hk),
        (inferInstance : (comap π (centralizer _)).Normal).conj_mem x (mem_inf.mp hx).2 k⟩
    · have h := mem_centralizer_iff.mp (mem_comap.mp (mem_inf.mp hk).2) (π x)
        (mem_map_of_mem π hx)
      refine (QuotientGroup.eq_one_iff _).mp ((map_commutatorElement π k x).trans ?_)
      exact commutatorElement_eq_one_iff_mul_comm.mpr h.symm
  have hmem {k : G} (hk : k ∈ K) (hk' : π k ∈ commutator (G ⧸ N) ∨ ∃ a, π k = a ^ (p - 1)) :
      k ∈ centralizer (N : Set G) := by
    refine hK₀ (mem_inf.mpr ⟨hk, mem_comap.mpr (mem_centralizer_iff.mpr fun y hy ↦ ?_)⟩)
    refine (commute_of_coprime_orderOf hp.out (P.isPGroup.map π) ?_ hk' hy).symm
    exact hcop.coprime_dvd_left ((orderOf_map_dvd π k).trans (orderOf_dvd_natCard K hk))
  refine natCard_eq_of_sup_eq_top hN (P.isPGroup.to_le hNP) hK.sup_eq_top hPN
    (fun a ha b hb ↦ ?_) fun a ha ↦ hmem (pow_mem ha _) (.inr ⟨π a, map_pow π a _⟩)
  refine hmem (commutator_le_self K (commutator_mem_commutator ha hb)) (.inl ?_)
  rw [map_commutatorElement]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

/-- The prime index condition on maximal subgroups passes to quotients. -/
private theorem prime_index_quotient (h : ∀ M : Subgroup G, IsCoatom M → M.index.Prime)
    (N : Subgroup G) [N.Normal] (M : Subgroup (G ⧸ N)) (hM : IsCoatom M) : M.index.Prime := by
  have hπ := QuotientGroup.mk'_surjective N
  exact index_comap_of_surjective M hπ ▸ h _ (isCoatom_comap_of_surjective hπ hM)

/-- **Huppert's theorem**: a finite group whose maximal subgroups all have prime index is
supersolvable. -/
private theorem isSupersolvable_of_forall_isCoatom [Finite G]
    (h : ∀ M : Subgroup G, IsCoatom M → M.index.Prime) : IsSupersolvable G := by
  induction hcard : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  obtain _ | _ := subsingleton_or_nontrivial G
  · infer_instance
  have hquot (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) : IsSupersolvable (G ⧸ N) :=
    ih _ (hcard ▸ card_quotient_lt_card_of_ne_bot N hN) (prime_index_quotient h N) rfl
  -- The Sylow subgroup `P` for the largest prime divisor `p` is normal.
  obtain ⟨p, hp, hpmax⟩ := (Nat.card G).primeFactors.exists_max_image id
    (Nat.nonempty_primeFactors.mpr Finite.one_lt_card)
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hPn : (P : Subgroup G).Normal := normal_sylow_of_forall_isCoatom (p := p) h (fun q hq hqd ↦
    hpmax q (Nat.mem_primeFactors.mpr ⟨hq, hqd, Nat.card_pos.ne'⟩)) P
  have hP : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨N, hN, hNP⟩ := exists_isMinimalNormal_le hP
  have := hN.normal
  have := hquot N hN.ne_bot
  by_cases huniq : ∃ L : Subgroup G, L.IsMinimalNormal ∧ L ≠ N
  · obtain ⟨L, hL, hLN⟩ := huniq
    have := hL.normal
    have := hquot L hL.ne_bot
    exact .of_disjoint (hL.disjoint_of_ne hN hLN)
  push Not at huniq
  have hmin (D : Subgroup G) (hD : D.Normal) (hDbot : D ≠ ⊥) : N ≤ D := by
    obtain ⟨L, hL, hLD⟩ := exists_isMinimalNormal_le hDbot
    exact huniq L hL ▸ hLD
  have hprime : (Nat.card N).Prime := by
    by_cases hmax : ∀ M : Subgroup G, IsCoatom M → N ≤ M
    · exact natCard_eq_of_forall_isCoatom_le P hN hNP hmax hmin ▸ Fact.out
    push Not at hmax
    obtain ⟨M, hM, hNM⟩ := hmax
    have : Group.IsNilpotent N := (P.isPGroup.to_le hNP).isNilpotent
    exact natCard_eq_index_of_isCoatom_of_not_le hN hM hNM ▸ h M hM
  have : IsCyclic N := isCyclic_of_prime_card (hp := ⟨hprime⟩) rfl
  exact .of_isCyclic_normal N

/-- **Huppert's criterion**: a finite group is supersolvable if and only if each of its maximal
subgroups has prime index. -/
theorem isSupersolvable_iff_forall_isCoatom_index_prime [Finite G] :
    IsSupersolvable G ↔ ∀ M : Subgroup G, IsCoatom M → M.index.Prime :=
  ⟨fun _ _ hM ↦ IsSupersolvable.prime_index_of_isCoatom hM, isSupersolvable_of_forall_isCoatom⟩

end TauCeti

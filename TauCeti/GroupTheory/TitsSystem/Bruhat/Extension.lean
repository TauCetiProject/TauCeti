/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Bruhat.Uniqueness
import TauCeti.Data.Setoid.Basic
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.DoubleCoset.Normalizer

/-!
# Extending the Bruhat decomposition across cosets

Suppose a subgroup `H` of `G` has a Tits system with subgroups `B` and `N ∩ H`.
If each right coset of `H` has a representative in `N` normalizing `B`, then
`N / (B ∩ N) ≃ B \ G / B`. Normality of `H` follows from these hypotheses:
the `H`-conjugates of `B` generate `H`, and the covering ensures that every
`G`-conjugate of `B` is an `H`-conjugate. The representatives need not form a complement.

This is the group-theoretic passage from the affine to the extended Iwahori–Weyl
group in the Iwahori–Bruhat decomposition. The parahoric-generated subgroup plays
the role of `H`, and the representatives are lifts of length-zero elements.
See T. Richarz, *On the Iwahori–Weyl group*, §1.1, Lemma 1.3 and Theorem 1.4.
-/

public section

open scoped Pointwise
open DoubleCoset

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] {H N : Subgroup G} (T : TitsSystem H)

local notation "B" => T.subgroupB.map H.subtype
local notation "D" => (N ⊓ Subgroup.normalizer B : Subgroup G)

/-- The Bruhat covering extends to any right translate by an element of `N` normalizing
`B`, provided that `N` contains the normalizer subgroup of the Tits system. -/
theorem exists_mem_doubleCoset_of_mem_mul_normalizer (hle : T.subgroupN ≤ N.subgroupOf H)
    {g : G} (hg : g ∈ (H : Set G) * (D : Set G)) :
    ∃ n : N, g ∈ doubleCoset (n : G) B B := by
  obtain ⟨h, hh, d, hd, rfl⟩ := Set.mem_mul.mp hg
  obtain ⟨n, hn⟩ := T.exists_mem_doubleCoset ⟨h, hh⟩
  refine ⟨⟨(n.val : G) * d, N.mul_mem (hle n.property) hd.1⟩, ?_⟩
  exact (mul_mem_doubleCoset_mul_iff_of_mem_normalizer hd.2 (n.val : G) h).mpr
    (map_mem_doubleCoset H.subtype (fun _ ↦ Subgroup.mem_map_of_mem _)
      (fun _ ↦ Subgroup.mem_map_of_mem _) hn)

/-- On an extended Bruhat cell the representatives in `N` form a single left coset
of `B ∩ N`. Only the coset of the first representative needs a normalizing lift. -/
theorem mem_doubleCoset_iff_inv_mul_mem_of_mem_mul_normalizer
    (hle : N.subgroupOf H ≤ T.subgroupN) {x y : N}
    (hx : (x : G) ∈ (H : Set G) * (D : Set G)) :
    (y : G) ∈ doubleCoset (x : G) B B ↔ (x : G)⁻¹ * y ∈ B := by
  refine ⟨fun hy ↦ ?_, fun h ↦ mem_doubleCoset.mpr ⟨1, (B).one_mem, _, h, by simp⟩⟩
  obtain ⟨a, ha, d, hd, he⟩ := Set.mem_mul.mp hx
  have hxd : (x : G) * d⁻¹ ∈ H := by rw [← he, mul_inv_cancel_right]; exact ha
  have hy' := (mul_mem_doubleCoset_mul_iff_of_mem_normalizer (H := (B : Set G))
    ((Subgroup.normalizer (B : Set G)).inv_mem hd.2) (x : G) (y : G)).mpr hy
  have hyd : (y : G) * d⁻¹ ∈ H :=
    Submonoid.mem_of_mem_doubleCoset (Δ := H.toSubmonoid) (H₁ := B) (H₂ := B)
      (Subgroup.map_subtype_le T.subgroupB) (Subgroup.map_subtype_le T.subgroupB) hxd hy'
  let shift (z : N) (hz : (z : G) * d⁻¹ ∈ H) : T.subgroupN :=
    ⟨⟨_, hz⟩, hle (N.mul_mem z.property (N.inv_mem hd.1))⟩
  have hm : (shift y hyd : H) ∈ doubleCoset (shift x hxd : H) T.subgroupB T.subgroupB :=
    (map_mem_doubleCoset_map_iff (φ := H.subtype) (by simp)).mp hy'
  have heq := T.eq_of_mem_bruhatCell_of_mem
    (T.mem_bruhatCell_iff.mpr ⟨shift x hxd, rfl, hm⟩)
    (T.mem_bruhatCell_iff.mpr ⟨shift y hyd, rfl, mem_doubleCoset_self _ _ _⟩)
  have hb := Subgroup.mem_map_of_mem H.subtype
    ((T.mem_intersection _).mp (QuotientGroup.eq.mp heq))
  exact (Subgroup.mem_normalizer_iff.mp hd.2 _).mpr (by
    simpa only [shift, Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_inv_rev, inv_inv, mul_assoc] using hb)

/-- Normality of the intersection in the larger normalizer follows from Bruhat
uniqueness as soon as the cosets meeting `N` admit normalizing lifts. -/
theorem normal_map_subgroupB_subgroupOf_of_subset_mul_normalizer
    (hle : N.subgroupOf H ≤ T.subgroupN)
    (hN : (N : Set G) ⊆ (H : Set G) * (D : Set G)) :
    ((B).subgroupOf N).Normal := by
  constructor
  intro b hb n
  have hm : ((b * n⁻¹ : N) : G) ∈ doubleCoset ((n⁻¹ : N) : G) B B :=
    mem_doubleCoset.mpr ⟨_, hb, 1, (B).one_mem, by simp⟩
  have := (T.mem_doubleCoset_iff_inv_mul_mem_of_mem_mul_normalizer hle
    (x := n⁻¹) (y := b * n⁻¹) (hN (N.inv_mem n.property))).mp hm
  simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv,
    mul_assoc] using this

/-- **Extended Bruhat decomposition.** If each right coset of `H` admits a representative
in `N` normalizing `B`, the quotient of `N` by `B ∩ N` indexes the ambient double cosets. -/
noncomputable def extendedBruhatEquiv (hN : T.subgroupN = N.subgroupOf H)
    (hG : (H : Set G) * (D : Set G) = Set.univ) :
    N ⧸ (B).subgroupOf N ≃ DoubleCoset.Quotient (B : Set G) B := by
  refine Setoid.surjectiveKerEqEquiv (QuotientGroup.leftRel ((B).subgroupOf N)) ?_
  refine ⟨fun n ↦ DoubleCoset.mk B B (n : G), ?_, Setoid.ext fun x y ↦ ?_⟩
  · rintro ⟨g⟩
    obtain ⟨n, hn⟩ := T.exists_mem_doubleCoset_of_mem_mul_normalizer hN.le
      (g := g) (by rw [hG]; exact Set.mem_univ _)
    exact ⟨n, ((doubleCosetMk_eq_mk_iff_mem _ _ _ _).mpr hn).symm⟩
  · rw [Setoid.ker_def, QuotientGroup.leftRel_apply, eq_comm, doubleCosetMk_eq_mk_iff_mem]
    exact T.mem_doubleCoset_iff_inv_mul_mem_of_mem_mul_normalizer hN.ge
      (x := x) (y := y) (by rw [hG]; exact Set.mem_univ _)

/-- The extended Bruhat equivalence sends the class of a lift to its double coset. -/
@[simp↓]
theorem extendedBruhatEquiv_mk (hN : T.subgroupN = N.subgroupOf H)
    (hG : (H : Set G) * (D : Set G) = Set.univ) (n : N) :
    T.extendedBruhatEquiv hN hG (QuotientGroup.mk n) = DoubleCoset.mk B B (n : G) := by
  unfold extendedBruhatEquiv
  exact Setoid.surjectiveKerEqEquiv_apply_mk _ _ _

/-- The inverse equivalence reads off the class of any representative in `N`. -/
@[simp↓]
theorem extendedBruhatEquiv_symm_mk (hN : T.subgroupN = N.subgroupOf H)
    (hG : (H : Set G) * (D : Set G) = Set.univ) (n : N) :
    (T.extendedBruhatEquiv hN hG).symm (DoubleCoset.mk B B (n : G)) = QuotientGroup.mk n := by
  rw [← T.extendedBruhatEquiv_mk hN hG, Equiv.symm_apply_apply]

end TauCeti.TitsSystem

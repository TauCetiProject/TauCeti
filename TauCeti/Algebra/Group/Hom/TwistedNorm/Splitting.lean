/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Localized splitting and gluing of twisted 1-cocycles

Let `G` be a group with an endomorphism `τ : G →* G` and component homomorphisms
`p : ∀ i : ι, G →* H i`. For `S : Set ι`, `MonoidHom.kerOn p S` (in
`TauCeti.Algebra.Group.Subgroup.Ker`) is the subgroup of elements trivial on `S`. A subgroup
`K ≤ G` splits twisted `1`-cocycles of length `q` on `S`
(`MonoidHom.TwistedCocycleSplitsOn p τ q S K`) if every `s ∈ K` with `τ.twistedNorm q s = 1`
admits `t ∈ K` trivial outside `S` such that `t⁻¹ * s * τ t` is trivial on `S`.

When the projections satisfy `(p (π i)).ker ≤ (p i).ker.comap τ` along `π : ι → ι`, `τ` preserves
`kerOn p Sᶜ` for any `π`-backward-invariant `S` (`MonoidHom.map_mem_kerOn_compl`), localized
splittings glue across disjoint `π`-backward-invariant sets (`TwistedCocycleSplitsOn.union`,
`TwistedCocycleSplitsOn.biUnion`), and when the components are jointly faithful they glue across
complementary `π`-invariant sets `S`, `Sᶜ` to yield a global coboundary `τ t = s⁻¹ * t` in `K ⊓ N`
(`TwistedCocycleSplitsOn.exists_mem_inf_eq_inv_mul`).

## Main definitions and results

* `MonoidHom.map_mem_kerOn_compl`, `MonoidHom.mul_inv_mul_map_mem_kerOn_union`: `τ` preserves
  `kerOn p Sᶜ` for `π`-backward-invariant `S`, and products of disjoint localized splittings split
  on the union.
* `MonoidHom.TwistedCocycleSplitsOn`, `MonoidHom.twistedCocycleSplitsOn_iff`,
  `MonoidHom.twistedCocycleSplitsOn_empty`, `MonoidHom.twistedCocycleSplitsOn_univ_iff`:
  localized splitting predicate and its empty/universal characterizations.
* `MonoidHom.TwistedCocycleSplitsOn.union`, `MonoidHom.TwistedCocycleSplitsOn.biUnion`,
  `MonoidHom.TwistedCocycleSplitsOn.exists_mem_inf_eq_inv_mul`: binary, finite-union, and
  complementary gluing of localized cocycle splittings.

## Attribution

`MonoidHom.TwistedCocycleSplitsOn` and `MonoidHom.TwistedCocycleSplitsOn.exists_mem_inf_eq_inv_mul`
are adapted and generalized from `New.CocyclesSplit` in `src/Lib/GaloisRep/BaseChange/Defs.lean`
and `New.exists_mem_inf_galoisGf_eq_inv_mul_of_cocyclesSplit` in
`src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace MonoidHom

/-- If `(p (π i)).ker ≤ (p i).ker.comap τ` and `S` is `π`-backward-invariant (`π ⁻¹' S ⊆ S`), then
`τ` maps `kerOn p Sᶜ` into itself. -/
theorem map_mem_kerOn_compl {G ι : Type*} [Group G] {H : ι → Type*} [∀ i, MulOneClass (H i)]
    {p : ∀ i : ι, G →* H i} {τ : G →* G} {π : ι → ι}
    (hp : ∀ i, (p (π i)).ker ≤ (p i).ker.comap τ) {S : Set ι} (hS : π ⁻¹' S ⊆ S) {t : G}
    (ht : t ∈ kerOn p Sᶜ) : τ t ∈ kerOn p Sᶜ :=
  mem_kerOn.mpr fun i hi ↦ hp i (mem_kerOn.mp ht (π i) (fun h ↦ hi (hS h)))

/-- Localized splitting of twisted `1`-cocycles of length `q` for `τ` in `K` over `S`: every
`s ∈ K` with `τ.twistedNorm q s = 1` admits `t ∈ K` in `kerOn p Sᶜ` with
`t⁻¹ * s * τ t ∈ kerOn p S`. -/
def TwistedCocycleSplitsOn {G ι : Type*} [Group G] {H : ι → Type*} [∀ i, Group (H i)]
    (p : ∀ i : ι, G →* H i) (τ : G →* G) (q : ℕ) (S : Set ι) (K : Subgroup G) : Prop :=
  ∀ s ∈ K, τ.twistedNorm q s = 1 → ∃ t ∈ K, t ∈ kerOn p Sᶜ ∧ t⁻¹ * s * τ t ∈ kerOn p S

/-- Unfolding lemma for `TwistedCocycleSplitsOn`. -/
theorem twistedCocycleSplitsOn_iff {G ι : Type*} [Group G] {H : ι → Type*} [∀ i, Group (H i)]
    {p : ∀ i : ι, G →* H i} {τ : G →* G} {q : ℕ} {S : Set ι} {K : Subgroup G} :
    TwistedCocycleSplitsOn p τ q S K ↔
      ∀ s ∈ K, τ.twistedNorm q s = 1 → ∃ t ∈ K, t ∈ kerOn p Sᶜ ∧ t⁻¹ * s * τ t ∈ kerOn p S :=
  Iff.rfl

/-- Twisted `1`-cocycles always split on `∅`, via `t = 1`. -/
@[simp]
theorem twistedCocycleSplitsOn_empty {G ι : Type*} [Group G] {H : ι → Type*} [∀ i, Group (H i)]
    (p : ∀ i : ι, G →* H i) (τ : G →* G) (q : ℕ) (K : Subgroup G) :
    TwistedCocycleSplitsOn p τ q ∅ K :=
  fun _ _ _ ↦ ⟨1, K.one_mem, one_mem _, by simp⟩

/-- When the component homomorphisms are jointly faithful, localized splitting on `Set.univ` is
equivalent to global coboundary splitting `τ t = s⁻¹ * t` inside `K`. -/
theorem twistedCocycleSplitsOn_univ_iff {G ι : Type*} [Group G] {H : ι → Type*} [∀ i, Group (H i)]
    {p : ∀ i : ι, G →* H i} (h_inj : ∀ x : G, (∀ i, p i x = 1) → x = 1)
    (τ : G →* G) (q : ℕ) (K : Subgroup G) :
    TwistedCocycleSplitsOn p τ q Set.univ K ↔
      ∀ s ∈ K, τ.twistedNorm q s = 1 → ∃ t ∈ K, τ t = s⁻¹ * t := by
  simp only [twistedCocycleSplitsOn_iff, Set.compl_univ, mem_kerOn, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, true_and, Set.mem_univ, forall_true_left]
  refine forall₃_congr fun s _ _ ↦ exists_congr fun t ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, ?_⟩
  · have h' : t⁻¹ * s * τ t = 1 := h_inj _ h
    calc τ t = s⁻¹ * (t * (t⁻¹ * s * τ t)) := by simp [mul_assoc]
      _ = s⁻¹ * t := by rw [h', mul_one]
  · exact fun h i ↦ by rw [h, mul_assoc, mul_inv_cancel_left, inv_mul_cancel, map_one]

/-- Product of two disjoint localized splittings: if `t₁ ∈ kerOn p S₁ᶜ` splits `s` on `S₁` and
`t₂ ∈ kerOn p S₂ᶜ` splits `s` on `S₂` for disjoint `π`-backward-invariant sets `S₁`, `S₂`, then
`t₁ * t₂` splits `s` on `S₁ ∪ S₂`. -/
theorem mul_inv_mul_map_mem_kerOn_union {G ι : Type*} [Group G] {H : ι → Type*}
    [∀ i, Group (H i)] {p : ∀ i : ι, G →* H i} {τ : G →* G} {π : ι → ι}
    (hp : ∀ i, (p (π i)).ker ≤ (p i).ker.comap τ) {S₁ S₂ : Set ι} (hdisj : Disjoint S₁ S₂)
    (hS₁ : π ⁻¹' S₁ ⊆ S₁) (hS₂ : π ⁻¹' S₂ ⊆ S₂) {s t₁ t₂ : G}
    (ht₁_off : t₁ ∈ kerOn p S₁ᶜ) (ht₂_off : t₂ ∈ kerOn p S₂ᶜ)
    (ht₁_on : t₁⁻¹ * s * τ t₁ ∈ kerOn p S₁) (ht₂_on : t₂⁻¹ * s * τ t₂ ∈ kerOn p S₂) :
    (t₁ * t₂)⁻¹ * s * τ (t₁ * t₂) ∈ kerOn p (S₁ ∪ S₂) := by
  have hτt₁ : τ t₁ ∈ kerOn p S₁ᶜ := map_mem_kerOn_compl hp hS₁ ht₁_off
  have hτt₂ : τ t₂ ∈ kerOn p S₂ᶜ := map_mem_kerOn_compl hp hS₂ ht₂_off
  refine mem_kerOn.mpr ?_
  rintro i (hi | hi)
  · have hi₂ : i ∉ S₂ := Set.disjoint_left.mp hdisj hi
    simpa only [mul_inv_rev, map_mul, map_inv, mem_kerOn.mp ht₂_off i hi₂,
      mem_kerOn.mp hτt₂ i hi₂, inv_one, one_mul, mul_one] using mem_kerOn.mp ht₁_on i hi
  · have hi₁ : i ∉ S₁ := Set.disjoint_right.mp hdisj hi
    simpa only [mul_inv_rev, map_mul, map_inv, mem_kerOn.mp ht₁_off i hi₁,
      mem_kerOn.mp hτt₁ i hi₁, inv_one, one_mul, mul_one] using mem_kerOn.mp ht₂_on i hi

/-- Gluing localized splittings across two disjoint `π`-backward-invariant component sets. -/
theorem TwistedCocycleSplitsOn.union {G ι : Type*} [Group G] {H : ι → Type*} [∀ i, Group (H i)]
    {p : ∀ i : ι, G →* H i} {τ : G →* G} {q : ℕ} {π : ι → ι}
    (hp : ∀ i, (p (π i)).ker ≤ (p i).ker.comap τ) {S₁ S₂ : Set ι} {K₁ K₂ : Subgroup G}
    (hdisj : Disjoint S₁ S₂) (hS₁ : π ⁻¹' S₁ ⊆ S₁) (hS₂ : π ⁻¹' S₂ ⊆ S₂)
    (hK₁ : kerOn p S₂ᶜ ≤ K₁) (hK₂ : kerOn p S₁ᶜ ≤ K₂)
    (h₁ : TwistedCocycleSplitsOn p τ q S₁ K₁) (h₂ : TwistedCocycleSplitsOn p τ q S₂ K₂) :
    TwistedCocycleSplitsOn p τ q (S₁ ∪ S₂) (K₁ ⊓ K₂) := by
  rintro s ⟨hs₁, hs₂⟩ hs_norm
  obtain ⟨t₁, ht₁K, ht₁_off, ht₁_on⟩ := h₁ s hs₁ hs_norm
  obtain ⟨t₂, ht₂K, ht₂_off, ht₂_on⟩ := h₂ s hs₂ hs_norm
  exact ⟨t₁ * t₂, mul_mem ⟨ht₁K, hK₂ ht₁_off⟩ ⟨hK₁ ht₂_off, ht₂K⟩,
    mul_mem (kerOn_anti p (Set.compl_subset_compl.mpr Set.subset_union_left) ht₁_off)
      (kerOn_anti p (Set.compl_subset_compl.mpr Set.subset_union_right) ht₂_off),
    mul_inv_mul_map_mem_kerOn_union hp hdisj hS₁ hS₂ ht₁_off ht₂_off ht₁_on ht₂_on⟩

/-- Gluing localized splittings across a finite pairwise-disjoint family of `π`-backward-invariant
component sets. -/
theorem TwistedCocycleSplitsOn.biUnion {G ι α : Type*} [Group G] {H : ι → Type*}
    [∀ i, Group (H i)] {p : ∀ i : ι, G →* H i} {τ : G →* G} {q : ℕ} {π : ι → ι}
    (hp : ∀ i, (p (π i)).ker ≤ (p i).ker.comap τ) (s : Finset α) {U : α → Set ι}
    {K : α → Subgroup G} (hdisj : Set.PairwiseDisjoint (s : Set α) U)
    (hU : ∀ a ∈ s, π ⁻¹' U a ⊆ U a) (hK : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → kerOn p (U b)ᶜ ≤ K a)
    (hsplit : ∀ a ∈ s, TwistedCocycleSplitsOn p τ q (U a) (K a)) :
    TwistedCocycleSplitsOn p τ q (⋃ a ∈ s, U a) (⨅ a ∈ s, K a) := by
  classical
  suffices ∀ x ∈ ⨅ a ∈ s, K a, τ.twistedNorm q x = 1 →
      ∃ t ∈ ⨅ a ∈ s, K a, t ∈ ⨆ a ∈ s, kerOn p (U a)ᶜ ∧
        t⁻¹ * x * τ t ∈ kerOn p (⋃ a ∈ s, U a) by
    intro x hx hnorm
    obtain ⟨t, htK, htsup, hton⟩ := this x hx hnorm
    exact ⟨t, htK, (iSup₂_le fun a ha ↦
      kerOn_anti p (Set.compl_subset_compl.mpr (Set.subset_biUnion_of_mem ha))) htsup, hton⟩
  induction s using Finset.induction_on with
  | empty => exact fun _ _ _ ↦ ⟨1, one_mem _, one_mem _, by simp⟩
  | insert a s ha ih =>
    intro x hx hnorm
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hsub : ∀ b ∈ s, b ∈ insert a s := fun _ hb ↦ Finset.mem_insert_of_mem hb
    obtain ⟨t₁, ht₁K, ht₁_off, ht₁_on⟩ := hsplit a ha_mem x
      ((Subgroup.mem_iInf.mp hx a |> Subgroup.mem_iInf.mp) ha_mem) hnorm
    obtain ⟨t₂, ht₂K, ht₂_sup, ht₂_on⟩ :=
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun b hb ↦ hU b (hsub b hb))
        (fun b hb c hc hbc ↦ hK b (hsub b hb) c (hsub c hc) hbc)
        (fun b hb ↦ hsplit b (hsub b hb)) x
        (Subgroup.mem_iInf.mpr fun b ↦ Subgroup.mem_iInf.mpr fun hb ↦
          (Subgroup.mem_iInf.mp hx b |> Subgroup.mem_iInf.mp) (hsub b hb)) hnorm
    have ht₁_s : t₁ ∈ ⨅ b ∈ s, K b := Subgroup.mem_iInf.mpr fun b ↦ Subgroup.mem_iInf.mpr fun hb ↦
      hK b (hsub b hb) a ha_mem (fun h ↦ ha (h ▸ hb)) ht₁_off
    have ht₂_a : t₂ ∈ K a :=
      (iSup₂_le fun b hb ↦ hK a ha_mem b (hsub b hb) (fun h ↦ ha (h ▸ hb))) ht₂_sup
    have ht₂_off : t₂ ∈ kerOn p (⋃ b ∈ s, U b)ᶜ :=
      (iSup₂_le fun b hb ↦
        kerOn_anti p (Set.compl_subset_compl.mpr (Set.subset_biUnion_of_mem hb))) ht₂_sup
    have hU_rest : π ⁻¹' (⋃ b ∈ s, U b) ⊆ ⋃ b ∈ s, U b :=
      Set.preimage_iUnion₂.le.trans (Set.iUnion₂_mono fun b hb ↦ hU b (hsub b hb))
    have hdisj_ins : Disjoint (U a) (⋃ b ∈ s, U b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦ hdisj ha_mem (hsub b hb) (fun h ↦ ha (h ▸ hb))
    refine ⟨t₁ * t₂, ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]
      exact mul_mem ⟨ht₁K, ht₁_s⟩ ⟨ht₂_a, ht₂K⟩
    · simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      exact mul_mem (Subgroup.mem_sup_left ht₁_off) (Subgroup.mem_sup_right ht₂_sup)
    · simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      exact mul_inv_mul_map_mem_kerOn_union hp hdisj_ins (hU a ha_mem) hU_rest ht₁_off ht₂_off
        ht₁_on ht₂_on

/-- Complementary gluing of twisted `1`-cocycles: if the components `p i` are jointly faithful and
satisfy `(p (π i)).ker ≤ (p i).ker.comap τ`, `S` is `π`-invariant, `kerOn p S ≤ K`,
`kerOn p Sᶜ ≤ N`, and twisted `1`-cocycles split in `K` on `S` and in `N` on `Sᶜ`, then every
`s ∈ K ⊓ N` with `τ.twistedNorm q s = 1` satisfies `τ t = s⁻¹ * t` for some `t ∈ K ⊓ N`. -/
theorem TwistedCocycleSplitsOn.exists_mem_inf_eq_inv_mul {G ι : Type*} [Group G]
    {H : ι → Type*} [∀ i, Group (H i)] {p : ∀ i : ι, G →* H i} {τ : G →* G} {q : ℕ}
    {π : ι → ι} (hp : ∀ i, (p (π i)).ker ≤ (p i).ker.comap τ)
    (h_inj : ∀ x : G, (∀ i, p i x = 1) → x = 1) {S : Set ι} {K N : Subgroup G} (hS : π ⁻¹' S = S)
    (hK : kerOn p S ≤ K) (hN : kerOn p Sᶜ ≤ N) (hK_split : TwistedCocycleSplitsOn p τ q S K)
    (hN_split : TwistedCocycleSplitsOn p τ q Sᶜ N) {s : G} (hs : s ∈ K ⊓ N)
    (hs_norm : τ.twistedNorm q s = 1) : ∃ t ∈ K ⊓ N, τ t = s⁻¹ * t := by
  refine (twistedCocycleSplitsOn_univ_iff h_inj τ q (K ⊓ N)).mp ?_ s hs hs_norm
  rw [← Set.union_compl_self S]
  exact hK_split.union hp disjoint_compl_right hS.subset (by rw [Set.preimage_compl, hS])
    (by rwa [compl_compl]) hN hN_split

end MonoidHom

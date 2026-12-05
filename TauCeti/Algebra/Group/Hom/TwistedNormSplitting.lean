/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Localized splitting and gluing of twisted 1-cocycles

Let `G` be a group with an endomorphism `τ : G →* G` and component homomorphisms
`p : ∀ i : ι, G →* H i`. For `S : Set ι`, `MonoidHom.kerOn p S` is the subgroup of elements
trivial on `S`. A subgroup `K ≤ G` splits twisted `1`-cocycles of length `q` on `S`
(`MonoidHom.TwistedCocycleSplitsOn p τ q S K`) if every `s ∈ K` with `τ.twistedNorm q s = 1`
admits `t ∈ K` trivial outside `S` such that `t⁻¹ * s * τ t` is trivial on `S`.

When the projections intertwine `τ` with `f i : H (π i) →* H i` along `π : ι → ι`, localized
splittings glue across disjoint `π`-backward-invariant sets (`TwistedCocycleSplitsOn.union`,
`TwistedCocycleSplitsOn.biUnion`) and across complementary sets `S`, `Sᶜ` to yield a global
coboundary `τ t = s⁻¹ * t` in `K ⊓ N` (`TwistedCocycleSplitsOn.exists_mem_inf_eq_inv_mul`).

## Main definitions and results

* `MonoidHom.kerOn`, `MonoidHom.mem_kerOn`, `MonoidHom.kerOn_anti`: componentwise kernel
  subgroup `⨅ i ∈ S, (p i).ker`.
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

/-- The subgroup of elements annihilated by every component homomorphism `p i` for `i ∈ S`. -/
def kerOn {G ι : Type*} [Group G] {H : ι → Type*} [∀ i, Group (H i)]
    (p : ∀ i : ι, G →* H i) (S : Set ι) : Subgroup G :=
  ⨅ i ∈ S, (p i).ker

/-- An element lies in `kerOn p S` iff its `i`-th component is `1` for all `i ∈ S`. -/
@[simp]
theorem mem_kerOn {G ι : Type*} [Group G] {H : ι → Type*} [∀ i, Group (H i)]
    {p : ∀ i : ι, G →* H i} {S : Set ι} {g : G} : g ∈ kerOn p S ↔ ∀ i ∈ S, p i g = 1 := by
  simp [kerOn, Subgroup.mem_iInf, mem_ker]

/-- `kerOn` is antitone in the set of components. -/
theorem kerOn_anti {G ι : Type*} [Group G] {H : ι → Type*} [∀ i, Group (H i)]
    (p : ∀ i : ι, G →* H i) {S T : Set ι} (hST : S ⊆ T) : kerOn p T ≤ kerOn p S :=
  fun _ hg ↦ mem_kerOn.mpr fun i hi ↦ mem_kerOn.mp hg i (hST hi)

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
  · exact eq_inv_mul_iff_mul_eq.mpr (inv_mul_eq_one.mp (mul_assoc t⁻¹ s (τ t) ▸ h_inj _ h)).symm
  · exact fun h i ↦ by rw [h, mul_assoc, mul_inv_cancel_left, inv_mul_cancel, map_one]

/-- Gluing localized splittings across two disjoint `π`-backward-invariant component sets. -/
theorem TwistedCocycleSplitsOn.union {G ι : Type*} [Group G] {H : ι → Type*} [∀ i, Group (H i)]
    {p : ∀ i : ι, G →* H i} {τ : G →* G} {q : ℕ} {π : ι → ι} {f : ∀ i : ι, H (π i) →* H i}
    (hp : ∀ (i : ι) (g : G), p i (τ g) = f i (p (π i) g)) {S₁ S₂ : Set ι} {K₁ K₂ : Subgroup G}
    (hdisj : Disjoint S₁ S₂) (hS₁ : π ⁻¹' S₁ ⊆ S₁) (hS₂ : π ⁻¹' S₂ ⊆ S₂)
    (hK₁ : kerOn p S₂ᶜ ≤ K₁) (hK₂ : kerOn p S₁ᶜ ≤ K₂)
    (h₁ : TwistedCocycleSplitsOn p τ q S₁ K₁) (h₂ : TwistedCocycleSplitsOn p τ q S₂ K₂) :
    TwistedCocycleSplitsOn p τ q (S₁ ∪ S₂) (K₁ ⊓ K₂) := by
  rintro s ⟨hs₁, hs₂⟩ hs_norm
  obtain ⟨t₁, ht₁K, ht₁_off, ht₁_on⟩ := h₁ s hs₁ hs_norm
  obtain ⟨t₂, ht₂K, ht₂_off, ht₂_on⟩ := h₂ s hs₂ hs_norm
  refine ⟨t₁ * t₂, mul_mem ⟨ht₁K, hK₂ ht₁_off⟩ ⟨hK₁ ht₂_off, ht₂K⟩, ?_, mem_kerOn.mpr ?_⟩
  · exact mem_kerOn.mpr fun i hi ↦ by
      rw [map_mul, mem_kerOn.mp ht₁_off i (fun h ↦ hi (.inl h)),
        mem_kerOn.mp ht₂_off i (fun h ↦ hi (.inr h)), mul_one]
  · rintro i (hi | hi)
    · have hi₂ : i ∉ S₂ := Set.disjoint_left.mp hdisj hi
      have hτt₂ : p i (τ t₂) = 1 := by
        rw [hp, mem_kerOn.mp ht₂_off (π i) (fun h ↦ hi₂ (hS₂ h)), map_one]
      simpa only [mul_inv_rev, map_mul, map_inv, mem_kerOn.mp ht₂_off i hi₂, hτt₂, inv_one,
        one_mul, mul_one] using mem_kerOn.mp ht₁_on i hi
    · have hi₁ : i ∉ S₁ := Set.disjoint_right.mp hdisj hi
      have hτt₁ : p i (τ t₁) = 1 := by
        rw [hp, mem_kerOn.mp ht₁_off (π i) (fun h ↦ hi₁ (hS₁ h)), map_one]
      simpa only [mul_inv_rev, map_mul, map_inv, mem_kerOn.mp ht₁_off i hi₁, hτt₁, inv_one,
        one_mul, mul_one] using mem_kerOn.mp ht₂_on i hi

/-- Gluing localized splittings across a finite pairwise-disjoint family of `π`-backward-invariant
component sets. -/
theorem TwistedCocycleSplitsOn.biUnion {G ι α : Type*} [Group G] {H : ι → Type*}
    [∀ i, Group (H i)] {p : ∀ i : ι, G →* H i} {τ : G →* G} {q : ℕ} {π : ι → ι}
    {f : ∀ i : ι, H (π i) →* H i} (hp : ∀ (i : ι) (g : G), p i (τ g) = f i (p (π i) g))
    (s : Finset α) {U : α → Set ι} {K : α → Subgroup G}
    (hdisj : Set.PairwiseDisjoint (s : Set α) U) (hU : ∀ a ∈ s, π ⁻¹' U a ⊆ U a)
    (hK : ∀ a ∈ s, kerOn p (U a) ≤ K a)
    (hsplit : ∀ a ∈ s, TwistedCocycleSplitsOn p τ q (U a) (K a)) :
    TwistedCocycleSplitsOn p τ q (⋃ a ∈ s, U a) (⨅ a ∈ s, K a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Set.iUnion_empty] using twistedCocycleSplitsOn_empty p τ q ⊤
  | insert a s ha ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, iInf_or, iInf_inf_eq,
      iInf_iInf_eq_left]
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hsub : ∀ b ∈ s, b ∈ insert a s := fun _ hb ↦ Finset.mem_insert_of_mem hb
    have hdisj_ins : Disjoint (U a) (⋃ b ∈ s, U b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦ hdisj ha_mem (hsub b hb) (fun h ↦ ha (h ▸ hb))
    have hU_rest : π ⁻¹' (⋃ b ∈ s, U b) ⊆ ⋃ b ∈ s, U b :=
      Set.preimage_iUnion₂.le.trans (Set.iUnion₂_mono fun b hb ↦ hU b (hsub b hb))
    have hKa : kerOn p (⋃ b ∈ s, U b)ᶜ ≤ K a :=
      (kerOn_anti p (Set.subset_compl_iff_disjoint_right.mpr hdisj_ins)).trans (hK a ha_mem)
    have hKrest : kerOn p (U a)ᶜ ≤ ⨅ b ∈ s, K b :=
      le_iInf₂ fun b hb ↦ (kerOn_anti p (Set.subset_compl_iff_disjoint_left.mpr
        (hdisj ha_mem (hsub b hb) (fun h ↦ ha (h ▸ hb))))).trans (hK b (hsub b hb))
    exact (hsplit a ha_mem).union hp hdisj_ins (hU a ha_mem) hU_rest hKa hKrest
      (ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun b hb ↦ hU b (hsub b hb)) (fun b hb ↦ hK b (hsub b hb))
        (fun b hb ↦ hsplit b (hsub b hb)))

/-- Complementary gluing of twisted `1`-cocycles: if `S` is `π`-invariant, `kerOn p S ≤ K`,
`kerOn p Sᶜ ≤ N`, and twisted `1`-cocycles split in `K` on `S` and in `N` on `Sᶜ`, then every
`s ∈ K ⊓ N` with `τ.twistedNorm q s = 1` satisfies `τ t = s⁻¹ * t` for some `t ∈ K ⊓ N`. -/
theorem TwistedCocycleSplitsOn.exists_mem_inf_eq_inv_mul {G ι : Type*} [Group G]
    {H : ι → Type*} [∀ i, Group (H i)] {p : ∀ i : ι, G →* H i} {τ : G →* G} {q : ℕ}
    {π : ι → ι} {f : ∀ i : ι, H (π i) →* H i}
    (hp : ∀ (i : ι) (g : G), p i (τ g) = f i (p (π i) g))
    (h_inj : ∀ x : G, (∀ i, p i x = 1) → x = 1) {S : Set ι} {K N : Subgroup G} (hS : π ⁻¹' S = S)
    (hK : kerOn p S ≤ K) (hN : kerOn p Sᶜ ≤ N) (hK_split : TwistedCocycleSplitsOn p τ q S K)
    (hN_split : TwistedCocycleSplitsOn p τ q Sᶜ N) {s : G} (hs : s ∈ K ⊓ N)
    (hs_norm : τ.twistedNorm q s = 1) : ∃ t ∈ K ⊓ N, τ t = s⁻¹ * t := by
  refine (twistedCocycleSplitsOn_univ_iff h_inj τ q (K ⊓ N)).mp ?_ s hs hs_norm
  rw [← Set.union_compl_self S]
  exact hK_split.union hp disjoint_compl_right hS.subset (by rw [Set.preimage_compl, hS])
    (by rwa [compl_compl]) hN hN_split

end MonoidHom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Automorphism.Outer.Basic
import TauCeti.GroupTheory.Complement.Local
import TauCeti.GroupTheory.Complement.Prod
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.Perm.Centralizer.Basic
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# Complete groups and Hölder's theorem

A group `G` is **complete** (`TauCeti.IsCompleteGroup G`) when `Subgroup.center G = ⊥` and
`MulAut.conj : G →* MulAut G` is surjective (giving `G ≃* MulAut G` via
`TauCeti.IsCompleteGroup.conjEquiv`). Every complete normal subgroup `N ⊴ G` is complemented by its
centralizer (`TauCeti.IsCompleteGroup.isComplement'_centralizer`) and splits as a direct factor
`N × Subgroup.centralizer (N : Set G) ≃* G` (`TauCeti.IsCompleteGroup.prodCentralizerEquiv`).

Our main theorem is **Hölder's theorem** (`TauCeti.isCompleteGroup_perm`,
`TauCeti.isCompleteGroup_perm_fin`) and its full classification (`TauCeti.isCompleteGroup_perm_iff`,
`TauCeti.isCompleteGroup_perm_fin_iff`): `Equiv.Perm α` is complete iff `Fintype.card α ∉ {2, 6}`.
We also show that every swap-preserving automorphism of `Equiv.Perm α` is inner for any (possibly
infinite) carrier type `α` (`TauCeti.exists_conj_of_maps_isSwap`), classify complete alternating
groups (`TauCeti.isCompleteGroup_alternatingGroup_iff`), and record non-closure under subgroups,
normal subgroups, quotients, products, and extensions.

## Main definitions

* `TauCeti.IsCompleteGroup`: a group with trivial centre and all automorphisms inner.
* `TauCeti.IsCompleteGroup.conjEquiv`: the canonical isomorphism `G ≃* MulAut G`.
* `TauCeti.IsCompleteGroup.prodCentralizerEquiv`: the Burnside–Hölder splitting
  `N × Subgroup.centralizer (N : Set G) ≃* G` for a complete normal subgroup `N ⊴ G`.

## Main results

* `TauCeti.isCompleteGroup_iff_bijective_conj`: `G` is complete iff `MulAut.conj` is bijective.
* `MulEquiv.isCompleteGroup_congr`: completeness is invariant under group isomorphism.
* `TauCeti.isCompleteGroup_iff_subsingleton_of_isMulCommutative`: a commutative group is complete
  iff it is trivial.
* `TauCeti.IsCompleteGroup.isComplement'_centralizer`: a complete normal subgroup is complemented
  by its centralizer.
* `TauCeti.exists_conj_of_maps_isSwap`: every automorphism of `Equiv.Perm α` sending transpositions
  to transpositions is inner (for arbitrary `α`).
* `TauCeti.maps_isSwap_of_card_ne_six`: every automorphism of `Equiv.Perm α` sends transpositions to
  transpositions whenever `Fintype.card α ≠ 6`.
* `TauCeti.isCompleteGroup_perm`, `TauCeti.isCompleteGroup_perm_iff`: Hölder's theorem and the
  classification of finite complete symmetric groups.
* `TauCeti.isCompleteGroup_alternatingGroup_iff`: `alternatingGroup α` is complete iff
  `Fintype.card α ≤ 2`.

## References

* O. Hölder, *Bildung zusammengesetzter Gruppen*, Math. Ann. **46** (1895), 321–422.
* B. Huppert, *Endliche Gruppen I*, Springer (1967), Kapitel II, Section 5, pp. 173–177.
* J. S. Milne, *Group Theory*, Version 3.13 (2013), Definition 3.3 and Example 3.4(a), p. 44.
-/

public section

universe u v

open Equiv Subgroup

namespace TauCeti

section Basic

variable {G : Type u} [Group G]

variable (G) in
/-- A group `G` is **complete** when it has trivial centre and every automorphism is inner. -/
def IsCompleteGroup : Prop :=
  center G = ⊥ ∧ Function.Surjective (MulAut.conj : G →* MulAut G)

/-- Unfolding lemma for `TauCeti.IsCompleteGroup`. -/
theorem isCompleteGroup_def :
    IsCompleteGroup G ↔ center G = ⊥ ∧ Function.Surjective (MulAut.conj : G →* MulAut G) := Iff.rfl

/-- A complete group has trivial centre. -/
theorem IsCompleteGroup.center_eq_bot (h : IsCompleteGroup G) : center G = ⊥ := h.left

/-- Every automorphism of a complete group is inner. -/
theorem IsCompleteGroup.surjective_conj (h : IsCompleteGroup G) :
    Function.Surjective (MulAut.conj : G →* MulAut G) := h.right

/-- A group is complete iff `MulAut.conj : G →* MulAut G` is bijective. -/
theorem isCompleteGroup_iff_bijective_conj :
    IsCompleteGroup G ↔ Function.Bijective (MulAut.conj : G →* MulAut G) :=
  and_congr_left' MulAut.conj_injective_iff.symm

/-- Conjugation is injective on a complete group. -/
theorem IsCompleteGroup.injective_conj (h : IsCompleteGroup G) :
    Function.Injective (MulAut.conj : G →* MulAut G) :=
  (isCompleteGroup_iff_bijective_conj.mp h).left

/-- Conjugation is bijective on a complete group. -/
theorem IsCompleteGroup.bijective_conj (h : IsCompleteGroup G) :
    Function.Bijective (MulAut.conj : G →* MulAut G) := isCompleteGroup_iff_bijective_conj.mp h

/-- The canonical isomorphism `G ≃* MulAut G` for a complete group `G`. -/
noncomputable def IsCompleteGroup.conjEquiv (h : IsCompleteGroup G) : G ≃* MulAut G :=
  MulEquiv.ofBijective MulAut.conj h.bijective_conj

/-- `conjEquiv` acts by conjugation. -/
@[simp] theorem IsCompleteGroup.conjEquiv_apply (h : IsCompleteGroup G) (g : G) :
    h.conjEquiv g = MulAut.conj g := by rw [conjEquiv]; rfl

/-- The inverse of `conjEquiv` recovers `g` from `MulAut.conj g`. -/
@[simp] theorem IsCompleteGroup.conjEquiv_symm_conj (h : IsCompleteGroup G) (g : G) :
    h.conjEquiv.symm (MulAut.conj g) = g := by
  rw [← h.conjEquiv_apply, MulEquiv.symm_apply_apply]

/-- Completeness transfers along a group isomorphism. -/
theorem IsCompleteGroup.of_mulEquiv {H : Type v} [Group H] (h : IsCompleteGroup G) (e : G ≃* H) :
    IsCompleteGroup H := by
  rw [isCompleteGroup_iff_bijective_conj] at h ⊢
  have hc : (MulAut.conj : H →* MulAut H) = (MulAut.congr e : MulAut G → MulAut H) ∘
      (MulAut.conj : G → MulAut G) ∘ e.symm := by ext y x; simp [MulAut.congr_apply]
  exact hc ▸ (MulAut.congr e).bijective.comp (h.comp e.symm.bijective)

/-- Completeness is invariant under group isomorphism. -/
theorem _root_.MulEquiv.isCompleteGroup_congr {H : Type v} [Group H] (e : G ≃* H) :
    IsCompleteGroup G ↔ IsCompleteGroup H := ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every trivial (subsingleton) group is complete. -/
theorem isCompleteGroup_of_subsingleton [Subsingleton G] : IsCompleteGroup G :=
  ⟨(eq_bot_iff_forall _).mpr fun g _ ↦ Subsingleton.elim g 1,
    fun _ ↦ ⟨1, by ext x; exact Subsingleton.elim _ _⟩⟩

/-- The trivial group `PUnit` is complete. -/
theorem isCompleteGroup_punit : IsCompleteGroup PUnit := isCompleteGroup_of_subsingleton

/-- A commutative group is complete if and only if it is trivial. -/
theorem isCompleteGroup_iff_subsingleton_of_isMulCommutative [IsMulCommutative G] :
    IsCompleteGroup G ↔ Subsingleton G :=
  ⟨fun h ↦ let hb : (⊤ : Subgroup G) = ⊥ :=
      (center_eq_top_iff.mpr inferInstance).symm.trans h.center_eq_bot
    ⟨fun x y ↦ (mem_bot.mp (hb ▸ mem_top x : x ∈ ⊥)).trans
      (mem_bot.mp (hb ▸ mem_top y : y ∈ ⊥)).symm⟩, fun _ ↦ isCompleteGroup_of_subsingleton⟩

end Basic

section DirectFactor

variable {G : Type u} [Group G]

/-- A complete subgroup intersects its centralizer trivially. -/
theorem IsCompleteGroup.inf_centralizer_eq_bot {N : Subgroup G} (hN : IsCompleteGroup N) :
    N ⊓ centralizer (N : Set G) = ⊥ := by
  rw [← Subgroup.map_center_subtype, hN.center_eq_bot, Subgroup.map_bot]

/-- A complete subgroup is disjoint from its centralizer. -/
theorem IsCompleteGroup.disjoint_centralizer {N : Subgroup G} (hN : IsCompleteGroup N) :
    Disjoint N (centralizer (N : Set G)) := disjoint_iff.mpr hN.inf_centralizer_eq_bot

/-- Every element of a group with a complete normal subgroup `N` differs from an element of `N`
by an element centralizing `N`. -/
theorem IsCompleteGroup.exists_mul_mem_centralizer {N : Subgroup G} [N.Normal]
    (hN : IsCompleteGroup N) (g : G) : ∃ n : N, (n : G)⁻¹ * g ∈ centralizer (N : Set G) := by
  obtain ⟨n, hn⟩ := hN.surjective_conj (MulAut.conjNormal g)
  refine ⟨n, ?_⟩
  rw [← MulAut.ker_conjNormal, MonoidHom.mem_ker, map_mul, map_inv, MulAut.conjNormal_val,
    hn, inv_mul_cancel]

/-- A complete normal subgroup and its centralizer generate the ambient group. -/
theorem IsCompleteGroup.sup_centralizer_eq_top {N : Subgroup G} [N.Normal]
    (hN : IsCompleteGroup N) : N ⊔ centralizer (N : Set G) = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ let ⟨n, hn⟩ := hN.exists_mul_mem_centralizer g
    mul_inv_cancel_left (n : G) g ▸ Subgroup.mul_mem _ (mem_sup_left n.prop) (mem_sup_right hn)

/-- A complete normal subgroup is complemented by its centralizer. -/
theorem IsCompleteGroup.isComplement'_centralizer {N : Subgroup G} [N.Normal]
    (hN : IsCompleteGroup N) : N.IsComplement' (centralizer (N : Set G)) :=
  isLocalComplement_top_iff.mp
    (isLocalComplement_iff.mpr ⟨hN.inf_centralizer_eq_bot, hN.sup_centralizer_eq_top⟩)

/-- **Burnside–Hölder splitting theorem.** Every complete normal subgroup `N ⊴ G` splits as a
direct factor `N × C_G(N) ≃* G`. -/
noncomputable def IsCompleteGroup.prodCentralizerEquiv {N : Subgroup G} [N.Normal]
    (hN : IsCompleteGroup N) : N × centralizer (N : Set G) ≃* G :=
  hN.isComplement'_centralizer.prodMulEquiv

/-- Evaluation of `prodCentralizerEquiv`. -/
@[simp] theorem IsCompleteGroup.prodCentralizerEquiv_apply {N : Subgroup G} [N.Normal]
    (hN : IsCompleteGroup N) (p : N × centralizer (N : Set G)) :
    hN.prodCentralizerEquiv p = (p.fst : G) * (p.snd : G) :=
  hN.isComplement'_centralizer.prodMulEquiv_apply p.fst p.snd

end DirectFactor

section SymmetricCenter

/-- For a finite type `α` with `Fintype.card α ≠ 2`, `Equiv.Perm α` has trivial centre. -/
theorem center_perm_eq_bot {α : Type u} [Fintype α] (h2 : Fintype.card α ≠ 2) :
    center (Perm α) = ⊥ := by
  rcases (by omega : Fintype.card α ≤ 1 ∨ 3 ≤ Fintype.card α) with h1 | h3
  · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp h1
    exact (eq_bot_iff_forall _).mpr fun σ _ ↦ Subsingleton.elim σ 1
  · exact Perm.center_eq_bot (by simpa [Cardinal.mk_fintype] using h3)

/-- `Equiv.Perm α` is not complete when `Fintype.card α = 2`. -/
theorem not_isCompleteGroup_perm_of_card_eq_two {α : Type u} [Fintype α]
    (h2 : Fintype.card α = 2) : ¬ IsCompleteGroup (Perm α) := by
  rw [(Fintype.equivFinOfCardEq h2).permCongrHom.isCompleteGroup_congr]
  have : IsMulCommutative (Perm (Fin 2)) := ⟨⟨fun σ τ ↦ by decide +revert⟩⟩
  rw [isCompleteGroup_iff_subsingleton_of_isMulCommutative]
  exact fun _ ↦ absurd (congrArg (· (0 : Fin 2)) (Subsingleton.elim (swap 0 1) 1)) (by decide)

end SymmetricCenter

section SwapPreserving

variable {α : Type u}

private theorem swap_mul_swap_ne_comm [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : ¬ Commute (swap x y) (swap x z) := fun hc ↦ by
  have h := congrArg (fun τ : Perm α ↦ τ y) hc.eq
  simp only [Perm.mul_apply] at h
  rw [swap_apply_of_ne_of_ne hxy.symm hyz, swap_apply_right, swap_apply_left] at h
  exact hxz h

private theorem swap_eq_of_moved_ne [DecidableEq α] {τ : Perm α} (hτ : τ.IsSwap)
    {x y : α} (hxy : x ≠ y) (hx : τ x ≠ x) (hy : τ y ≠ y) : τ = swap x y := by
  obtain ⟨u, v, _, rfl⟩ := hτ
  by_cases hxu : x = u <;> by_cases hxv : x = v <;>
    by_cases hyu : y = u <;> by_cases hyv : y = v <;>
    simp_all [swap_apply_of_ne_of_ne, swap_comm]

private theorem swap_eq_of_moved [DecidableEq α] {τ : Perm α} (hτ : τ.IsSwap) {y : α}
    (hy : τ y ≠ y) : τ = swap y (τ y) := by
  have hsq : τ (τ y) = y := by obtain ⟨_, _, _, rfl⟩ := hτ; simp
  exact swap_eq_of_moved_ne hτ hy.symm hy (by rw [hsq]; exact hy.symm)

private theorem moved_of_not_commute_swap [DecidableEq α] {τ : Perm α} {y u : α}
    (hnc : ¬ Commute τ (swap y u)) (hy : τ y = y) : τ u ≠ u := fun hu ↦
  hnc (Perm.Disjoint.commute fun x ↦ by
    by_cases hxy : x = y <;> by_cases hxu : x = u <;> simp_all [swap_apply_of_ne_of_ne])

private theorem swap_mem_pair_of_swap_eq [DecidableEq α] {a b c d : α} (hab : a ≠ b)
    (h : swap a b = swap c d) : a = c ∨ a = d := by
  by_contra hne; push Not at hne
  have ha := congrArg (· a) h
  rw [swap_apply_left, swap_apply_of_ne_of_ne hne.left hne.right] at ha
  exact hab.symm ha

private theorem existsUnique_common_moved [DecidableEq α] (h3 : 3 ≤ ENat.card α)
    {φ : MulAut (Perm α)} (hφ : ∀ τ : Perm α, τ.IsSwap → (φ τ).IsSwap) (a : α) :
    ∃! y : α, ∀ x : α, x ≠ a → (φ (swap a x)) y ≠ y := by
  obtain ⟨b, hba, -⟩ := ENat.exists_ne_ne_of_three_le h3 a a
  obtain ⟨c, hca, hcb⟩ := ENat.exists_ne_ne_of_three_le h3 a b
  obtain ⟨y, hyb, hyc⟩ : ∃ y : α, (φ (swap a b)) y ≠ y ∧ (φ (swap a c)) y ≠ y := by
    by_contra h; push Not at h
    exact swap_mul_swap_ne_comm hba.symm hca.symm hcb.symm (φ.injective <| by
      rw [map_mul, map_mul]
      exact (Perm.Disjoint.commute fun x ↦ by
        by_cases hx : (φ (swap a b)) x = x <;> simp_all).eq)
  set u := (φ (swap a b)) y; set v := (φ (swap a c)) y
  have hφb := swap_eq_of_moved (hφ _ ⟨a, b, hba.symm, rfl⟩) hyb
  have hφc := swap_eq_of_moved (hφ _ ⟨a, c, hca.symm, rfl⟩) hyc
  have huv : u ≠ v := fun heq ↦ by
    have h1 := congrArg (· a) (φ.injective (hφb.trans ((congrArg (swap y) heq).trans hφc.symm)))
    simp [hcb.symm] at h1
  refine ⟨y, fun x hxa ↦ ?_, fun z hz ↦ ?_⟩
  · rcases eq_or_ne x b with rfl | hxb; · exact hyb
    rcases eq_or_ne x c with rfl | hxc; · exact hyc
    intro hfix
    have hnc : ∀ z, z ≠ a → z ≠ x → ¬ Commute (φ (swap a x)) (φ (swap a z)) := fun z hza hzx hc ↦
      swap_mul_swap_ne_comm hxa.symm hza.symm hzx.symm
        (φ.injective (by rw [map_mul, map_mul]; exact hc.eq))
    have hφx := swap_eq_of_moved_ne (hφ _ ⟨a, x, hxa.symm, rfl⟩) huv
      (moved_of_not_commute_swap (hφb ▸ hnc b hba (Ne.symm hxb)) hfix)
      (moved_of_not_commute_swap (hφc ▸ hnc c hca (Ne.symm hxc)) hfix)
    have htri : φ (swap b c) = swap u v := by
      rw [← swap_mul_swap_mul_swap hca hcb, swap_comm c a, map_mul, map_mul, hφb, hφc,
        swap_comm y v, swap_mul_swap_mul_swap hyc huv.symm]
    have h1 := congrArg (· a) (φ.injective (hφx.trans htri.symm))
    rw [swap_apply_left, swap_apply_of_ne_of_ne hba.symm hca.symm] at h1; exact hxa h1
  · have hzb : z = y ∨ z = u := by
      by_contra hne; push Not at hne
      exact hz b hba (by rw [hφb, swap_apply_of_ne_of_ne hne.left hne.right])
    have hzc : z = y ∨ z = v := by
      by_contra hne; push Not at hne
      exact hz c hca (by rw [hφc, swap_apply_of_ne_of_ne hne.left hne.right])
    rcases hzb with h | h; · exact h
    rcases hzc with h' | h'; · exact h'
    exact absurd (h.symm.trans h') huv

private theorem common_moved_injective [DecidableEq α] (h3 : 3 ≤ ENat.card α)
    {φ : MulAut (Perm α)} (hφ : ∀ τ : Perm α, τ.IsSwap → (φ τ).IsSwap)
    {g : α → α} (hg : ∀ a x : α, x ≠ a → (φ (swap a x)) (g a) ≠ g a) : Function.Injective g := by
  intro a b hab; by_contra hne
  obtain ⟨c, hca, hcb⟩ := ENat.exists_ne_ne_of_three_le h3 a b
  set y := g a
  have hyb : (φ (swap a b)) y ≠ y := hg a b (Ne.symm hne)
  have hyc : (φ (swap a c)) y ≠ y := hg a c hca
  set u := (φ (swap a b)) y; set v := (φ (swap a c)) y
  have hφb := swap_eq_of_moved (hφ _ ⟨a, b, hne, rfl⟩) hyb
  have hφc := swap_eq_of_moved (hφ _ ⟨a, c, hca.symm, rfl⟩) hyc
  have huv : u ≠ v := fun heq ↦ by
    have h1 := congrArg (· a) (φ.injective (hφb.trans ((congrArg (swap y) heq).trans hφc.symm)))
    simp [hcb.symm] at h1
  have hbc : φ (swap b c) = swap u v := by
    rw [← swap_mul_swap_mul_swap hca hcb, swap_comm c a, map_mul, map_mul, hφb, hφc,
      swap_comm y v, swap_mul_swap_mul_swap hyc huv.symm]
  have hfix : (φ (swap b c)) y = y := by rw [hbc, swap_apply_of_ne_of_ne hyb.symm hyc.symm]
  exact hg b c hcb (hab.symm ▸ hfix)

private theorem surjective_of_map_swap [DecidableEq α] {φ : MulAut (Perm α)} {g : α → α}
    (hφ : ∀ a b : α, φ (swap a b) = swap (g a) (g b)) : Function.Surjective g := by
  have hg : Function.Injective g := fun a b h ↦
    swap_eq_one_iff.mp (φ.injective (by rw [hφ, h, swap_self, ← Perm.one_def, map_one]))
  rcases finite_or_infinite α with _ | _
  · exact Finite.injective_iff_surjective.mp hg
  · intro y; by_contra hy; push Not at hy
    let τ : Perm α := φ.symm (swap y (g y))
    have hfix : ∀ b : α, b ≠ y → τ b = b := fun b hby ↦ by
      have hcomm : ∀ c : α, c ≠ y → swap (τ b) (τ c) = swap b c := fun c hcy ↦ by
        have hd : Commute (swap y (g y)) (swap (g b) (g c)) := Perm.Disjoint.commute fun x ↦ by
          by_cases h1 : x = y
          · exact Or.inr (swap_apply_of_ne_of_ne (h1 ▸ (hy b).symm) (h1 ▸ (hy c).symm))
          · by_cases h2 : x = g y
            · exact Or.inr (swap_apply_of_ne_of_ne (h2 ▸ hg.ne hby.symm) (h2 ▸ hg.ne hcy.symm))
            · exact Or.inl (swap_apply_of_ne_of_ne h1 h2)
        have hc : Commute τ (swap b c) := by simpa [τ, ← hφ b c] using hd.map φ.symm
        rw [swap_apply_apply, hc.eq, mul_inv_cancel_right]
      obtain ⟨c₁, hc₁⟩ := (Set.infinite_univ.sdiff (Set.toFinite ({y, b} : Set α))).nonempty
      obtain ⟨c₂, hc₂⟩ := (Set.infinite_univ.sdiff (Set.toFinite ({y, b, c₁} : Set α))).nonempty
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hc₁ hc₂
      have h1 := swap_mem_pair_of_swap_eq (τ.injective.ne (Ne.symm hc₁.right)) (hcomm c₁ hc₁.left)
      have h2 := swap_mem_pair_of_swap_eq (τ.injective.ne (Ne.symm hc₂.right.left))
        (hcomm c₂ hc₂.left)
      rcases h1 with h | h; · exact h
      rcases h2 with h' | h'; · exact h'
      exact absurd (h.symm.trans h') (Ne.symm hc₂.right.right)
    have hτ1 : τ = 1 := Equiv.ext fun x ↦ by
      rcases eq_or_ne x y with rfl | hxy
      · by_contra hne; exact hne (τ.injective (hfix (τ x) hne))
      · exact hfix x hxy
    exact (hy y).symm (swap_eq_one_iff.mp (by simpa [τ] using congrArg φ hτ1))

private theorem eq_conj_of_map_swap [DecidableEq α] {φ : MulAut (Perm α)} {σ : Perm α}
    (hφ : ∀ a b : α, φ (swap a b) = swap (σ a) (σ b)) : φ = MulAut.conj σ := by
  by_cases h3 : 3 ≤ ENat.card α
  · refine MulEquiv.ext fun ρ ↦ Equiv.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ := σ.surjective x
    suffices (φ ρ) (σ a) = σ (ρ a) by
      simpa [MulAut.conj_apply, Perm.mul_apply, Perm.inv_def] using this
    obtain ⟨b, hba, -⟩ := ENat.exists_ne_ne_of_three_le h3 a a
    obtain ⟨c, hca, hcb⟩ := ENat.exists_ne_ne_of_three_le h3 a b
    have hsw : ∀ u : α, u ≠ a →
        swap ((φ ρ) (σ a)) ((φ ρ) (σ u)) = swap (σ (ρ a)) (σ (ρ u)) := fun u _ ↦ by
      rw [swap_apply_apply, ← hφ a u, ← map_inv, ← map_mul, ← map_mul, ← swap_apply_apply, hφ]
    have h1 := swap_mem_pair_of_swap_eq (((φ ρ).injective.comp σ.injective).ne hba.symm) (hsw b hba)
    have h2 := swap_mem_pair_of_swap_eq (((φ ρ).injective.comp σ.injective).ne hca.symm) (hsw c hca)
    rcases h1 with h | h; · exact h
    rcases h2 with h' | h'; · exact h'
    exact absurd (h.symm.trans h') ((σ.injective.comp ρ.injective).ne hcb.symm)
  · have : Finite α := ENat.card_lt_top.mp ((lt_of_not_ge h3).trans (by decide))
    let : Fintype α := Fintype.ofFinite α
    have hle : Fintype.card α ≤ 2 := by
      have : (Fintype.card α : ENat) < 3 := by
        simpa [ENat.card_eq_coe_fintype_card] using lt_of_not_ge h3
      exact_mod_cast ENat.lt_natCast_add_one_iff.mp this
    refine MulEquiv.ext fun ρ ↦ ?_
    by_cases h1 : ρ = 1; · simp [h1]
    obtain ⟨a, ha⟩ : ∃ a : α, ρ a ≠ a := by
      by_contra h; push Not at h; exact h1 (Equiv.ext h)
    have hpair : ∀ x : α, x = a ∨ x = ρ a := fun x ↦ by
      by_contra hne; push Not at hne
      have h3c : ({a, ρ a, x} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hne.right]
        · simp [ha.symm, Ne.symm hne.left]
      have := h3c ▸ Finset.card_le_univ ({a, ρ a, x} : Finset α); omega
    have hsq : ρ (ρ a) = a := (hpair (ρ (ρ a))).resolve_right fun h ↦ ha (ρ.injective h)
    have hρ : ρ = swap a (ρ a) := Equiv.ext fun x ↦
      (hpair x).elim (by rintro rfl; simp) (by rintro rfl; simp [hsq])
    rw [hρ, hφ, MulAut.conj_apply, ← swap_apply_apply]

private theorem mulAut_perm_fin_two_eq_one (φ : MulAut (Perm (Fin 2))) : φ = 1 :=
  MulEquiv.ext fun σ ↦ by
    have h2 : ∀ y : Perm (Fin 2), y = 1 ∨ y = swap 0 1 := by decide
    rcases h2 σ with rfl | rfl; · exact map_one φ
    exact (h2 _).resolve_left fun h ↦ absurd (φ.injective (h.trans (map_one φ).symm)) (by decide)

/-- Every automorphism of `Equiv.Perm α` that sends transpositions to transpositions is inner. -/
theorem exists_conj_of_maps_isSwap [DecidableEq α] {φ : MulAut (Perm α)}
    (hφ : ∀ τ : Perm α, τ.IsSwap → (φ τ).IsSwap) : ∃ σ : Perm α, φ = MulAut.conj σ := by
  by_cases h3 : 3 ≤ ENat.card α
  · choose g hg using fun a ↦ (existsUnique_common_moved h3 hφ a).exists
    have hginj : Function.Injective g := common_moved_injective h3 hφ hg
    have hφs : ∀ a b : α, φ (swap a b) = swap (g a) (g b) := fun a b ↦ by
      rcases eq_or_ne a b with rfl | hab; · simp [← Perm.one_def]
      exact swap_eq_of_moved_ne (hφ _ ⟨a, b, hab, rfl⟩) (hginj.ne hab) (hg a b hab.symm)
        (by rw [swap_comm]; exact hg b a hab)
    let σ : Perm α := ofBijective g ⟨hginj, surjective_of_map_swap hφs⟩
    exact ⟨σ, eq_conj_of_map_swap hφs⟩
  · have : Finite α := ENat.card_lt_top.mp ((lt_of_not_ge h3).trans (by decide))
    let : Fintype α := Fintype.ofFinite α
    by_cases h2 : Fintype.card α = 2
    · let e := (Fintype.equivFinOfCardEq h2).permCongrHom
      exact ⟨1, MulEquiv.ext fun τ ↦ by
        simpa [MulAut.congr_apply] using congrArg (fun ψ : MulAut _ ↦ e.symm (ψ (e τ)))
          (mulAut_perm_fin_two_eq_one (MulAut.congr e φ))⟩
    · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by
        have : (Fintype.card α : ENat) < 3 := by
          simpa [ENat.card_eq_coe_fintype_card] using lt_of_not_ge h3
        have : Fintype.card α < 3 := by exact_mod_cast this
        omega)
      exact ⟨1, by ext σ x; exact Subsingleton.elim _ _⟩

end SwapPreserving

section InvolutionCounting

private theorem mul_factorial_lt_of_four_le (m k : ℕ) (hk : 4 ≤ k) :
    m.factorial * 2 ^ k * k.factorial < 2 * (m + 2 * k - 2).factorial := by
  have hbase : 2 ^ k * k.factorial < 2 * (2 * k - 2).factorial := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have h7 : 7 ≤ 2 * k - 1 := by omega
      have hfac : (2 * (k + 1) - 2).factorial = (2 * k) * (2 * k - 1) * (2 * k - 2).factorial := by
        rw [show 2 * (k + 1) - 2 = (2 * k - 2) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ,
          show 2 * k - 2 + 1 = 2 * k - 1 by omega, show 2 * k - 1 + 1 = 2 * k by omega]; ring
      have hlt : 2 * (k + 1) * (2 ^ k * k.factorial) <
          (2 * k) * (2 * k - 1) * (2 * (2 * k - 2).factorial) :=
        (Nat.mul_lt_mul_of_pos_left ih (by omega)).trans_le (Nat.mul_le_mul_right _ (by nlinarith))
      rw [pow_succ, Nat.factorial_succ, hfac]; linarith
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    have hfac : (m + 1 + 2 * k - 2).factorial = (m + 2 * k - 1) * (m + 2 * k - 2).factorial := by
      rw [show m + 1 + 2 * k - 2 = (m + 2 * k - 2) + 1 by omega, Nat.factorial_succ]; congr 1; omega
    have hlt : (m + 1) * (m.factorial * 2 ^ k * k.factorial) <
        (m + 2 * k - 1) * (2 * (m + 2 * k - 2).factorial) :=
      (Nat.mul_lt_mul_of_pos_left ih (by omega)).trans_le (Nat.mul_le_mul_right _ (by omega))
    rw [Nat.factorial_succ, hfac]; linarith

private theorem involution_centralizer_eq_imp {m k : ℕ} (hk1 : 1 ≤ k) (hm6 : m + 2 * k ≠ 6)
    (heq : (m + 2 * k - 2).factorial * 2 = m.factorial * 2 ^ k * k.factorial) : k = 1 := by
  rcases eq_or_ne k 1 with rfl | h1; · rfl
  rcases eq_or_ne k 2 with rfl | h2
  · have hmul : (m + 2) * (m + 1) = 4 := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) (by
      have h0 : (m + 2).factorial = m.factorial * 4 := by simpa using heq
      rw [Nat.factorial_succ, Nat.factorial_succ] at h0; linarith)
    rcases (by omega : m = 0 ∨ 1 ≤ m) with hm0 | hm1 <;> nlinarith
  rcases eq_or_ne k 3 with rfl | h3
  · have hmul : (m + 4) * (m + 3) * (m + 2) * (m + 1) = 24 :=
      Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) (by
        have h0 : (m + 4).factorial * 2 = m.factorial * 8 * Nat.factorial 3 := by simpa using heq
        simp only [Nat.factorial] at h0; linarith)
    have hm1 : 1 ≤ m := by omega
    have : 20 ≤ (m + 4) * (m + 3) ∧ 6 ≤ (m + 2) * (m + 1) := ⟨by nlinarith, by nlinarith⟩
    nlinarith
  · have hlt := mul_factorial_lt_of_four_le m k (by omega); omega

/-- For a finite type `α` of cardinality different from `6`, every automorphism of `Equiv.Perm α`
maps transpositions to transpositions. -/
theorem maps_isSwap_of_card_ne_six {α : Type u} [Fintype α] [DecidableEq α]
    (h6 : Fintype.card α ≠ 6) (φ : MulAut (Perm α)) {τ : Perm α} (hτ : τ.IsSwap) :
    (φ τ).IsSwap := by
  have hord : orderOf (φ τ) = 2 := by rw [MulEquiv.orderOf_eq, hτ.orderOf]
  obtain ⟨m, hm⟩ := Perm.cycleType_prime_order (hord.symm ▸ Nat.prime_two)
  rw [hord] at hm; set k := m + 1
  have hkn : 2 * k ≤ Fintype.card α := by
    simpa [hm, Multiset.sum_replicate, mul_comm] using Perm.sum_cycleType_le (φ τ)
  have hiff : ∀ σ : Perm α, σ.cycleType = Multiset.replicate 1 2 ↔
      (φ σ).cycleType = Multiset.replicate k 2 := fun σ ↦ by
    rw [← hm, ← Perm.isConj_iff_cycleType_eq,
      show Multiset.replicate 1 2 = τ.cycleType from (Perm.isSwap_iff_cycleType.mp hτ).symm,
      ← Perm.isConj_iff_cycleType_eq]
    exact ⟨φ.toMonoidHom.map_isConj, fun hc ↦ by simpa using φ.symm.toMonoidHom.map_isConj hc⟩
  have hcard_eq : ({σ : Perm α | σ.cycleType = Multiset.replicate 1 2} : Finset _).card =
      ({σ : Perm α | σ.cycleType = Multiset.replicate k 2} : Finset _).card :=
    Finset.card_bij (fun σ _ ↦ φ σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hiff σ).mp (Finset.mem_filter.mp hσ).right⟩)
      (fun _ _ _ _ h ↦ φ.injective h)
      (fun σ hσ ↦ ⟨φ.symm σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hiff (φ.symm σ)).mpr (by simpa using (Finset.mem_filter.mp hσ).right)⟩,
        φ.apply_symm_apply σ⟩)
  have hmul : ∀ r : ℕ, 1 ≤ r → 2 * r ≤ Fintype.card α →
      ({σ : Perm α | σ.cycleType = Multiset.replicate r 2} : Finset _).card *
        ((Fintype.card α - 2 * r).factorial * 2 ^ r * r.factorial) =
        (Fintype.card α).factorial := fun r hr hrn ↦ by
    have h := Perm.card_of_cycleType_mul_eq α (Multiset.replicate r 2)
    have hto : (Multiset.replicate r 2).toFinset = {2} := by
      simp [Multiset.toFinset_replicate, show r ≠ 0 by omega]
    simpa [hto, Multiset.sum_replicate, Multiset.prod_replicate, Multiset.count_replicate_self,
      Multiset.mem_replicate, mul_comm r 2, hrn] using h
  have heq : (Fintype.card α - 2 * k + 2 * k - 2).factorial * 2 =
      (Fintype.card α - 2 * k).factorial * 2 ^ k * k.factorial := by
    rw [Nat.sub_add_cancel hkn]
    simpa using Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr
        ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Perm.isSwap_iff_cycleType.mp hτ⟩⟩)
      ((hmul 1 le_rfl (by omega)).trans (hcard_eq ▸ hmul k (Nat.succ_pos m) hkn).symm)
  rw [Perm.isSwap_iff_cycleType, hm,
    involution_centralizer_eq_imp (k := k) (Nat.succ_pos m) (by omega) heq]; rfl

/-- **Hölder's theorem** for finite symmetric groups: `Equiv.Perm α` is complete whenever
`Fintype.card α ≠ 2` and `Fintype.card α ≠ 6`. -/
theorem isCompleteGroup_perm {α : Type u} [Fintype α] (h2 : Fintype.card α ≠ 2)
    (h6 : Fintype.card α ≠ 6) : IsCompleteGroup (Perm α) := by
  classical
  exact ⟨center_perm_eq_bot h2, fun φ ↦
    let ⟨σ, hσ⟩ := exists_conj_of_maps_isSwap (fun _ hτ ↦ maps_isSwap_of_card_ne_six h6 φ hτ)
    ⟨σ, hσ.symm⟩⟩

/-- **Hölder's theorem** on `Fin n`: `Equiv.Perm (Fin n)` is complete for all `n ∉ {2, 6}`. -/
theorem isCompleteGroup_perm_fin {n : ℕ} (h2 : n ≠ 2) (h6 : n ≠ 6) :
    IsCompleteGroup (Perm (Fin n)) := isCompleteGroup_perm (by simpa using h2) (by simpa using h6)

end InvolutionCounting

section OuterAutSix

private def synthemeFn (a : ZMod 5) : Option (ZMod 5) → Option (ZMod 5)
  | none => some a
  | some x => if x = a then none else some (2 * a - x)

private def syntheme (a : ZMod 5) : Perm (Option (ZMod 5)) :=
  ⟨synthemeFn a, synthemeFn a,
    (by decide : ∀ a : ZMod 5, ∀ u, synthemeFn a (synthemeFn a u) = u) a,
    (by decide : ∀ a : ZMod 5, ∀ u, synthemeFn a (synthemeFn a u) = u) a⟩

private def shiftFive : Perm (Option (ZMod 5)) :=
  ⟨Option.map (· + 1), Option.map (· - 1), fun u ↦ by cases u <;> simp, fun u ↦ by cases u <;> simp⟩

private def totalSix (u : Option (ZMod 5)) : Set (Perm (Option (ZMod 5))) :=
  Set.range fun a : ZMod 5 ↦ MulAut.conj (swap u none) (syntheme a)

private theorem totalSix_image_eq {g π : Perm (Option (ZMod 5))}
    (h : ∀ u, (∀ a : ZMod 5, ∃ b : ZMod 5, ∀ x, MulAut.conj g (MulAut.conj (swap u none)
        (syntheme a)) x = MulAut.conj (swap (π u) none) (syntheme b) x) ∧
      (∀ b : ZMod 5, ∃ a : ZMod 5, ∀ x, MulAut.conj g (MulAut.conj (swap u none)
        (syntheme a)) x = MulAut.conj (swap (π u) none) (syntheme b) x)) :
    ∀ u, (MulAut.conj g) '' totalSix u = totalSix (π u) := fun u ↦
  Set.ext fun _ ↦ ⟨fun ⟨_, ⟨a, rfl⟩, hσ⟩ ↦ let ⟨b, hb⟩ := (h u).left a
      ⟨b, (Equiv.ext hb).symm.trans hσ⟩,
    fun ⟨b, hb⟩ ↦ let ⟨a, ha⟩ := (h u).right b; ⟨_, ⟨a, rfl⟩, (Equiv.ext ha).trans hb⟩⟩

private theorem totalSix_injective : Function.Injective totalSix := fun u v huv ↦ by
  by_contra h
  obtain ⟨a, ha⟩ := (by decide : ∀ u v : Option (ZMod 5), u ≠ v → ∃ a : ZMod 5, ∀ b : ZMod 5,
    ∃ x, MulAut.conj (swap u none) (syntheme a) x ≠ MulAut.conj (swap v none) (syntheme b) x) u v h
  obtain ⟨b, hb⟩ : MulAut.conj (swap u none) (syntheme a) ∈ totalSix v := huv ▸ ⟨a, rfl⟩
  obtain ⟨x, hx⟩ := ha b; exact hx (congrArg (· x) hb.symm)

private def totalActionSubgroup : Subgroup (Perm (Option (ZMod 5))) where
  carrier := {g | ∃ π : Perm (Option (ZMod 5)), ∀ u, (MulAut.conj g) '' totalSix u = totalSix (π u)}
  one_mem' := ⟨1, fun _ ↦ by simp⟩
  mul_mem' := fun ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ ↦ ⟨π₁ * π₂, fun u ↦ by
    rw [map_mul, MulAut.coe_mul, Set.image_comp, hπ₂ u, hπ₁ (π₂ u)]; rfl⟩
  inv_mem' := fun ⟨π, hπ⟩ ↦ ⟨π⁻¹, fun u ↦ by
    have h1 := hπ (π⁻¹ u); rw [Perm.inv_def, π.apply_symm_apply] at h1
    rw [← h1, map_inv, ← Set.image_comp]; simp [Perm.inv_def]⟩

private theorem swap_zero_none_acts_totalSix :
    ∀ u, (MulAut.conj (swap (some 0) none)) '' totalSix u = totalSix (syntheme 0 u) :=
  totalSix_image_eq (by decide)

private theorem totalActionSubgroup_eq_top : totalActionSubgroup = ⊤ := by
  have hs : shiftFive ∈ totalActionSubgroup := ⟨shiftFive, totalSix_image_eq (by decide)⟩
  have hswap : ∀ a : ZMod 5, swap (some a) none ∈ totalActionSubgroup := fun a ↦ by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod 5) = a := ⟨a.val, ZMod.natCast_zmod_val a⟩
    induction k with
    | zero => exact ⟨syntheme 0, swap_zero_none_acts_totalSix⟩
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, show swap (some ((k : ZMod 5) + 1)) none =
        shiftFive * swap (some (k : ZMod 5)) none * shiftFive⁻¹ from Equiv.ext ((by decide :
          ∀ b : ZMod 5, ∀ u, swap (some (b + 1)) none u =
            (shiftFive * swap (some b) none * shiftFive⁻¹) u) k)]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hs ih) (Subgroup.inv_mem _ hs)
  rw [eq_top_iff, ← Perm.closure_isSwap, closure_le]; rintro _ ⟨u, v, huv, rfl⟩
  match u, v with
  | none, none => exact absurd rfl huv
  | none, some b => exact swap_comm (some b) none ▸ hswap b
  | some a, none => exact hswap a
  | some a, some b =>
    rw [show swap (some a) (some b) =
        swap (some a) none * swap (some b) none * swap (some a) none by
      rw [swap_comm (some a) none, swap_mul_swap_mul_swap (by simp) huv.symm]]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hswap a) (hswap b)) (hswap a)

private noncomputable def outerFunSix (g : Perm (Option (ZMod 5))) : Perm (Option (ZMod 5)) :=
  (totalActionSubgroup_eq_top.symm ▸ mem_top g : g ∈ totalActionSubgroup).choose

private theorem outerFunSix_spec (g : Perm (Option (ZMod 5))) (u : Option (ZMod 5)) :
    (MulAut.conj g) '' totalSix u = totalSix (outerFunSix g u) :=
  (totalActionSubgroup_eq_top.symm ▸ mem_top g : g ∈ totalActionSubgroup).choose_spec u

private noncomputable def outerHomSix : Perm (Option (ZMod 5)) →* Perm (Option (ZMod 5)) where
  toFun := outerFunSix
  map_one' := Equiv.ext fun u ↦ totalSix_injective (by simpa using (outerFunSix_spec 1 u).symm)
  map_mul' g₁ g₂ := Equiv.ext fun u ↦ totalSix_injective <| by
    rw [← outerFunSix_spec (g₁ * g₂) u, map_mul, MulAut.coe_mul, Set.image_comp,
      outerFunSix_spec g₂ u, outerFunSix_spec g₁]; rfl

private theorem outerHomSix_injective : Function.Injective outerHomSix := by
  rw [← MonoidHom.ker_eq_bot_iff]
  have hinter_eq : ∀ a : ZMod 5, totalSix none ∩ totalSix (some a) = {syntheme a} := fun a ↦ by
    have hnone : totalSix none = Set.range syntheme := by ext σ; simp [totalSix, ← Perm.one_def]
    ext σ; rw [Set.mem_inter_iff, hnone, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨c, hc⟩, ⟨b, hb⟩⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨a, rfl⟩, ⟨a, Equiv.ext
      ((by decide : ∀ a : ZMod 5, ∀ x, MulAut.conj (swap (some a) none) (syntheme a) x =
        syntheme a x) a)⟩⟩⟩
    rw [← hc, (by decide : ∀ a b c : ZMod 5, (∀ x, MulAut.conj (swap (some a) none) (syntheme b) x =
      syntheme c x) → c = a) a b c fun x ↦ congrArg (· x) (hb.trans hc.symm)]
  refine (eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  have hfix : ∀ u, (MulAut.conj g) '' totalSix u = totalSix u := fun u ↦ by
    have h1 : outerFunSix g = 1 := hg; simpa [h1] using outerFunSix_spec g u
  have hmul : ∀ a : ZMod 5, g * syntheme a = syntheme a * g := fun a ↦ by
    have hi : (MulAut.conj g) '' (totalSix none ∩ totalSix (some a)) = {syntheme a} := by
      rw [Set.image_inter (MulAut.conj g).injective, hfix none, hfix (some a), hinter_eq]
    rw [hinter_eq, Set.image_singleton, Set.singleton_eq_singleton_iff] at hi
    exact mul_inv_eq_iff_eq_mul.mp hi
  have hgnone : g none = none := by
    cases h : g none with
    | none => rfl
    | some b =>
      have hgs : ∀ a : ZMod 5, g (some a) = syntheme a (some b) := fun a ↦ by
        simpa [Perm.mul_apply, h, syntheme, synthemeFn] using congrArg (· none) (hmul a)
      have hc := congrArg (· (some b)) (hmul (b + 1))
      simp only [Perm.mul_apply, (by decide : ∀ b : ZMod 5, syntheme (b + 1) (some b) =
        some (b + 2)) b, hgs] at hc
      exact absurd hc ((by decide : ∀ b : ZMod 5,
        syntheme (b + 2) (some b) ≠ syntheme (b + 1) (syntheme b (some b))) b)
  exact Equiv.ext fun u ↦ by
    cases u with
    | none => exact hgnone
    | some a =>
      simpa [Perm.mul_apply, hgnone, syntheme, synthemeFn] using congrArg (· none) (hmul a)

/-- `Equiv.Perm α` is not complete when `Fintype.card α = 6`, witnessed by the outer automorphism
acting on the six synthematic totals (`1`-factorizations of `K₆`). -/
theorem not_isCompleteGroup_perm_of_card_eq_six {α : Type u} [Fintype α]
    (h6 : Fintype.card α = 6) : ¬ IsCompleteGroup (Perm α) := by
  rw [← (Fintype.equivOfCardEq (by rw [h6]; decide) :
    Option (ZMod 5) ≃ α).permCongrHom.isCompleteGroup_congr]
  intro hcomp
  obtain ⟨σ, hσ⟩ := hcomp.surjective_conj (MulEquiv.ofBijective outerHomSix
    (Finite.injective_iff_bijective.mp outerHomSix_injective))
  have hval : outerFunSix (swap (some 0) none) = syntheme 0 := Equiv.ext fun u ↦
    totalSix_injective ((outerFunSix_spec _ u).symm.trans (swap_zero_none_acts_totalSix u))
  have hswap : syntheme 0 = swap (σ (some 0)) (σ none) := by
    rw [← hval, swap_apply_apply]; exact (MulEquiv.ext_iff.mp hσ _).symm
  obtain ⟨x, hx⟩ := (by decide : ∀ u v : Option (ZMod 5), ∃ x, syntheme 0 x ≠ swap u v x) _ _
  exact hx (congrArg (· x) hswap)

/-- **Complete classification of finite complete symmetric groups.** `Equiv.Perm α` is complete
if and only if `Fintype.card α ≠ 2` and `Fintype.card α ≠ 6`. -/
theorem isCompleteGroup_perm_iff {α : Type u} [Fintype α] :
    IsCompleteGroup (Perm α) ↔ Fintype.card α ≠ 2 ∧ Fintype.card α ≠ 6 :=
  ⟨fun h ↦ ⟨fun h2 ↦ not_isCompleteGroup_perm_of_card_eq_two h2 h,
      fun h6 ↦ not_isCompleteGroup_perm_of_card_eq_six h6 h⟩,
    fun ⟨h2, h6⟩ ↦ isCompleteGroup_perm h2 h6⟩

/-- `Equiv.Perm (Fin n)` is complete if and only if `n ≠ 2` and `n ≠ 6`. -/
theorem isCompleteGroup_perm_fin_iff (n : ℕ) :
    IsCompleteGroup (Perm (Fin n)) ↔ n ≠ 2 ∧ n ≠ 6 := by
  simpa using isCompleteGroup_perm_iff (α := Fin n)

end OuterAutSix

section AlternatingAndChecks

private theorem exists_ne_triple {α : Type u} [Fintype α] (h : 4 ≤ Fintype.card α) (a b c : α) :
    ∃ d : α, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  classical
  obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b, c}) (t := Finset.univ)
    (by have := Finset.card_insert_le a {b, c}; have := Finset.card_le_two (a := b) (b := c)
        rw [Finset.card_univ]; omega)
  exact ⟨d, by simpa [not_or] using hd⟩

/-- The centralizer of `alternatingGroup α` in `Equiv.Perm α` is trivial for `4 ≤ card α`. -/
theorem centralizer_alternatingGroup_eq_bot {α : Type u} [Fintype α] [DecidableEq α]
    (h4 : 4 ≤ Fintype.card α) : centralizer (alternatingGroup α : Set (Perm α)) = ⊥ :=
  (eq_bot_iff_forall _).mpr fun σ hσ ↦ Perm.ext fun a ↦ by
    change σ a = a; by_contra hne
    obtain ⟨c, hca, hcb⟩ := ENat.exists_ne_ne_of_three_le
      (by simpa [ENat.card_eq_coe_fintype_card] using show 3 ≤ Fintype.card α by omega) a (σ a)
    obtain ⟨d, hda, hdb, hdc⟩ := exists_ne_triple h4 a (σ a) c
    have heval := congrArg (· a) (mem_centralizer_iff.mp hσ _
      (Perm.mul_mem_alternatingGroup_of_isSwap ⟨σ a, c, hcb.symm, rfl⟩ ⟨c, d, hdc.symm, rfl⟩)).symm
    simp only [Perm.mul_apply] at heval
    rw [swap_apply_of_ne_of_ne hca.symm hda.symm, swap_apply_of_ne_of_ne (Ne.symm hne) hca.symm,
      swap_apply_of_ne_of_ne hcb.symm hdb.symm, swap_apply_left] at heval
    exact hcb heval.symm

/-- `alternatingGroup α` is not complete whenever `3 ≤ Fintype.card α`. -/
theorem not_isCompleteGroup_alternatingGroup {α : Type u} [Fintype α] [DecidableEq α]
    (h3 : 3 ≤ Fintype.card α) : ¬ IsCompleteGroup (alternatingGroup α) := by
  by_cases h4 : 4 ≤ Fintype.card α
  · intro hcomp
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    obtain ⟨g, hmem⟩ := hcomp.exists_mul_mem_centralizer (swap a b)
    have hsign : Perm.sign (swap a b) = 1 := by
      rw [← inv_mul_eq_one.mp (mem_bot.mp
        (centralizer_alternatingGroup_eq_bot h4 ▸ hmem : (g : Perm α)⁻¹ * swap a b ∈ ⊥))]
      exact Perm.mem_alternatingGroup.mp g.prop
    rw [Perm.sign_swap hab] at hsign
    exact absurd hsign (by decide)
  · have : IsMulCommutative (alternatingGroup α) :=
      alternatingGroup.isMulCommutative_of_card_le_three (by rw [Nat.card_eq_fintype_card]; omega)
    have : Nontrivial (alternatingGroup α) :=
      alternatingGroup.nontrivial_of_three_le_card (by rw [Nat.card_eq_fintype_card]; exact h3)
    exact isCompleteGroup_iff_subsingleton_of_isMulCommutative.not.mpr (not_subsingleton _)

/-- `alternatingGroup α` is complete if and only if `Fintype.card α ≤ 2`. -/
theorem isCompleteGroup_alternatingGroup_iff {α : Type u} [Fintype α] [DecidableEq α] :
    IsCompleteGroup (alternatingGroup α) ↔ Fintype.card α ≤ 2 :=
  ⟨fun h ↦ by by_contra hlt; exact not_isCompleteGroup_alternatingGroup (by omega) h, fun hle ↦ by
    have hb : alternatingGroup α = ⊥ :=
      alternatingGroup.eq_bot_of_card_le_two (by rwa [Nat.card_eq_fintype_card])
    have : Subsingleton (alternatingGroup α) := ⟨fun x y ↦ Subtype.ext <|
      (mem_bot.mp (hb ▸ x.prop : (x : Perm α) ∈ ⊥)).trans
        (mem_bot.mp (hb ▸ y.prop : (y : Perm α) ∈ ⊥)).symm⟩
    exact isCompleteGroup_of_subsingleton⟩

/-- `alternatingGroup (Fin n)` is complete if and only if `n ≤ 2`. -/
theorem isCompleteGroup_alternatingGroup_fin_iff (n : ℕ) :
    IsCompleteGroup (alternatingGroup (Fin n)) ↔ n ≤ 2 := by
  simpa using isCompleteGroup_alternatingGroup_iff (α := Fin n)

/-- `S₀` is complete. -/
theorem isCompleteGroup_perm_fin_zero : IsCompleteGroup (Perm (Fin 0)) :=
  isCompleteGroup_perm_fin (by decide) (by decide)
/-- `S₁` is complete. -/
theorem isCompleteGroup_perm_fin_one : IsCompleteGroup (Perm (Fin 1)) :=
  isCompleteGroup_perm_fin (by decide) (by decide)
/-- `S₂` is not complete. -/
theorem not_isCompleteGroup_perm_fin_two : ¬ IsCompleteGroup (Perm (Fin 2)) :=
  not_isCompleteGroup_perm_of_card_eq_two (Fintype.card_fin 2)
/-- `S₃` is complete. -/
theorem isCompleteGroup_perm_fin_three : IsCompleteGroup (Perm (Fin 3)) :=
  isCompleteGroup_perm_fin (by decide) (by decide)
/-- `S₄` is complete. -/
theorem isCompleteGroup_perm_fin_four : IsCompleteGroup (Perm (Fin 4)) :=
  isCompleteGroup_perm_fin (by decide) (by decide)
/-- `S₅` is complete. -/
theorem isCompleteGroup_perm_fin_five : IsCompleteGroup (Perm (Fin 5)) :=
  isCompleteGroup_perm_fin (by decide) (by decide)
/-- `S₆` is not complete. -/
theorem not_isCompleteGroup_perm_fin_six : ¬ IsCompleteGroup (Perm (Fin 6)) :=
  not_isCompleteGroup_perm_of_card_eq_six (Fintype.card_fin 6)
/-- `A₅` is not complete, even though it has trivial centre (`alternatingGroup.center_eq_bot`). -/
theorem not_isCompleteGroup_alternatingGroup_fin_five :
    ¬ IsCompleteGroup (alternatingGroup (Fin 5)) := not_isCompleteGroup_alternatingGroup (by decide)

end AlternatingAndChecks

section NonClosure

/-- The direct square `G × G` of any nontrivial group `G` is never complete, because the factor
swap `MulEquiv.prodComm` is an outer automorphism. -/
theorem not_isCompleteGroup_prod_self_of_nontrivial {G : Type u} [Group G] [Nontrivial G] :
    ¬ IsCompleteGroup (G × G) := fun hcomp ↦ by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨⟨x, y⟩, hxy⟩ := hcomp.surjective_conj (MulEquiv.prodComm : G × G ≃* G × G)
  exact hg <| by
    simpa [MulAut.conj_apply] using (congrArg (fun φ : MulAut (G × G) ↦ (φ (g, 1)).snd) hxy).symm

/-- `S₃ × S₃` is not complete, even though `S₃` is complete. -/
theorem not_isCompleteGroup_perm_fin_three_prod_self :
    ¬ IsCompleteGroup (Perm (Fin 3) × Perm (Fin 3)) := not_isCompleteGroup_prod_self_of_nontrivial

/-- Completeness is not closed under normal subgroups (`A₃ ⊴ S₃`). -/
theorem exists_normal_subgroup_not_isCompleteGroup :
    ∃ (G : Type) (_ : Group G) (N : Subgroup G),
      IsCompleteGroup G ∧ N.Normal ∧ ¬ IsCompleteGroup N :=
  ⟨Perm (Fin 3), inferInstance, alternatingGroup (Fin 3), isCompleteGroup_perm_fin_three,
    inferInstance, not_isCompleteGroup_alternatingGroup (by decide)⟩

/-- Completeness is not closed under subgroups (`A₃ ≤ S₃`). -/
theorem exists_subgroup_not_isCompleteGroup :
    ∃ (G : Type) (_ : Group G) (H : Subgroup G), IsCompleteGroup G ∧ ¬ IsCompleteGroup H :=
  ⟨Perm (Fin 3), inferInstance, alternatingGroup (Fin 3),
    isCompleteGroup_perm_fin_three, not_isCompleteGroup_alternatingGroup (by decide)⟩

/-- Completeness is not closed under quotients (`S₃ ⧸ A₃ ≃* C₂`). -/
theorem exists_quotient_not_isCompleteGroup :
    ∃ (G : Type) (_ : Group G) (N : Subgroup G) (_ : N.Normal),
      IsCompleteGroup G ∧ ¬ IsCompleteGroup (G ⧸ N) := by
  refine ⟨Perm (Fin 3), inferInstance, alternatingGroup (Fin 3), inferInstance,
    isCompleteGroup_perm_fin_three, ?_⟩
  rw [((QuotientGroup.quotientMulEquivOfEq alternatingGroup_eq_sign_ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ fun u ↦ (Int.units_eq_one_or u).elim
      (fun h ↦ ⟨1, h ▸ map_one _⟩) fun h ↦ ⟨swap 0 1, h ▸ Perm.sign_swap (by decide)⟩)
    ).isCompleteGroup_congr, isCompleteGroup_iff_subsingleton_of_isMulCommutative]
  exact fun _ ↦ absurd (Subsingleton.elim (1 : ℤˣ) (-1)) (by decide)

/-- Completeness is not closed under direct products (`S₃ × S₃`). -/
theorem exists_prod_not_isCompleteGroup :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      IsCompleteGroup G ∧ IsCompleteGroup H ∧ ¬ IsCompleteGroup (G × H) :=
  ⟨Perm (Fin 3), Perm (Fin 3), inferInstance, inferInstance, isCompleteGroup_perm_fin_three,
    isCompleteGroup_perm_fin_three, not_isCompleteGroup_perm_fin_three_prod_self⟩

/-- Completeness is not closed under group extensions (`S₃ ⊴ S₃ × S₃` with quotient `S₃`). -/
theorem exists_extension_not_isCompleteGroup :
    ∃ (G : Type) (_ : Group G) (N : Subgroup G) (_ : N.Normal),
      IsCompleteGroup N ∧ IsCompleteGroup (G ⧸ N) ∧ ¬ IsCompleteGroup G := by
  let S := Perm (Fin 3)
  let N : Subgroup (S × S) := Subgroup.fst S S
  have hN : N.Normal := MonoidHom.normal_ker (MonoidHom.snd S S)
  refine ⟨S × S, inferInstance, N, hN, ?_, ?_, not_isCompleteGroup_perm_fin_three_prod_self⟩
  · exact (Subgroup.fstEquiv S S).isCompleteGroup_congr.mpr isCompleteGroup_perm_fin_three
  · exact ((QuotientGroup.quotientMulEquivOfEq (show N = (MonoidHom.snd S S).ker from rfl)).trans
      (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd S S)
        Prod.snd_surjective)).isCompleteGroup_congr.mpr isCompleteGroup_perm_fin_three

end NonClosure

section Sharpness

-- Trivial centre alone does not imply completeness (`A₅`).
example : center (alternatingGroup (Fin 5)) = ⊥ ∧
    ¬ IsCompleteGroup (alternatingGroup (Fin 5)) :=
  ⟨alternatingGroup.center_eq_bot (by simp), not_isCompleteGroup_alternatingGroup_fin_five⟩

-- Surjectivity of `MulAut.conj` alone does not imply completeness (`S₂`).
example : Function.Surjective (MulAut.conj : Perm (Fin 2) →* MulAut (Perm (Fin 2))) ∧
    ¬ IsCompleteGroup (Perm (Fin 2)) :=
  ⟨fun φ ↦ ⟨1, by rw [map_one, mulAut_perm_fin_two_eq_one φ]⟩, not_isCompleteGroup_perm_fin_two⟩

-- Normality of `N` is necessary in `IsCompleteGroup.sup_centralizer_eq_top` (`S₃ ≤ S₄`).
example : ∃ N : Subgroup (Perm (Fin 4)),
    IsCompleteGroup N ∧ N ⊔ centralizer (N : Set (Perm (Fin 4))) ≠ ⊤ := by
  let f : Perm {x : Fin 4 // x ≠ 3} →* Perm (Fin 4) := Perm.ofSubtype
  have hcard : Fintype.card {x : Fin 4 // x ≠ 3} = 3 := by
    rw [Fintype.card_subtype]; simp [Finset.filter_ne']
  refine ⟨f.range, (MonoidHom.ofInjective Perm.ofSubtype_injective).isCompleteGroup_congr.mp
      (isCompleteGroup_perm (by omega) (by omega)), fun htop ↦ ?_⟩
  have hcent : centralizer (f.range : Set (Perm (Fin 4))) ≤
      MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4) := fun σ hσ ↦ by
    have hc1 := congrArg (· (3 : Fin 4)) (mem_centralizer_iff.mp hσ (swap 0 1)
      ⟨swap ⟨0, by decide⟩ ⟨1, by decide⟩, by ext x; fin_cases x <;> decide⟩)
    have hc2 := congrArg (· (3 : Fin 4)) (mem_centralizer_iff.mp hσ (swap 1 2)
      ⟨swap ⟨1, by decide⟩ ⟨2, by decide⟩, by ext x; fin_cases x <;> decide⟩)
    simp only [Perm.mul_apply, show swap (0 : Fin 4) 1 3 = 3 by decide,
      show swap (1 : Fin 4) 2 3 = 3 by decide] at hc1 hc2
    exact (by decide : ∀ x : Fin 4, swap 0 1 x = x → swap 1 2 x = x → x = 3) (σ 3) hc1 hc2
  have h3 : (swap (0 : Fin 4) 3) 3 = 3 := sup_le (a := f.range)
    (fun _ ⟨σ, hσ⟩ ↦ hσ ▸ Perm.ofSubtype_apply_of_not_mem σ (by simp)) hcent (htop ▸ mem_top _)
  simp at h3

end Sharpness

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete groups and Hölder's theorem

A group `G` is **complete** (`TauCeti.IsCompleteGroup G`) when `Subgroup.center G = ⊥` and
`MulAut.conj : G →* MulAut G` is surjective (giving `G ≃* MulAut G` via
`TauCeti.IsCompleteGroup.conjEquiv`). Every complete normal subgroup `N ⊴ G` splits as a direct
factor `N × Subgroup.centralizer (N : Set G) ≃* G` (`TauCeti.IsCompleteGroup.prodCentralizerEquiv`).

Our main theorem is **Hölder's theorem** (`TauCeti.isCompleteGroup_perm`,
`TauCeti.isCompleteGroup_perm_fin`) and its full classification (`TauCeti.isCompleteGroup_perm_iff`,
`TauCeti.isCompleteGroup_perm_fin_iff`): `Equiv.Perm α` is complete iff `Fintype.card α ∉ {2, 6}`.
We also classify complete alternating groups (`TauCeti.isCompleteGroup_alternatingGroup_iff`) and
record non-closure under subgroups, normal subgroups, quotients, products, and extensions.

## References

* B. Huppert, *Endliche Gruppen I*, Springer (1967), Kapitel II, Section 5, pp. 173–177.
* J. S. Milne, *Group Theory*, Version 3.13 (2013), Definition 3.3 and Example 3.4(a), p. 44.
-/

public section

universe u v

open Equiv Subgroup

namespace TauCeti

section Basic

variable {G : Type u} [Group G] {H : Type v} [Group H]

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
    IsCompleteGroup G ↔ Function.Bijective (MulAut.conj : G →* MulAut G) := by
  have hker : (MulAut.conj : G →* MulAut G).ker = center G := by
    ext g; simp only [MonoidHom.mem_ker, MulEquiv.ext_iff, MulAut.conj_apply, MulAut.one_apply,
      mem_center_iff, mul_inv_eq_iff_eq_mul]
    exact forall_congr' fun _ ↦ eq_comm
  rw [isCompleteGroup_def, Function.Bijective, ← MonoidHom.ker_eq_bot_iff, hker]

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

/-- Completeness transfers along a group isomorphism. -/
theorem IsCompleteGroup.of_mulEquiv (h : IsCompleteGroup G) (e : G ≃* H) : IsCompleteGroup H := by
  rw [isCompleteGroup_iff_bijective_conj] at h ⊢
  have hc : (MulAut.conj : H →* MulAut H) = (MulAut.congr e : MulAut G → MulAut H) ∘
      (MulAut.conj : G → MulAut G) ∘ e.symm := by ext y x; simp [MulAut.congr_apply]
  exact hc ▸ (MulAut.congr e).bijective.comp (h.comp e.symm.bijective)

/-- Completeness is invariant under group isomorphism. -/
theorem _root_.MulEquiv.isCompleteGroup_congr (e : G ≃* H) :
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

private theorem inv_mul_mem_centralizer {S : Set G} {n g : G}
    (h : ∀ x ∈ S, n * x * n⁻¹ = g * x * g⁻¹) : n⁻¹ * g ∈ centralizer S :=
  mem_centralizer_iff.mpr fun x hx ↦ by simpa [mul_assoc] using congrArg (n⁻¹ * · * g) (h x hx)

/-- A complete subgroup intersects its centralizer trivially. -/
theorem IsCompleteGroup.inf_centralizer_eq_bot {N : Subgroup G} (hN : IsCompleteGroup N) :
    N ⊓ centralizer (N : Set G) = ⊥ :=
  (eq_bot_iff_forall _).mpr fun x hx ↦ congrArg Subtype.val <| mem_bot.mp <|
    (hN.center_eq_bot ▸ (mem_center_iff.mpr fun y ↦ Subtype.ext
      (mem_centralizer_iff.mp hx.right y.val y.prop) : (⟨x, hx.left⟩ : N) ∈ center N) :
      (⟨x, hx.left⟩ : N) ∈ ⊥)

/-- A complete subgroup is disjoint from its centralizer. -/
theorem IsCompleteGroup.disjoint_centralizer {N : Subgroup G} (hN : IsCompleteGroup N) :
    Disjoint N (centralizer (N : Set G)) := disjoint_iff.mpr hN.inf_centralizer_eq_bot

/-- Every element of a group with a complete normal subgroup `N` differs from an element of `N`
by an element centralizing `N`. -/
theorem IsCompleteGroup.exists_mul_mem_centralizer {N : Subgroup G} [N.Normal]
    (hN : IsCompleteGroup N) (g : G) : ∃ n : N, (n : G)⁻¹ * g ∈ centralizer (N : Set G) :=
  let ⟨n, hn⟩ := hN.surjective_conj (N.normalizerMonoidHom ⟨g, N.normalizer_eq_top ▸ mem_top g⟩)
  ⟨n, inv_mul_mem_centralizer fun x hx ↦ congrArg Subtype.val (MulEquiv.ext_iff.mp hn ⟨x, hx⟩)⟩

/-- A complete normal subgroup and its centralizer generate the ambient group. -/
theorem IsCompleteGroup.sup_centralizer_eq_top {N : Subgroup G} [N.Normal]
    (hN : IsCompleteGroup N) : N ⊔ centralizer (N : Set G) = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ let ⟨n, hn⟩ := hN.exists_mul_mem_centralizer g
    mul_inv_cancel_left (n : G) g ▸ Subgroup.mul_mem _ (mem_sup_left n.prop) (mem_sup_right hn)

private def prodCentralizerHom (N : Subgroup G) : N × centralizer (N : Set G) →* G where
  toFun p := (p.fst : G) * (p.snd : G)
  map_one' := mul_one 1
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, mul_assoc]
    rw [← mul_assoc (p.snd : G), ← mem_centralizer_iff.mp p.snd.prop q.fst.val q.fst.prop,
      mul_assoc]

/-- **Burnside–Hölder splitting theorem.** Every complete normal subgroup `N ⊴ G` splits as a
direct factor `N × C_G(N) ≃* G`. -/
noncomputable def IsCompleteGroup.prodCentralizerEquiv {N : Subgroup G} [N.Normal]
    (hN : IsCompleteGroup N) : N × centralizer (N : Set G) ≃* G :=
  MulEquiv.ofBijective (prodCentralizerHom N)
    ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ hpq ↦ by
      have hmem : c⁻¹ * a ∈ N ⊓ centralizer (N : Set G) := ⟨N.mul_mem (N.inv_mem hc) ha, by
        rw [inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc]; exact eq_mul_inv_iff_mul_eq.mpr hpq)]
        exact Subgroup.mul_mem _ hd (Subgroup.inv_mem _ hb)⟩
      have hac : a = c :=
        (inv_mul_eq_one.mp (mem_bot.mp (hN.inf_centralizer_eq_bot ▸ hmem : c⁻¹ * a ∈ ⊥))).symm
      subst hac; exact Prod.ext rfl (Subtype.ext (mul_left_cancel hpq)),
    fun g ↦ let ⟨n, hn⟩ := hN.exists_mul_mem_centralizer g
      ⟨⟨n, ⟨(n : G)⁻¹ * g, hn⟩⟩, by simp [prodCentralizerHom]⟩⟩

/-- Evaluation of `prodCentralizerEquiv`. -/
@[simp] theorem IsCompleteGroup.prodCentralizerEquiv_apply {N : Subgroup G} [N.Normal]
    (hN : IsCompleteGroup N) (p : N × centralizer (N : Set G)) :
    hN.prodCentralizerEquiv p = (p.fst : G) * (p.snd : G) := by rw [prodCentralizerEquiv]; rfl

end DirectFactor

section SymmetricCenter

private def permMulEquiv {α : Type u} {β : Type v} (e : α ≃ β) : Perm α ≃* Perm β :=
  ⟨e.permCongr, fun _ _ ↦ by ext x; simp⟩

private theorem conj_swap {α : Type u} [DecidableEq α] (σ : Perm α) (a b : α) :
    MulAut.conj σ (swap a b) = swap (σ a) (σ b) := by
  ext x; simp only [MulAut.conj_apply, Perm.mul_apply, Perm.inv_def, swap_apply_def]
  split_ifs <;> simp_all [Equiv.symm_apply_eq]

/-- `Equiv.Perm α` has trivial centre whenever `α` has no exact `2`-element cardinality. -/
theorem center_perm_eq_bot_of_forall_exists_ne {α : Type u}
    (h : ∀ a b : α, a ≠ b → ∃ c : α, c ≠ a ∧ c ≠ b) : center (Perm α) = ⊥ := by
  classical
  refine (eq_bot_iff_forall _).mpr fun σ hσ ↦ ?_
  ext a; change σ a = a; by_contra hne
  obtain ⟨c, hca, hcb⟩ := h a (σ a) (Ne.symm hne)
  have heval := congrArg (fun τ : Perm α ↦ τ a) (mem_center_iff.mp hσ (swap (σ a) c)).symm
  simp only [Perm.mul_apply] at heval
  rw [swap_apply_of_ne_of_ne (Ne.symm hne) (Ne.symm hca), swap_apply_left] at heval
  exact hcb heval.symm

/-- For a finite type `α` with `Fintype.card α ≠ 2`, `Equiv.Perm α` has trivial centre. -/
theorem center_perm_eq_bot {α : Type u} [Fintype α] (h2 : Fintype.card α ≠ 2) :
    center (Perm α) = ⊥ := by
  classical
  refine center_perm_eq_bot_of_forall_exists_ne fun a b hab ↦ ?_
  by_contra hnone; push Not at hnone
  exact h2 (le_antisymm ((Finset.card_le_card (s := Finset.univ) (t := {a, b}) fun c _ ↦ by
    simpa [or_iff_not_imp_left] using hnone c).trans_eq (Finset.card_pair hab))
    ((Finset.card_pair hab).symm.trans_le (Finset.card_le_univ _)))

/-- `Equiv.Perm α` is not complete when `Fintype.card α = 2`. -/
theorem not_isCompleteGroup_perm_of_card_eq_two {α : Type u} [Fintype α]
    (h2 : Fintype.card α = 2) : ¬ IsCompleteGroup (Perm α) := by
  rw [(permMulEquiv (Fintype.equivFinOfCardEq h2)).isCompleteGroup_congr]
  have : IsMulCommutative (Perm (Fin 2)) := ⟨⟨fun σ τ ↦ by decide +revert⟩⟩
  rw [isCompleteGroup_iff_subsingleton_of_isMulCommutative]
  exact fun _ ↦ absurd (congrArg (· (0 : Fin 2)) (Subsingleton.elim (swap 0 1) 1)) (by decide)

end SymmetricCenter

section SwapPreserving

variable {α : Type u}

private theorem exists_ne_pair [Fintype α] (h : 3 ≤ Fintype.card α) (a b : α) :
    ∃ c : α, c ≠ a ∧ c ≠ b := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := Finset.univ)
    (Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega))
  exact ⟨c, by simpa [not_or] using hc⟩

private theorem exists_ne_triple [Fintype α] (h : 4 ≤ Fintype.card α) (a b c : α) :
    ∃ d : α, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  classical
  obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b, c}) (t := Finset.univ)
    (by have := Finset.card_insert_le a {b, c}; have := Finset.card_le_two (a := b) (b := c)
        rw [Finset.card_univ]; omega)
  exact ⟨d, by simpa [not_or] using hd⟩

private theorem swap_mul_swap_ne_comm [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : ¬ Commute (swap x y) (swap x z) := fun hc ↦ by
  have h := congrArg (fun τ : Perm α ↦ τ y) hc.eq; simp only [Perm.mul_apply] at h
  rw [swap_apply_of_ne_of_ne hxy.symm hyz, swap_apply_right, swap_apply_left] at h; exact hxz h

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

private theorem swap_conj_swap [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : swap a b * swap a c * swap a b = swap b c := by
  ext x; simp only [Perm.mul_apply, swap_apply_def]; split_ifs <;> simp_all

private theorem exists_common_moved_of_four_le [Fintype α] [DecidableEq α]
    (h4 : 4 ≤ Fintype.card α) {φ : MulAut (Perm α)} (hφ : ∀ τ : Perm α, τ.IsSwap → (φ τ).IsSwap)
    (a : α) : ∃ y : α, ∀ x : α, x ≠ a → (φ (swap a x)) y ≠ y := by
  obtain ⟨b, hba, -⟩ := exists_ne_pair (by omega) a a
  obtain ⟨c, hca, hcb⟩ := exists_ne_pair (by omega) a b
  obtain ⟨y, hyb, hyc⟩ : ∃ y : α, (φ (swap a b)) y ≠ y ∧ (φ (swap a c)) y ≠ y := by
    by_contra h; push Not at h
    exact swap_mul_swap_ne_comm hba.symm hca.symm hcb.symm (φ.injective <| by
      rw [map_mul, map_mul]
      exact (Perm.Disjoint.commute fun x ↦ by by_cases hx : (φ (swap a b)) x = x <;> simp_all).eq)
  set u := (φ (swap a b)) y; set v := (φ (swap a c)) y
  have hφb := swap_eq_of_moved (hφ _ ⟨a, b, hba.symm, rfl⟩) hyb
  have hφc := swap_eq_of_moved (hφ _ ⟨a, c, hca.symm, rfl⟩) hyc
  have huv : u ≠ v := fun heq ↦ by
    have h1 := congrArg (· a) (φ.injective (hφb.trans ((congrArg (swap y) heq).trans hφc.symm)))
    simp [hcb.symm] at h1
  refine ⟨y, fun x hxa ↦ ?_⟩
  rcases eq_or_ne x b with rfl | hxb; · exact hyb
  rcases eq_or_ne x c with rfl | hxc; · exact hyc
  intro hfix
  have hnc : ∀ z, z ≠ a → z ≠ x → ¬ Commute (φ (swap a x)) (φ (swap a z)) := fun z hza hzx hc ↦
    swap_mul_swap_ne_comm hxa.symm hza.symm hzx.symm
      (φ.injective (by rw [map_mul, map_mul]; exact hc.eq))
  have hφx := swap_eq_of_moved_ne (hφ _ ⟨a, x, hxa.symm, rfl⟩) huv
    (moved_of_not_commute_swap (hφb ▸ hnc b hba (Ne.symm hxb)) hfix)
    (moved_of_not_commute_swap (hφc ▸ hnc c hca (Ne.symm hxc)) hfix)
  have htri : φ (swap b c) = swap u v := by
    rw [← swap_conj_swap hba.symm hca.symm hcb.symm, map_mul, map_mul, hφb, hφc,
      swap_conj_swap hyb.symm hyc.symm huv]
  have h1 := congrArg (· a) (φ.injective (hφx.trans htri.symm))
  rw [swap_apply_left, swap_apply_of_ne_of_ne hba.symm hca.symm] at h1; exact hxa h1

private theorem common_moved_injective [Fintype α] [DecidableEq α] (h4 : 4 ≤ Fintype.card α)
    {φ : MulAut (Perm α)} (hφ : ∀ τ : Perm α, τ.IsSwap → (φ τ).IsSwap)
    {g : α → α} (hg : ∀ a x : α, x ≠ a → (φ (swap a x)) (g a) ≠ g a) : Function.Injective g := by
  intro a b hab; by_contra hne
  obtain ⟨c, hca, hcb⟩ := exists_ne_pair (by omega) a b
  obtain ⟨d, hda, hdb, hdc⟩ := exists_ne_triple h4 a b c
  have hcomm : Commute (swap a c) (swap b d) := Perm.Disjoint.commute fun x ↦ by
    by_cases hxa : x = a <;> by_cases hxc : x = c <;>
      simp_all [swap_apply_of_ne_of_ne, Ne.symm]
  have h1 := hg a c hca; have h2 : (φ (swap b d)) (g a) ≠ g a := hab ▸ hg b d hdb
  have heq1 := swap_eq_of_moved (hφ _ ⟨a, c, hca.symm, rfl⟩) h1
  have heq2 := swap_eq_of_moved (hφ _ ⟨b, d, hdb.symm, rfl⟩) h2
  have huv : (φ (swap a c)) (g a) ≠ (φ (swap b d)) (g a) := fun heq ↦ by
    have h0 := congrArg (fun τ : Perm α ↦ τ a) (φ.injective (heq1.trans (heq ▸ heq2.symm)))
    rw [swap_apply_left, swap_apply_of_ne_of_ne hne hda.symm] at h0; exact hca h0
  exact swap_mul_swap_ne_comm h1.symm h2.symm huv (by rw [← heq1, ← heq2]; exact hcomm.map φ)

private theorem mulAut_perm_fin_two_eq_one (φ : MulAut (Perm (Fin 2))) : φ = 1 :=
  MulEquiv.ext fun σ ↦ by
    have h2 : ∀ y : Perm (Fin 2), y = 1 ∨ y = swap 0 1 := by decide
    rcases h2 σ with rfl | rfl; · exact map_one φ
    exact (h2 _).resolve_left fun h ↦ absurd (φ.injective (h.trans (map_one φ).symm)) (by decide)

private theorem exists_conj_perm_fin_three (φ : MulAut (Perm (Fin 3))) :
    ∃ σ : Perm (Fin 3), φ = MulAut.conj σ := by
  let s₁ : Perm (Fin 3) := swap 0 1; let s₂ : Perm (Fin 3) := swap 0 2
  let S : Finset (Perm (Fin 3)) := {1, s₁, s₂, s₁ * s₂, s₂ * s₁, s₁ * s₂ * s₁}
  let I : Finset (Perm (Fin 3)) := {s₁, s₂, s₁ * s₂ * s₁}
  have hinv : ∀ τ : Perm (Fin 3), τ * τ = 1 → τ ≠ 1 → τ ∈ I := by decide
  have hsw : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ∃ σ ∈ S, σ * s₁ * σ⁻¹ = u ∧ σ * s₂ * σ⁻¹ = v := by decide
  obtain ⟨σ, -, hσ1, hσ2⟩ := hsw _ (hinv (φ s₁) (by rw [← map_mul]; simp [s₁])
    fun h ↦ absurd (φ.injective (h.trans (map_one φ).symm)) (by decide))
    _ (hinv (φ s₂) (by rw [← map_mul]; simp [s₂])
      fun h ↦ absurd (φ.injective (h.trans (map_one φ).symm)) (by decide))
    (fun h ↦ absurd (φ.injective h) (by decide))
  refine ⟨σ, MulEquiv.ext fun τ ↦ ?_⟩
  rcases (by decide : ∀ τ : Perm (Fin 3),
      τ = 1 ∨ τ = s₁ ∨ τ = s₂ ∨ τ = s₁ * s₂ ∨ τ = s₂ * s₁ ∨ τ = s₁ * s₂ * s₁) τ with
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp [MulAut.conj_apply, map_mul, hσ1, hσ2]

/-- Every automorphism of `Equiv.Perm α` that sends transpositions to transpositions is inner. -/
theorem exists_conj_of_maps_isSwap [Finite α] [DecidableEq α] {φ : MulAut (Perm α)}
    (hφ : ∀ τ : Perm α, τ.IsSwap → (φ τ).IsSwap) : ∃ σ : Perm α, φ = MulAut.conj σ := by
  let : Fintype α := Fintype.ofFinite α
  by_cases h4 : 4 ≤ Fintype.card α
  · choose g hg using exists_common_moved_of_four_le h4 hφ
    let σ : Perm α := ofBijective g
      (Finite.injective_iff_bijective.mp (common_moved_injective h4 hφ hg))
    refine ⟨σ, MulEquiv.toMonoidHom_injective <|
      MonoidHom.eq_of_eqOn_dense (s := {τ : Perm α | τ.IsSwap}) Perm.closure_isSwap
        fun _ ⟨a, b, hab, hτ⟩ ↦ hτ ▸ (swap_eq_of_moved_ne (hφ _ ⟨a, b, hab, rfl⟩)
          (σ.injective.ne hab) (hg a b hab.symm)
          (by rw [swap_comm]; exact hg b a hab)).trans (conj_swap σ a b).symm⟩
  · by_cases h3 : Fintype.card α = 3
    · let e := permMulEquiv (Fintype.equivFinOfCardEq h3)
      obtain ⟨σ, hσ⟩ := exists_conj_perm_fin_three (MulAut.congr e φ)
      exact ⟨e.symm σ, MulEquiv.ext fun τ ↦ by
        simpa [MulAut.congr_apply, MulAut.conj_apply] using
          congrArg (fun ψ : MulAut (Perm (Fin 3)) ↦ e.symm (ψ (e τ))) hσ⟩
    · by_cases h2 : Fintype.card α = 2
      · let e := permMulEquiv (Fintype.equivFinOfCardEq h2)
        exact ⟨1, MulEquiv.ext fun τ ↦ by
          simpa [MulAut.congr_apply] using congrArg (fun ψ : MulAut _ ↦ e.symm (ψ (e τ)))
            (mulAut_perm_fin_two_eq_one (MulAut.congr e φ))⟩
      · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact ⟨1, by ext σ x; exact Subsingleton.elim _ _⟩

end SwapPreserving

section InvolutionCounting

private def invFinset (α : Type u) [Fintype α] [DecidableEq α] (k : ℕ) : Finset (Perm α) :=
  Finset.univ.filter fun σ ↦ σ.cycleType = Multiset.replicate k 2

private theorem cycleType_ofSubtype_mul_swap {α : Type u} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) (ρ : Perm {x : α // x ≠ a ∧ x ≠ b}) :
    (Perm.ofSubtype ρ * swap a b).cycleType = ρ.cycleType + {2} := by
  have hdisj : (Perm.ofSubtype ρ).Disjoint (swap a b) := fun x ↦
    if hx : x ≠ a ∧ x ≠ b then Or.inr (swap_apply_of_ne_of_ne hx.left hx.right)
    else Or.inl (Perm.ofSubtype_apply_of_not_mem ρ hx)
  rw [hdisj.cycleType_mul, Perm.cycleType_ofSubtype, Perm.isSwap_iff_cycleType.mp ⟨a, b, hab, rfl⟩]

private theorem card_involution_fixing_pair {α : Type u} [Fintype α] [DecidableEq α]
    (k : ℕ) {a b : α} (hab : a ≠ b) :
    ((invFinset α (k + 1)).filter fun σ ↦ σ a = b).card =
      (invFinset {x : α // x ≠ a ∧ x ≠ b} k).card := by
  symm; refine Finset.card_bij (fun ρ _ ↦ Perm.ofSubtype ρ * swap a b)
    (fun ρ hρ ↦ by
      simp only [invFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      exact ⟨by rw [cycleType_ofSubtype_mul_swap hab, hρ, Multiset.replicate_succ,
        ← Multiset.singleton_add, add_comm], by simp [Perm.ofSubtype_apply_of_not_mem]⟩)
    (fun _ _ _ _ h ↦ Perm.ofSubtype_injective (mul_right_cancel h)) (fun σ hσ ↦ ?_)
  simp only [invFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq : σ ^ 2 = 1 :=
    Perm.pow_prime_eq_one_iff.mpr fun _ hc ↦ Multiset.eq_of_mem_replicate (hσ.left ▸ hc)
  let τ : Perm α := σ * swap a b
  have hτa : τ a = a := by simp [τ, show σ b = a by simpa [sq, hσ.right] using congrArg (· a) hsq]
  have hτb : τ b = b := by simp [τ, hσ.right]
  let ρ : Perm {x : α // x ≠ a ∧ x ≠ b} := τ.subtypePerm fun x ↦ by
    rw [← hτa, ← hτb, τ.injective.ne_iff, τ.injective.ne_iff, hτa, hτb]
  have hσeq : Perm.ofSubtype ρ * swap a b = σ := by
    suffices Perm.ofSubtype ρ = τ by simp [this, τ, mul_assoc]
    ext x; by_cases hx : x ≠ a ∧ x ≠ b
    · exact Perm.ofSubtype_apply_of_mem ρ hx
    · rw [Perm.ofSubtype_apply_of_not_mem ρ hx]; push Not at hx
      rcases eq_or_ne x a with rfl | hxa <;> simp_all
  have hct : ρ.cycleType + {2} = Multiset.replicate k 2 + {2} := by
    rw [← cycleType_ofSubtype_mul_swap hab, hσeq, hσ.left, Multiset.replicate_succ,
      ← Multiset.singleton_add, add_comm]
  exact ⟨ρ, by simp [invFinset, add_right_cancel hct], hσeq⟩

private theorem double_count_involution {α : Type u} [Fintype α] [DecidableEq α] (k : ℕ) :
    2 * (k + 1) * (invFinset α (k + 1)).card = ∑ p ∈ (Finset.univ : Finset α).offDiag,
      (invFinset {x : α // x ≠ p.fst ∧ x ≠ p.snd} k).card := by
  rw [show 2 * (k + 1) * (invFinset α (k + 1)).card =
      ((invFinset α (k + 1)).sigma fun σ ↦ σ.supportFinset).card by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun σ hσ ↦ by
      rw [← Perm.sum_cycleType, (Finset.mem_filter.mp hσ).right,
        Multiset.sum_replicate, smul_eq_mul, mul_comm], Finset.sum_const, smul_eq_mul, mul_comm]]
  trans ((Finset.univ : Finset α).offDiag.sigma fun p ↦
      (invFinset α (k + 1)).filter fun σ ↦ σ p.fst = p.snd).card
  · refine Finset.card_bij (fun x _ ↦ ⟨(x.snd, x.fst x.snd), x.fst⟩)
      (fun ⟨_, _⟩ hx ↦ by
        simp only [Finset.mem_sigma, invFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Perm.mem_supportFinset_iff, Finset.mem_offDiag] at hx ⊢
        exact ⟨hx.right.symm, hx.left, trivial⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
        simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
        exact Sigma.ext h.right (heq_of_eq h.left.left))
      (fun ⟨⟨a, _⟩, σ⟩ hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_univ, true_and,
          invFinset, Finset.mem_filter, Perm.mem_supportFinset_iff] at hx ⊢
        exact ⟨⟨σ, a⟩, ⟨hx.right.left, hx.right.right ▸ hx.left.symm⟩, by simp [hx.right.right]⟩)
  · rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun p hp ↦
      card_involution_fixing_pair k (Finset.mem_offDiag.mp hp).right.right

private theorem card_cycleType_replicate_two_mul :
    ∀ (k : ℕ) {α : Type u} [Fintype α] [DecidableEq α], 2 * k ≤ Fintype.card α →
      (invFinset α k).card * ((Fintype.card α - 2 * k).factorial * 2 ^ k * k.factorial) =
        (Fintype.card α).factorial := by
  intro k; induction k with
  | zero => intro α _ _ _; rw [show invFinset α 0 = {1} by
      ext σ; simp [invFinset, Perm.cycleType_eq_zero]]; simp
  | succ k ih =>
    intro α _ _ hkn; set n := Fintype.card α
    have hmul := congrArg (· * ((n - 2 * (k + 1)).factorial * 2 ^ k * k.factorial))
      (double_count_involution (α := α) k)
    rw [Finset.sum_mul, Finset.sum_congr rfl fun p hp ↦ show
        (invFinset {x : α // x ≠ p.fst ∧ x ≠ p.snd} k).card *
          ((n - 2 * (k + 1)).factorial * 2 ^ k * k.factorial) = (n - 2).factorial from by
      have hcard : Fintype.card {x : α // x ≠ p.fst ∧ x ≠ p.snd} = n - 2 := by
        rw [Fintype.card_subtype, show (Finset.univ.filter fun x : α ↦ x ≠ p.fst ∧ x ≠ p.snd) =
            (Finset.univ : Finset α) \ {p.fst, p.snd} by ext x; simp [not_or],
          Finset.card_sdiff, Finset.inter_univ,
          Finset.card_pair (Finset.mem_offDiag.mp hp).right.right]; rfl
      rw [show n - 2 * (k + 1) = Fintype.card {x : α // x ≠ p.fst ∧ x ≠ p.snd} - 2 * k by omega,
        ← hcard]; exact ih (by omega),
      Finset.sum_const, smul_eq_mul, Finset.offDiag_card] at hmul
    have hfac : (n * n - n) * (n - 2).factorial = n.factorial := by
      obtain ⟨r, hr⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
      rw [hr, show (r + 2) * (r + 2) - (r + 2) = (r + 2) * (r + 1) by rw [← Nat.mul_sub_one]; rfl,
        Nat.factorial_succ, Nat.factorial_succ, Nat.add_sub_cancel]; ring
    change _ = (n * n - n) * (n - 2).factorial at hmul; rw [hfac] at hmul
    rw [← hmul, pow_succ, Nat.factorial_succ]; ring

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

private theorem involution_centralizer_eq_imp {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n)
    (hn6 : n ≠ 6) (heq : (n - 2).factorial * 2 = (n - 2 * k).factorial * 2 ^ k * k.factorial) :
    k = 1 := by
  set m := n - 2 * k; have hn : n = m + 2 * k := by omega
  rcases eq_or_ne k 1 with rfl | h1; · rfl
  rcases eq_or_ne k 2 with rfl | h2
  · have hmul : (m + 2) * (m + 1) = 4 := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) (by
      have h0 : (m + 2).factorial = m.factorial * 4 := by simpa [hn] using heq
      rw [Nat.factorial_succ, Nat.factorial_succ] at h0; linarith)
    rcases (by omega : m = 0 ∨ 1 ≤ m) with hm0 | hm1 <;> nlinarith
  rcases eq_or_ne k 3 with rfl | h3
  · have hmul : (m + 4) * (m + 3) * (m + 2) * (m + 1) = 24 :=
      Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) (by
        have h0 : (m + 4).factorial * 2 = m.factorial * 8 * Nat.factorial 3 := by
          simpa [hn] using heq
        simp only [Nat.factorial] at h0; linarith)
    have hm1 : 1 ≤ m := by omega
    have : 20 ≤ (m + 4) * (m + 3) ∧ 6 ≤ (m + 2) * (m + 1) := ⟨by nlinarith, by nlinarith⟩
    nlinarith
  · have hlt := mul_factorial_lt_of_four_le m k (by omega); rw [hn] at heq; omega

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
  have hcard_eq : (invFinset α 1).card = (invFinset α k).card :=
    Finset.card_bij (fun σ _ ↦ φ σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hiff σ).mp (Finset.mem_filter.mp hσ).right⟩)
      (fun _ _ _ _ h ↦ φ.injective h)
      (fun σ hσ ↦ ⟨φ.symm σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hiff (φ.symm σ)).mpr (by simpa using (Finset.mem_filter.mp hσ).right)⟩,
        φ.apply_symm_apply σ⟩)
  have heq : (Fintype.card α - 2).factorial * 2 =
      (Fintype.card α - 2 * k).factorial * 2 ^ k * k.factorial := by
    simpa using Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr
        ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Perm.isSwap_iff_cycleType.mp hτ⟩⟩)
      ((card_cycleType_replicate_two_mul 1 (α := α) (by omega)).trans
        (hcard_eq ▸ card_cycleType_replicate_two_mul k (α := α) hkn).symm)
  rw [Perm.isSwap_iff_cycleType, hm,
    involution_centralizer_eq_imp (k := k) (Nat.succ_pos m) hkn h6 heq]; rfl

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
        (syntheme a)) x = MulAut.conj (swap (π u) none) (syntheme b) x))
    (u : Option (ZMod 5)) : (MulAut.conj g) '' totalSix u = totalSix (π u) :=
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

private theorem swap_zero_none_acts_totalSix (u : Option (ZMod 5)) :
    (MulAut.conj (swap (some 0) none)) '' totalSix u = totalSix (syntheme 0 u) :=
  totalSix_image_eq (by decide) u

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
    rw [show swap (some a) (some b) = swap (some a) none * swap (some b) none * swap (some a) none
      by rw [swap_comm (some a) none, swap_comm (some b) none]
         exact (swap_conj_swap (a := none) (by simp) (by simp) huv).symm]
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
  rw [← (permMulEquiv (Fintype.equivOfCardEq (by rw [h6]; decide) :
    Option (ZMod 5) ≃ α)).isCompleteGroup_congr]
  intro hcomp
  obtain ⟨σ, hσ⟩ := hcomp.surjective_conj (MulEquiv.ofBijective outerHomSix
    (Finite.injective_iff_bijective.mp outerHomSix_injective))
  have hval : outerFunSix (swap (some 0) none) = syntheme 0 := Equiv.ext fun u ↦
    totalSix_injective ((outerFunSix_spec _ u).symm.trans (swap_zero_none_acts_totalSix u))
  have hswap : syntheme 0 = swap (σ (some 0)) (σ none) := by
    rw [← hval, ← conj_swap]; exact (MulEquiv.ext_iff.mp hσ _).symm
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

/-- The centralizer of `alternatingGroup α` in `Equiv.Perm α` is trivial for `4 ≤ card α`. -/
theorem centralizer_alternatingGroup_eq_bot {α : Type u} [Fintype α] [DecidableEq α]
    (h4 : 4 ≤ Fintype.card α) : centralizer (alternatingGroup α : Set (Perm α)) = ⊥ :=
  (eq_bot_iff_forall _).mpr fun σ hσ ↦ Perm.ext fun a ↦ by
    change σ a = a; by_contra hne
    obtain ⟨c, hca, hcb⟩ := exists_ne_pair (by omega) a (σ a)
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
    obtain ⟨g, hg⟩ := hcomp.surjective_conj ((alternatingGroup α).normalizerMonoidHom
      ⟨swap a b, (alternatingGroup α).normalizer_eq_top ▸ mem_top _⟩)
    have hmem : (g : Perm α)⁻¹ * swap a b ∈ centralizer (alternatingGroup α : Set (Perm α)) :=
      inv_mul_mem_centralizer fun x hx ↦ congrArg Subtype.val (MulEquiv.ext_iff.mp hg ⟨x, hx⟩)
    have hsign : Perm.sign (swap a b) = 1 := by
      rw [← inv_mul_eq_one.mp (mem_bot.mp
        (centralizer_alternatingGroup_eq_bot h4 ▸ hmem : (g : Perm α)⁻¹ * swap a b ∈ ⊥))]
      exact Perm.mem_alternatingGroup.mp g.prop
    rw [Perm.sign_swap hab] at hsign; exact absurd hsign (by decide)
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
  let N : Subgroup (Perm (Fin 3) × Perm (Fin 3)) := (⊤ : Subgroup _).prod ⊥
  refine ⟨Perm (Fin 3) × Perm (Fin 3), inferInstance, N, inferInstance, ?_, ?_,
    not_isCompleteGroup_perm_fin_three_prod_self⟩
  · exact (MulEquiv.mk ⟨fun p ↦ p.val.fst, fun g ↦ ⟨(g, 1), ⟨trivial, rfl⟩⟩,
      fun ⟨⟨_, _⟩, ⟨_, hh⟩⟩ ↦ Subtype.ext (Prod.ext rfl (mem_bot.mp hh).symm), fun _ ↦ rfl⟩
      fun _ _ ↦ rfl).isCompleteGroup_congr.mpr isCompleteGroup_perm_fin_three
  · exact ((QuotientGroup.quotientMulEquivOfEq (show N = (MonoidHom.snd _ _).ker by
        ext ⟨g, h⟩; simp [N, mem_prod])).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ Prod.snd_surjective)).isCompleteGroup_congr.mpr
      isCompleteGroup_perm_fin_three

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
  refine ⟨f.range, (MulEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h ↦ Perm.ofSubtype_injective (congrArg Subtype.val h),
        f.rangeRestrict_surjective⟩).isCompleteGroup_congr.mp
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

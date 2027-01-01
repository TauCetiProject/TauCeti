/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SequentCalculus.CutElimination

/-!
# Examples: cut elimination for the sequent calculus `LK`

These examples exercise the tower of twos and cut elimination with its height bound, from a
downstream module through public statements only.

* `tower 0 h = h`, `tower 1 3 = 8`, `tower 2 2 = 16` and `tower 2 3 = 256`.
* For an atomic `p`, the identity sequent `¬¬p ⇒ ¬¬p` has a derivation of height `3` with one cut,
  on `p`, with the premises `¬¬p ⇒ p, ¬¬p` and `p, ¬¬p ⇒ ¬¬p`, each derived with height `2`; its cut
  rank is `1`. Cut elimination gives a derivation of it without cuts of height at most
  `tower 1 3 = 8`.
* The reduction lemma removes that cut directly, keeping the cut rank `depth p = 0` and the height
  at most `2 + 2 + 1 = 5`.
* For every atomic `p`, the least height of `¬¬p ⇒ ¬¬p` is `3` at every positive cut rank bound, and
  that of `p ⇒ ¬¬p` is `2`, with or without cuts. Every derivation of `¬¬p ⇒ ¬¬p` has height at
  least `3` for any formula `p` other than `⊥`.
* Unless the atomic `p` is a reflexive equation `t = t`, the least height of `¬¬p ⇒ ¬¬p` without
  cuts is `4`, so removing the cut must raise the height, and that of `¬¬p ⇒ p` is `2` at every cut
  rank bound. If `p` is `t = t`, these least heights are `3` and `1`, with or without cuts, since
  reflexivity puts `p` on the left in one step.
-/

public section

universe u v

open FirstOrder FirstOrder.Language BoundedFormula TauCeti.SequentCalculus LKDerivation

variable {L : Language.{u, v}}

/-! ### The tower of twos -/

example (h : ℕ) : Nat.tower 0 h = h := Nat.tower_zero h

example : Nat.tower 1 3 = 8 := by simp

example : Nat.tower 2 2 = 16 := by simp

example : Nat.tower 2 3 = 256 := by simp

/-! ### Eliminating a cut on an atom -/

namespace TauCeti.SequentCalculus

variable {p : L.Formula ℕ}

open Classical in
-- `¬¬p ⇒ p, ¬¬p` and `p, ¬¬p ⇒ ¬¬p` have derivations of height `2` without cuts, and the cut on
-- `p` between them derives `¬¬p ⇒ ¬¬p` with height `3` and cut rank `1`. The first is left
-- implication on `¬¬p = ¬p → ⊥`, then right implication on `¬p = p → ⊥` and an initial sequent on
-- `p`; the second is right implication on `¬¬p`, then left implication on `¬p`.
private theorem exists_cut_not_not (hp : p.IsAtomic) :
    ∃ (d₁ : LKDerivation {(p.imp ⊥).imp ⊥} (insert p {(p.imp ⊥).imp ⊥}))
      (d₂ : LKDerivation (insert p {(p.imp ⊥).imp ⊥}) {(p.imp ⊥).imp ⊥}),
      d₁.height = 2 ∧ d₁.cutRank = 0 ∧ d₂.height = 2 ∧ d₂.cutRank = 0 ∧
        (cut p d₁ d₂).height = 3 ∧ (cut p d₁ d₂).cutRank = 1 :=
  ⟨impL (p.imp ⊥) ⊥ (by simp) (impR p ⊥ (by simp) (ax p hp (by simp) (by simp)))
      (botL (by simp)),
    impR (p.imp ⊥) ⊥ (by simp) (impL p ⊥ (by simp) (ax p hp (by simp) (by simp)) (botL (by simp))),
    by simp [hp.depth_eq_zero]⟩

-- Cut elimination: `¬¬p ⇒ ¬¬p` has a derivation without cuts of height at most `tower 1 3 = 8`,
-- obtained from the derivation of height `3` with one cut on `p`.
example (hp : p.IsAtomic) :
    ∃ d : LKDerivation {(p.imp ⊥).imp ⊥} {(p.imp ⊥).imp ⊥}, d.cutRank = 0 ∧ d.height ≤ 8 := by
  obtain ⟨d₁, d₂, -, -, -, -, h, c⟩ := exists_cut_not_not hp
  simpa [h, c] using (cut p d₁ d₂).exists_cutRank_eq_zero_height_le

-- The reduction lemma removes the cut on `p` directly, within height `2 + 2 + 1 = 5`.
example (hp : p.IsAtomic) :
    ∃ d : LKDerivation {(p.imp ⊥).imp ⊥} {(p.imp ⊥).imp ⊥}, d.cutRank = 0 ∧ d.height ≤ 5 := by
  obtain ⟨d₁, d₂, h₁, c₁, h₂, c₂, -, -⟩ := exists_cut_not_not hp
  obtain ⟨d, c, h⟩ := exists_cutRank_le_height_le_of_cut hp.depth_eq_zero.le d₁ d₂ (by simp [c₁])
    (by simp [c₂])
  exact ⟨d, by omega, by simpa [h₁, h₂] using h⟩

/-! ### Lower bounds without cuts -/

open Classical in
/-- The number of implication rules that bring `p` to both sides of `Γ ⇒ Δ`, starting from `¬¬p`
on both sides. On the left, `p` comes from `¬p` on the right, which comes from `¬¬p` on the left;
the other side is symmetric. By `notNotRank_le_height` it bounds the height of suitable derivations
without cuts from below. -/
private noncomputable def notNotRank (p : L.Formula ℕ) (Γ Δ : Finset (L.Formula ℕ)) : ℕ :=
  (if p ∈ Γ then 0 else if p.imp ⊥ ∈ Δ then 1 else 2) +
    (if p ∈ Δ then 0 else if p.imp ⊥ ∈ Γ then 1 else 2)

-- Each rule lowers `notNotRank` by at most one in one of its premises. Before `p` reaches the
-- antecedent, the only equations there are reflexive, so replacement adds nothing.
private theorem notNotRank_le_height (hp : p.IsAtomic) (hne : ∀ t, p ≠ Term.equal t t)
    {Γ Δ : Finset (L.Formula ℕ)} (d : LKDerivation Γ Δ) (hd : d.cutRank = 0)
    (hΓ : ∀ φ ∈ Γ, φ = (p.imp ⊥).imp ⊥ ∨ φ = p.imp ⊥ ∨ φ.IsAtomic)
    (hΓ' : p ∈ Γ ∨ ∀ φ ∈ Γ, φ.IsAtomic → ∃ t, φ = Term.equal t t)
    (hΔ : ∀ φ ∈ Δ, φ = (p.imp ⊥).imp ⊥ ∨ φ = p.imp ⊥ ∨ φ = p ∨ φ = ⊥) :
    notNotRank p Γ Δ ≤ d.height := by
  classical
  have hbot : ¬(⊥ : L.Formula ℕ).IsAtomic := nofun
  have hpb : p ≠ ⊥ := fun h => hbot (h ▸ hp)
  have hn : p.imp ⊥ ≠ (⊥ : L.Formula ℕ) := nofun
  have hnn : p.imp ⊥ ≠ (p.imp ⊥).imp ⊥ := fun h => hp.ne_imp _ _ (imp.inj h).1
  have himp (a b : L.Formula ℕ) : a.imp b ≠ p := (hp.ne_imp a b).symm
  induction d with
  | ax φ hφ h h' =>
    obtain rfl : φ = p := by
      rcases hΔ φ h' with rfl | rfl | rfl | rfl
      exacts [(hφ.ne_imp _ _ rfl).elim, (hφ.ne_imp _ _ rfl).elim, rfl, (hbot hφ).elim]
    simp [notNotRank, h, h']
  | botL h => rcases hΓ _ h with h | h | h <;> cases h
  | @impL Γ Δ a b h d₁ d₂ ih₁ _ =>
    have hab : a = p.imp ⊥ ∨ a = p ∧ p.imp ⊥ ∈ Γ := by
      rcases hΓ _ h with e | e | e
      · exact .inl (imp.inj e).1
      · exact .inr ⟨(imp.inj e).1, e ▸ h⟩
      · exact (e.ne_imp _ _ rfl).elim
    have := ih₁ (by simp at hd; omega) hΓ hΓ' (by grind)
    grind [notNotRank, height_impL]
  | @impR Γ Δ a b h d ih =>
    have hab : b = ⊥ ∧ (a = p.imp ⊥ ∨ a = p ∧ p.imp ⊥ ∈ Δ) := by
      rcases hΔ _ h with e | e | e | e
      · exact ⟨(imp.inj e).2, .inl (imp.inj e).1⟩
      · exact ⟨(imp.inj e).2, .inr ⟨(imp.inj e).1, e ▸ h⟩⟩
      · exact (himp _ _ e).elim
      · cases e
    have := ih (by simpa using hd) (by grind) (by grind [IsAtomic.ne_imp]) (by grind)
    grind [notNotRank, height_impR]
  | allL _ _ h _ _ => rcases hΓ _ h with h | h | h <;> cases h
  | allR φ _ h _ _ _ =>
    rcases hΔ _ h with h | h | h | h
    exacts [(nomatch h), (nomatch h), (hp.ne_all φ h.symm).elim, (nomatch h)]
  | ref t d ih =>
    have ht : (t.equal t).IsAtomic := Formula.isAtomic_equal _ _
    have := ih (by simpa using hd) (by grind) (by grind) hΔ
    grind [notNotRank, height_ref, IsAtomic.ne_imp]
  | @repl Γ Δ φ hφ s t h h' d ih =>
    have ht := hφ.inst ![t]
    have hst : p ∈ Γ ∨ s = t := hΓ'.imp_right fun H => by
      obtain ⟨u, hu⟩ := H _ h (Formula.isAtomic_equal _ _)
      exact (Term.equal_inj.1 hu).1.trans (Term.equal_inj.1 hu).2.symm
    have := ih (by simpa using hd) (by grind) (by grind) hΔ
    grind [notNotRank, height_repl, IsAtomic.ne_imp]
  | cut φ _ _ _ _ => simp at hd

/-! ### Lower bounds with cuts -/

-- When every formula on the right is `¬¬p`, `¬p`, `⊥` or `∀x ⊥`, a derivation of height at most
-- one, even with cuts, needs `⊥`, `∀x ⊥`, or an atom together with its negation on the left.
private theorem mem_of_height_le_one (hp : p ≠ ⊥) {Γ Δ : Finset (L.Formula ℕ)}
    (hΔ : ∀ φ ∈ Δ, φ = (p.imp ⊥).imp ⊥ ∨ φ = p.imp ⊥ ∨ φ = ⊥ ∨
      φ = (⊥ : L.BoundedFormula ℕ 1).all)
    (d : LKDerivation Γ Δ) (hd : d.height ≤ 1) :
    (⊥ : L.Formula ℕ) ∈ Γ ∨ (⊥ : L.BoundedFormula ℕ 1).all ∈ Γ ∨
      ∃ a : L.Formula ℕ, a.IsAtomic ∧ a ∈ Γ ∧ a.imp ⊥ ∈ Γ := by
  classical
  have hbot : ¬(⊥ : L.Formula ℕ).IsAtomic := nofun
  -- No formula of `Δ` is atomic, so an initial premise has `⊥` on the left, unless the rule put an
  -- atom on the right.
  have hat : ∀ φ ∈ Δ, ¬φ.IsAtomic := by
    intro φ h
    rcases hΔ φ h with rfl | rfl | rfl | rfl <;> nofun
  have init {Γ' : Finset (L.Formula ℕ)} {φ : L.Formula ℕ} (d : LKDerivation Γ' (insert φ Δ))
      (h : d.height = 0) : (φ.IsAtomic ∧ φ ∈ Γ') ∨ ⊥ ∈ Γ' := by
    have := d.exists_isAtomic_or_bot_mem_of_height_eq_zero h
    grind
  have init' {Γ' : Finset (L.Formula ℕ)} (d : LKDerivation Γ' Δ) (h : d.height = 0) :
      ⊥ ∈ Γ' := by
    have := d.exists_isAtomic_or_bot_mem_of_height_eq_zero h
    grind
  cases d with
  | ax φ hφ _ h => exact (hat φ h hφ).elim
  | botL h => exact .inl h
  | impL a b h d₁ d₂ =>
    rw [height_impL] at hd
    have h₁ := init d₁ (by omega)
    have h₂ := init' d₂ (by omega)
    grind
  | impR a b h d =>
    rw [height_impR] at hd
    have ha : p.imp ⊥ ≠ (⊥ : L.Formula ℕ) := nofun
    have := init d (by omega)
    rcases hΔ _ h with e | e | e | e <;> cases e <;> grind
  | allL φ t h d =>
    rw [height_allL] at hd
    rcases Finset.mem_insert.1 (init' d (by omega)) with e | e
    · exact .inr (.inl (inst_eq_bot_iff.1 e.symm ▸ h))
    · exact .inl e
  | allR φ y h _ d =>
    rw [height_allR] at hd
    have := init d (by omega)
    rcases hΔ _ h with e | e | e | e <;> cases e
    grind [inst_bot]
  | ref t d =>
    rw [height_ref] at hd
    exact .inl ((Finset.mem_insert.1 (init' d (by omega))).resolve_left nofun)
  | repl φ hφ s t _ _ d =>
    rw [height_repl] at hd
    exact .inl ((Finset.mem_insert.1 (init' d (by omega))).resolve_left
      fun h => hbot (h ▸ hφ.inst ![t]))
  | cut φ d₁ d₂ =>
    rw [height_cut] at hd
    have h₁ := init d₁ (by omega)
    have h₂ := init' d₂ (by omega)
    grind

/-- For a formula `p` other than `⊥`, every derivation of `¬¬p ⇒ ¬¬p`, with cuts of any rank, has
height at least three. -/
theorem LKDerivation.three_le_height_not_not_self
    (d : LKDerivation {(p.imp ⊥).imp ⊥} {(p.imp ⊥).imp ⊥}) (hp : p ≠ ⊥) : 3 ≤ d.height := by
  classical
  by_contra! hd
  have hbi (a b : L.Formula ℕ) : (⊥ : L.Formula ℕ) ≠ a.imp b := nofun
  have short {Γ Δ : Finset (L.Formula ℕ)} := mem_of_height_le_one hp (Γ := Γ) (Δ := Δ)
  cases d with
  | ax φ hφ h _ => exact hφ.ne_imp _ _ (Finset.mem_singleton.1 h)
  | botL h => cases Finset.mem_singleton.1 h
  | impL a b h d₁ d₂ =>
    rw [height_impL] at hd
    obtain ⟨rfl, rfl⟩ := imp.inj (Finset.mem_singleton.1 h)
    have := short (by simp) d₁ (by omega)
    grind [IsAtomic.ne_imp]
  | impR a b h d =>
    rw [height_impR] at hd
    obtain ⟨rfl, rfl⟩ := imp.inj (Finset.mem_singleton.1 h)
    have := short (by simp) d (by omega)
    grind [IsAtomic.ne_imp]
  | allL _ _ h _ => cases Finset.mem_singleton.1 h
  | allR _ _ h _ _ => cases Finset.mem_singleton.1 h
  | ref t d =>
    rw [height_ref] at hd
    have ht : (t.equal t).IsAtomic := Formula.isAtomic_equal _ _
    have hte : (⊥ : L.Formula ℕ) ≠ t.equal t := nofun
    have := short (by simp) d (by omega)
    grind [IsAtomic.ne_imp, IsAtomic.ne_all]
  | repl _ _ s t h _ _ =>
    exact (Formula.isAtomic_equal s t).ne_imp _ _ (Finset.mem_singleton.1 h)
  | cut φ d₁ d₂ =>
    rw [height_cut] at hd
    have h₂ := short (by simp) d₂ (by omega)
    have h₁ := short (Δ := insert φ {(p.imp ⊥).imp ⊥}) (by grind [IsAtomic.ne_imp]) d₁ (by omega)
    grind [IsAtomic.ne_imp]

/-! ### The least heights of the double negation sequents -/

/-- For an atomic `p` other than a reflexive equation, the least height of a derivation of
`¬¬p ⇒ ¬¬p` without cuts is four. -/
theorem
    _root_.FirstOrder.Language.BoundedFormula.IsAtomic.isLeast_height_not_not_self_cutRank_eq_zero
    (hp : p.IsAtomic) (hne : ∀ t, p ≠ Term.equal t t) :
    IsLeast {h | ∃ d : LKDerivation {(p.imp ⊥).imp ⊥} {(p.imp ⊥).imp ⊥},
      d.cutRank = 0 ∧ d.height = h} 4 := by
  classical
  refine ⟨⟨impR (p.imp ⊥) ⊥ (by simp) <| impL (p.imp ⊥) ⊥ (by simp)
    (impR p ⊥ (by simp) <| impL p ⊥ (by simp) (ax p hp (by simp) (by simp)) (botL (by simp)))
    (botL (by simp)), by simp, by simp⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  have := notNotRank_le_height hp hne d hd (by simp)
    (.inr fun φ h hφ => (hφ.ne_imp _ _ (Finset.mem_singleton.1 h)).elim) (by simp)
  have hnn : p.imp ⊥ ≠ (p.imp ⊥).imp ⊥ := fun h => hp.ne_imp _ _ (imp.inj h).1
  simpa [notNotRank, hp.ne_imp, hnn] using this

/-- For an atomic `p`, the least height of a derivation of `¬¬p ⇒ ¬¬p` is three as soon as cuts on
atoms are allowed; cuts on deeper formulas do not lower it further. -/
theorem _root_.FirstOrder.Language.BoundedFormula.IsAtomic.isLeast_height_not_not_self_of_ne_zero
    (hp : p.IsAtomic) {c : ℕ} (hc : c ≠ 0) :
    IsLeast {h | ∃ d : LKDerivation {(p.imp ⊥).imp ⊥} {(p.imp ⊥).imp ⊥},
      d.cutRank ≤ c ∧ d.height = h} 3 := by
  classical
  obtain ⟨d₁, d₂, -, -, -, -, h, c'⟩ := exists_cut_not_not hp
  refine ⟨⟨cut p d₁ d₂, by omega, h⟩, ?_⟩
  rintro _ ⟨d, -, rfl⟩
  exact d.three_le_height_not_not_self (by rintro rfl; cases hp)

/-- For a reflexive equation `p = (t = t)`, the least height of a derivation of `¬¬p ⇒ ¬¬p` is
three at every cut rank bound: reflexivity puts `p` on the left in one step, without a cut. -/
theorem _root_.FirstOrder.Language.Term.isLeast_height_not_not_equal_self (t : L.Term ℕ) (c : ℕ) :
    IsLeast {h | ∃ d : LKDerivation {((t.equal t).imp ⊥).imp ⊥} {((t.equal t).imp ⊥).imp ⊥},
      d.cutRank ≤ c ∧ d.height = h} 3 := by
  classical
  have hp : (t.equal t).IsAtomic := Formula.isAtomic_equal _ _
  refine ⟨⟨impR ((t.equal t).imp ⊥) ⊥ (by simp) <| impL (t.equal t) ⊥ (by simp)
    (ref t <| ax _ hp (by simp) (by simp)) (botL (by simp)), by simp, by simp⟩, ?_⟩
  rintro _ ⟨d, -, rfl⟩
  exact d.three_le_height_not_not_self nofun

/-- For an atomic `p` other than a reflexive equation, the least height of a derivation of
`¬¬p ⇒ p` is two at every cut rank bound. -/
theorem _root_.FirstOrder.Language.BoundedFormula.IsAtomic.isLeast_height_not_not_elim
    (hp : p.IsAtomic) (hne : ∀ t, p ≠ Term.equal t t) (c : ℕ) :
    IsLeast {h | ∃ d : LKDerivation {(p.imp ⊥).imp ⊥} {p}, d.cutRank ≤ c ∧ d.height = h} 2 := by
  classical
  refine ⟨⟨impL (p.imp ⊥) ⊥ (by simp) (impR p ⊥ (by simp) (ax p hp (by simp) (by simp)))
    (botL (by simp)), by simp, by simp⟩, ?_⟩
  rintro _ ⟨d, -, rfl⟩
  by_contra! hd
  cases d with
  | ax φ hφ h _ => exact hφ.ne_imp _ _ (Finset.mem_singleton.1 h)
  | botL h => cases Finset.mem_singleton.1 h
  | impL _ _ _ d₁ _ =>
    rw [height_impL] at hd
    exact d₁.height_ne_zero_of_singleton_imp (by omega)
  | impR a b h _ => exact hp.ne_imp a b (Finset.mem_singleton.1 h).symm
  | allL _ _ h _ => cases Finset.mem_singleton.1 h
  | allR φ _ h _ _ => exact hp.ne_all φ (Finset.mem_singleton.1 h).symm
  | ref t d =>
    rw [height_ref] at hd
    have hte : (⊥ : L.Formula ℕ) ≠ t.equal t := nofun
    have hbi : (⊥ : L.Formula ℕ) ≠ (p.imp ⊥).imp ⊥ := nofun
    have := d.exists_isAtomic_or_bot_mem_of_height_eq_zero (by omega)
    simp [hp.ne_imp, hne, hte, hbi] at this
  | repl _ _ s t h _ _ =>
    exact (Formula.isAtomic_equal s t).ne_imp _ _ (Finset.mem_singleton.1 h)
  | cut _ d₁ _ =>
    rw [height_cut] at hd
    exact d₁.height_ne_zero_of_singleton_imp (by omega)

/-- For a reflexive equation `p = (t = t)`, the least height of a derivation of `¬¬p ⇒ p` is one
at every cut rank bound: reflexivity derives `p` without using the antecedent. -/
theorem _root_.FirstOrder.Language.Term.isLeast_height_not_not_elim_equal_self
    (t : L.Term ℕ) (c : ℕ) :
    IsLeast {h | ∃ d : LKDerivation {((t.equal t).imp ⊥).imp ⊥} {t.equal t},
      d.cutRank ≤ c ∧ d.height = h} 1 := by
  classical
  refine ⟨⟨ref t <| ax _ (Formula.isAtomic_equal t t) (by simp) (by simp), by simp, by simp⟩, ?_⟩
  rintro _ ⟨d, -, rfl⟩
  exact Nat.one_le_iff_ne_zero.2 d.height_ne_zero_of_singleton_imp

/-- For an atomic `p`, the least height of a derivation of `p ⇒ ¬¬p` is two at every cut rank
bound. -/
theorem _root_.FirstOrder.Language.BoundedFormula.IsAtomic.isLeast_height_not_not_intro
    (hp : p.IsAtomic) (c : ℕ) :
    IsLeast {h | ∃ d : LKDerivation {p} {(p.imp ⊥).imp ⊥}, d.cutRank ≤ c ∧ d.height = h} 2 := by
  classical
  refine ⟨⟨impR (p.imp ⊥) ⊥ (by simp) (impL p ⊥ (by simp) (ax p hp (by simp) (by simp))
    (botL (by simp))), by simp, by simp⟩, ?_⟩
  rintro _ ⟨d, -, rfl⟩
  by_contra! hd
  have hpb : p ≠ ⊥ := by rintro rfl; cases hp
  rcases mem_of_height_le_one hpb (by simp) d (by omega) with h | h | ⟨a, -, -, h'⟩
  · cases Finset.mem_singleton.1 h ▸ hp
  · exact hp.ne_all _ (Finset.mem_singleton.1 h).symm
  · exact hp.ne_imp _ _ (Finset.mem_singleton.1 h').symm

-- For a propositional letter `p`, eliminating the cut from the derivation of height `3` of
-- `¬¬p ⇒ ¬¬p` must raise its height, to at least `4`, which is within the bound `tower 1 3 = 8`.
example (P : L.Relations 0) :
    let p : L.Formula ℕ := P.formula Fin.elim0
    IsLeast {h | ∃ d : LKDerivation {(p.imp ⊥).imp ⊥} {(p.imp ⊥).imp ⊥},
      d.cutRank = 0 ∧ d.height = h} 4 ∧
    IsLeast {h | ∃ d : LKDerivation {(p.imp ⊥).imp ⊥} {(p.imp ⊥).imp ⊥},
      d.cutRank ≤ 1 ∧ d.height = h} 3 ∧ 4 ≤ Nat.tower 1 3 := by
  intro p
  have hp : p.IsAtomic := IsAtomic.rel _ _
  exact ⟨hp.isLeast_height_not_not_self_cutRank_eq_zero fun _ => nofun,
    hp.isLeast_height_not_not_self_of_ne_zero one_ne_zero, by simp⟩

end TauCeti.SequentCalculus

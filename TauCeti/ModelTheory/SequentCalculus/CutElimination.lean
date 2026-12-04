/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Tower
public import TauCeti.ModelTheory.SequentCalculus.Structural
import TauCeti.Data.Nat.Pow

/-!
# Cut elimination for the sequent calculus `LK`

This file proves Gentzen's cut elimination theorem for the sequent calculus `LK` with equality,
with a bound on the height of the cut-free derivation: a derivation of `Γ ⇒ Δ` of height `h` and
cut rank `c` can be replaced by a derivation of `Γ ⇒ Δ` without cuts whose height is at most the
tower `Nat.tower c h = 2 ^ 2 ^ ⋯ ^ 2 ^ h` of `c` twos topped by `h`. The proof is syntactic, by
three steps.

* *The reduction lemma.* If `Γ ⇒ Δ, A` and `Γ, A ⇒ Δ` have derivations of heights `h₁` and `h₂`
  whose cut ranks are at most some `c ≥ depth A`, then `Γ ⇒ Δ` has a derivation of cut rank at most
  `c` and height at most `h₁ + h₂ + 1`. The cut on `A` is pushed towards the initial sequents and
  replaced by cuts on formulas of smaller depth: an atomic formula or `⊥` on the right is used
  only by initial sequents, which are replaced by weakenings of the derivation of `Γ, A ⇒ Δ`; an
  implication is removed by inverting both derivations and cutting on its two sides; and a
  universal formula `∀'φ` on the left is removed at each left universal rule on it, with term `t`,
  by a cut on `φ[t]` against the inversion of the derivation of `Γ ⇒ Δ, ∀'φ` at `t`.
* *Lowering the cut rank by one.* A derivation of height `h` and cut rank at most `c + 1` can be
  replaced by a derivation of cut rank at most `c` and height at most `2 ^ h - 1`, by applying the
  reduction lemma to every cut of depth `c`, from the initial sequents down.
* *Cut elimination.* Lowering the cut rank `c` times gives the tower bound.

Since sequents are sets of formulas and the principal formula of every logical rule stays in the
premises, every case of the reduction lemma needs at most two cuts, one more than in Gallier's
calculus `G1nnf` of formulas in negation normal form; the additional `1` in the bound
`h₁ + h₂ + 1` absorbs the second cut, needed for an implication.

## Main results

* `TauCeti.SequentCalculus.LKDerivation.exists_cutRank_le_height_le_of_cut`: the reduction lemma.
* `TauCeti.SequentCalculus.LKDerivation.exists_cutRank_le_height_lt_two_pow`: lowering the cut
  rank by one, at the cost of an exponential in the height.
* `TauCeti.SequentCalculus.LKDerivation.exists_cutRank_eq_zero_height_le`: cut elimination, with
  the height of the cut-free derivation bounded by a tower of twos.
* `TauCeti.SequentCalculus.IsSubformulaInstance`: closure under implication sides and
  universal instantiation, using `FirstOrder.Language.BoundedFormula.inst`.
* `TauCeti.SequentCalculus.LKDerivation.subformula_property`: in a cut-free derivation, every
  formula is atomic or a subformula instance of a formula of the end sequent.

## References

* Jean H. Gallier, *Logic for Computer Science: Foundations of Automatic Theorem Proving*, second
  edition, Dover, 2015, Lemma 6.4.7 (the reduction lemma for `G1nnf`) and Theorem 6.4.1 (cut
  elimination with the bound `exp(2, c, h)`).
-/

public section

universe u v

open FirstOrder Language BoundedFormula

namespace TauCeti.SequentCalculus.LKDerivation

variable {L : Language.{u, v}} {Γ Δ : Finset (L.Formula ℕ)}

/-! ### The reduction lemma -/

open Classical in
/-- An initial sequent `Γ ⇒ Δ, A` whose formula `A` is not atomic stays initial without `A`. -/
private theorem exists_height_eq_zero_of_insert_right {A : L.Formula ℕ} (hA : ¬A.IsAtomic)
    (d : LKDerivation Γ (insert A Δ)) (hd : d.height = 0) :
    ∃ d' : LKDerivation Γ Δ, d'.cutRank = 0 ∧ d'.height = 0 := by
  rcases d.exists_isAtomic_or_bot_mem_of_height_eq_zero hd with ⟨φ, hφ, hΓ, hΔ⟩ | h
  · exact ⟨ax φ hφ hΓ (Finset.mem_of_mem_insert_of_ne hΔ (by rintro rfl; exact hA hφ)), by simp,
      by simp⟩
  · exact ⟨botL h, by simp, by simp⟩

open Classical in
/-- An initial sequent `Γ, A ⇒ Δ` whose formula `A` is neither atomic nor `⊥` stays initial
without `A`. -/
private theorem exists_height_eq_zero_of_insert_left {A : L.Formula ℕ} (hA : ¬A.IsAtomic)
    (hA' : A ≠ ⊥) (d : LKDerivation (insert A Γ) Δ) (hd : d.height = 0) :
    ∃ d' : LKDerivation Γ Δ, d'.cutRank = 0 ∧ d'.height = 0 := by
  rcases d.exists_isAtomic_or_bot_mem_of_height_eq_zero hd with ⟨φ, hφ, hΓ, hΔ⟩ | h
  · exact ⟨ax φ hφ (Finset.mem_of_mem_insert_of_ne hΓ (by rintro rfl; exact hA hφ)) hΔ, by simp,
      by simp⟩
  · exact ⟨botL (Finset.mem_of_mem_insert_of_ne h hA'.symm), by simp, by simp⟩

open Classical in
/-- The reduction lemma for a cut formula `A` that is neither an implication nor a universal
formula, by induction on the derivation `d₁` of `Γ' ⇒ Δ', A`, where `Γ ⊆ Γ'` and `Δ ⊆ Δ'`. Such a
formula is principal on the right only in initial sequents, which are replaced by weakenings of
the derivation `d₂` of `Γ, A ⇒ Δ`. -/
private theorem exists_cutRank_le_height_le_of_cut_right_aux {A : L.Formula ℕ}
    (hA : ∀ φ ψ : L.Formula ℕ, A ≠ φ.imp ψ) (hA' : ∀ φ : L.BoundedFormula ℕ 1, A ≠ φ.all)
    {c : ℕ} (d₂ : LKDerivation (insert A Γ) Δ) (hc₂ : d₂.cutRank ≤ c)
    {Γ' Δ₀ Δ' : Finset (L.Formula ℕ)} (d₁ : LKDerivation Γ' Δ₀) (hc₁ : d₁.cutRank ≤ c)
    (hΓ : Γ ⊆ Γ') (hΔ₀ : Δ₀ = insert A Δ') (hΔ : Δ ⊆ Δ') :
    ∃ d : LKDerivation Γ' Δ', d.cutRank ≤ c ∧ d.height ≤ d₁.height + d₂.height := by
  induction d₁ generalizing Δ' with
  | ax χ hχ hχΓ hχΔ =>
    subst hΔ₀
    by_cases hχA : χ = A
    · -- The initial sequent uses `A`, which then lies in the antecedent: weaken `d₂`.
      subst hχA
      obtain ⟨d, hh, hc⟩ := d₂.exists_weaken (Finset.insert_subset hχΓ hΓ) hΔ
      exact ⟨d, by omega, by simp; omega⟩
    · exact ⟨ax χ hχ hχΓ (Finset.mem_of_mem_insert_of_ne hχΔ hχA), by simp, by simp⟩
  | botL h => exact ⟨botL h, by simp, by simp⟩
  | impL χ θ h _ _ ih₁ ih₂ =>
    subst hΔ₀
    simp only [cutRank_impL, max_le_iff] at hc₁
    obtain ⟨d₁, c₁, h₁⟩ := ih₁ hc₁.1 hΓ (Finset.insert_comm _ _ _)
      (hΔ.trans (Finset.subset_insert _ _))
    obtain ⟨d₂, c₂, h₂⟩ := ih₂ hc₁.2 (hΓ.trans (Finset.subset_insert _ _)) rfl hΔ
    exact ⟨impL χ θ h d₁ d₂, by simp; omega, by simp; omega⟩
  | impR χ θ h _ ih =>
    subst hΔ₀
    obtain ⟨d, c₁, h₁⟩ := ih (by simpa using hc₁) (hΓ.trans (Finset.subset_insert _ _))
      (Finset.insert_comm _ _ _) (hΔ.trans (Finset.subset_insert _ _))
    exact ⟨impR χ θ (Finset.mem_of_mem_insert_of_ne h (hA χ θ).symm) d, by simp; omega,
      by simp; omega⟩
  | allL χ t h _ ih =>
    obtain ⟨d, c₁, h₁⟩ := ih (by simpa using hc₁) (hΓ.trans (Finset.subset_insert _ _)) hΔ₀ hΔ
    exact ⟨allL χ t h d, by simp; omega, by simp; omega⟩
  | allR χ y h hy _ ih =>
    subst hΔ₀
    obtain ⟨d, c₁, h₁⟩ := ih (by simpa using hc₁) hΓ (Finset.insert_comm _ _ _)
      (hΔ.trans (Finset.subset_insert _ _))
    exact ⟨allR χ y (Finset.mem_of_mem_insert_of_ne h (hA' χ).symm) (fun ψ hψ => hy ψ (by grind))
      d, by simp; omega, by simp; omega⟩
  | ref t _ ih =>
    obtain ⟨d, c₁, h₁⟩ := ih (by simpa using hc₁) (hΓ.trans (Finset.subset_insert _ _)) hΔ₀ hΔ
    exact ⟨ref t d, by simp; omega, by simp; omega⟩
  | repl χ hχ s t h₁ h₂ _ ih =>
    obtain ⟨d, c₁, h₁'⟩ := ih (by simpa using hc₁) (hΓ.trans (Finset.subset_insert _ _)) hΔ₀ hΔ
    exact ⟨repl χ hχ s t h₁ h₂ d, by simp; omega, by simp; omega⟩
  | cut χ _ _ ih₁ ih₂ =>
    subst hΔ₀
    simp only [cutRank_cut, max_le_iff] at hc₁
    obtain ⟨d₁, c₁, h₁⟩ := ih₁ hc₁.2.1 hΓ (Finset.insert_comm _ _ _)
      (hΔ.trans (Finset.subset_insert _ _))
    obtain ⟨d₂, c₂, h₂⟩ := ih₂ hc₁.2.2 (hΓ.trans (Finset.subset_insert _ _)) rfl hΔ
    exact ⟨cut χ d₁ d₂, by simp; omega, by simp; omega⟩

open Classical in
/-- The principal case of the reduction lemma for a universal cut formula `∀'φ`: a derivation `e`
of `Γ', φ[t] ⇒ Δ'` and a derivation `d₁` of `Γ ⇒ Δ, ∀'φ`, with `Γ ⊆ Γ'` and `Δ ⊆ Δ'`, give a
derivation of `Γ' ⇒ Δ'` by a cut on `φ[t]` against the inversion of `d₁` at `t`. -/
private theorem exists_cut_inst {φ : L.BoundedFormula ℕ 1} {c : ℕ} (hφ : φ.all.depth ≤ c)
    (d₁ : LKDerivation Γ (insert φ.all Δ)) (hc₁ : d₁.cutRank ≤ c) {Γ' Δ' : Finset (L.Formula ℕ)}
    {t : L.Term ℕ} (e : LKDerivation (insert (φ.inst ![t]) Γ') Δ') (hc : e.cutRank ≤ c)
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    ∃ d : LKDerivation Γ' Δ', d.cutRank ≤ c ∧ d.height ≤ max d₁.height e.height + 1 := by
  obtain ⟨e₁, h₁, c₁⟩ := d₁.exists_allR_inversion t
  obtain ⟨e₁, h₂, c₂⟩ := e₁.exists_weaken hΓ (Finset.insert_subset_insert _ hΔ)
  simp only [depth_all] at hφ
  exact ⟨cut _ e₁ e, by simp; omega, by simp; omega⟩

open Classical in
/-- The reduction lemma for a universal cut formula `∀'φ`, by induction on the derivation `d₂` of
`Γ', ∀'φ ⇒ Δ'`, where `Γ ⊆ Γ'` and `Δ ⊆ Δ'`. Each left universal rule on `∀'φ`, with a term `t`, is
replaced by a cut on `φ[t]` against the inversion at `t` of the derivation `d₁` of `Γ ⇒ Δ, ∀'φ`. -/
private theorem exists_cutRank_le_height_le_of_cut_all_aux {φ : L.BoundedFormula ℕ 1} {c : ℕ}
    (hφ : φ.all.depth ≤ c) (d₁ : LKDerivation Γ (insert φ.all Δ)) (hc₁ : d₁.cutRank ≤ c)
    {Γ₀ Γ' Δ' : Finset (L.Formula ℕ)} (d₂ : LKDerivation Γ₀ Δ') (hc₂ : d₂.cutRank ≤ c)
    (hΓ₀ : Γ₀ = insert φ.all Γ') (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    ∃ d : LKDerivation Γ' Δ', d.cutRank ≤ c ∧ d.height ≤ d₁.height + d₂.height + 1 := by
  induction d₂ generalizing Γ' with
  | ax χ hχ hχΓ hχΔ => exact ⟨ax χ hχ (by grind [hχ.ne_all φ]) hχΔ, by simp, by simp⟩
  | botL h => exact ⟨botL (by grind [show (⊥ : L.Formula ℕ) ≠ φ.all from nofun]), by simp, by simp⟩
  | impL χ θ h _ _ ih₁ ih₂ =>
    subst hΓ₀
    simp only [cutRank_impL, max_le_iff] at hc₂
    obtain ⟨d₁, c₁, h₁⟩ := ih₁ hc₂.1 rfl hΓ (hΔ.trans (Finset.subset_insert _ _))
    obtain ⟨d₂, c₂, h₂⟩ := ih₂ hc₂.2 (Finset.insert_comm _ _ _)
      (hΓ.trans (Finset.subset_insert _ _)) hΔ
    exact ⟨impL χ θ (Finset.mem_of_mem_insert_of_ne h nofun) d₁ d₂, by simp; omega, by simp; omega⟩
  | impR χ θ h _ ih =>
    subst hΓ₀
    obtain ⟨d, c₁, h₁⟩ := ih (by simpa using hc₂) (Finset.insert_comm _ _ _)
      (hΓ.trans (Finset.subset_insert _ _)) (hΔ.trans (Finset.subset_insert _ _))
    exact ⟨impR χ θ h d, by simp; omega, by simp; omega⟩
  | allL χ t h _ ih =>
    subst hΓ₀
    obtain ⟨d, c₁, h₁⟩ := ih (by simpa using hc₂) (Finset.insert_comm _ _ _)
      (hΓ.trans (Finset.subset_insert _ _)) hΔ
    by_cases hχ : χ = φ
    · -- The principal case: cut on `φ[t]` against the inversion of `d₁` at `t`.
      subst hχ
      obtain ⟨d, c₂, h₂⟩ := exists_cut_inst hφ d₁ hc₁ d c₁ hΓ hΔ
      exact ⟨d, c₂, by simp; omega⟩
    · exact ⟨allL χ t (Finset.mem_of_mem_insert_of_ne h (mt all.inj hχ)) d, by simp; omega,
        by simp; omega⟩
  | allR χ y h hy _ ih =>
    subst hΓ₀
    obtain ⟨d, c₁, h₁⟩ := ih (by simpa using hc₂) rfl hΓ (hΔ.trans (Finset.subset_insert _ _))
    exact ⟨allR χ y h (fun ψ hψ => hy ψ (by grind)) d, by simp; omega, by simp; omega⟩
  | ref t _ ih =>
    subst hΓ₀
    obtain ⟨d, c₁, h₁⟩ := ih (by simpa using hc₂) (Finset.insert_comm _ _ _)
      (hΓ.trans (Finset.subset_insert _ _)) hΔ
    exact ⟨ref t d, by simp; omega, by simp; omega⟩
  | repl χ hχ s t h₁ h₂ _ ih =>
    subst hΓ₀
    obtain ⟨d, c₁, h₁'⟩ := ih (by simpa using hc₂) (Finset.insert_comm _ _ _)
      (hΓ.trans (Finset.subset_insert _ _)) hΔ
    exact ⟨repl χ hχ s t (by grind [(Formula.isAtomic_equal s t).ne_all φ])
      (by grind [(hχ.inst ![s]).ne_all φ]) d, by simp; omega, by simp; omega⟩
  | cut χ _ _ ih₁ ih₂ =>
    subst hΓ₀
    simp only [cutRank_cut, max_le_iff] at hc₂
    obtain ⟨d₁, c₁, h₁⟩ := ih₁ hc₂.2.1 rfl hΓ (hΔ.trans (Finset.subset_insert _ _))
    obtain ⟨d₂, c₂, h₂⟩ := ih₂ hc₂.2.2 (Finset.insert_comm _ _ _)
      (hΓ.trans (Finset.subset_insert _ _)) hΔ
    exact ⟨cut χ d₁ d₂, by simp; omega, by simp; omega⟩

open Classical in
/-- The reduction lemma: if `Γ ⇒ Δ, A` and `Γ, A ⇒ Δ` have derivations `d₁` and `d₂` whose cut
ranks are at most some `c ≥ depth A`, then `Γ ⇒ Δ` has a derivation of cut rank at most `c` and
height at most `d₁.height + d₂.height + 1`. In particular, a cut on `A` whose premises have
derivations of cut rank at most `depth A` can be removed without raising the cut rank above
`depth A`. -/
theorem exists_cutRank_le_height_le_of_cut {A : L.Formula ℕ} {c : ℕ} (hA : A.depth ≤ c)
    (d₁ : LKDerivation Γ (insert A Δ)) (d₂ : LKDerivation (insert A Γ) Δ) (hc₁ : d₁.cutRank ≤ c)
    (hc₂ : d₂.cutRank ≤ c) :
    ∃ d : LKDerivation Γ Δ, d.cutRank ≤ c ∧ d.height ≤ d₁.height + d₂.height + 1 := by
  -- `A` is principal on the right of `d₁` only in initial sequents unless it is an implication or
  -- a universal formula.
  have right {A : L.Formula ℕ} (d₁ : LKDerivation Γ (insert A Δ))
      (d₂ : LKDerivation (insert A Γ) Δ) (hc₁ : d₁.cutRank ≤ c) (hc₂ : d₂.cutRank ≤ c)
      (hA : ∀ φ ψ : L.Formula ℕ, A ≠ φ.imp ψ) (hA' : ∀ φ : L.BoundedFormula ℕ 1, A ≠ φ.all) :
      ∃ d : LKDerivation Γ Δ, d.cutRank ≤ c ∧ d.height ≤ d₁.height + d₂.height + 1 := by
    obtain ⟨d, c₁, h₁⟩ := exists_cutRank_le_height_le_of_cut_right_aux hA hA' d₂ hc₂ d₁ hc₁
      subset_rfl rfl subset_rfl
    exact ⟨d, by omega, by omega⟩
  cases A with
  | falsum => exact right d₁ d₂ hc₁ hc₂ (fun _ _ => nofun) (fun _ => nofun)
  | equal t₁ t₂ => exact right d₁ d₂ hc₁ hc₂ (fun _ _ => nofun) (fun _ => nofun)
  | rel R ts => exact right d₁ d₂ hc₁ hc₂ (fun _ _ => nofun) (fun _ => nofun)
  | imp φ ψ =>
    -- If either derivation is an initial sequent, so is `Γ ⇒ Δ`, since `φ → ψ` is not atomic.
    have hat : ¬(φ.imp ψ).IsAtomic := fun h => h.ne_imp φ ψ rfl
    by_cases h₁ : d₁.height = 0
    · obtain ⟨d, hd₀, hh₀⟩ := exists_height_eq_zero_of_insert_right hat d₁ h₁
      exact ⟨d, by omega, by omega⟩
    by_cases h₂ : d₂.height = 0
    · obtain ⟨d, hd₀, hh₀⟩ := exists_height_eq_zero_of_insert_left hat nofun d₂ h₂
      exact ⟨d, by omega, by omega⟩
    -- Otherwise invert both derivations, cut on `ψ` and then on `φ`.
    obtain ⟨e₁, he₁, ce₁⟩ := d₁.exists_impR_inversion
    obtain ⟨e₂, he₂, ce₂⟩ := d₂.exists_impL_inversion_left
    obtain ⟨e₃, he₃, ce₃⟩ := d₂.exists_impL_inversion_right
    obtain ⟨e₃, he₃', ce₃'⟩ := e₃.exists_weaken (Γ' := insert ψ (insert φ Γ)) (Δ' := Δ)
      (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) subset_rfl
    simp only [depth_imp] at hA
    exact ⟨cut φ e₂ (cut ψ e₁ e₃), by simp; omega, by simp; omega⟩
  | all φ =>
    obtain ⟨d, c₁, h₁⟩ := exists_cutRank_le_height_le_of_cut_all_aux hA d₁ hc₁ d₂ hc₂ rfl
      subset_rfl subset_rfl
    exact ⟨d, c₁, h₁⟩

/-! ### Lowering the cut rank -/

/-- Lowering the cut rank by one: a derivation of `Γ ⇒ Δ` of cut rank at most `c + 1` can be
replaced by a derivation of `Γ ⇒ Δ` of cut rank at most `c` whose height is at most `2 ^ h - 1`,
where `h` is the height of the given derivation. -/
theorem exists_cutRank_le_height_lt_two_pow {c : ℕ} (d : LKDerivation Γ Δ)
    (hd : d.cutRank ≤ c + 1) :
    ∃ d' : LKDerivation Γ Δ, d'.cutRank ≤ c ∧ d'.height < 2 ^ d.height := by
  induction d with
  | ax φ hφ hΓ hΔ => exact ⟨ax φ hφ hΓ hΔ, by simp, by simp⟩
  | botL h => exact ⟨botL h, by simp, by simp⟩
  | impL φ ψ h _ _ ih₁ ih₂ =>
    simp only [cutRank_impL, max_le_iff] at hd
    obtain ⟨d₁, c₁, h₁⟩ := ih₁ hd.1
    obtain ⟨d₂, c₂, h₂⟩ := ih₂ hd.2
    have := Nat.add_add_one_lt_two_pow_max_add_one h₁ h₂
    exact ⟨impL φ ψ h d₁ d₂, by simp; omega, by simp only [height_impL]; omega⟩
  | impR φ ψ h _ ih =>
    obtain ⟨d, c₁, h₁⟩ := ih (by simpa using hd)
    exact ⟨impR φ ψ h d, by simpa using c₁, by simp only [height_impR, pow_succ]; omega⟩
  | allL φ t h _ ih =>
    obtain ⟨d, c₁, h₁⟩ := ih (by simpa using hd)
    exact ⟨allL φ t h d, by simpa using c₁, by simp only [height_allL, pow_succ]; omega⟩
  | allR φ y h hy _ ih =>
    obtain ⟨d, c₁, h₁⟩ := ih (by simpa using hd)
    exact ⟨allR φ y h hy d, by simpa using c₁, by simp only [height_allR, pow_succ]; omega⟩
  | ref t _ ih =>
    obtain ⟨d, c₁, h₁⟩ := ih (by simpa using hd)
    exact ⟨ref t d, by simpa using c₁, by simp only [height_ref, pow_succ]; omega⟩
  | repl φ hφ s t h₁ h₂ _ ih =>
    obtain ⟨d, c₁, h₁'⟩ := ih (by simpa using hd)
    exact ⟨repl φ hφ s t h₁ h₂ d, by simpa using c₁, by simp only [height_repl, pow_succ]; omega⟩
  | cut φ _ _ ih₁ ih₂ =>
    -- The cut formula has depth at most `c`: apply the reduction lemma to the lowered premises.
    simp only [cutRank_cut, max_le_iff] at hd
    obtain ⟨d₁, c₁, h₁⟩ := ih₁ hd.2.1
    obtain ⟨d₂, c₂, h₂⟩ := ih₂ hd.2.2
    obtain ⟨d, c₃, h₃⟩ := exists_cutRank_le_height_le_of_cut (by omega) d₁ d₂ c₁ c₂
    have := Nat.add_add_one_lt_two_pow_max_add_one h₁ h₂
    exact ⟨d, c₃, by simp only [height_cut]; omega⟩

/-! ### Cut elimination -/

/-- Cut elimination with a height bound: every derivation `d` of `Γ ⇒ Δ` can be replaced by a
derivation of `Γ ⇒ Δ` without cuts whose height is at most the tower
`Nat.tower d.cutRank d.height = 2 ^ 2 ^ ⋯ ^ 2 ^ d.height` of `d.cutRank` twos. -/
theorem exists_cutRank_eq_zero_height_le (d : LKDerivation Γ Δ) :
    ∃ d' : LKDerivation Γ Δ, d'.cutRank = 0 ∧ d'.height ≤ Nat.tower d.cutRank d.height := by
  -- Lower the cut rank one step at a time, by induction on a bound `c` for it.
  suffices ∀ c (d : LKDerivation Γ Δ), d.cutRank ≤ c →
      ∃ d' : LKDerivation Γ Δ, d'.cutRank = 0 ∧ d'.height ≤ Nat.tower c d.height from
    this _ d le_rfl
  intro c
  induction c with
  | zero => exact fun d hd => ⟨d, by omega, by simp⟩
  | succ c ih =>
    intro d hd
    obtain ⟨e, c₁, h₁⟩ := d.exists_cutRank_le_height_lt_two_pow hd
    obtain ⟨d', c₂, h₂⟩ := ih e c₁
    exact ⟨d', c₂, h₂.trans ((Nat.monotone_tower c h₁.le).trans (Nat.tower_succ' c _).ge)⟩

end TauCeti.SequentCalculus.LKDerivation

namespace TauCeti.SequentCalculus

variable {L : Language.{u, v}}

/-- `IsSubformulaInstance S` is the least predicate containing `S` closed under taking either
side of an implication and instantiating the body of a universal formula at any term. -/
inductive IsSubformulaInstance {α : Type*} (S : Set (L.Formula α)) : L.Formula α → Prop
  /-- Each formula of `S` is a subformula instance of `S`. -/
  | mem {φ} : φ ∈ S → IsSubformulaInstance S φ
  /-- Take the antecedent of a subformula instance `φ → ψ`. -/
  | imp_left {φ ψ : L.Formula α} : IsSubformulaInstance S (φ.imp ψ) → IsSubformulaInstance S φ
  /-- Take the consequent of a subformula instance `φ → ψ`. -/
  | imp_right {φ ψ : L.Formula α} : IsSubformulaInstance S (φ.imp ψ) → IsSubformulaInstance S ψ
  /-- Instantiate the body of a subformula instance `∀′φ` at a term `t`. -/
  | all_inst {φ : L.BoundedFormula α 1} (t : L.Term α) :
      IsSubformulaInstance S φ.all → IsSubformulaInstance S (φ.inst ![t])

/-- A predicate containing `S` and closed under implication projections and universal
instantiation contains every subformula instance of `S`. -/
theorem IsSubformulaInstance.least {α : Type*} {S : Set (L.Formula α)}
    {P : L.Formula α → Prop} (hS : ∀ ⦃φ⦄, φ ∈ S → P φ)
    (hImpLeft : ∀ ⦃φ ψ : L.Formula α⦄, P (φ.imp ψ) → P φ)
    (hImpRight : ∀ ⦃φ ψ : L.Formula α⦄, P (φ.imp ψ) → P ψ)
    (hAll : ∀ ⦃φ : L.BoundedFormula α 1⦄ (t : L.Term α), P φ.all → P (φ.inst ![t]))
    {φ : L.Formula α} (hφ : IsSubformulaInstance S φ) : P φ := by
  induction hφ with
  | mem h => exact hS h
  | imp_left _ ih => exact hImpLeft ih
  | imp_right _ ih => exact hImpRight ih
  | all_inst t _ ih => exact hAll t ih

namespace LKDerivation

/-- In a derivation `d` of cut rank zero, every formula is atomic or a subformula instance
of a formula in the end sequent. Compare Buss, Proposition 1.2.4 (the propositional case),
and Gallier, §5.6 (equality can introduce new atomic formulas). -/
theorem subformula_property {Γ Δ : Finset (L.Formula ℕ)} (d : LKDerivation Γ Δ)
    (hd : d.cutRank = 0) {φ : L.Formula ℕ} (hφ : φ ∈ d.formulas) :
    φ.IsAtomic ∨ IsSubformulaInstance (↑Γ ∪ ↑Δ) φ := by
  classical
  let S : Set (L.Formula ℕ) := ↑Γ ∪ ↑Δ
  let P : Set (L.Formula ℕ) := {χ | χ.IsAtomic ∨ IsSubformulaInstance S χ}
  have imp_closed {A B : L.Formula ℕ} (h : A.imp B ∈ P) : A ∈ P ∧ B ∈ P := by
    have hAB : IsSubformulaInstance S (A.imp B) :=
      Or.resolve_left h (fun ha => ha.ne_imp A B rfl)
    exact ⟨.inr hAB.imp_left, .inr hAB.imp_right⟩
  have all_closed {A : L.BoundedFormula ℕ 1} (t : L.Term ℕ) (h : A.all ∈ P) :
      A.inst ![t] ∈ P :=
    .inr ((Or.resolve_left h (not_all_isAtomic A)).all_inst t)
  -- Fix the end-sequent closure while checking each premise of the derivation.
  suffices h : ∀ {Γ₀ Δ₀ : Finset (L.Formula ℕ)} (e : LKDerivation Γ₀ Δ₀),
      e.cutRank = 0 → ↑Γ₀ ∪ ↑Δ₀ ⊆ P → e.formulas ⊆ P from
    h d hd (fun _ hx => Or.inr (.mem hx)) hφ
  intro Γ₀ Δ₀ e he hEnd
  induction e <;>
    simp only [formulas_ax, formulas_botL, formulas_impL, formulas_impR, formulas_allL,
      formulas_allR, formulas_ref, formulas_repl, formulas_cut, cutRank_impL, cutRank_impR,
      cutRank_allL, cutRank_allR, cutRank_ref, cutRank_repl, cutRank_cut, Set.union_subset_iff,
      Finset.coe_insert, Set.insert_subset_iff] at *
  case ax | botL => exact hEnd
  case impL A B h _ _ ih₁ ih₂ =>
    have hAB := imp_closed (hEnd.1 h)
    exact ⟨⟨hEnd, ih₁ (by omega) ⟨hEnd.1, hAB.1, hEnd.2⟩⟩,
      ih₂ (by omega) ⟨⟨hAB.2, hEnd.1⟩, hEnd.2⟩⟩
  case impR A B h _ ih =>
    have hAB := imp_closed (hEnd.2 h)
    exact ⟨hEnd, ih he ⟨⟨hAB.1, hEnd.1⟩, ⟨hAB.2, hEnd.2⟩⟩⟩
  case allL _ t h _ ih =>
    exact ⟨hEnd, ih he ⟨⟨all_closed t (hEnd.1 h), hEnd.1⟩, hEnd.2⟩⟩
  case allR _ y h _ _ ih =>
    exact ⟨hEnd, ih he ⟨hEnd.1, ⟨all_closed (Term.var y) (hEnd.2 h), hEnd.2⟩⟩⟩
  case ref t _ ih =>
    exact ⟨hEnd, ih he ⟨⟨Or.inl (Formula.isAtomic_equal t t), hEnd.1⟩, hEnd.2⟩⟩
  case repl A hA _ t _ _ _ ih =>
    exact ⟨hEnd, ih he ⟨⟨Or.inl (hA.inst ![t]), hEnd.1⟩, hEnd.2⟩⟩
  case cut => omega

end LKDerivation

end TauCeti.SequentCalculus

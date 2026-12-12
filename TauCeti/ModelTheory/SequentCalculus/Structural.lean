/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SequentCalculus.Derivation

/-!
# Structural lemmas of the sequent calculus `LK`

This file proves the structural properties of the sequent calculus `LK` with equality that
completeness and cut elimination use: substitution and weakening, inversion of the rules for
implication and of the right universal rule, and the identity lemma. Each transformation of a
derivation keeps its height and its cut rank (or lowers them), so it can be applied inside the
height-bounded arguments of cut elimination.

* *Substitution and weakening.* A derivation of `Γ ⇒ Δ` gives one of any sequent `Γ' ⇒ Δ'`
  that contains the result of substituting terms for the free variables in every formula of
  `Γ ⇒ Δ`, with the same height and cut rank. Weakening is the case of the identity substitution.
  Eigenvariables are renamed along the way: the induction runs over all substitutions at once,
  and at a right universal rule the substitution is updated to send the eigenvariable to a
  variable that is fresh for the target sequent.
* *Inversion.* From `Γ ⇒ Δ, φ → ψ` one obtains `Γ, φ ⇒ Δ, ψ`; from `Γ, φ → ψ ⇒ Δ` one obtains
  `Γ ⇒ Δ, φ` and `Γ, ψ ⇒ Δ`; and from `Γ ⇒ Δ, ∀'φ` one obtains `Γ ⇒ Δ, φ[t]` for every term
  `t`. In each case the principal formula is removed, and the height and the cut rank do not
  grow. Inversion works because initial sequents share an atomic formula, never a compound one.
* *Identity.* A sequent whose antecedent and succedent share a formula has a derivation without
  cuts.

The left universal rule has no such inversion: `∀x P(x) ⇒ P(x₀)` is derivable while
`P(x₁) ⇒ P(x₀)` is not valid, which is why the principal formula of that rule stays in its
premise.

## Main results

* `TauCeti.SequentCalculus.LKDerivation.exists_subst`: substitution of terms for free variables,
  followed by weakening.
* `TauCeti.SequentCalculus.LKDerivation.exists_weaken`: weakening.
* `TauCeti.SequentCalculus.LKDerivation.exists_impR_inversion`: inversion of right implication.
* `TauCeti.SequentCalculus.LKDerivation.exists_impL_inversion_left`,
  `TauCeti.SequentCalculus.LKDerivation.exists_impL_inversion_right`: inversion of left
  implication.
* `TauCeti.SequentCalculus.LKDerivation.exists_image_not_inversion`: negations in the antecedent
  move to the succedent.
* `TauCeti.SequentCalculus.LKDerivation.exists_allR_inversion`: inversion of the right universal
  rule.
* `TauCeti.SequentCalculus.LKDerivation.exists_cutRank_eq_zero_of_mem`: the identity lemma.

## References

* Jean H. Gallier, *Logic for Computer Science: Foundations of Automatic Theorem Proving*, second
  edition, Dover, 2015, Lemmas 6.4.4, 6.4.5 and 6.4.6 (weakening, substitution and inversion for
  `G1nnf`, preserving height and cut rank).
-/

public section

universe u v

open FirstOrder Language BoundedFormula

namespace TauCeti.SequentCalculus.LKDerivation

variable {L : Language.{u, v}} {Γ Δ : Finset (L.Formula ℕ)}

/-! ### Substitution and weakening -/

open Classical in
/-- If the substitution `σ` sends every formula of `Γ` into `Γ'`, then it sends every formula of
`Γ, χ` into `Γ', χ'` for any `χ'` that `σ` sends `χ` to. -/
private theorem forall_mem_insert_subst {σ : ℕ → L.Term ℕ} {Γ' : Finset (L.Formula ℕ)}
    {χ χ' : L.Formula ℕ} (hχ : χ.subst σ = χ') (hΓ : ∀ φ ∈ Γ, φ.subst σ ∈ Γ') :
    ∀ φ ∈ insert χ Γ, φ.subst σ ∈ insert χ' Γ' := by
  intro φ hφ
  rcases Finset.mem_insert.1 hφ with rfl | hφ
  · exact hχ ▸ Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (hΓ φ hφ)

open Classical in
/-- Substitution and weakening: if a substitution `σ` of terms for the free variables sends every
formula of `Γ` into `Γ'` and every formula of `Δ` into `Δ'`, then a derivation of `Γ ⇒ Δ` gives a
derivation of `Γ' ⇒ Δ'` of the same height and cut rank. Eigenvariables of the right universal
rule are renamed to variables fresh for the new sequent. -/
theorem exists_subst (d : LKDerivation Γ Δ) (σ : ℕ → L.Term ℕ) {Γ' Δ' : Finset (L.Formula ℕ)}
    (hΓ : ∀ φ ∈ Γ, φ.subst σ ∈ Γ') (hΔ : ∀ φ ∈ Δ, φ.subst σ ∈ Δ') :
    ∃ d' : LKDerivation Γ' Δ', d'.height = d.height ∧ d'.cutRank = d.cutRank := by
  induction d generalizing σ Γ' Δ' with
  | ax φ hφ hφΓ hφΔ => exact ⟨ax _ (hφ.subst σ) (hΓ φ hφΓ) (hΔ φ hφΔ), by simp, by simp⟩
  | botL h => exact ⟨botL (by simpa using hΓ _ h), by simp, by simp⟩
  | impL φ ψ h _ _ ih₁ ih₂ =>
    obtain ⟨d₁, h₁, c₁⟩ := ih₁ σ hΓ (forall_mem_insert_subst rfl hΔ)
    obtain ⟨d₂, h₂, c₂⟩ := ih₂ σ (forall_mem_insert_subst rfl hΓ) hΔ
    exact ⟨impL _ _ (by simpa using hΓ _ h) d₁ d₂, by simp [h₁, h₂], by simp [c₁, c₂]⟩
  | impR φ ψ h _ ih =>
    obtain ⟨d, h₁, c₁⟩ := ih σ (forall_mem_insert_subst rfl hΓ) (forall_mem_insert_subst rfl hΔ)
    exact ⟨impR _ _ (by simpa using hΔ _ h) d, by simp [h₁], by simp [c₁]⟩
  | allL φ t h _ ih =>
    obtain ⟨d, h₁, c₁⟩ := ih σ (forall_mem_insert_subst (subst_inst₁ φ t σ) hΓ) hΔ
    exact ⟨allL _ _ (by simpa using hΓ _ h) d, by simp [h₁], by simp [c₁]⟩
  | @allR Γ Δ φ y h hy _ ih =>
    -- Send the eigenvariable `y` to a variable `z` that is fresh for `Γ' ∪ Δ'`.
    obtain ⟨z, hz⟩ := exists_forall_notMem_freeVarFinset (Γ' ∪ Δ')
    have hσ {χ : L.Formula ℕ} (hχ : χ ∈ Γ ∪ Δ) :
        χ.subst (Function.update σ y (Term.var z)) = χ.subst σ :=
      subst_update_of_notMem _ (hy χ hχ)
    obtain ⟨d, h₁, c₁⟩ := ih (Function.update σ y (Term.var z))
      (fun χ hχ => hσ (Finset.mem_union_left _ hχ) ▸ hΓ χ hχ)
      (forall_mem_insert_subst (subst_update_inst_var _ (hy _ (Finset.mem_union_right _ h)))
        fun χ hχ => hσ (Finset.mem_union_right _ hχ) ▸ hΔ χ hχ)
    exact ⟨allR _ z (by simpa using hΔ _ h) hz d, by simp [h₁], by simp [c₁]⟩
  | ref t _ ih =>
    obtain ⟨d, h₁, c₁⟩ := ih σ (forall_mem_insert_subst (Formula.subst_equal t t σ) hΓ) hΔ
    exact ⟨ref _ d, by simp [h₁], by simp [c₁]⟩
  | repl φ hφ s t h₁ h₂ _ ih =>
    obtain ⟨d, h₁', c₁⟩ := ih σ (forall_mem_insert_subst (subst_inst₁ φ t σ) hΓ) hΔ
    exact ⟨repl _ (hφ.subst σ) _ _ (Formula.subst_equal s t σ ▸ hΓ _ h₁)
      (subst_inst₁ φ s σ ▸ hΓ _ h₂) d, by simp [h₁'], by simp [c₁]⟩
  | cut φ _ _ ih₁ ih₂ =>
    obtain ⟨d₁, h₁, c₁⟩ := ih₁ σ hΓ (forall_mem_insert_subst rfl hΔ)
    obtain ⟨d₂, h₂, c₂⟩ := ih₂ σ (forall_mem_insert_subst rfl hΓ) hΔ
    exact ⟨cut _ d₁ d₂, by simp [h₁, h₂], by simp [c₁, c₂]⟩

/-- Weakening: a derivation of `Γ ⇒ Δ` gives a derivation of the same height and cut rank of
every sequent `Γ' ⇒ Δ'` with `Γ ⊆ Γ'` and `Δ ⊆ Δ'`. -/
theorem exists_weaken (d : LKDerivation Γ Δ) {Γ' Δ' : Finset (L.Formula ℕ)} (hΓ : Γ ⊆ Γ')
    (hΔ : Δ ⊆ Δ') :
    ∃ d' : LKDerivation Γ' Δ', d'.height = d.height ∧ d'.cutRank = d.cutRank :=
  d.exists_subst Term.var (fun φ hφ => (subst_var φ).symm ▸ hΓ hφ)
    (fun φ hφ => (subst_var φ).symm ▸ hΔ hφ)

open Classical in
/-- Exchanging two formulas inserted into the antecedent keeps bounds on height and cut rank. -/
private theorem exists_insert_comm_left {a b : L.Formula ℕ} {h c : ℕ}
    (H : ∃ d : LKDerivation (insert a (insert b Γ)) Δ, d.height ≤ h ∧ d.cutRank ≤ c) :
    ∃ d : LKDerivation (insert b (insert a Γ)) Δ, d.height ≤ h ∧ d.cutRank ≤ c :=
  Finset.insert_comm a b Γ ▸ H

open Classical in
/-- Exchanging two formulas inserted into the succedent keeps bounds on height and cut rank. -/
private theorem exists_insert_comm_right {a b : L.Formula ℕ} {h c : ℕ}
    (H : ∃ d : LKDerivation Γ (insert a (insert b Δ)), d.height ≤ h ∧ d.cutRank ≤ c) :
    ∃ d : LKDerivation Γ (insert b (insert a Δ)), d.height ≤ h ∧ d.cutRank ≤ c :=
  Finset.insert_comm a b Δ ▸ H

/-! ### The identity lemma -/

open Classical in
/-- The identity lemma: a sequent whose antecedent and succedent share a formula has a derivation
without cuts. -/
theorem exists_cutRank_eq_zero_of_mem {φ : L.Formula ℕ} (hΓ : φ ∈ Γ) (hΔ : φ ∈ Δ) :
    ∃ d : LKDerivation Γ Δ, d.cutRank = 0 := by
  -- Induction on the depth of the shared formula.
  induction hn : φ.depth using Nat.strong_induction_on generalizing φ Γ Δ with
  | _ n ih =>
  cases φ with
  | falsum => exact ⟨botL hΓ, by simp⟩
  -- `Term.bdEqual` and `Relations.boundedFormula` are the constructors `equal` and `rel`.
  | equal t₁ t₂ => exact ⟨ax (equal t₁ t₂) (IsAtomic.equal t₁ t₂) hΓ hΔ, cutRank_ax ..⟩
  | rel R ts => exact ⟨ax (rel R ts) (IsAtomic.rel R ts) hΓ hΔ, cutRank_ax ..⟩
  | imp φ ψ =>
    -- Right implication, then left implication.
    simp only [depth_imp] at hn
    obtain ⟨d₁, c₁⟩ := ih φ.depth (by omega) (Finset.mem_insert_self φ Γ)
      (Finset.mem_insert_self φ (insert ψ Δ)) rfl
    obtain ⟨d₂, c₂⟩ := ih ψ.depth (by omega) (Finset.mem_insert_self ψ (insert φ Γ))
      (Finset.mem_insert_self ψ Δ) rfl
    exact ⟨impR φ ψ hΔ (impL φ ψ (Finset.mem_insert_of_mem hΓ) d₁ d₂), by simp [c₁, c₂]⟩
  | all φ =>
    -- Right universal rule at a fresh variable `z`, then left universal rule at `z`.
    simp only [depth_all] at hn
    obtain ⟨z, hz⟩ := exists_forall_notMem_freeVarFinset (Γ ∪ Δ)
    obtain ⟨d, c⟩ := ih (φ.inst ![Term.var z]).depth (by simp; omega)
      (Finset.mem_insert_self _ Γ) (Finset.mem_insert_self _ Δ) rfl
    exact ⟨allR φ z hΔ hz (allL φ (Term.var z) hΓ d), by simp [c]⟩

/-! ### Inversion of the implication rules -/

open Classical in
/-- Inversion of right implication, with the succedent `Δ₀ = Δ, φ → ψ` named for induction. -/
private theorem exists_impR_inversion_aux {φ ψ : L.Formula ℕ} {Δ₀ : Finset (L.Formula ℕ)}
    (d : LKDerivation Γ Δ₀) (Δ : Finset (L.Formula ℕ)) (hΔ₀ : Δ₀ = insert (φ.imp ψ) Δ) :
    ∃ d' : LKDerivation (insert φ Γ) (insert ψ Δ),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  induction d generalizing Δ with
  | ax χ hχ hχΓ hχΔ =>
    subst hΔ₀
    exact ⟨ax χ hχ (Finset.mem_insert_of_mem hχΓ) (by grind [hχ.ne_imp φ ψ]), by simp, by simp⟩
  | botL h => exact ⟨botL (Finset.mem_insert_of_mem h), by simp, by simp⟩
  | impL χ θ h _ _ ih₁ ih₂ =>
    subst hΔ₀
    obtain ⟨d₁, h₁, c₁⟩ := exists_insert_comm_right (ih₁ (insert χ Δ) (Finset.insert_comm _ _ _))
    obtain ⟨d₂, h₂, c₂⟩ := exists_insert_comm_left (ih₂ Δ rfl)
    exact ⟨impL χ θ (Finset.mem_insert_of_mem h) d₁ d₂, by simp; omega, by simp; omega⟩
  | @impR Γ₀ _ χ θ h _ ih =>
    subst hΔ₀
    obtain ⟨d, h₁, c₁⟩ := ih (insert θ Δ) (Finset.insert_comm _ _ _)
    by_cases hχθ : χ.imp θ = φ.imp ψ
    · -- The principal case: the premise is `Γ, φ ⇒ Δ, φ → ψ, ψ`.
      cases hχθ
      obtain ⟨d', h₂, c₂⟩ := d.exists_weaken (Γ' := insert φ Γ₀) (Δ' := insert ψ Δ) (by simp)
        (by simp)
      exact ⟨d', by simp; omega, by simp; omega⟩
    · obtain ⟨d, h₂, c₂⟩ := exists_insert_comm_left (exists_insert_comm_right ⟨d, h₁, c₁⟩)
      exact ⟨impR χ θ (by grind) d, by simp; omega, by simp; omega⟩
  | allL χ t h _ ih =>
    obtain ⟨d, h₁, c₁⟩ := exists_insert_comm_left (ih Δ hΔ₀)
    exact ⟨allL χ t (Finset.mem_insert_of_mem h) d, by simp; omega, by simp; omega⟩
  | allR χ y h hy _ ih =>
    subst hΔ₀
    obtain ⟨d, h₁, c₁⟩ := exists_insert_comm_right (ih (insert _ Δ) (Finset.insert_comm _ _ _))
    -- The eigenvariable is fresh for `φ → ψ`, hence for `φ` and for `ψ`.
    have hφψ : y ∉ φ.freeVarFinset ∧ y ∉ ψ.freeVarFinset := by
      simpa using hy (φ.imp ψ) (by simp)
    exact ⟨allR χ y (by grind) (by grind) d, by simp; omega, by simp; omega⟩
  | ref t _ ih =>
    obtain ⟨d, h₁, c₁⟩ := exists_insert_comm_left (ih Δ hΔ₀)
    exact ⟨ref t d, by simp; omega, by simp; omega⟩
  | repl χ hχ s t h₁ h₂ _ ih =>
    obtain ⟨d, h₁', c₁⟩ := exists_insert_comm_left (ih Δ hΔ₀)
    exact ⟨repl χ hχ s t (Finset.mem_insert_of_mem h₁) (Finset.mem_insert_of_mem h₂) d,
      by simp; omega, by simp; omega⟩
  | cut χ _ _ ih₁ ih₂ =>
    subst hΔ₀
    obtain ⟨d₁, h₁, c₁⟩ := exists_insert_comm_right (ih₁ (insert χ Δ) (Finset.insert_comm _ _ _))
    obtain ⟨d₂, h₂, c₂⟩ := exists_insert_comm_left (ih₂ Δ rfl)
    exact ⟨cut χ d₁ d₂, by simp; omega, by simp; omega⟩

open Classical in
/-- Inversion of right implication: a derivation of `Γ ⇒ Δ, φ → ψ` gives a derivation of
`Γ, φ ⇒ Δ, ψ` of no greater height and cut rank. -/
theorem exists_impR_inversion {φ ψ : L.Formula ℕ} (d : LKDerivation Γ (insert (φ.imp ψ) Δ)) :
    ∃ d' : LKDerivation (insert φ Γ) (insert ψ Δ),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank :=
  exists_impR_inversion_aux d Δ rfl

open Classical in
/-- Inversion of left implication towards its left premise, with the antecedent
`Γ₀ = Γ, φ → ψ` named for induction. -/
private theorem exists_impL_inversion_left_aux {φ ψ : L.Formula ℕ} {Γ₀ : Finset (L.Formula ℕ)}
    (d : LKDerivation Γ₀ Δ) (Γ : Finset (L.Formula ℕ)) (hΓ₀ : Γ₀ = insert (φ.imp ψ) Γ) :
    ∃ d' : LKDerivation Γ (insert φ Δ), d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  induction d generalizing Γ with
  | ax χ hχ hχΓ hχΔ =>
    subst hΓ₀
    exact ⟨ax χ hχ (by grind [hχ.ne_imp φ ψ]) (Finset.mem_insert_of_mem hχΔ), by simp, by simp⟩
  | botL h =>
    subst hΓ₀
    exact ⟨botL (Finset.mem_of_mem_insert_of_ne h nofun), by simp, by simp⟩
  | @impL _ Δ₀ χ θ h _ _ ih₁ ih₂ =>
    subst hΓ₀
    obtain ⟨d₁, h₁, c₁⟩ := ih₁ Γ rfl
    by_cases hχθ : χ.imp θ = φ.imp ψ
    · -- The principal case: the left premise is `Γ, φ → ψ ⇒ Δ, φ`.
      cases hχθ
      obtain ⟨d', h₂, c₂⟩ := d₁.exists_weaken (Γ' := Γ) (Δ' := insert φ Δ₀) subset_rfl (by simp)
      exact ⟨d', by simp; omega, by simp; omega⟩
    · obtain ⟨d₁, h₁', c₁'⟩ := exists_insert_comm_right ⟨d₁, h₁, c₁⟩
      obtain ⟨d₂, h₂, c₂⟩ := ih₂ (insert θ Γ) (Finset.insert_comm _ _ _)
      exact ⟨impL χ θ (by grind) d₁ d₂, by simp; omega, by simp; omega⟩
  | impR χ θ h _ ih =>
    obtain ⟨d, h₁, c₁⟩ := exists_insert_comm_right (ih (insert χ Γ) (by grind))
    exact ⟨impR χ θ (Finset.mem_insert_of_mem h) d, by simp; omega, by simp; omega⟩
  | allL χ t h _ ih =>
    subst hΓ₀
    obtain ⟨d, h₁, c₁⟩ := ih (insert _ Γ) (Finset.insert_comm _ _ _)
    exact ⟨allL χ t (by grind) d, by simp; omega, by simp; omega⟩
  | allR χ y h hy _ ih =>
    subst hΓ₀
    obtain ⟨d, h₁, c₁⟩ := exists_insert_comm_right (ih Γ rfl)
    -- The eigenvariable is fresh for `φ → ψ`, hence for `φ`.
    have hφψ : y ∉ φ.freeVarFinset ∧ y ∉ ψ.freeVarFinset := by
      simpa using hy (φ.imp ψ) (by simp)
    exact ⟨allR χ y (Finset.mem_insert_of_mem h) (by grind) d, by simp; omega, by simp; omega⟩
  | ref t _ ih =>
    obtain ⟨d, h₁, c₁⟩ := ih (insert (t.equal t) Γ) (by grind)
    exact ⟨ref t d, by simp; omega, by simp; omega⟩
  | repl χ hχ s t h₁ h₂ _ ih =>
    subst hΓ₀
    obtain ⟨d, h₁', c₁⟩ := ih (insert _ Γ) (Finset.insert_comm _ _ _)
    exact ⟨repl χ hχ s t (by grind [(Formula.isAtomic_equal s t).ne_imp φ ψ])
      (by grind [(hχ.inst ![s]).ne_imp φ ψ]) d, by simp; omega, by simp; omega⟩
  | cut χ _ _ ih₁ ih₂ =>
    subst hΓ₀
    obtain ⟨d₁, h₁, c₁⟩ := exists_insert_comm_right (ih₁ Γ rfl)
    obtain ⟨d₂, h₂, c₂⟩ := ih₂ (insert χ Γ) (Finset.insert_comm _ _ _)
    exact ⟨cut χ d₁ d₂, by simp; omega, by simp; omega⟩

open Classical in
/-- Inversion of left implication towards its left premise: a derivation of `Γ, φ → ψ ⇒ Δ`
gives a derivation of `Γ ⇒ Δ, φ` of no greater height and cut rank. -/
theorem exists_impL_inversion_left {φ ψ : L.Formula ℕ} (d : LKDerivation (insert (φ.imp ψ) Γ) Δ) :
    ∃ d' : LKDerivation Γ (insert φ Δ), d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank :=
  exists_impL_inversion_left_aux d Γ rfl

open Classical in
/-- Negations move from the antecedent to the succedent: a derivation of
`Γ, ¬δ₁, …, ¬δₘ ⇒ Δ` gives a derivation of `Γ ⇒ Δ, δ₁, …, δₘ` of no greater height and cut rank.
This is inversion of left implication on each `¬δᵢ = δᵢ → ⊥`. -/
theorem exists_image_not_inversion (Θ : Finset (L.Formula ℕ))
    (d : LKDerivation (Γ ∪ Θ.image BoundedFormula.not) Δ) :
    ∃ d' : LKDerivation Γ (Δ ∪ Θ), d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  induction Θ using Finset.induction_on generalizing Δ with
  | empty =>
    obtain ⟨d', h, c⟩ := d.exists_weaken (Γ' := Γ) (Δ' := Δ ∪ ∅) (by simp) (by simp)
    exact ⟨d', h.le, c.le⟩
  | insert δ Θ _ ih =>
    obtain ⟨d₁, h₁, c₁⟩ := d.exists_weaken
      (Γ' := insert (δ.imp ⊥) (Γ ∪ Θ.image BoundedFormula.not)) (Δ' := Δ)
      (by rw [Finset.image_insert, Finset.union_insert]; exact subset_rfl) subset_rfl
    obtain ⟨d₂, h₂, c₂⟩ := exists_impL_inversion_left d₁
    obtain ⟨d₃, h₃, c₃⟩ := ih d₂
    obtain ⟨d₄, h₄, c₄⟩ := d₃.exists_weaken (Γ' := Γ) (Δ' := Δ ∪ insert δ Θ) subset_rfl
      (by rw [Finset.insert_union, Finset.union_insert])
    exact ⟨d₄, by omega, by omega⟩

open Classical in
/-- Inversion of left implication towards its right premise, with the antecedent
`Γ₀ = Γ, φ → ψ` named for induction. -/
private theorem exists_impL_inversion_right_aux {φ ψ : L.Formula ℕ} {Γ₀ : Finset (L.Formula ℕ)}
    (d : LKDerivation Γ₀ Δ) (Γ : Finset (L.Formula ℕ)) (hΓ₀ : Γ₀ = insert (φ.imp ψ) Γ) :
    ∃ d' : LKDerivation (insert ψ Γ) Δ, d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  induction d generalizing Γ with
  | ax χ hχ hχΓ hχΔ =>
    subst hΓ₀
    exact ⟨ax χ hχ (by grind [hχ.ne_imp φ ψ]) hχΔ, by simp, by simp⟩
  | botL h =>
    subst hΓ₀
    exact ⟨botL (Finset.mem_insert_of_mem (Finset.mem_of_mem_insert_of_ne h nofun)), by simp,
      by simp⟩
  | @impL _ Δ₀ χ θ h _ _ ih₁ ih₂ =>
    subst hΓ₀
    obtain ⟨d₂, h₂, c₂⟩ := exists_insert_comm_left (ih₂ (insert θ Γ) (Finset.insert_comm _ _ _))
    by_cases hχθ : χ.imp θ = φ.imp ψ
    · -- The principal case: the right premise is `Γ, φ → ψ, ψ ⇒ Δ`.
      cases hχθ
      obtain ⟨d', h₃, c₃⟩ := d₂.exists_weaken (Γ' := insert ψ Γ) (Δ' := Δ₀) (by simp) subset_rfl
      exact ⟨d', by simp; omega, by simp; omega⟩
    · obtain ⟨d₁, h₁, c₁⟩ := ih₁ Γ rfl
      exact ⟨impL χ θ (by grind) d₁ d₂, by simp; omega, by simp; omega⟩
  | impR χ θ h _ ih =>
    obtain ⟨d, h₁, c₁⟩ := exists_insert_comm_left (ih (insert χ Γ) (by grind))
    exact ⟨impR χ θ h d, by simp; omega, by simp; omega⟩
  | allL χ t h _ ih =>
    subst hΓ₀
    obtain ⟨d, h₁, c₁⟩ := exists_insert_comm_left (ih (insert _ Γ) (Finset.insert_comm _ _ _))
    exact ⟨allL χ t (by grind) d, by simp; omega, by simp; omega⟩
  | allR χ y h hy _ ih =>
    subst hΓ₀
    obtain ⟨d, h₁, c₁⟩ := ih Γ rfl
    -- The eigenvariable is fresh for `φ → ψ`, hence for `ψ`.
    have hφψ : y ∉ φ.freeVarFinset ∧ y ∉ ψ.freeVarFinset := by
      simpa using hy (φ.imp ψ) (by simp)
    exact ⟨allR χ y h (by grind) d, by simp; omega, by simp; omega⟩
  | ref t _ ih =>
    obtain ⟨d, h₁, c₁⟩ := exists_insert_comm_left (ih (insert (t.equal t) Γ) (by grind))
    exact ⟨ref t d, by simp; omega, by simp; omega⟩
  | repl χ hχ s t h₁ h₂ _ ih =>
    subst hΓ₀
    obtain ⟨d, h₁', c₁⟩ := exists_insert_comm_left (ih (insert _ Γ) (Finset.insert_comm _ _ _))
    exact ⟨repl χ hχ s t (by grind [(Formula.isAtomic_equal s t).ne_imp φ ψ])
      (by grind [(hχ.inst ![s]).ne_imp φ ψ]) d, by simp; omega, by simp; omega⟩
  | cut χ _ _ ih₁ ih₂ =>
    subst hΓ₀
    obtain ⟨d₁, h₁, c₁⟩ := ih₁ Γ rfl
    obtain ⟨d₂, h₂, c₂⟩ := exists_insert_comm_left (ih₂ (insert χ Γ) (Finset.insert_comm _ _ _))
    exact ⟨cut χ d₁ d₂, by simp; omega, by simp; omega⟩

open Classical in
/-- Inversion of left implication towards its right premise: a derivation of `Γ, φ → ψ ⇒ Δ`
gives a derivation of `Γ, ψ ⇒ Δ` of no greater height and cut rank. -/
theorem exists_impL_inversion_right {φ ψ : L.Formula ℕ} (d : LKDerivation (insert (φ.imp ψ) Γ) Δ) :
    ∃ d' : LKDerivation (insert ψ Γ) Δ, d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank :=
  exists_impL_inversion_right_aux d Γ rfl

/-! ### Inversion of the right universal rule -/

open Classical in
/-- Substitution for an eigenvariable: if `y` occurs free in no formula of `Γ ∪ Δ` and not in
`χ`, then a derivation of `Γ ⇒ Δ, χ[y]` gives a derivation of `Γ ⇒ Δ, χ[s]` of the same height
and cut rank, for every term `s`. -/
private theorem exists_subst_eigenvariable {χ : L.BoundedFormula ℕ 1} {y : ℕ}
    (hχ : y ∉ χ.freeVarFinset) (hy : ∀ θ ∈ Γ ∪ Δ, y ∉ θ.freeVarFinset)
    (d : LKDerivation Γ (insert (χ.inst ![Term.var y]) Δ)) (s : L.Term ℕ) :
    ∃ d' : LKDerivation Γ (insert (χ.inst ![s]) Δ),
      d'.height = d.height ∧ d'.cutRank = d.cutRank := by
  have hθ {θ : L.Formula ℕ} (hθ : θ ∈ Γ ∪ Δ) : θ.subst (Function.update Term.var y s) = θ := by
    rw [subst_update_of_notMem _ (hy θ hθ), subst_var]
  refine d.exists_subst (Function.update Term.var y s)
    (fun θ h => (hθ (Finset.mem_union_left _ h)).symm ▸ h) ?_
  refine forall_mem_insert_subst ?_ fun θ h => (hθ (Finset.mem_union_right _ h)).symm ▸ h
  rw [subst_update_inst_var _ hχ, subst_var]

open Classical in
/-- Inversion of the right universal rule, by strong induction on the height `n`, with the
succedent `Δ₀ = Δ, ∀'φ` named. -/
private theorem exists_allR_inversion_aux (φ : L.BoundedFormula ℕ 1) (n : ℕ) :
    ∀ {Γ Δ₀ : Finset (L.Formula ℕ)} (d : LKDerivation Γ Δ₀), d.height ≤ n →
      ∀ Δ : Finset (L.Formula ℕ), Δ₀ = insert φ.all Δ → ∀ t : L.Term ℕ,
        ∃ d' : LKDerivation Γ (insert (φ.inst ![t]) Δ),
          d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Γ Δ₀ d hn Δ hΔ₀ t
  subst hΔ₀
  cases d with
  | ax χ hχ hχΓ hχΔ =>
    exact ⟨ax χ hχ hχΓ (by grind [hχ.ne_all φ]), by simp, by simp⟩
  | botL h => exact ⟨botL h, by simp, by simp⟩
  | impL χ θ h d₁ d₂ =>
    obtain ⟨d₁, h₁, c₁⟩ := exists_insert_comm_right
      (ih _ (by simp at hn; omega) d₁ le_rfl (insert χ Δ) (Finset.insert_comm _ _ _) t)
    obtain ⟨d₂, h₂, c₂⟩ := ih _ (by simp at hn; omega) d₂ le_rfl Δ rfl t
    exact ⟨impL χ θ h d₁ d₂, by simp; omega, by simp; omega⟩
  | impR χ θ h d =>
    obtain ⟨d, h₁, c₁⟩ := exists_insert_comm_right
      (ih _ (by simp at hn; omega) d le_rfl (insert θ Δ) (Finset.insert_comm _ _ _) t)
    exact ⟨impR χ θ (by grind) d, by simp; omega, by simp; omega⟩
  | allL χ s h d =>
    obtain ⟨d, h₁, c₁⟩ := ih _ (by simp at hn; omega) d le_rfl Δ rfl t
    exact ⟨allL χ s h d, by simp; omega, by simp; omega⟩
  | allR χ y h hy d =>
    have hχ : y ∉ χ.freeVarFinset := hy χ.all (Finset.mem_union_right _ h)
    by_cases hχφ : χ = φ
    · -- The principal case: invert the premise at `y`, then substitute `t` for `y`.
      subst hχφ
      obtain ⟨d, h₁, c₁⟩ := ih _ (by simp at hn; omega) d le_rfl (insert _ Δ)
        (Finset.insert_comm _ _ _) (Term.var y)
      obtain ⟨d, h₂, c₂⟩ := d.exists_weaken (Γ' := Γ) (Δ' := insert (χ.inst ![Term.var y]) Δ)
        subset_rfl (by simp)
      obtain ⟨d', h₃, c₃⟩ := exists_subst_eigenvariable hχ (fun θ hθ => hy θ (by grind)) d t
      exact ⟨d', by simp; omega, by simp; omega⟩
    · -- Otherwise rename the eigenvariable to `z`, fresh also for `φ[t]`, and invert.
      obtain ⟨z, hz⟩ := exists_forall_notMem_freeVarFinset (Γ ∪ insert (φ.inst ![t]) Δ)
      obtain ⟨d, h₁, c₁⟩ := exists_subst_eigenvariable hχ hy d (Term.var z)
      obtain ⟨d, h₂, c₂⟩ := exists_insert_comm_right
        (ih d.height (by simp at hn; omega) d le_rfl (insert _ Δ) (Finset.insert_comm _ _ _) t)
      exact ⟨allR χ z (by grind) hz d, by simp; omega, by simp; omega⟩
  | ref s d =>
    obtain ⟨d, h₁, c₁⟩ := ih _ (by simp at hn; omega) d le_rfl Δ rfl t
    exact ⟨ref s d, by simp; omega, by simp; omega⟩
  | repl χ hχ s u h₁ h₂ d =>
    obtain ⟨d, h₁', c₁⟩ := ih _ (by simp at hn; omega) d le_rfl Δ rfl t
    exact ⟨repl χ hχ s u h₁ h₂ d, by simp; omega, by simp; omega⟩
  | cut χ d₁ d₂ =>
    obtain ⟨d₁, h₁, c₁⟩ := exists_insert_comm_right
      (ih _ (by simp at hn; omega) d₁ le_rfl (insert χ Δ) (Finset.insert_comm _ _ _) t)
    obtain ⟨d₂, h₂, c₂⟩ := ih _ (by simp at hn; omega) d₂ le_rfl Δ rfl t
    exact ⟨cut χ d₁ d₂, by simp; omega, by simp; omega⟩

open Classical in
/-- Inversion of the right universal rule: a derivation of `Γ ⇒ Δ, ∀'φ` gives, for every term
`t`, a derivation of `Γ ⇒ Δ, φ[t]` of no greater height and cut rank. -/
theorem exists_allR_inversion {φ : L.BoundedFormula ℕ 1} (d : LKDerivation Γ (insert φ.all Δ))
    (t : L.Term ℕ) :
    ∃ d' : LKDerivation Γ (insert (φ.inst ![t]) Δ),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank :=
  exists_allR_inversion_aux φ d.height d le_rfl Δ rfl t

end TauCeti.SequentCalculus.LKDerivation

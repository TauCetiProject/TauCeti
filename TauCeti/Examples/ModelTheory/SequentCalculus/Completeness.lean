/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SequentCalculus.Completeness

/-!
# Examples of completeness for the sequent calculus `LK`

Replacement derives `s = t, P(s) ⇒ P(t)` in a single step. Completeness gives cut-free proofs of
excluded middle and Peirce's law for arbitrary formulas. For atomic `p` we also compute the least
height of a proof of `⇒ ((p → q) → p) → p`, allowing arbitrary cuts. The minimum is three unless
`p` is a reflexive equation, in which case it is two.

For theories, we recover an empty antecedent from validity of `∃x (x = x)` and exhibit the finite
witness for the theory consisting of `∀x P(x)` alone.
-/

public section

universe u v

open FirstOrder FirstOrder.Language BoundedFormula TauCeti.SequentCalculus LKDerivation

variable {L : Language.{u, v}}

/-! ### Equality and classical logic -/

open Classical in
-- The same atomic context P(#0) relates both premise and conclusion of replacement.
example (P : L.Relations 1) (s t : L.Term ℕ) :
    Valid {s.equal t, P.formula₁ s} {P.formula₁ t} ∧
      ∃ d : LKDerivation {s.equal t, P.formula₁ s} {P.formula₁ t},
        d.cutRank = 0 ∧ d.height = 1 := by
  have hi (u : L.Term ℕ) : (P.boundedFormula₁ &0).inst ![u] = P.formula₁ u := by
    simp [Relations.boundedFormula₁, Relations.formula₁, Matrix.vec_single_eq_const]
  let d : LKDerivation {s.equal t, P.formula₁ s} {P.formula₁ t} :=
    repl (P.boundedFormula₁ &0) (IsAtomic.rel _ _) s t (by simp) (by rw [hi]; simp)
      (ax (P.formula₁ t) (IsAtomic.rel _ _) (by rw [hi]; simp) (Finset.mem_singleton_self _))
  exact ⟨d.valid, d, (cutRank_repl ..).trans (cutRank_ax ..),
    (height_repl ..).trans (congrArg Nat.succ (height_ax ..))⟩

example (p : L.Formula ℕ) :
    ∃ d : LKDerivation ∅ {p ⊔ p.not}, d.cutRank = 0 := by
  refine exists_cutRank_eq_zero_of_valid (valid_iff.2 fun _ _ _ _ =>
    ⟨_, Finset.mem_singleton_self _, ?_⟩)
  rw [Formula.realize_sup, Formula.realize_not]
  exact em _

example (p q : L.Formula ℕ) :
    ∃ d : LKDerivation ∅ {((p ⟹ q) ⟹ p) ⟹ p}, d.cutRank = 0 := by
  refine exists_cutRank_eq_zero_of_valid (valid_iff.2 fun _ _ _ _ =>
    ⟨_, Finset.mem_singleton_self _, ?_⟩)
  simp only [Formula.realize_imp]
  exact peirce _ _

/-! ### The least height of Peirce's law -/

namespace TauCeti.SequentCalculus

variable {p q A : L.Formula ℕ}

-- If a cut at the root could give height at most two, its left premise would have height at
-- most one. Only a right implication on the cut formula or reflexivity can then close it.
private theorem peirce_cut_formula
    {Δ : Finset (L.Formula ℕ)} (hΔ : ∀ φ ∈ Δ, φ = A ∨ φ = ((p ⟹ q) ⟹ p) ⟹ p)
    (d : LKDerivation ∅ Δ) (hd : d.height ≤ 1) :
    (∃ a b, A = imp a b) ∨ ∃ t, A = Term.equal t t := by
  cases d with
  | impR a b h d =>
    rcases hΔ _ h with h | h
    · exact .inl ⟨a, b, h.symm⟩
    obtain ⟨rfl, rfl⟩ := imp.inj h
    rw [height_impR] at hd
    rcases d.exists_isAtomic_or_bot_mem_of_height_eq_zero (by omega) with ⟨φ, hφ, h, -⟩ | h
    · exact (hφ.ne_imp _ _ (by simpa using h)).elim
    · cases Finset.mem_singleton.1 h
  | ref t d =>
    rw [height_ref] at hd
    rcases d.exists_isAtomic_or_bot_mem_of_height_eq_zero (by omega) with ⟨φ, hφ, h, h'⟩ | h
    · rcases hΔ _ h' with rfl | h'
      · exact .inr ⟨t, Finset.mem_singleton.1 h⟩
      · exact (hφ.ne_imp _ _ h').elim
    · cases Finset.mem_singleton.1 h
  | allR _ _ _ _ d | cut _ d _ =>
    simp only [height_allR, height_cut] at hd
    simpa using d.exists_isAtomic_or_bot_mem_of_height_eq_zero (by omega)
  | _ => grind

-- A one-step replacement from a singleton reflexive equation just repeats the instance
-- already in the antecedent.
private theorem peirce_repl_eq {s t : L.Term ℕ}
    (hA : (∃ a b, A = imp a b) ∨ ∃ u, A = Term.equal u u) (he : s.equal t ∈ ({A} : Finset _)) :
    s = t := by
  have h := Finset.mem_singleton.1 he
  obtain ⟨u, hu⟩ := hA.resolve_left fun ⟨a, b, hab⟩ =>
    (Formula.isAtomic_equal s t).ne_imp a b (h.trans hab)
  obtain ⟨hs, ht⟩ := equal.inj (h.trans hu)
  exact Term.relabel_injective Sum.inl_injective (hs.trans ht.symm)

-- On the right, Peirce's law itself cannot close an initial sequent.
private theorem mem_or_bot_mem_of_peirce_initial {Γ Δ : Finset (L.Formula ℕ)}
    (hΔ : ∀ φ ∈ Δ, φ = p ∨ φ = ((p ⟹ q) ⟹ p) ⟹ p)
    (d : LKDerivation Γ Δ) (hd : d.height = 0) :
    p ∈ Γ ∨ (⊥ : L.Formula ℕ) ∈ Γ := by
  rcases d.exists_isAtomic_or_bot_mem_of_height_eq_zero hd with ⟨φ, hφ, h, h'⟩ | h
  · rw [(hΔ φ h').resolve_right (hφ.ne_imp _ _)] at h
    exact .inl h
  · exact .inr h

-- In each possible right premise the only atom on the right can be p. With at most one
-- rule left, even introducing the outer implication cannot put p on the left.
private theorem two_le_height_peirce_premise (hp : p.IsAtomic) (hne : ∀ t, p ≠ Term.equal t t)
    (hA : (∃ a b, A = imp a b) ∨ ∃ t, A = Term.equal t t)
    {Δ : Finset (L.Formula ℕ)} (hΔ : ∀ φ ∈ Δ, φ = p ∨ φ = ((p ⟹ q) ⟹ p) ⟹ p)
    (d : LKDerivation {A} Δ) : 2 ≤ d.height := by
  classical
  have hb : (⊥ : L.Formula ℕ) ≠ A := by
    rcases hA with ⟨a, b, rfl⟩ | ⟨t, rfl⟩ <;> nofun
  have ha : p ≠ A := hA.elim (by rintro ⟨a, b, rfl⟩; exact hp.ne_imp a b)
    (by rintro ⟨t, rfl⟩; exact hne t)
  have init {B : L.Formula ℕ} (e : LKDerivation (insert B {A}) Δ) (he : e.height = 0) :
      p = B ∨ (⊥ : L.Formula ℕ) = B := by
    simpa [ha, hb] using mem_or_bot_mem_of_peirce_initial hΔ e he
  by_contra! hd
  cases d with
  | ax φ hφ h h' =>
    rw [(hΔ φ h').resolve_right (hφ.ne_imp _ _)] at h
    exact ha (Finset.mem_singleton.1 h)
  | botL h => exact hb (Finset.mem_singleton.1 h)
  | impL a b h d _ =>
    rw [height_impL] at hd
    rcases d.exists_isAtomic_or_bot_mem_of_height_eq_zero (by omega) with ⟨φ, hφ, h', -⟩ | h'
    · exact hφ.ne_imp a b ((Finset.mem_singleton.1 h').trans (Finset.mem_singleton.1 h).symm)
    · exact hb (Finset.mem_singleton.1 h')
  | impR a b h d =>
    obtain ⟨rfl, rfl⟩ := imp.inj (((hΔ _ h).resolve_left (hp.ne_imp a b).symm).symm)
    rw [height_impR] at hd
    have hi := mem_or_bot_mem_of_peirce_initial (p := p) (q := q)
      ((Finset.forall_mem_insert ..).2 ⟨Or.inl rfl, hΔ⟩) d (by omega)
    have hbot : (⊥ : L.Formula ℕ) ≠ (p ⟹ q) ⟹ p := nofun
    simp [hp.ne_imp, ha, hb, hbot] at hi
  | allL _ _ h _ => rcases hA with ⟨a, b, rfl⟩ | ⟨t, rfl⟩ <;> cases Finset.mem_singleton.1 h
  | allR φ _ h _ _ => cases (hΔ _ h).resolve_left (hp.ne_all φ).symm
  | ref t d =>
    rw [height_ref] at hd
    exact (init d (by omega)).elim (hne t) nofun
  | repl φ _ s t h h' d =>
    rw [height_repl] at hd
    obtain rfl := peirce_repl_eq hA h
    have hi := init d (by omega)
    rw [Finset.mem_singleton.1 h'] at hi
    exact hi.elim ha hb
  | cut B d₁ d₂ =>
    rw [height_cut] at hd
    rcases d₁.exists_isAtomic_or_bot_mem_of_height_eq_zero (by omega) with ⟨φ, hφ, h, h'⟩ | h
    · obtain rfl := Finset.mem_singleton.1 h
      rcases Finset.mem_insert.1 h' with rfl | h'
      · exact (init d₂ (by omega)).elim ha hb
      · exact ha ((hΔ _ h').resolve_right (hφ.ne_imp _ _)).symm
    · exact hb (Finset.mem_singleton.1 h)

/-- For an atomic `p` other than a reflexive equation, the least height of a derivation of
Peirce's law is three at every cut rank bound. -/
theorem _root_.FirstOrder.Language.BoundedFormula.IsAtomic.isLeast_height_peirce
    (hp : p.IsAtomic) (hne : ∀ t, p ≠ Term.equal t t)
    (q : L.Formula ℕ) (c : ℕ) :
    IsLeast {h | ∃ d : LKDerivation ∅ {((p ⟹ q) ⟹ p) ⟹ p},
      d.cutRank ≤ c ∧ d.height = h} 3 := by
  classical
  constructor
  · refine ⟨impR ((p ⟹ q) ⟹ p) p (Finset.mem_singleton_self _) <|
      impL (p ⟹ q) p (by simp)
        (impR p q (by simp) (ax p hp (by simp) (by simp)))
        (ax p hp (by simp) (by simp)), ?_, ?_⟩
    · simp only [cutRank_impR, cutRank_impL, cutRank_ax, max_self, Nat.zero_le]
    · simp only [height_impR, height_impL, height_ax]
      rfl
  rintro _ ⟨d, -, rfl⟩
  by_contra! hd
  cases d with
  | impR a b h d =>
    obtain ⟨rfl, rfl⟩ := imp.inj (Finset.mem_singleton.1 h).symm
    have := two_le_height_peirce_premise (q := q) hp hne (.inl ⟨_, _, rfl⟩)
      (by simp) d
    rw [height_impR] at hd
    exact hd.not_ge (Nat.succ_le_succ this)
  | ref t d =>
    have := two_le_height_peirce_premise (q := q) hp hne (.inr ⟨t, rfl⟩) (by simp) d
    rw [height_ref] at hd
    exact hd.not_ge (Nat.succ_le_succ this)
  | cut B d₁ d₂ =>
    rw [height_cut] at hd
    have hB := peirce_cut_formula (q := q) (p := p) (A := B) (by simp) d₁ (by omega)
    have := two_le_height_peirce_premise (q := q) hp hne hB (by simp) d₂
    exact hd.not_ge (Nat.succ_le_succ (this.trans (le_max_right _ _)))
  | allR _ _ h _ _ => cases Finset.mem_singleton.1 h
  | _ => grind

-- A propositional letter is a nullary relation. No restriction on the second formula is needed.
example (P : L.Relations 0) (q : L.Formula ℕ) :
    let p : L.Formula ℕ := P.formula Fin.elim0
    IsLeast {h | ∃ d : LKDerivation ∅ {((p ⟹ q) ⟹ p) ⟹ p},
      d.cutRank = 0 ∧ d.height = h} 3 := by
  have hp : (P.formula Fin.elim0 : L.Formula ℕ).IsAtomic := IsAtomic.rel _ _
  simpa using hp.isLeast_height_peirce (fun _ => nofun) q 0

/-- For a reflexive equation `p = (t = t)`, the least height of a derivation of Peirce's law
is two at every cut rank bound. Reflexivity closes the right implication premise in one step. -/
theorem _root_.FirstOrder.Language.Term.isLeast_height_peirce_equal_self
    (t : L.Term ℕ) (q : L.Formula ℕ) (c : ℕ) :
    let p := t.equal t
    IsLeast {h | ∃ d : LKDerivation ∅ {((p ⟹ q) ⟹ p) ⟹ p},
      d.cutRank ≤ c ∧ d.height = h} 2 := by
  classical
  intro p
  constructor
  · refine ⟨impR ((p ⟹ q) ⟹ p) p (by simp) <| ref t <|
      ax p (Formula.isAtomic_equal _ _) (by simp [p]) (by simp), ?_, ?_⟩
    · rw [cutRank_impR, cutRank_ref, cutRank_ax]
      exact Nat.zero_le _
    · rw [height_impR, height_ref, height_ax]
  rintro _ ⟨d, -, rfl⟩
  by_contra! hd
  rcases peirce_cut_formula (A := ⊥) (p := p) (q := q) (by simp) d (by omega) with
    ⟨a, b, h⟩ | ⟨u, h⟩ <;> cases h

end TauCeti.SequentCalculus

/-! ### Completeness for theories -/

-- The finite subtheory returned by completeness must be empty. The witness in each model
-- exists because the carriers of models of a theory are nonempty.
example :
    let φ : L.Sentence := ((&0).bdEqual (&0) : L.BoundedFormula Empty 1).ex
    (∅ : L.Theory) ⊨ᵇ φ ∧
      ∃ d : LKDerivation ∅ {φ.relabel Empty.elim}, d.cutRank = 0 := by
  classical
  intro φ
  have h : (∅ : L.Theory) ⊨ᵇ φ := by
    refine Theory.models_sentence_iff.2 fun M => ?_
    simp only [φ, Sentence.Realize, Formula.Realize, realize_ex, realize_bdEqual]
    exact ⟨Classical.arbitrary M, trivial⟩
  obtain ⟨T, hT, hd⟩ := models_iff_exists_cutRank_eq_zero.1 h
  have hT' : T = ∅ := by simpa using hT
  subst T
  rw [Finset.image_empty] at hd
  exact ⟨h, hd⟩

-- Conversely, for the singleton theory we supply the entire theory as the finite witness.
-- The eigenvariable of the right rule also serves as the term of the left rule.
example (P : L.Relations 1) :
    let φ : L.Sentence := (P.boundedFormula₁ &0).all
    ({φ} : L.Theory) ⊨ᵇ φ ∧
      ∃ d : LKDerivation {φ.relabel Empty.elim} {φ.relabel Empty.elim},
        d.cutRank = 0 ∧ d.height = 2 := by
  classical
  intro φ
  have hd : ∃ d : LKDerivation {φ.relabel Empty.elim} {φ.relabel Empty.elim},
      d.cutRank = 0 ∧ d.height = 2 := by
    rw [Formula.relabel, relabel_all, Relations.boundedFormula₁]
    refine ⟨allR _ 0 (Finset.mem_singleton_self _) ?_ <|
      allL _ (Term.var 0) (Finset.mem_singleton_self _) <|
        ax _ ((IsAtomic.rel _ _).relabel _ |>.inst _) (Finset.mem_insert_self _ _)
          (Finset.mem_insert_self _ _), ?_, ?_⟩
    · simp [mem_freeVarFinset_relabel]
    · rw [cutRank_allR, cutRank_allL, cutRank_ax]
    · rw [height_allR, height_allL, height_ax]
  refine ⟨models_iff_exists_cutRank_eq_zero.2 ⟨{φ}, by simp, ?_⟩, hd⟩
  obtain ⟨d, hc, -⟩ := hd
  rw [Finset.image_singleton]
  exact ⟨d, hc⟩

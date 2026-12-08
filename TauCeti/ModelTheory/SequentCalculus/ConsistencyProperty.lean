/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.ModelExistence.ConsistencyProperty
public import TauCeti.ModelTheory.SequentCalculus.Henkin
public import TauCeti.ModelTheory.SequentCalculus.Structural

/-!
# The consistency property of unrefutable sets

A finite set `Γ` of first-order formulas with free variables in `ℕ` is *refutable* when the
sequent `Γ ⇒ ∅` has a derivation without cuts in the sequent calculus `LK`. This file proves that
the sets of Henkin sentences of unrefutable finite sets form a consistency property over `L`
(`TauCeti.SequentCalculus.unrefutableConsistencyProperty`). A member is a set
`toHenkin '' Γ` of sentences of `L[[ℕ]]`, in which each free variable `c` of `Γ` is read as the
Henkin constant `L.con c`, such that `Γ ⇒ ∅` has no cut-free derivation. When `L` has countably
many function and relation symbols, the model existence theorem for consistency properties gives
every member a model; this is the route to the completeness of the cut-free calculus.

Each clause of a consistency property is the contrapositive of a rule of `LK` or of an inversion
lemma, applied to a cut-free derivation of the enlarged sequent:

* `no_falsum` is the initial sequent with `⊥` in the antecedent, and `no_contradiction` is the
  identity lemma followed by left implication on `¬φ = φ → ⊥`;
* `imp` combines inversion of left implication, which turns `Γ, ¬φ ⇒ ∅` into `Γ ⇒ φ`, with left
  implication, and `not_imp` combines weakening and inversion with right and left implication;
* `all` is left universal instantiation at the variable `c`, and `not_all` is right universal
  generalization at a variable `c` free in no formula of `Γ`, which exists because `Γ` is finite;
* `eq_refl` is reflexivity, `eq_subst` is replacement in atomic formulas, and `eq_name` substitutes
  a term `t` for a fresh variable `c` in a refutation of `Γ, c = t ⇒ ∅` and closes it by
  reflexivity;
* the clauses for countable conjunctions and disjunctions hold vacuously, since no Henkin sentence
  is a countable conjunction or disjunction.

The Henkin constant `c` that a quantifier or naming clause introduces is matched with the free
variable `c` by `BoundedFormula.toHenkin`, which carries the instances of `LK` to the instances of
consistency properties (`BoundedFormula.toHenkin_inst₁`).

## Main definitions

* `TauCeti.SequentCalculus.unrefutableConsistencyProperty`: the consistency property of the sets
  of Henkin sentences of finite sets `Γ` for which `Γ ⇒ ∅` has no cut-free derivation.

## Main results

* `TauCeti.SequentCalculus.mem_unrefutableConsistencyProperty_iff`: the members.
* `TauCeti.SequentCalculus.image_toHenkin_mem_unrefutableConsistencyProperty_iff`: the set of
  Henkin sentences of `Γ` is a member exactly when `Γ ⇒ ∅` has no cut-free derivation.

## References

* R. M. Smullyan, *First-Order Logic*, Springer, 1968, Chapter VI: the unifying principle, under
  which the sets not refuted by a cut-free analytic calculus form an analytic consistency
  property.
* H. J. Keisler, *Model Theory for Infinitary Logic*, North-Holland, 1971, and D. Marker,
  *Lectures on Infinitary Model Theory*, Cambridge University Press, 2016, §4.1: consistency
  properties and model existence.
-/

public section

universe u v

open FirstOrder Language BoundedFormula

namespace TauCeti.SequentCalculus

variable {L : Language.{u, v}}

/-- The sets of Henkin sentences of finite sets `Γ` for which `Γ ⇒ ∅` has no cut-free
derivation. -/
private def unrefutableSets (L : Language.{u, v}) : Set L[[ℕ]].Theoryω :=
  {s | ∃ Γ : Finset (L.Formula ℕ),
    s = toHenkin '' (Γ : Set (L.Formula ℕ)) ∧ ¬∃ d : LKDerivation Γ ∅, d.cutRank = 0}

/-- A formula whose Henkin sentence lies in the Henkin sentences of `Γ` lies in `Γ`. -/
private theorem mem_of_toHenkin_mem {Γ : Finset (L.Formula ℕ)} {χ : L.Formula ℕ}
    (h : χ.toHenkin ∈ toHenkin '' (Γ : Set (L.Formula ℕ))) : χ ∈ Γ :=
  Finset.mem_coe.1 (toHenkin_injective.mem_set_image.1 h)

open Classical in
/-- Adding the Henkin sentence of `χ` to the Henkin sentences of `Γ` gives a member when
`Γ, χ ⇒ ∅` has no cut-free derivation. -/
private theorem insert_mem {Γ : Finset (L.Formula ℕ)} {χ : L.Formula ℕ}
    (h : ¬∃ d : LKDerivation (insert χ Γ) ∅, d.cutRank = 0) :
    insert χ.toHenkin (toHenkin '' (Γ : Set (L.Formula ℕ))) ∈ unrefutableSets L :=
  ⟨insert χ Γ, by rw [Finset.coe_insert, Set.image_insert_eq], h⟩

open Classical in
/-- Left implication applied to derivations of cut rank `0` has cut rank `0`. -/
private theorem cutRank_impL_eq_zero {Γ Δ : Finset (L.Formula ℕ)} {φ ψ : L.Formula ℕ}
    {h : φ.imp ψ ∈ Γ} {d₁ : LKDerivation Γ (insert φ Δ)} {d₂ : LKDerivation (insert ψ Γ) Δ}
    (h₁ : d₁.cutRank ≤ 0) (h₂ : d₂.cutRank ≤ 0) : (LKDerivation.impL φ ψ h d₁ d₂).cutRank = 0 := by
  simp only [LKDerivation.cutRank_impL]
  omega

open Classical in
/-- No member of `unrefutableSets L` contains `⊥`. -/
private theorem no_falsum_mem :
    ∀ s ∈ unrefutableSets L, (⊥ : L[[ℕ]].Sentenceω) ∉ s := by
  -- `Γ ⇒ ∅` is an initial sequent when `⊥ ∈ Γ`.
  rintro _ ⟨Γ, rfl, hΓ⟩ h
  rw [← toHenkin_bot] at h
  exact hΓ ⟨.botL (mem_of_toHenkin_mem h), by simp⟩

open Classical in
/-- No member of `unrefutableSets L` contains a sentence together with its negation. -/
private theorem no_contradiction_mem :
    ∀ s ∈ unrefutableSets L, ∀ φ : L[[ℕ]].Sentenceω, φ ∈ s → φ.not ∉ s := by
  -- The identity lemma and left implication refute `Γ` when it contains `χ` and `¬χ`.
  rintro _ ⟨Γ, rfl, hΓ⟩ _ ⟨χ, hχ, rfl⟩ h
  rw [← toHenkin_not] at h
  obtain ⟨d₁, hd₁⟩ := LKDerivation.exists_cutRank_eq_zero_of_mem (Δ := insert χ ∅) hχ
    (Finset.mem_insert_self _ _)
  exact hΓ ⟨.impL χ ⊥ (mem_of_toHenkin_mem h) d₁ (.botL (Finset.mem_insert_self _ _)),
    cutRank_impL_eq_zero hd₁.le (by simp)⟩

open Classical in
/-- The members of `unrefutableSets L` satisfy the implication clause. -/
private theorem imp_mem :
    ∀ s ∈ unrefutableSets L, ∀ φ ψ : L[[ℕ]].Sentenceω, φ.imp ψ ∈ s →
    insert φ.not s ∈ unrefutableSets L ∨ insert ψ s ∈ unrefutableSets L := by
  -- If `Γ, ¬χ₁ ⇒ ∅` and `Γ, χ₂ ⇒ ∅` have cut-free derivations, inversion of left implication gives
  -- `Γ ⇒ χ₁`, and left implication on `χ₁ → χ₂ ∈ Γ` refutes `Γ`.
  rintro _ ⟨Γ, rfl, hΓ⟩ φ ψ ⟨χ, hχ, h⟩
  obtain ⟨χ₁, χ₂, rfl, rfl, rfl⟩ := exists_of_toHenkin_eq_imp h
  rw [← toHenkin_not]
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨d₁, hd₁⟩ := not_not.1 (mt insert_mem hc.1)
  obtain ⟨d₂, hd₂⟩ := not_not.1 (mt insert_mem hc.2)
  obtain ⟨d₁, -, hd₁'⟩ := LKDerivation.exists_impL_inversion_left d₁
  exact hΓ ⟨.impL χ₁ χ₂ hχ d₁ d₂, cutRank_impL_eq_zero (hd₁'.trans hd₁.le) hd₂.le⟩

open Classical in
/-- The members of `unrefutableSets L` satisfy the negated implication clause. -/
private theorem not_imp_mem :
    ∀ s ∈ unrefutableSets L, ∀ φ ψ : L[[ℕ]].Sentenceω, (φ.imp ψ).not ∈ s →
    insert φ s ∈ unrefutableSets L ∧ insert ψ.not s ∈ unrefutableSets L := by
  rintro _ ⟨Γ, rfl, hΓ⟩ φ ψ ⟨χ, hχ, h⟩
  obtain ⟨χ', χ₃, rfl, h', h₃⟩ := exists_of_toHenkin_eq_imp h
  obtain ⟨χ₁, χ₂, rfl, rfl, rfl⟩ := exists_of_toHenkin_eq_imp h'
  rw [← toHenkin_falsum, toHenkin_inj] at h₃
  subst h₃
  -- From a derivation of `Γ ⇒ χ₁ → χ₂` the negated implication in `Γ` refutes `Γ`.
  have key (d : LKDerivation Γ (insert (χ₁.imp χ₂) ∅)) (hd : d.cutRank ≤ 0) : False :=
    hΓ ⟨.impL (χ₁.imp χ₂) ⊥ hχ d (.botL (Finset.mem_insert_self _ _)),
      cutRank_impL_eq_zero hd (by simp)⟩
  refine ⟨insert_mem fun ⟨d, hd⟩ => ?_, ?_⟩
  · obtain ⟨d, -, hd'⟩ := d.exists_weaken (Γ' := insert χ₁ Γ)
      (Δ' := insert χ₂ (insert (χ₁.imp χ₂) ∅)) subset_rfl (Finset.empty_subset _)
    exact key (.impR χ₁ χ₂ (Finset.mem_insert_self _ _) d)
      (by rw [LKDerivation.cutRank_impR]; exact hd'.trans_le hd.le)
  · rw [← toHenkin_not]
    refine insert_mem fun ⟨d, hd⟩ => ?_
    obtain ⟨d, -, hd'⟩ := LKDerivation.exists_impL_inversion_left d
    obtain ⟨d, -, hd''⟩ := d.exists_weaken (Γ' := insert χ₁ Γ)
      (Δ' := insert χ₂ (insert (χ₁.imp χ₂) ∅)) (Finset.subset_insert _ _)
      (by simp)
    exact key (.impR χ₁ χ₂ (Finset.mem_insert_self _ _) d)
      (by rw [LKDerivation.cutRank_impR]; exact hd''.trans_le (hd'.trans hd.le))

open Classical in
/-- The members of `unrefutableSets L` satisfy the universal clause. -/
private theorem all_mem :
    ∀ s ∈ unrefutableSets L, ∀ φ : L[[ℕ]].BoundedFormulaω Empty 1, φ.all ∈ s →
    ∀ c : ℕ, insert (φ.inst (L.con c).term) s ∈ unrefutableSets L := by
  rintro _ ⟨Γ, rfl, hΓ⟩ φ ⟨χ, hχ, h⟩ c
  obtain ⟨χ, rfl, rfl⟩ := exists_of_toHenkin_eq_all h
  rw [← Term.toHenkin_var, ← toHenkin_inst₁]
  exact insert_mem fun ⟨d, hd⟩ => hΓ ⟨.allL χ (Term.var c) hχ d, by simp [hd]⟩

open Classical in
/-- The members of `unrefutableSets L` satisfy the negated universal clause. -/
private theorem not_all_mem :
    ∀ s ∈ unrefutableSets L, ∀ φ : L[[ℕ]].BoundedFormulaω Empty 1, φ.all.not ∈ s →
    ∃ c : ℕ, insert (φ.inst (L.con c).term).not s ∈ unrefutableSets L := by
  rintro _ ⟨Γ, rfl, hΓ⟩ φ ⟨χ, hχ, h⟩
  obtain ⟨χ', χ₂, rfl, h', h₂⟩ := exists_of_toHenkin_eq_imp h
  obtain ⟨χ, rfl, rfl⟩ := exists_of_toHenkin_eq_all h'
  rw [← toHenkin_falsum, toHenkin_inj] at h₂
  subst h₂
  -- At a variable `c` free in no formula of `Γ`, a cut-free refutation of `Γ, ¬χ[c]` gives
  -- `Γ ⇒ χ[c]` by inversion, then `Γ ⇒ ∀'χ` by the right universal rule with eigenvariable `c`,
  -- and left implication on `¬∀'χ ∈ Γ` refutes `Γ`.
  obtain ⟨c, hc⟩ := exists_forall_notMem_freeVarFinset Γ
  refine ⟨c, ?_⟩
  rw [← Term.toHenkin_var, ← toHenkin_inst₁, ← toHenkin_not]
  refine insert_mem fun ⟨d, hd⟩ => hΓ ?_
  obtain ⟨d, -, hd'⟩ := LKDerivation.exists_impL_inversion_left d
  obtain ⟨d, -, hd''⟩ := d.exists_weaken (Γ' := Γ)
    (Δ' := insert (χ.inst ![Term.var c]) (insert χ.all ∅)) subset_rfl (by simp)
  have hy : ∀ ψ ∈ Γ ∪ insert χ.all ∅, c ∉ ψ.freeVarFinset := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with hψ | hψ
    · exact hc ψ hψ
    · rw [Finset.mem_singleton.1 hψ]
      simpa [freeVarFinset] using hc _ hχ
  exact ⟨.impL χ.all ⊥ hχ (.allR χ c (Finset.mem_insert_self _ _) hy d)
    (.botL (Finset.mem_insert_self _ _)),
    cutRank_impL_eq_zero
      (by rw [LKDerivation.cutRank_allR]; exact hd''.trans_le (hd'.trans hd.le)) (by simp)⟩

open Classical in
/-- The members of `unrefutableSets L` satisfy the reflexivity clause. -/
private theorem eq_refl_mem :
    ∀ s ∈ unrefutableSets L, ∀ t : L[[ℕ]].Term (Empty ⊕ Fin 0),
    insert (BoundedFormulaInf.equal t t : L[[ℕ]].Sentenceω) s ∈ unrefutableSets L := by
  rintro _ ⟨Γ, rfl, hΓ⟩ t
  obtain ⟨s, rfl⟩ := Term.toHenkin_surjective t
  rw [← toHenkin_equal]
  exact insert_mem fun ⟨d, hd⟩ => hΓ ⟨.ref s d, by simp [hd]⟩

open Classical in
/-- The members of `unrefutableSets L` satisfy the clause of substitution of equals. -/
private theorem eq_subst_mem :
    ∀ s ∈ unrefutableSets L, ∀ (t t' : L[[ℕ]].Term (Empty ⊕ Fin 0))
      (φ : L[[ℕ]].BoundedFormulaω Empty 1),
    φ.IsAtomic → (BoundedFormulaInf.equal t t' : L[[ℕ]].Sentenceω) ∈ s → φ.inst t ∈ s →
      insert (φ.inst t') s ∈ unrefutableSets L := by
  rintro _ ⟨Γ, rfl, hΓ⟩ t t' φ hφ ht hφt
  obtain ⟨s, rfl⟩ := Term.toHenkin_surjective t
  obtain ⟨s', rfl⟩ := Term.toHenkin_surjective t'
  obtain ⟨χ, hχ, rfl⟩ := exists_toHenkin_eq_of_isAtomic hφ
  rw [← toHenkin_equal] at ht
  rw [← toHenkin_inst₁] at hφt ⊢
  exact insert_mem fun ⟨d, hd⟩ => hΓ ⟨.repl χ hχ s s' (mem_of_toHenkin_mem ht)
    (mem_of_toHenkin_mem hφt) d, by simp [hd]⟩

open Classical in
/-- The members of `unrefutableSets L` satisfy the naming clause. -/
private theorem eq_name_mem :
    ∀ s ∈ unrefutableSets L, ∀ t : L[[ℕ]].Term (Empty ⊕ Fin 0),
    ∃ c : ℕ, insert (BoundedFormulaInf.equal (L.con c).term t : L[[ℕ]].Sentenceω) s ∈
      unrefutableSets L := by
  rintro _ ⟨Γ, rfl, hΓ⟩ t
  obtain ⟨s, rfl⟩ := Term.toHenkin_surjective t
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Γ.biUnion freeVarFinset ∪ s.varFinset)
  refine ⟨c, ?_⟩
  rw [← Term.toHenkin_var, ← toHenkin_equal]
  refine insert_mem fun ⟨d, hd⟩ => hΓ ?_
  -- Substitute `s` for the fresh variable `c`, then apply reflexivity.
  have hs : s.subst (Function.update Term.var c s) = s := by
    rw [Term.subst_congr (g := Term.var), Term.subst_var]
    intro a ha
    exact Function.update_of_ne (fun h => hc (by simp [← h, ha])) _ _
  obtain ⟨d, -, hd'⟩ := d.exists_subst (Function.update Term.var c s)
    (Γ' := insert (s.equal s) Γ) (Δ' := ∅) (by
      intro ψ hψ
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · simp [hs]
      · rw [subst_update_of_notMem _ (fun h => hc (by simp [Finset.mem_biUnion]; grind)),
          subst_var]
        exact Finset.mem_insert_of_mem hψ) (by simp)
  exact ⟨.ref s d, by simp [hd', hd]⟩

open Classical in
variable (L) in
/-- The **consistency property of unrefutable sets**: its members are the sets `toHenkin '' Γ` of
Henkin sentences of finite sets `Γ` of formulas with free variables in `ℕ` such that the sequent
`Γ ⇒ ∅` has no derivation without cuts. -/
def unrefutableConsistencyProperty : ConsistencyProperty L where
  sets := unrefutableSets L
  no_falsum := no_falsum_mem
  no_contradiction := no_contradiction_mem
  imp := imp_mem
  not_imp := not_imp_mem
  iInf := by
    rintro _ ⟨Γ, rfl, -⟩ φs ⟨χ, -, h⟩
    exact absurd h (toHenkin_ne_iInf χ φs)
  not_iInf := by
    rintro _ ⟨Γ, rfl, -⟩ φs ⟨χ, -, h⟩
    obtain ⟨χ₁, χ₂, rfl, h₁, -⟩ := exists_of_toHenkin_eq_imp h
    exact absurd h₁ (toHenkin_ne_iInf χ₁ φs)
  iSup := by
    rintro _ ⟨Γ, rfl, -⟩ φs ⟨χ, -, h⟩
    exact absurd h (toHenkin_ne_iSup χ φs)
  not_iSup := by
    rintro _ ⟨Γ, rfl, -⟩ φs ⟨χ, -, h⟩
    obtain ⟨χ₁, χ₂, rfl, h₁, -⟩ := exists_of_toHenkin_eq_imp h
    exact absurd h₁ (toHenkin_ne_iSup χ₁ φs)
  all := all_mem
  not_all := not_all_mem
  eq_refl := eq_refl_mem
  eq_subst := eq_subst_mem
  eq_name := eq_name_mem

/-- The members of the consistency property of unrefutable sets are the sets of Henkin sentences
of the finite sets `Γ` for which `Γ ⇒ ∅` has no cut-free derivation. -/
theorem mem_unrefutableConsistencyProperty_iff {s : L[[ℕ]].Theoryω} :
    s ∈ (unrefutableConsistencyProperty L).sets ↔ ∃ Γ : Finset (L.Formula ℕ),
      s = toHenkin '' (Γ : Set (L.Formula ℕ)) ∧ ¬∃ d : LKDerivation Γ ∅, d.cutRank = 0 :=
  Iff.rfl

/-- The set of Henkin sentences of a finite set `Γ` is a member of the consistency property of
unrefutable sets exactly when `Γ ⇒ ∅` has no cut-free derivation. -/
theorem image_toHenkin_mem_unrefutableConsistencyProperty_iff {Γ : Finset (L.Formula ℕ)} :
    toHenkin '' (Γ : Set (L.Formula ℕ)) ∈ (unrefutableConsistencyProperty L).sets ↔
      ¬∃ d : LKDerivation Γ ∅, d.cutRank = 0 := by
  refine ⟨fun ⟨Γ', h, hΓ'⟩ => ?_, fun h => ⟨Γ, rfl, h⟩⟩
  rwa [Finset.coe_inj.1 ((Set.image_injective.2 toHenkin_injective) h)]

end TauCeti.SequentCalculus

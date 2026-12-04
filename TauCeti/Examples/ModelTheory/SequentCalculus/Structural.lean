/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SequentCalculus.Soundness
public import TauCeti.ModelTheory.SequentCalculus.Structural

/-!
# Examples: structural lemmas of the sequent calculus `LK`

These examples exercise inversion and the identity lemma of `LK` from a downstream module through
public statements only.

* Inverting right implication in a derivation of `⇒ p → p` of height `1` gives a derivation of
  `p ⇒ p` of height at most `1`.
* Inverting the right universal rule in a derivation of `⇒ ∀x (x = x)` of height `2` gives, for
  every term `t`, a derivation of `⇒ t = t` of height at most `2`, without cuts.
* The left universal rule cannot be inverted with its principal formula removed: `∀x P(x) ⇒ P(x₀)`
  has a derivation, while `P(x₁) ⇒ P(x₀)` is not valid (carrier `{0, 1}`, `P = {1}`, `x₁ ↦ 1`,
  every other variable sent to `0`), so by soundness it has none.
* By the identity lemma, `∀x P(x) ⇒ ∀x P(x)`, whose shared formula is not atomic, has a
  derivation without cuts.
-/

public section

universe u v

open FirstOrder FirstOrder.Language BoundedFormula TauCeti.SequentCalculus LKDerivation

variable {L : Language.{u, v}}

/-! ### Inversion -/

open Classical in
-- Inverting `⇒ p → p`, of height `1`, gives `p ⇒ p` of height at most `1`.
example {p : L.Formula ℕ} (hp : p.IsAtomic) :
    ∃ d : LKDerivation (insert p ∅) (insert p ∅), d.height ≤ 1 ∧ d.cutRank = 0 := by
  let d₀ : LKDerivation ∅ (insert (p.imp p) ∅) :=
    impR p p (Finset.mem_insert_self _ ∅) (ax p hp (by simp) (by simp))
  have h₀ : d₀.height = 1 := by rw [height_impR, height_ax]
  have c₀ : d₀.cutRank = 0 := by rw [cutRank_impR, cutRank_ax]
  obtain ⟨d, h, c⟩ := d₀.exists_impR_inversion
  exact ⟨d, h₀ ▸ h, by omega⟩

open Classical in
-- Inverting `⇒ ∀x (x = x)`, of height `2`, at any term `t` gives `⇒ t = t` without cuts.
example (t : L.Term ℕ) :
    ∃ d : LKDerivation ∅ (insert (t.equal t) ∅), d.height ≤ 2 ∧ d.cutRank = 0 := by
  -- The formula `#0 = #0` with one bound position, and its instance `s = s` at a term `s`.
  let φ : L.BoundedFormula ℕ 1 := (&0).bdEqual (&0)
  have hinst (s : L.Term ℕ) : φ.inst ![s] = s.equal s := by simp [φ]
  let d₀ : LKDerivation ∅ (insert φ.all ∅) :=
    allR φ 0 (Finset.mem_insert_self _ ∅)
      (by simp [φ, freeVarFinset, Term.bdEqual, Term.varFinsetLeft]) <| ref (Term.var 0) <|
        ax _ ((IsAtomic.equal _ _).inst _) (by simp) (Finset.mem_insert_self _ _)
  have h₀ : d₀.height = 2 := by rw [height_allR, height_ref, height_ax]
  have c₀ : d₀.cutRank = 0 := by rw [cutRank_allR, cutRank_ref, cutRank_ax]
  have H := d₀.exists_allR_inversion t
  rw [hinst] at H
  obtain ⟨d, h, c⟩ := H
  exact ⟨d, h₀ ▸ h, by omega⟩

section LeftUniversal

variable (P : L.Relations 1)

/-- The structure on `{0, 1}`, written `ULift Bool` with `0` as `false`, in which every relation
holds exactly of the tuples of ones and every function is constantly zero. -/
local instance allTrueStructure : L.Structure (ULift.{max u v} Bool) where
  funMap _ _ := ⟨false⟩
  RelMap _ xs := ∀ i, xs i = ⟨true⟩

open Classical in
-- `∀x P(x) ⇒ P(x₀)` has a derivation: the left universal rule at `x₀`, then an initial sequent.
example : Nonempty (LKDerivation {(P.boundedFormula₁ &0).all} {P.formula₁ (Term.var 0)}) := by
  have hinst : (P.boundedFormula₁ &0).inst ![Term.var 0] = P.formula₁ (Term.var 0) := by
    simp only [Relations.boundedFormula₁, Relations.formula₁, inst_boundedFormula]
    congr 1
    funext i
    simp [Matrix.cons_val_fin_one, Term.subst]
  exact ⟨allL (P.boundedFormula₁ &0) (Term.var 0) (Finset.mem_singleton_self _) <|
    ax (P.formula₁ (Term.var 0)) (IsAtomic.rel _ _) (by rw [hinst]; simp) (by simp)⟩

-- `P(x₁) ⇒ P(x₀)` is not valid, so it has no derivation: the left universal rule has no inversion
-- that removes its principal formula.
example : IsEmpty (LKDerivation {P.formula₁ (Term.var 1)} {P.formula₁ (Term.var 0)}) :=
  isEmpty_lkDerivation_of_not_valid fun h => by
    obtain ⟨ψ, hψ, hψv⟩ := valid_iff.1 h (ULift.{max u v} Bool) (fun n => ⟨n = 1⟩) (by
      simp [Relations.formula₁, Structure.RelMap])
    rw [Finset.mem_singleton.1 hψ] at hψv
    simp [Relations.formula₁, Structure.RelMap] at hψv

end LeftUniversal

/-! ### The identity lemma -/

-- `∀x P(x) ⇒ ∀x P(x)` has a derivation without cuts, although its shared formula is not atomic.
example (P : L.Relations 1) :
    ∃ d : LKDerivation {(P.boundedFormula₁ &0).all} {(P.boundedFormula₁ &0).all},
      d.cutRank = 0 :=
  exists_cutRank_eq_zero_of_mem (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)

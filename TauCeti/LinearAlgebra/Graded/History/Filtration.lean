/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Graded.History.Basic
import TauCeti.Data.List.Count

/-!
# Filtration bounds for homogeneous histories

In a path of coefficient transfers a mark can depend on both the incoming and
outgoing degree at an encounter. If marked transfers raise the filtration and
the others preserve it, the number of marks controls the filtration of the output.
For a finite filtration this bounds the number of marks in any surviving history.

`Quiver.Path.length_lt_of_homogeneousHistory_ne_zero` combines this with a bound on
unmarked blocks to give a uniform depth for enumeration of contributing paths.
For instance, in a broken line one can mark changes of degree and bound the
remaining straight stretches by the number of walls.
-/

public section

namespace Quiver.Path

variable {Q : Type*} [Quiver Q] {a b c : Q} {ι : Q → Type*}
  (mark : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c → Bool)

/-- Marks in traversal order, testing each arrow on its two incident degrees. -/
def historyMarks (i₀ : ι a) : {b : Q} → (p : Path a b) → p.Degrees ι → List Bool
  | _, nil, _ => []
  | _, cons p e, d =>
    historyMarks i₀ p d.1 ++ [mark e (Degrees.terminalDegree i₀ p d.1) d.2]

@[simp]
theorem historyMarks_nil (i₀ : ι a) (d : (nil : Path a a).Degrees ι) :
    (nil : Path a a).historyMarks mark i₀ d = [] := (rfl)

@[simp]
theorem historyMarks_cons (i₀ : ι a) (p : Path a b) (e : b ⟶ c)
    (d : (p.cons e).Degrees ι) :
    (p.cons e).historyMarks mark i₀ d =
      p.historyMarks mark i₀ d.1 ++ [mark e (Degrees.terminalDegree i₀ p d.1) d.2] := (rfl)

/-- Every arrow contributes one test. -/
@[simp]
theorem length_historyMarks (i₀ : ι a) (p : Path a b) (d : p.Degrees ι) :
    (p.historyMarks mark i₀ d).length = p.length := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

/-- At a cut, the second block starts with the degree reached by the first. -/
@[simp]
theorem historyMarks_comp (i₀ : ι a) (p : Path a b) (q : Path b c)
    (d : p.Degrees ι) (d' : q.Degrees ι) :
    (p.comp q).historyMarks mark i₀ ((degreesComp (ι := ι) p q).symm (d, d')) =
      p.historyMarks mark i₀ d ++ q.historyMarks mark (Degrees.terminalDegree i₀ p d) d' := by
  induction q with
  | nil =>
    rw [degreesComp_symm_nil, historyMarks_nil, List.append_nil]
    -- The empty suffix reduces away in the path indexing the remaining degrees.
    rfl
  | cons q e ih =>
    obtain ⟨d', j⟩ := d'
    -- Composition with a final arrow appends that arrow to the composite prefix,
    -- and the inverse of degreesComp appends its selected degree in the same way.
    rw [degreesComp_symm_cons]
    let u := (degreesComp (ι := ι) p q).symm (d, d')
    calc
      _ = (p.comp q).historyMarks mark i₀ u ++
          [mark e (Degrees.terminalDegree i₀ (p.comp q) u) j] :=
        historyMarks_cons mark i₀ (p.comp q) e (u, j)
      _ = _ := by simp only [u, ih, Degrees.terminalDegree_comp, historyMarks_cons,
        List.append_assoc]

variable {R : Type*} [Semiring R]
  {M : Q → Type*} [∀ q, AddCommMonoid (M q)] [∀ q, Module R (M q)]
  [∀ q, DecidableEq (ι q)] {ℳ : ∀ q, ι q → Submodule R (M q)}
  [∀ q, DirectSum.Decomposition (ℳ q)]
  {T : ∀ {b c : Q}, (b ⟶ c) → M b →ₗ[R] M c}
  {F : ∀ q, ℕ → Submodule R (M q)}
  (step : ∀ {b c : Q} (e : b ⟶ c) (i : ι b) (j : ι c) (n : ℕ) (y : M b),
    y ∈ ℳ b i → y ∈ F b n →
      TauCeti.homogeneousComponent (ℳ c) j (T e y) ∈ F c (n + (mark e i j).toNat))
  {i₀ : ι a} {x : M a} {s : ℕ}

include step

/-- Starting at depth `s`, the selected output gains at least one level per mark.
Only the action on homogeneous inputs needs to respect the filtration. -/
theorem homogeneousHistory_mem_of_marked (p : Path a b) (d : p.Degrees ι)
    (hx : x ∈ ℳ a i₀) (hs : x ∈ F a s) :
    p.homogeneousHistory T ℳ d x ∈ F b (s + (p.historyMarks mark i₀ d).countP id) := by
  induction p with
  | nil => simpa using hs
  | cons p e ih =>
    obtain ⟨d, j⟩ := d
    have h := step e _ j _ _ (p.homogeneousHistory_mem_vertex d i₀ x hx) (ih d)
    rw [homogeneousHistory_cons, LinearMap.comp_apply, LinearMap.comp_apply,
      historyMarks_cons, List.countP_append, ← Nat.add_assoc]
    cases he : mark e (Degrees.terminalDegree i₀ p d) j <;> simpa [he] using h

/-- A nonzero history cannot use up the remaining filtration levels. In particular,
starting at level zero there are at most `r - 1` marked encounters. -/
theorem countP_historyMarks_lt_of_homogeneousHistory_ne_zero
    (p : Path a b) (d : p.Degrees ι) (hx : x ∈ ℳ a i₀) (hs : x ∈ F a s)
    {r : ℕ} (hF : Antitone (F b)) (hr : F b r = ⊥)
    (hne : p.homogeneousHistory T ℳ d x ≠ 0) :
    (p.historyMarks mark i₀ d).countP id < r - s := by
  by_contra! h
  have hz := hF (by omega : r ≤ s + (p.historyMarks mark i₀ d).countP id)
    (p.homogeneousHistory_mem_of_marked mark step d hx hs)
  rw [hr, Submodule.mem_bot] at hz
  exact hne hz

/-- The filtration encounter bound. If every contiguous unmarked block has length
at most `h`, a surviving history from level zero has at most `r * h + r - 1`
encounters, including the initial and final unmarked blocks. -/
theorem length_lt_of_homogeneousHistory_ne_zero
    (p : Path a b) (d : p.Degrees ι) (hx : x ∈ ℳ a i₀) (hs : x ∈ F a s)
    {r : ℕ} (hF : Antitone (F b)) (hr : F b r = ⊥)
    (hne : p.homogeneousHistory T ℳ d x ≠ 0) {h : ℕ}
    (hgap : ∀ l : List Bool, l <:+: p.historyMarks mark i₀ d → l.countP id = 0 →
      l.length ≤ h) :
    p.length < (r - s) * (h + 1) := by
  have hm := p.countP_historyMarks_lt_of_homogeneousHistory_ne_zero mark step d hx hs hF hr hne
  have hl :=
    (List.length_add_one_le_of_infix_countP_eq_zero hgap).trans (Nat.mul_le_mul_right (h + 1) hm)
  rwa [length_historyMarks] at hl

end Quiver.Path

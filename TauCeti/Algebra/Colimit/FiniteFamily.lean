/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Directed

/-!
# Lifting finite families along directed colimits of rings

Let `of i : G i →+* R` be a cocone over a directed system of rings `G i`. When the cocone is
compatible with the transition maps and jointly surjective, every finite family of elements
of `R` lifts to one common stage `G i`. The lift needs no injectivity of the transition maps.

## Main results

* `TauCeti.DirectLimit.exists_lift_fin`: a family indexed by `Fin n` lifts to one stage.
* `TauCeti.DirectLimit.exists_lift_of_finite`: a family indexed by a finite type lifts to one
  stage.

## References

* The Stacks Project, Chapter 10, Section 10.127 (colimits of rings).
-/

public section

namespace TauCeti.DirectLimit

variable {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
variable {G : ι → Type*} [∀ i, Semiring (G i)] {R : Type*} [Semiring R]

/-- Let `of i : G i →+* R` be compatible with the transition maps `f` and jointly surjective onto
`R`. Then every family `z : Fin n → R` has a lift `x : Fin n → G i` over one stage `i`. -/
theorem exists_lift_fin (of : ∀ i, G i →+* R) (f : ∀ i j, i ≤ j → G i →+* G j)
    (hf : ∀ i j (h : i ≤ j) (x : G i), of j (f i j h x) = of i x)
    (hsurj : ∀ r : R, ∃ i, ∃ x : G i, of i x = r) {n : ℕ} (z : Fin n → R) :
    ∃ i, ∃ x : Fin n → G i, ∀ k, of i (x k) = z k := by
  induction n with
  | zero =>
    obtain ⟨i, -⟩ := hsurj 0
    exact ⟨i, fun k => k.elim0, fun k => k.elim0⟩
  | succ n ih =>
    obtain ⟨i, x, hx⟩ := ih (fun k => z k.castSucc)
    obtain ⟨j, y, hy⟩ := hsurj (z (Fin.last n))
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    refine ⟨k, Fin.lastCases (motive := fun _ => G k) (f j k hjk y)
      (fun m => f i k hik (x m)), fun m => ?_⟩
    induction m using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact (hf j k hjk y).trans hy
    | cast m =>
      simp only [Fin.lastCases_castSucc]
      exact (hf i k hik (x m)).trans (hx m)

/-- Let `of i : G i →+* R` be compatible with the transition maps `f` and jointly surjective onto
`R`. Then every family `z : ι' → R` indexed by a finite type `ι'` has a lift
`x : ι' → G i` over one stage `i`. -/
theorem exists_lift_of_finite {ι' : Type*} [Finite ι'] (of : ∀ i, G i →+* R)
    (f : ∀ i j, i ≤ j → G i →+* G j)
    (hf : ∀ i j (h : i ≤ j) (x : G i), of j (f i j h x) = of i x)
    (hsurj : ∀ r : R, ∃ i, ∃ x : G i, of i x = r) (z : ι' → R) :
    ∃ i, ∃ x : ι' → G i, ∀ a, of i (x a) = z a := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι'
  obtain ⟨i, x, hx⟩ := exists_lift_fin of f hf hsurj (z ∘ e.symm)
  exact ⟨i, x ∘ e, fun a => by simpa using hx (e a)⟩

end TauCeti.DirectLimit

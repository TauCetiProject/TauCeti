/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Fibres of an integer matrix and Markov bases

Let `A` be an integer matrix with rows indexed by a type `κ` and columns indexed by a finite type
`ι`. The fibre `Matrix.Fibre A b` over `b : κ → ℤ` is the set of nonnegative integer solutions
`c : ι → ℕ` of `A c = b`, as a subtype of `ι → ℕ`; it may be empty or infinite. A set `M` of
integer vectors acts on `ℕ^ι` by steps `x ↦ x ± m`, and `M` is a *Markov basis* of `A`
if these steps join any two points of each fibre inside that fibre. For moves in the kernel of
`A`, a step never leaves a fibre, so a Markov basis is the same as a set of moves whose steps
join any two points of `ℕ^ι` with the same image under `A`.

The fundamental theorem of Markov bases, which characterizes Markov bases by the toric ideal of
`A`, is in `TauCeti.RingTheory.MvPolynomial.ToricIdeal.MarkovBasis`.

## Main definitions

* `Matrix.Fibre A b`: the nonnegative integer solutions `c` of `A c = b`.
* `Set.IsMoveStep M x y`: `y = x + m` or `x = y + m` coordinatewise for some `m ∈ M`.
* `Matrix.IsMarkovBasis A M`: any two points of a fibre of `A` are joined by steps of
  `Set.IsMoveStep M` inside the fibre.

## Main statements

* `Matrix.Fibre.mulVec_eq`: each point `c` of `Matrix.Fibre A b` satisfies `A c = b`.
* `Matrix.mulVec_natCast_eq_linearCombination`: for an exponent `u : ι →₀ ℕ`, the product `A u`
  is the combination `∑ j, u j • A_j` of the columns `A_j` of `A`.
* `Set.IsMoveStep.mulVec_eq`: a step by a vector in the kernel of `A` does not change `A x`.
* `Matrix.isMarkovBasis_iff_reflTransGen`: for moves in the kernel of `A`, `M` is a Markov basis
  exactly when any two `x y : ι → ℕ` with `A x = A y` are joined by steps of `M` in `ℕ^ι`.

## References

* Diaconis and Sturmfels (1998), for the fundamental theorem of Markov bases.
-/

public section

open Matrix

variable {κ ι : Type*}

namespace Set

/-- `y` arises from `x` by adding or subtracting one vector of `M`: some `m ∈ M` has
`y = x + m` or `x = y + m` coordinatewise. -/
def IsMoveStep (M : Set (ι → ℤ)) (x y : ι → ℕ) : Prop :=
  ∃ m ∈ M, (∀ j, (y j : ℤ) = x j + m j) ∨ ∀ j, (x j : ℤ) = y j + m j

variable {M : Set (ι → ℤ)} {x y : ι → ℕ}

/-- The unfolding lemma of `Set.IsMoveStep`. -/
theorem isMoveStep_iff :
    M.IsMoveStep x y ↔ ∃ m ∈ M, (∀ j, (y j : ℤ) = x j + m j) ∨ ∀ j, (x j : ℤ) = y j + m j :=
  Iff.rfl

/-- The relation `M.IsMoveStep` is symmetric. -/
theorem IsMoveStep.symm (h : M.IsMoveStep x y) : M.IsMoveStep y x := by
  obtain ⟨m, hm, h | h⟩ := isMoveStep_iff.1 h
  exacts [isMoveStep_iff.2 ⟨m, hm, .inr h⟩, isMoveStep_iff.2 ⟨m, hm, .inl h⟩]

/-- A step by a vector in the kernel of `A` does not change the value `A x`. -/
theorem IsMoveStep.mulVec_eq [Fintype ι] {A : Matrix κ ι ℤ} (hM : ∀ m ∈ M, A *ᵥ m = 0)
    (h : M.IsMoveStep x y) :
    A *ᵥ (fun j => (x j : ℤ)) = A *ᵥ (fun j => (y j : ℤ)) := by
  obtain ⟨m, hm, hxy⟩ := isMoveStep_iff.1 h
  have key (x y : ι → ℕ) (h : ∀ j, (y j : ℤ) = x j + m j) :
      A *ᵥ (fun j => (x j : ℤ)) = A *ᵥ (fun j => (y j : ℤ)) := by
    have hy : (fun j => (y j : ℤ)) = (fun j => (x j : ℤ)) + m :=
      funext fun j => by rw [Pi.add_apply, h j]
    rw [hy, Matrix.mulVec_add, hM m hm, add_zero]
  rcases hxy with h | h
  exacts [key x y h, (key y x h).symm]

end Set

namespace Matrix

/-- The fibre of an integer matrix `A` over `b`: the vectors `c : ι → ℕ` with
`∑ j, A i j * c j = b i` for every row `i`, that is, the nonnegative integer solutions of
`A c = b`. -/
abbrev Fibre [Fintype ι] (A : Matrix κ ι ℤ) (b : κ → ℤ) :=
  {c : ι → ℕ // ∀ i, ∑ j, A i j * (c j : ℤ) = b i}

variable [Fintype ι]

/-- A point `c` of the fibre of `A` over `b` satisfies `A c = b`. -/
theorem Fibre.mulVec_eq {A : Matrix κ ι ℤ} {b : κ → ℤ} (c : Fibre A b) :
    A *ᵥ (fun j => (c.val j : ℤ)) = b :=
  -- The `i`-th entry of `A *ᵥ c` is the row sum `∑ j, A i j * c j` by definition.
  funext c.property

/-- For an exponent `u : ι →₀ ℕ`, the product of `A` with `u` is the combination
`∑ j, u j • A_j` of the columns `A_j = fun i => A i j` of `A`. -/
theorem mulVec_natCast_eq_linearCombination {R : Type*} [NonAssocSemiring R]
    (A : Matrix κ ι R) (u : ι →₀ ℕ) :
    A *ᵥ (fun j => (u j : R)) = Finsupp.linearCombination ℕ (fun j i => A i j) u := by
  ext i
  simp only [mulVec, dotProduct]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Finset.sum_apply]
  · exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_comm]
  · simp

/-- A *Markov basis* of `A`: for every `b`, any two points of `Fibre A b` are joined by a
finite sequence of points of `Fibre A b`, each obtained from the previous one by adding or
subtracting a vector of `M`. -/
def IsMarkovBasis (A : Matrix κ ι ℤ) (M : Set (ι → ℤ)) : Prop :=
  ∀ (b : κ → ℤ) (x y : Fibre A b),
    Relation.ReflTransGen (fun u v : Fibre A b => M.IsMoveStep u.val v.val) x y

variable {A : Matrix κ ι ℤ} {M : Set (ι → ℤ)}

/-- The unfolding lemma of `Matrix.IsMarkovBasis`. -/
theorem isMarkovBasis_iff : A.IsMarkovBasis M ↔ ∀ (b : κ → ℤ) (x y : Fibre A b),
    Relation.ReflTransGen (fun u v : Fibre A b => M.IsMoveStep u.val v.val) x y :=
  Iff.rfl

/-- For moves in the kernel of `A`, a sequence of steps of `M` in `ℕ^ι` that starts at a point
of a fibre stays in that fibre. -/
private theorem reflTransGen_fibre (hM : ∀ m ∈ M, A *ᵥ m = 0) {b : κ → ℤ} {x y : Fibre A b}
    (h : Relation.ReflTransGen M.IsMoveStep x.val y.val) :
    Relation.ReflTransGen (fun u v : Fibre A b => M.IsMoveStep u.val v.val) x y := by
  -- `congrFun hz` is the fibre condition: `(A *ᵥ z) i` is the row sum by definition.
  suffices ∀ z, Relation.ReflTransGen M.IsMoveStep x.val z →
      ∃ hz : A *ᵥ (fun j => (z j : ℤ)) = b,
        Relation.ReflTransGen (fun u v : Fibre A b => M.IsMoveStep u.val v.val) x
          ⟨z, congrFun hz⟩
    from (this y.val h).elim fun _ h => h
  intro z hz
  induction hz with
  | refl => exact ⟨x.mulVec_eq, .refl⟩
  | tail _ hzw ih =>
    obtain ⟨hz, ih⟩ := ih
    exact ⟨(Set.IsMoveStep.mulVec_eq hM hzw).symm.trans hz, ih.tail hzw⟩

/-- For moves in the kernel of `A`, `M` is a Markov basis of `A` exactly when any two vectors
`x y : ι → ℕ` with `A x = A y` are joined by steps of `M` in `ℕ^ι`. -/
theorem isMarkovBasis_iff_reflTransGen (hM : ∀ m ∈ M, A *ᵥ m = 0) :
    A.IsMarkovBasis M ↔ ∀ x y : ι → ℕ,
      A *ᵥ (fun j => (x j : ℤ)) = A *ᵥ (fun j => (y j : ℤ)) →
        Relation.ReflTransGen M.IsMoveStep x y := by
  refine ⟨fun h x y hxy => ?_, fun h b x y => reflTransGen_fibre hM (h _ _ ?_)⟩
  · -- `x` lies in the fibre over `A x`, and `y` too: `(A *ᵥ x) i` is the row sum by definition.
    exact (isMarkovBasis_iff.1 h (A *ᵥ fun j => (x j : ℤ)) ⟨x, fun _ => rfl⟩
      ⟨y, fun i => (congrFun hxy i).symm⟩).lift Subtype.val fun _ _ h => h
  · rw [x.mulVec_eq, y.mulVec_eq]

end Matrix

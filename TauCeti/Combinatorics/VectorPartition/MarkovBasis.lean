/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MoveStep
public import TauCeti.Combinatorics.VectorPartition.Defs

/-!
# Markov bases of an integer matrix

Let `A` be an integer matrix with rows indexed by a type `κ` and columns indexed by a finite type
`ι`. The fibre of `A` over `b : κ → ℤ` is the set `A.vectorPartitions b` of nonnegative integer
solutions `c : ι → ℕ` of `A c = b`; it may be empty or infinite. A set `M` of integer vectors
acts on `ℕ^ι` by the steps `Set.IsMoveStep M` (`x ↦ x ± m`, in
`TauCeti.Combinatorics.MoveStep`), and `M` is a *Markov basis* of `A` if these steps join any
two points of each fibre inside that fibre. For moves in the kernel of `A`, a step never leaves
a fibre, so a Markov basis is the same as a set of moves whose steps join any two points of
`ℕ^ι` with the same image under `A`.

Drton, Sturmfels and Sullivant require a Markov basis to be a finite set of vectors in the integer
kernel of `A`. Neither condition is part of the definition here. A vector outside the kernel is
never used by a step inside a fibre, so it has no effect on the property.

The fundamental theorem of Markov bases, which characterizes Markov bases by the toric ideal of
`A`, is in `TauCeti.RingTheory.MvPolynomial.ToricIdeal.MarkovBasis`.

## Main definitions

* `Matrix.IsMarkovBasis A M`: any two points of a fibre `A.vectorPartitions b` are joined by
  steps of `Set.IsMoveStep M` inside the fibre.

## Main statements

* `Set.IsMoveStep.mulVec_eq`: if every vector of `M` lies in the kernel of `A`, then a step of
  `M` does not change `A x`.
* `Matrix.IsMarkovBasis.reflTransGen`: steps of a Markov basis of `A` join any two
  `x y : ι → ℕ` with `A x = A y` in `ℕ^ι`.
* `Matrix.IsMarkovBasis.of_forall_mem_or_neg_mem`: a superset up to sign of a Markov basis is one.
* `Matrix.isMarkovBasis_iff_reflTransGen`: for moves in the kernel of `A`, `M` is a Markov basis
  exactly when any two `x y : ι → ℕ` with `A x = A y` are joined by steps of `M` in `ℕ^ι`.

## References

* Diaconis and Sturmfels (1998), for the fundamental theorem of Markov bases.
* M. Drton, B. Sturmfels and S. Sullivant, *Lectures on Algebraic Statistics*, Oberwolfach Seminars
  39, Birkhäuser (2009), Definition 1.1.12.
-/

public section

open Matrix

variable {κ ι : Type*}

namespace Set

variable {M : Set (ι → ℤ)} {x y : ι → ℕ}

/-- If every vector of `M` lies in the kernel of `A`, then a step of `M` does not change the
value `A x`. -/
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

variable [Fintype ι] {A : Matrix κ ι ℤ} {b : κ → ℤ}

/-- A *Markov basis* of `A`: for every `b`, any two points of the fibre `A.vectorPartitions b`
are joined by a finite sequence of points of the fibre, each obtained from the previous one by
adding or subtracting a vector of `M`. The set `M` may be infinite, and its vectors need not lie in
the kernel of `A`, both of which Drton, Sturmfels and Sullivant require; a vector outside the kernel
is never used by a step inside a fibre. -/
def IsMarkovBasis (A : Matrix κ ι ℤ) (M : Set (ι → ℤ)) : Prop :=
  ∀ (b : κ → ℤ) (x y : A.vectorPartitions b),
    Relation.ReflTransGen (fun u v : A.vectorPartitions b => M.IsMoveStep u.val v.val) x y

variable {M : Set (ι → ℤ)}

/-- `M` is a Markov basis of `A` exactly when, for every `b`, any two points of the fibre
`A.vectorPartitions b` are joined by steps of `M` inside the fibre. -/
theorem isMarkovBasis_iff : A.IsMarkovBasis M ↔ ∀ (b : κ → ℤ) (x y : A.vectorPartitions b),
    Relation.ReflTransGen (fun u v : A.vectorPartitions b => M.IsMoveStep u.val v.val) x y :=
  Iff.rfl

/-- Steps of a Markov basis `M` of `A` join any two vectors `x y : ι → ℕ` with `A x = A y` in
`ℕ^ι`. -/
theorem IsMarkovBasis.reflTransGen (h : A.IsMarkovBasis M) {x y : ι → ℕ}
    (hxy : A *ᵥ (fun j => (x j : ℤ)) = A *ᵥ (fun j => (y j : ℤ))) :
    Relation.ReflTransGen M.IsMoveStep x y :=
  -- `x` and `y` are points of the fibre over `A x`.
  (isMarkovBasis_iff.1 h _ ⟨x, mem_vectorPartitions.mpr rfl⟩
    ⟨y, mem_vectorPartitions.mpr hxy.symm⟩).lift Subtype.val fun _ _ h => h

/-- A set containing every vector of a Markov basis of `A` up to sign is a Markov basis of `A`. -/
theorem IsMarkovBasis.of_forall_mem_or_neg_mem {N : Set (ι → ℤ)} (hN : A.IsMarkovBasis N)
    (h : ∀ g ∈ N, g ∈ M ∨ -g ∈ M) : A.IsMarkovBasis M :=
  isMarkovBasis_iff.2 fun b x y => Relation.ReflTransGen.mono
    (fun _ _ huv => huv.of_forall_mem_or_neg_mem h) _ _ (isMarkovBasis_iff.1 hN b x y)

/-- For moves in the kernel of `A`, a sequence of steps of `M` in `ℕ^ι` that starts at a point
of a fibre stays in that fibre. -/
private theorem reflTransGen_vectorPartitions (hM : ∀ m ∈ M, A *ᵥ m = 0)
    {x y : A.vectorPartitions b} (h : Relation.ReflTransGen M.IsMoveStep x.val y.val) :
    Relation.ReflTransGen (fun u v : A.vectorPartitions b => M.IsMoveStep u.val v.val) x y := by
  suffices ∀ z, Relation.ReflTransGen M.IsMoveStep x.val z → ∃ hz : z ∈ A.vectorPartitions b,
      Relation.ReflTransGen (fun u v : A.vectorPartitions b => M.IsMoveStep u.val v.val) x
        ⟨z, hz⟩ by
    obtain ⟨_, hxy⟩ := this y.val h
    rwa [Subtype.coe_eta] at hxy
  intro z hz
  induction hz with
  | refl => exact ⟨x.property, by rw [Subtype.coe_eta]⟩
  | tail _ hzw ih =>
    obtain ⟨hz, ih⟩ := ih
    exact ⟨mem_vectorPartitions.mpr
      ((Set.IsMoveStep.mulVec_eq hM hzw).symm.trans (mem_vectorPartitions.mp hz)), ih.tail hzw⟩

/-- For moves in the kernel of `A`, `M` is a Markov basis of `A` exactly when any two vectors
`x y : ι → ℕ` with `A x = A y` are joined by steps of `M` in `ℕ^ι`. -/
theorem isMarkovBasis_iff_reflTransGen (hM : ∀ m ∈ M, A *ᵥ m = 0) :
    A.IsMarkovBasis M ↔ ∀ x y : ι → ℕ,
      A *ᵥ (fun j => (x j : ℤ)) = A *ᵥ (fun j => (y j : ℤ)) →
        Relation.ReflTransGen M.IsMoveStep x y :=
  ⟨fun h _ _ hxy => h.reflTransGen hxy, fun h _ x y =>
    reflTransGen_vectorPartitions hM (h _ _ (by
      rw [mem_vectorPartitions.mp x.property, mem_vectorPartitions.mp y.property]))⟩

end Matrix

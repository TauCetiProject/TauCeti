/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Combinatorics.MoveStep

/-!
# Fibers of an integer matrix and Markov bases

Let `A` be an integer matrix with rows indexed by a type `κ` and columns indexed by a finite type
`ι`. The fibre `Matrix.Fiber A b` over `b : κ → ℤ` is the set of nonnegative integer solutions
`c : ι → ℕ` of `A c = b`, as a subtype of `ι → ℕ`; it may be empty or infinite. A set `M` of
integer vectors acts on `ℕ^ι` by the steps `Set.IsMoveStep M` (`x ↦ x ± m`, in
`TauCeti.Combinatorics.MoveStep`), and `M` is a *Markov basis* of `A`
if these steps join any two points of each fibre inside that fibre. For moves in the kernel of
`A`, a step never leaves a fibre, so a Markov basis is the same as a set of moves whose steps
join any two points of `ℕ^ι` with the same image under `A`.

The fundamental theorem of Markov bases, which characterizes Markov bases by the toric ideal of
`A`, is in `TauCeti.RingTheory.MvPolynomial.ToricIdeal.MarkovBasis`.

## Main definitions

* `Matrix.Fiber A b`: the nonnegative integer solutions `c` of `A c = b`.
* `Matrix.Fiber.mk c h`: the point `c` of `Matrix.Fiber A b`, from a proof `h` of `A c = b`.
* `Matrix.IsMarkovBasis A M`: any two points of a fibre of `A` are joined by steps of
  `Set.IsMoveStep M` inside the fibre.

## Main statements

* `Matrix.Fiber.mulVec_eq`: each point `c` of `Matrix.Fiber A b` satisfies `A c = b`.
* `Set.IsMoveStep.mulVec_eq`: if every vector of `M` lies in the kernel of `A`, then a step of
  `M` does not change `A x`.
* `Matrix.IsMarkovBasis.reflTransGen`: steps of a Markov basis of `A` join any two
  `x y : ι → ℕ` with `A x = A y` in `ℕ^ι`.
* `Matrix.isMarkovBasis_iff_reflTransGen`: for moves in the kernel of `A`, `M` is a Markov basis
  exactly when any two `x y : ι → ℕ` with `A x = A y` are joined by steps of `M` in `ℕ^ι`.

## References

* Diaconis and Sturmfels (1998), for the fundamental theorem of Markov bases.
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

/-- The fibre of an integer matrix `A` over `b`: the vectors `c : ι → ℕ` with
`∑ j, A i j * c j = b i` for every row `i`, that is, the nonnegative integer solutions of
`A c = b`. -/
abbrev Fiber [Fintype ι] (A : Matrix κ ι ℤ) (b : κ → ℤ) :=
  {c : ι → ℕ // ∀ i, ∑ j, A i j * (c j : ℤ) = b i}

variable [Fintype ι] {A : Matrix κ ι ℤ} {b : κ → ℤ}

/-- The point `c` of the fibre of `A` over `b`, for a vector `c : ι → ℕ` with `A c = b`. -/
def Fiber.mk (c : ι → ℕ) (h : A *ᵥ (fun j => (c j : ℤ)) = b) : Fiber A b :=
  -- The `i`-th entry of `A *ᵥ c` is the row sum `∑ j, A i j * c j` by definition.
  ⟨c, congrFun h⟩

/-- The point `Fiber.mk c h` of the fibre is the vector `c`. -/
@[simp]
theorem Fiber.val_mk (c : ι → ℕ) (h : A *ᵥ (fun j => (c j : ℤ)) = b) :
    (Fiber.mk c h).val = c := by
  rw [Fiber.mk]

/-- A point `c` of the fibre of `A` over `b` satisfies `A c = b`. -/
@[simp]
theorem Fiber.mulVec_eq (c : Fiber A b) : A *ᵥ (fun j => (c.val j : ℤ)) = b :=
  -- The `i`-th entry of `A *ᵥ c` is the row sum `∑ j, A i j * c j` by definition.
  funext c.property

/-- A *Markov basis* of `A`: for every `b`, any two points of `Fiber A b` are joined by a
finite sequence of points of `Fiber A b`, each obtained from the previous one by adding or
subtracting a vector of `M`. -/
def IsMarkovBasis (A : Matrix κ ι ℤ) (M : Set (ι → ℤ)) : Prop :=
  ∀ (b : κ → ℤ) (x y : Fiber A b),
    Relation.ReflTransGen (fun u v : Fiber A b => M.IsMoveStep u.val v.val) x y

variable {M : Set (ι → ℤ)}

/-- `M` is a Markov basis of `A` exactly when, for every `b`, any two points of `Fiber A b` are
joined by steps of `M` inside `Fiber A b`. -/
theorem isMarkovBasis_iff : A.IsMarkovBasis M ↔ ∀ (b : κ → ℤ) (x y : Fiber A b),
    Relation.ReflTransGen (fun u v : Fiber A b => M.IsMoveStep u.val v.val) x y :=
  Iff.rfl

/-- Steps of a Markov basis `M` of `A` join any two vectors `x y : ι → ℕ` with `A x = A y` in
`ℕ^ι`. -/
theorem IsMarkovBasis.reflTransGen (h : A.IsMarkovBasis M) {x y : ι → ℕ}
    (hxy : A *ᵥ (fun j => (x j : ℤ)) = A *ᵥ (fun j => (y j : ℤ))) :
    Relation.ReflTransGen M.IsMoveStep x y := by
  -- `x` and `y` are points of the fibre over `A x`.
  simpa only [Function.onFun, Fiber.val_mk] using
    (isMarkovBasis_iff.1 h _ (Fiber.mk x rfl) (Fiber.mk y hxy.symm)).lift Subtype.val
      fun _ _ h => h

/-- For moves in the kernel of `A`, a sequence of steps of `M` in `ℕ^ι` that starts at a point
of a fibre stays in that fibre. -/
private theorem reflTransGen_fiber (hM : ∀ m ∈ M, A *ᵥ m = 0) {x y : Fiber A b}
    (h : Relation.ReflTransGen M.IsMoveStep x.val y.val) :
    Relation.ReflTransGen (fun u v : Fiber A b => M.IsMoveStep u.val v.val) x y := by
  suffices ∀ z, Relation.ReflTransGen M.IsMoveStep x.val z →
      ∃ hz : A *ᵥ (fun j => (z j : ℤ)) = b,
        Relation.ReflTransGen (fun u v : Fiber A b => M.IsMoveStep u.val v.val) x (Fiber.mk z hz)
    by
      obtain ⟨hy, hxy⟩ := this y.val h
      rwa [Subtype.ext (Fiber.val_mk y.val hy)] at hxy
  intro z hz
  induction hz with
  | refl => exact ⟨x.mulVec_eq, by rw [Subtype.ext (Fiber.val_mk x.val x.mulVec_eq)]⟩
  | tail _ hzw ih =>
    obtain ⟨hz, ih⟩ := ih
    exact ⟨(Set.IsMoveStep.mulVec_eq hM hzw).symm.trans hz,
      ih.tail (by simpa only [Fiber.val_mk] using hzw)⟩

/-- For moves in the kernel of `A`, `M` is a Markov basis of `A` exactly when any two vectors
`x y : ι → ℕ` with `A x = A y` are joined by steps of `M` in `ℕ^ι`. -/
theorem isMarkovBasis_iff_reflTransGen (hM : ∀ m ∈ M, A *ᵥ m = 0) :
    A.IsMarkovBasis M ↔ ∀ x y : ι → ℕ,
      A *ᵥ (fun j => (x j : ℤ)) = A *ᵥ (fun j => (y j : ℤ)) →
        Relation.ReflTransGen M.IsMoveStep x y :=
  ⟨fun h _ _ hxy => h.reflTransGen hxy, fun h _ x y =>
    reflTransGen_fiber hM (h _ _ (by rw [x.mulVec_eq, y.mulVec_eq]))⟩

end Matrix

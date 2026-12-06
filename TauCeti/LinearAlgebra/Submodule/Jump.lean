/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Jumps of vectors in submodule filtrations

For an integer-indexed family of submodules, `Submodule.hasJump_iff` characterizes a jump by
membership at one index and non-membership at the next. If the family is antitone,
`Submodule.HasJump.unique` shows that the jump index is unique. This is a filtration degree of
a vector, not a dimension as in the Hodge–Tate weight-space notion `PadicComplex.hodgeTateJump`.

## References

* I. Gleason, D. G. Lim, Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  Invent. Math. (2026). Section and equation numbering refer to
  [arXiv:2208.07195v3](https://arxiv.org/abs/2208.07195v3).
-/

public section

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A vector `x` has jump `d` for `F` if it belongs to `F d` but not to `F (d + 1)`.
For decreasing filtrations, this is the jump of Gleason–Lim–Xu, §5.1, equation (5.2). -/
def HasJump (F : ℤ → Submodule R M) (x : M) (d : ℤ) : Prop :=
  x ∈ F d ∧ x ∉ F (d + 1)

variable {F : ℤ → Submodule R M} {x : M} {d e : ℤ}

/-- A jump of `x` at `d` is membership in `F d` and non-membership in `F (d + 1)`. -/
@[simp]
theorem hasJump_iff : HasJump F x d ↔ x ∈ F d ∧ x ∉ F (d + 1) :=
  Iff.rfl

/-- If `x` has jump `d`, then it belongs to `F d`. -/
theorem HasJump.mem (hd : HasJump F x d) : x ∈ F d :=
  hd.1

/-- If `x` has jump `d`, then it does not belong to `F (d + 1)`. -/
theorem HasJump.notMem_add_one (hd : HasJump F x d) : x ∉ F (d + 1) :=
  hd.2

/-- A vector `x` has at most one jump for a decreasing filtration `F`. -/
theorem HasJump.unique (hd : HasJump F x d) (he : HasJump F x e) (hF : Antitone F) : d = e := by
  have le_of_jumps {i j : ℤ} (hi : HasJump F x i) (hj : HasJump F x j) : i ≤ j := by
    by_contra! hji
    have hsucc : j + 1 ≤ i := Int.add_one_le_iff.mpr hji
    have hx : x ∈ F (j + 1) := hF hsucc hi.mem
    exact hj.notMem_add_one hx
  exact le_antisymm (le_of_jumps hd he) (le_of_jumps he hd)

end Submodule

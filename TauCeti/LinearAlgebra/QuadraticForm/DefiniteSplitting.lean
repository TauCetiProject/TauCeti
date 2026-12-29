/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.Dimension.SubspaceRank

/-!
# Quadratic maps that are definite on two complementary submodules

Let `Q` be a quadratic form on a vector space `M` over a linearly ordered field, and let `W` and
`H` be complementary subspaces such that `Q` is negative on `W` and positive on `H`, away from the
origin. No orthogonality between `W` and `H` is assumed: this is the splitting one meets in
practice, for instance as a pair of invariant subspaces of a linear flow along which `Q`
decreases.

Such a form is nondegenerate, and the sets `{x | Q x ≤ 0}` and `{x | 0 ≤ Q x}` have ranks `dim W`
and `dim H`, in the sense of `TauCeti.subspaceRank`: these are the largest dimensions of a
subspace on which `Q` is negative, respectively positive, semidefinite. In finite dimension this is
Sylvester's law of inertia; the statements here hold in any dimension.

## Main results

* `QuadraticMap.radical_eq_bot_of_codisjoint_of_neg_of_pos`,
  `QuadraticMap.nondegenerate_of_codisjoint_of_neg_of_pos`: a quadratic map negative on one and
  positive on the other of two submodules that span the module has trivial radical, and is
  nondegenerate when `2` is invertible.
* `QuadraticForm.subspaceRank_setOf_nonpos`, `QuadraticForm.subspaceRank_setOf_nonneg`: the ranks
  of `{x | Q x ≤ 0}` and `{x | 0 ≤ Q x}`.
-/

public section

open Module Set TauCeti

namespace QuadraticMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Preorder N] {Q : QuadraticMap R M N} {W H : Submodule R M}

/-- A quadratic map that is negative at the nonzero vectors of `W` and positive at those of `H`,
where `W` and `H` span the module, has trivial radical: if `w + h` is in the radical then
`Q h = Q w`, which forces `w = h = 0`. -/
theorem radical_eq_bot_of_codisjoint_of_neg_of_pos (hWH : Codisjoint W H)
    (hW : ∀ w ∈ W, w ≠ 0 → Q w < 0) (hH : ∀ h ∈ H, h ≠ 0 → 0 < Q h) : Q.radical = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain ⟨w, hw, h, hh, rfl⟩ := Submodule.mem_sup.1 (hWH.eq_top ▸ Submodule.mem_top (x := x))
  have hQ : Q h = Q w := by
    simpa using (mem_radical_iff'.1 hx).2 (-w)
  by_cases hw0 : w = 0
  · by_contra hne
    exact (hH h hh (by simpa [hw0] using hne)).ne' (by rw [hQ, hw0, Q.map_zero])
  · by_cases hh0 : h = 0
    · exact ((hW w hw hw0).ne (by rw [← hQ, hh0, Q.map_zero])).elim
    · exact ((hH h hh hh0).trans (hQ ▸ hW w hw hw0)).false.elim

/-- A quadratic map that is negative at the nonzero vectors of `W` and positive at those of `H`,
where `W` and `H` span the module, is nondegenerate when `2` is invertible. -/
theorem nondegenerate_of_codisjoint_of_neg_of_pos [Invertible (2 : R)] (hWH : Codisjoint W H)
    (hW : ∀ w ∈ W, w ≠ 0 → Q w < 0) (hH : ∀ h ∈ H, h ≠ 0 → 0 < Q h) : Q.Nondegenerate :=
  nondegenerate_iff_radical_eq_bot.2 (radical_eq_bot_of_codisjoint_of_neg_of_pos hWH hW hH)

end QuadraticMap

namespace QuadraticForm

variable {K M : Type*} [Field K] [LinearOrder K] [AddCommGroup M] [Module K M]
  (Q : QuadraticForm K M) {W H : Submodule K M}

/-- If `Q` is nonpositive on `W` and positive at the nonzero vectors of a complement of `W`, the
subspaces on which `Q` is nonpositive have dimension at most `dim W`, which `W` attains. -/
theorem subspaceRank_setOf_nonpos (hWH : IsCompl W H) (hW : ∀ w ∈ W, Q w ≤ 0)
    (hH : ∀ h ∈ H, h ≠ 0 → 0 < Q h) : subspaceRank K {x | Q x ≤ 0} = Module.rank K W :=
  subspaceRank_eq_rank_of_isCompl hWH hW fun x hx ↦
    by_contra fun hx0 ↦ (hH x hx.1 hx0).not_ge hx.2

/-- If `Q` is nonnegative on `H` and negative at the nonzero vectors of a complement of `H`, the
subspaces on which `Q` is nonnegative have dimension at most `dim H`, which `H` attains. -/
theorem subspaceRank_setOf_nonneg (hWH : IsCompl W H) (hW : ∀ w ∈ W, w ≠ 0 → Q w < 0)
    (hH : ∀ h ∈ H, 0 ≤ Q h) : subspaceRank K {x | 0 ≤ Q x} = Module.rank K H :=
  subspaceRank_eq_rank_of_isCompl hWH.symm hH fun x hx ↦
    by_contra fun hx0 ↦ (hW x hx.1 hx0).not_ge hx.2

end QuadraticForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InvariantForm.RootPlane.RootPairing
public import Mathlib.LinearAlgebra.RootSystem.Base
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# Each real root of a compact Lie algebra has a single root plane

Let `B` be a positive definite invariant form on a Lie algebra `L`, the Lie algebra of a compact
Lie group for instance, and let `t` be a subspace of `L` containing every element commuting with
it, such as a maximal commutative subspace. A **root pair** of `t` with root `α` is a pair `x, y`
that every `H ∈ t` rotates by the angle `α(H)`: `⁅H, x⁆ = α(H) y` and `⁅H, y⁆ = -α(H) x`. These
are the bases `v, J v` of the real root planes `TauCeti.IsRootPlane B t α E J`. **A real root
has multiplicity one**: if `x ≠ 0, y` is a root pair with root `α ≠ 0`, every root pair `u, w`
with the same root which is `B`-orthogonal to `x` and `y` has `u = 0`
(`LinearMap.BilinForm.eq_zero_of_lie_eq_smul_smul_of_apply_eq_zero`, in
`TauCeti.Algebra.Lie.Coadjoint.RootPlane`), and so `w = 0` too, applying this to the root pair
`w, -u`. This file draws the consequences for root-plane decompositions.

The argument is real and needs no complexification.

* The brackets `A = ⁅x, u⁆ + ⁅y, w⁆` and `C = ⁅x, w⁆ - ⁅y, u⁆` commute with `t`, so they lie in
  `t`. Invariance gives `B(H, A) = α(H) (B(y, u) - B(x, w))` and
  `B(H, C) = α(H) (B(y, w) + B(x, u))` for `H ∈ t`, which vanish by orthogonality; taking `H = A`
  and `H = C` shows `A = C = 0`.
* The bracket `K = ⁅x, y⁆` lies in `t` and `α(K) > 0`
  (`LinearMap.BilinForm.lieInvariant.root_apply_lie_pos_of_lie_eq_smul`). By the Jacobi identity
  and `A = C = 0`, `α(K) w = ⁅K, u⁆ = ⁅x, ⁅x, w⁆⁆ + ⁅y, ⁅y, w⁆⁆`, so by invariance
  `α(K) B(w, w) = -B(⁅x, w⁆, ⁅x, w⁆) - B(⁅y, w⁆, ⁅y, w⁆) ≤ 0`. Hence `w = 0`, and then
  `α(K) u = -⁅K, w⁆ = 0` gives `u = 0`.

In the language of complex root spaces, `u + i w` would be a vector of the root space of `x + i y`
killed by the lowering operator of its `𝔰𝔩₂`-triple, a lowest weight vector of positive weight.

Consequently, two orthogonal root planes with the same root `α ≠ 0` cannot both be nonzero
(`TauCeti.IsRootPlane.eq_bot_of_le_orthogonal`, also in `TauCeti.Algebra.Lie.Coadjoint.RootPlane`),
and in a root-plane decomposition `L = t + E₁ + ⋯ + E_r` with nonzero planes and nonzero roots,
distinct planes have roots that are not equal up to sign
(`TauCeti.IsRootPlaneDecomposition.eq_of_eq_or_eq_neg`). For a base of the root pairing of the
real roots `±α_i` (`TauCeti.IsRootPlaneDecomposition.rootPairing`) the planes are therefore in
bijection with the positive roots, `i ↦` the positive one of `±α_i`. So a count of planes by a
condition on `α_i` invariant under `α_i ↦ -α_i` is the count of positive roots by the same
condition (`TauCeti.IsRootPlaneDecomposition.ncard_setOf_isPos_and`). This is how the counts of
root planes in the indices of height functions on coadjoint orbits become counts of positive roots,
to which the length formulas of Weyl groups apply.

## Main results

* `TauCeti.IsRootPlaneDecomposition.eq_of_eq_or_eq_neg`: distinct planes of a root-plane
  decomposition have roots that differ up to sign.
* `TauCeti.IsRootPlaneDecomposition.ncard_setOf_isPos_and`: counting positive roots by a condition
  invariant under negation is counting planes by that condition.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, §1 (the root spaces of a compact Lie algebra are
  planes).
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics 9, Springer, 1972, §8.4 (root spaces are one-dimensional).
-/

public section

open Module Set
open scoped Pointwise

namespace TauCeti.IsRootPlaneDecomposition

section Field

variable {K L ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {B : LinearMap.BilinForm K L} {t : Submodule K L} {α : ι → Dual K t}
  {E : ι → Submodule K L} {J : ∀ i, Module.End K (E i)} [Finite ι]

/-- **Distinct root planes have distinct roots up to sign.** For a positive definite invariant form
and a root-plane decomposition `L = t + E₁ + ⋯ + E_r` with nonzero planes and nonzero roots, if
`α_i = α_j` or `α_i = -α_j` then `i = j`. -/
theorem eq_of_eq_or_eq_neg (hD : IsRootPlaneDecomposition B t α E J)
    (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) (hE : ∀ i, E i ≠ ⊥)
    (hα : ∀ i, α i ≠ 0) {i j : ι} (h : α i = α j ∨ α i = -α j) : i = j := by
  by_contra hij
  have ht : ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t :=
    fun _ hz ↦ hD.mem_of_forall_lie_eq_zero hα hz
  rcases h with h | h
  · exact hE j ((hD.isRootPlane i).eq_bot_of_le_orthogonal (h ▸ hD.isRootPlane j) hBp hB ht
      (hα i) (hE i) (hD.le_orthogonal hij))
  · exact hE j ((hD.isRootPlane i).eq_bot_of_le_orthogonal (h ▸ (hD.isRootPlane j).neg) hBp hB ht
      (hα i) (hE i) (hD.le_orthogonal hij))

end Field

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  {B : LinearMap.BilinForm ℝ L} {t : Submodule ℝ L} {α : ι → Dual ℝ t} {E : ι → Submodule ℝ L}
  {J : ∀ i, Module.End ℝ (E i)} [Finite ι] (hD : IsRootPlaneDecomposition B t α E J)
  (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) (hE : ∀ i, E i ≠ ⊥)
  (hα : ∀ i, α i ≠ 0)

/-- **Counting positive roots is counting root planes.** For a base of the root pairing of the real
roots `±α_i` and a condition `p` on forms on `t` invariant under negation, the number of positive
roots satisfying `p` is the number of planes `E_i` whose root satisfies `p`. -/
theorem ncard_setOf_isPos_and (b : (hD.rootPairing hBs hBp hB hE hα).Base)
    (p : Dual ℝ t → Prop) (hp : ∀ f, p (-f) ↔ p f) :
    {γ | b.IsPos γ ∧ p γ}.ncard = {i | p (α i)}.ncard := by
  classical
  let := (hD.rootPairing hBs hBp hB hE hα).indexNeg
  have hmem (i : ι) : α i ∈ range α ∪ -range α := Or.inl (mem_range_self i)
  have hmem' (i : ι) : -α i ∈ range α ∪ -range α := Or.inr (by simp)
  -- The positive one of the two real roots `±α_i`.
  let pos (i : ι) : ↥(range α ∪ -range α) :=
    if b.IsPos ⟨α i, hmem i⟩ then ⟨α i, hmem i⟩ else ⟨-α i, hmem' i⟩
  have hneg (i : ι) : (-⟨α i, hmem i⟩ : ↥(range α ∪ -range α)) = ⟨-α i, hmem' i⟩ :=
    Subtype.ext (by
      simpa only [rootPairing_root] using
        (hD.rootPairing hBs hBp hB hE hα).root_neg_index ⟨α i, hmem i⟩)
  have hpos (i : ι) : b.IsPos (pos i) := by
    by_cases h : b.IsPos ⟨α i, hmem i⟩
    · simp [pos, h]
    · have h' := (RootPairing.Base.IsPos.or_neg b _).resolve_left h
      rw [hneg] at h'
      simpa [pos, h] using h'
  have hcoe (i : ι) : (pos i : Dual ℝ t) = α i ∨ (pos i : Dual ℝ t) = -α i := by
    by_cases h : b.IsPos ⟨α i, hmem i⟩ <;> simp [pos, h]
  symm
  refine ncard_congr (fun i _ ↦ pos i) (fun i hi ↦ ⟨hpos i, ?_⟩) (fun i j _ _ hij ↦ ?_) ?_
  · rcases hcoe i with h | h <;> simpa [h, hp] using hi
  · refine hD.eq_of_eq_or_eq_neg hBp hB hE hα ?_
    rcases hcoe i with hi | hi <;> rcases hcoe j with hj | hj
    · exact Or.inl (hi.symm.trans (congrArg Subtype.val hij ▸ hj))
    · exact Or.inr (hi.symm.trans (congrArg Subtype.val hij ▸ hj))
    · exact Or.inr (by rw [← neg_neg (α i), ← hi, congrArg Subtype.val hij, hj])
    · exact Or.inl (neg_injective (hi.symm.trans (congrArg Subtype.val hij ▸ hj)))
  · rintro γ ⟨hγpos, hγp⟩
    rcases γ.property with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨i, by simpa [hi] using hγp, ?_⟩
      have hγ : (⟨α i, hmem i⟩ : ↥(range α ∪ -range α)) = γ := Subtype.ext hi
      simp [pos, hγ, hγpos]
    · have hi' : -α i = γ := by simpa using congrArg Neg.neg hi
      refine ⟨i, by simpa [← hi', hp] using hγp, ?_⟩
      have hγ : (⟨-α i, hmem' i⟩ : ↥(range α ∪ -range α)) = γ := Subtype.ext hi'
      have hnpos : ¬ b.IsPos ⟨α i, hmem i⟩ := by
        rw [← RootPairing.Base.IsPos.neg_iff_not, hneg, hγ]
        exact hγpos
      simp [pos, hnpos, hγ]

end TauCeti.IsRootPlaneDecomposition

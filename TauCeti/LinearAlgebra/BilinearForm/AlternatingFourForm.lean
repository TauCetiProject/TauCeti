/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Pairings of products through an alternating four-form

Let `B` be a bilinear form on a finite-dimensional space `N` over an ordered field, and let
`m : V → V → N` be a product whose pairings are an alternating four-form `F` on `V`:
`B (m a b) (m c d) = F ![a, b, c, d]`. The model is the cohomology of a closed oriented
four-manifold `X`: `V = H¹(X; ℝ)`, `N = H²(X; ℝ)`, `m` is the cup product, `B` is the intersection
pairing and `F a b c d = ⟨a ∪ b ∪ c ∪ d, [X]⟩`.

If `F` is nonzero, say `t = F ![a, b, c, d] ≠ 0`, then the six products of `a, b, c, d` span a
subspace of `N` on which the intersection form has both indices of inertia at least three. Indeed
the three vectors `m a b + t • m c d`, `m a d + t • m b c`, `m a c - t • m b d` are pairwise
orthogonal for `B`, and `B` takes the value `2 t²` on each of them; the negative index follows by
applying this to `-B`.

Consequently, if the positive (or negative) index of inertia of `B` is at most two, every
fourfold pairing `B (m a b) (m c d)` vanishes. For a closed oriented four-manifold with `b₂⁺ ≤ 2`,
in particular `b₂⁺ = 1`, the fourfold cup products of degree-one classes therefore pair to zero
with the fundamental class.

The orthogonality computation only uses that `B` is bilinear and `F` alternating over a
commutative ring `R`. So the same conclusions hold for the extension of scalars `B_K` of `B` to an
ordered field `K` containing `R`, when the pairings of `m` over `R` are an alternating four-form
over `R`: the three vectors above, read in `K ⊗[R] N`, are orthogonal for `B_K` with squares
`2 t²`, which are positive since `R → K` is injective. This is the form in which the vanishing
applies to integral cohomology, with `R = ℤ` and `K = ℝ`, in
`TauCeti.AlgebraicTopology.Cohomology.InsertionForm`.

## Main results

* `LinearMap.BilinForm.three_le_sigPos_toQuadraticMap_of_alternatingMap`,
  `LinearMap.BilinForm.three_le_sigNeg_toQuadraticMap_of_alternatingMap`: a nonzero alternating
  four-form of pairings forces both indices of inertia of `B` to be at least three.
* `LinearMap.BilinForm.apply_eq_zero_of_alternatingMap_of_sigPos_lt_three`,
  `LinearMap.BilinForm.apply_eq_zero_of_alternatingMap_of_sigNeg_lt_three`: if either index of
  inertia of `B` is at most two, all such pairings vanish.
* `LinearMap.BilinForm.three_le_sigPos_toQuadraticMap_baseChange_of_alternatingMap`,
  `LinearMap.BilinForm.three_le_sigNeg_toQuadraticMap_baseChange_of_alternatingMap`,
  `LinearMap.BilinForm.apply_eq_zero_of_alternatingMap_of_sigPos_baseChange_lt_three`,
  `LinearMap.BilinForm.apply_eq_zero_of_alternatingMap_of_sigNeg_baseChange_lt_three`: the same
  statements for a form over a commutative ring and its extension of scalars to an ordered field.

## References

This vanishing enters the wall-crossing formula for Seiberg–Witten invariants of four-manifolds
with `b₂⁺ = 1`, see

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with `b₊ = 1` and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832.
-/

public section

open QuadraticMap

open scoped TensorProduct

namespace LinearMap.BilinForm

variable {R K V N : Type*} [AddCommGroup V] [AddCommGroup N]

section CommRing

variable [CommRing R] [Module R V] [Module R N]

section FourForm

variable (F : V [⋀^Fin 4]→ₗ[R] R)

/-- An alternating four-form changes sign when two of its arguments are exchanged. -/
private theorem apply_eq_neg_of_comp_swap {v w : Fin 4 → V} {i j : Fin 4} (hij : i ≠ j)
    (hw : v ∘ Equiv.swap i j = w) : F v = -F w := by
  rw [← hw, F.map_swap v hij, neg_neg]

/-- An alternating four-form changes sign when its first two arguments are exchanged. -/
private theorem apply_swap_zero_one (x y z w : V) : F ![x, y, z, w] = -F ![y, x, z, w] :=
  apply_eq_neg_of_comp_swap F (i := 0) (j := 1) (by decide) (by
    ext k; fin_cases k <;> simp [Equiv.swap_apply_of_ne_of_ne])

/-- An alternating four-form changes sign when its middle two arguments are exchanged. -/
private theorem apply_swap_one_two (x y z w : V) : F ![x, y, z, w] = -F ![x, z, y, w] :=
  apply_eq_neg_of_comp_swap F (i := 1) (j := 2) (by decide) (by
    ext k; fin_cases k <;> simp [Equiv.swap_apply_of_ne_of_ne])

/-- An alternating four-form changes sign when its last two arguments are exchanged. -/
private theorem apply_swap_two_three (x y z w : V) : F ![x, y, z, w] = -F ![x, y, w, z] :=
  apply_eq_neg_of_comp_swap F (i := 2) (j := 3) (by decide) (by
    ext k; fin_cases k <;> simp [Equiv.swap_apply_of_ne_of_ne])

/-- An alternating four-form is unchanged when its two pairs of arguments are exchanged. -/
private theorem apply_swap_pairs (x y z w : V) : F ![x, y, z, w] = F ![z, w, x, y] := by
  rw [apply_swap_one_two, apply_swap_zero_one, apply_swap_two_three, apply_swap_one_two]
  ring

/-- A nonzero alternating four-form takes a nonzero value at some `![a, b, c, d]`. -/
private theorem exists_apply_ne_zero (hF₀ : F ≠ 0) : ∃ a b c d : V, F ![a, b, c, d] ≠ 0 := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hF₀
  refine ⟨v 0, v 1, v 2, v 3, ?_⟩
  have hv' : ![v 0, v 1, v 2, v 3] = v := by
    ext i
    fin_cases i <;> rfl
  simpa [hv'] using hv

end FourForm

variable {B : LinearMap.BilinForm R N} {m : V → V → N} {F : V [⋀^Fin 4]→ₗ[R] R}

/-- If the pairings `B (m a b) (m c d)` form an alternating four-form `F` and
`t = F ![a, b, c, d]`, then the vectors `m a b + t • m c d`, `m a d + t • m b c` and
`m a c - t • m b d` are pairwise orthogonal for `B`, and the quadratic form of `B` takes the value
`2 t²` on each of them. -/
private theorem isOrthoᵢ_and_toQuadraticMap_apply
    (hF : ∀ a b c d, B (m a b) (m c d) = F ![a, b, c, d]) (a b c d : V) :
    letI t := F ![a, b, c, d]
    (polarBilin B.toQuadraticMap).IsOrthoᵢ
        ![m a b + t • m c d, m a d + t • m b c, m a c - t • m b d] ∧
      ∀ i, B.toQuadraticMap (![m a b + t • m c d, m a d + t • m b c, m a c - t • m b d] i) =
        2 * (t * t) := by
  -- A pairing in which a vector occurs in both factors vanishes.
  have h₀₂ (x y z : V) : B (m x y) (m x z) = 0 := by
    rw [hF]; exact F.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have h₀₃ (x y z : V) : B (m x y) (m z x) = 0 := by
    rw [hF]; exact F.map_eq_zero_of_eq _ (i := 0) (j := 3) rfl (by decide)
  have h₁₂ (x y z : V) : B (m y x) (m x z) = 0 := by
    rw [hF]; exact F.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  have h₁₃ (x y z : V) : B (m y x) (m z x) = 0 := by
    rw [hF]; exact F.map_eq_zero_of_eq _ (i := 1) (j := 3) rfl (by decide)
  -- The pairings of complementary products, in terms of `t = F ![a, b, c, d]`.
  have hcdab : B (m c d) (m a b) = F ![a, b, c, d] := by rw [hF, apply_swap_pairs]
  have hadbc : B (m a d) (m b c) = F ![a, b, c, d] := by
    rw [hF, apply_swap_one_two, apply_swap_two_three, neg_neg]
  have hbcad : B (m b c) (m a d) = F ![a, b, c, d] := by
    rw [hF, apply_swap_pairs, ← hF, hadbc]
  have hacbd : B (m a c) (m b d) = -F ![a, b, c, d] := by rw [hF, apply_swap_one_two]
  have hbdac : B (m b d) (m a c) = -F ![a, b, c, d] := by
    rw [hF, apply_swap_pairs, ← hF, hacbd]
  refine ⟨LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [polarBilin_apply_apply, BilinMap.polar_toQuadraticMap]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp [h₀₂, h₀₃, h₁₂, h₁₃]
  · fin_cases i <;>
      simp [BilinMap.toQuadraticMap_apply, h₀₂, hF a b c d, hcdab, hadbc, hbcad, hacbd, hbdac] <;>
      ring

/-- The pairings of `-B` are the alternating four-form `-F`. -/
private theorem neg_apply_apply_eq (hF : ∀ a b c d, B (m a b) (m c d) = F ![a, b, c, d])
    (a b c d : V) : (-B) (m a b) (m c d) = (-F) ![a, b, c, d] := by
  simp [hF]

end CommRing

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Module K V] [Module K N]
  [FiniteDimensional K N] (B : LinearMap.BilinForm K N) {m : V → V → N} {F : V [⋀^Fin 4]→ₗ[K] K}

/-- **A nonzero alternating four-form of pairings forces a positive index of inertia of at least
three.** If the pairings `B (m a b) (m c d)` of a product `m : V → V → N` form a nonzero alternating
four-form on `V`, then the quadratic form of `B` is positive definite on a three-dimensional
subspace of `N`. -/
theorem three_le_sigPos_toQuadraticMap_of_alternatingMap
    (hF : ∀ a b c d, B (m a b) (m c d) = F ![a, b, c, d])
    (hF₀ : F ≠ 0) : 3 ≤ sigPos B.toQuadraticMap := by
  obtain ⟨a, b, c, d, ht₀⟩ := exists_apply_ne_zero F hF₀
  obtain ⟨horth, hval⟩ := isOrthoᵢ_and_toQuadraticMap_apply hF a b c d
  simpa using QuadraticForm.card_le_sigPos_of_isOrthoᵢ horth fun i ↦ by
    rw [hval]
    exact mul_pos two_pos (mul_self_pos.2 ht₀)

/-- **A nonzero alternating four-form of pairings forces a negative index of inertia of at least
three.** If the pairings `B (m a b) (m c d)` of a product `m : V → V → N` form a nonzero alternating
four-form on `V`, then the quadratic form of `B` is negative definite on a three-dimensional
subspace of `N`. -/
theorem three_le_sigNeg_toQuadraticMap_of_alternatingMap
    (hF : ∀ a b c d, B (m a b) (m c d) = F ![a, b, c, d])
    (hF₀ : F ≠ 0) : 3 ≤ sigNeg B.toQuadraticMap := by
  simpa [BilinMap.toQuadraticMap_neg] using
    three_le_sigPos_toQuadraticMap_of_alternatingMap (-B) (neg_apply_apply_eq hF)
      (neg_ne_zero.2 hF₀)

/-- **Vanishing of fourfold pairings when the positive index of inertia is small.** If the
pairings `B (m a b) (m c d)` of a product `m : V → V → N` form an alternating four-form and the
positive index of inertia of `B` is at most two, then all of these pairings vanish. -/
theorem apply_eq_zero_of_alternatingMap_of_sigPos_lt_three
    (hF : ∀ a b c d, B (m a b) (m c d) = F ![a, b, c, d])
    (hsig : sigPos B.toQuadraticMap < 3) (a b c d : V) : B (m a b) (m c d) = 0 := by
  have hF₀ : F = 0 := by
    by_contra hF₀
    exact (B.three_le_sigPos_toQuadraticMap_of_alternatingMap hF hF₀).not_gt hsig
  rw [hF, hF₀, _root_.zero_apply]

/-- **Vanishing of fourfold pairings when the negative index of inertia is small.** If the
pairings `B (m a b) (m c d)` of a product `m : V → V → N` form an alternating four-form and the
negative index of inertia of `B` is at most two, then all of these pairings vanish. -/
theorem apply_eq_zero_of_alternatingMap_of_sigNeg_lt_three
    (hF : ∀ a b c d, B (m a b) (m c d) = F ![a, b, c, d])
    (hsig : sigNeg B.toQuadraticMap < 3) (a b c d : V) : B (m a b) (m c d) = 0 := by
  simpa using apply_eq_zero_of_alternatingMap_of_sigPos_lt_three (-B) (neg_apply_apply_eq hF)
    (by simpa [BilinMap.toQuadraticMap_neg] using hsig) a b c d

end Field

section BaseChange

variable [CommRing R] [Module R V] [Module R N] {B : LinearMap.BilinForm R N} {m : V → V → N}
  {F : V [⋀^Fin 4]→ₗ[R] R} (K) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra R K]
  [FaithfulSMul R K] [FiniteDimensional K (K ⊗[R] N)]

/-- **A nonzero alternating four-form of pairings forces a positive index of inertia of at least
three, after extension of scalars.** If the pairings `B (m a b) (m c d)` of a product
`m : V → V → N` over a commutative ring `R` form a nonzero alternating four-form on `V`, then the
quadratic form of the extension of scalars `B_K` of `B` to an ordered field `K` containing `R` is
positive definite on a three-dimensional subspace of `K ⊗[R] N`. The model is `R = ℤ`, `K = ℝ` and
the integral cohomology of a closed oriented four-manifold. -/
theorem three_le_sigPos_toQuadraticMap_baseChange_of_alternatingMap
    (hF : ∀ a b c d, B (m a b) (m c d) = F ![a, b, c, d]) (hF₀ : F ≠ 0) :
    3 ≤ sigPos (B.baseChange K).toQuadraticMap := by
  obtain ⟨a, b, c, d, ht₀⟩ := exists_apply_ne_zero F hF₀
  obtain ⟨horth, hval⟩ := isOrthoᵢ_and_toQuadraticMap_apply hF a b c d
  have hB (x y : N) : B.baseChange K ((1 : K) ⊗ₜ x) ((1 : K) ⊗ₜ y) = algebraMap R K (B x y) := by
    rw [baseChange_tmul, mul_one, Algebra.algebraMap_eq_smul_one]
  -- The orthogonal family of `N` read in `K ⊗[R] N` stays orthogonal, with squares `2 t²`.
  have h := QuadraticForm.card_le_sigPos_of_isOrthoᵢ (Q := (B.baseChange K).toQuadraticMap)
    (v := fun i ↦ (1 : K) ⊗ₜ[R] ![m a b + F ![a, b, c, d] • m c d,
      m a d + F ![a, b, c, d] • m b c, m a c - F ![a, b, c, d] • m b d] i)
    (fun i j hij ↦ by
      have h := horth hij
      simp only [Function.onFun, polarBilin_apply_apply, BilinMap.polar_toQuadraticMap] at h ⊢
      rw [hB, hB, ← map_add, h, map_zero])
    fun i ↦ by
      rw [BilinMap.toQuadraticMap_apply, hB, ← BilinMap.toQuadraticMap_apply, hval, map_mul,
        map_mul, map_ofNat]
      exact mul_pos two_pos (mul_self_pos.2 ((FaithfulSMul.algebraMap_eq_zero_iff R K).not.2 ht₀))
  simpa using h

/-- **A nonzero alternating four-form of pairings forces a negative index of inertia of at least
three, after extension of scalars.** If the pairings `B (m a b) (m c d)` of a product
`m : V → V → N` over a commutative ring `R` form a nonzero alternating four-form on `V`, then the
quadratic form of the extension of scalars `B_K` of `B` to an ordered field `K` containing `R` is
negative definite on a three-dimensional subspace of `K ⊗[R] N`. -/
theorem three_le_sigNeg_toQuadraticMap_baseChange_of_alternatingMap
    (hF : ∀ a b c d, B (m a b) (m c d) = F ![a, b, c, d]) (hF₀ : F ≠ 0) :
    3 ≤ sigNeg (B.baseChange K).toQuadraticMap := by
  have h := three_le_sigPos_toQuadraticMap_baseChange_of_alternatingMap K
    (neg_apply_apply_eq hF) (neg_ne_zero.2 hF₀)
  rwa [baseChange_neg, BilinMap.toQuadraticMap_neg, sigPos_neg] at h

/-- **Vanishing of fourfold pairings when the positive index of inertia of the extension of scalars
is small.** If the pairings `B (m a b) (m c d)` of a product `m : V → V → N` over a commutative ring
`R` form an alternating four-form and the extension of scalars of `B` to an ordered field `K`
containing `R` has positive index of inertia at most two, then all of these pairings vanish. For
the integral cohomology of a closed oriented four-manifold with `b₂⁺ ≤ 2`, this is the vanishing of
the fourfold cup products of degree-one classes against the fundamental class. -/
theorem apply_eq_zero_of_alternatingMap_of_sigPos_baseChange_lt_three
    (hF : ∀ a b c d, B (m a b) (m c d) = F ![a, b, c, d])
    (hsig : sigPos (B.baseChange K).toQuadraticMap < 3) (a b c d : V) : B (m a b) (m c d) = 0 := by
  have hF₀ : F = 0 := by
    by_contra hF₀
    exact (three_le_sigPos_toQuadraticMap_baseChange_of_alternatingMap K hF hF₀).not_gt hsig
  rw [hF, hF₀, _root_.zero_apply]

/-- **Vanishing of fourfold pairings when the negative index of inertia of the extension of scalars
is small.** If the pairings `B (m a b) (m c d)` of a product `m : V → V → N` over a commutative ring
`R` form an alternating four-form and the extension of scalars of `B` to an ordered field `K`
containing `R` has negative index of inertia at most two, then all of these pairings vanish. -/
theorem apply_eq_zero_of_alternatingMap_of_sigNeg_baseChange_lt_three
    (hF : ∀ a b c d, B (m a b) (m c d) = F ![a, b, c, d])
    (hsig : sigNeg (B.baseChange K).toQuadraticMap < 3) (a b c d : V) : B (m a b) (m c d) = 0 := by
  have hF₀ : F = 0 := by
    by_contra hF₀
    exact (three_le_sigNeg_toQuadraticMap_baseChange_of_alternatingMap K hF hF₀).not_gt hsig
  rw [hF, hF₀, _root_.zero_apply]

end BaseChange

end LinearMap.BilinForm

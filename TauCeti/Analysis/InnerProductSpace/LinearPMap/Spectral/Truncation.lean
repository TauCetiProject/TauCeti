/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power

/-!
# Spectral truncation in the domains of the powers of a positive operator

Let `A` be a self-adjoint partial linear map with compact resolvent on a complex Hilbert space
`H`, and let `b` be a Hilbert basis of eigenvectors of `A`, with `A (b k) = λ k • b k`. For a
threshold `Λ`, the spectral truncation `Π_Λ = b.projection {k | λ k ≤ Λ}` keeps the coordinates
along the eigenvectors with eigenvalues at most `Λ`. This file bounds the remainder `u - Π_Λ u`
by the spectral powers `A^s` (`LinearPMap.posPow`) for every real `s ≥ 0`: if `ker A = 0`, then
for `Λ > 0` and `u` in the domain of `A^s`,

`‖u - Π_Λ u‖ ≤ Λ^{-s} ‖A^s u‖`

(`LinearPMap.norm_sub_projection_apply_le`). Equivalently, the high-mode part of the negative
power `A^{-s}` has norm at most `Λ^{-s}`
(`LinearPMap.norm_negPow_sub_projection_mul_negPow_le`). When the quadratic form of `A` is
nonnegative, the operator `A^{-s} - Π_Λ A^{-s}` is diagonal in the basis `b`, with entries
`λ k ^ (-s)` for `λ k > Λ` and `0` otherwise; when it is not, `A^{-s} = 0` by convention.

For strictly positive `A` and `s = 1/2` the norm `‖A^{1/2} u‖` is the form norm
`(re ⟪A u, u⟫)^{1/2}` on the domain of `A`, so the estimate extends
`LinearPMap.IsFormalAdjoint.mul_norm_apply_sub_apply_projection_sq_le_re_inner` from the domain of
`A` to the whole form domain, the domain of `A^{1/2}`. When `A` is the realization of a strictly
positive elliptic operator of order `m` on a compact manifold, the domain of `A^s` is the Sobolev
space `H^{s m}`, so `Π_Λ` approximates the identity from `H^{s m}` to `L²` at the rate `Λ^{-s}`.

## Main results

* `LinearPMap.norm_negPow_sub_projection_mul_negPow_le`: `‖A^{-s} - Π_Λ A^{-s}‖ ≤ Λ^{-s}`.
* `LinearPMap.norm_sub_projection_apply_le`: `‖u - Π_Λ u‖ ≤ Λ^{-s} ‖A^s u‖` on the domain of
  `A^s`, when `ker A = 0`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §8 (the eigenfunction expansion of an elliptic operator) and §10 (its powers).
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal lp

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {h : A.HasCompactResolvent}
  (hker : A.ker = ⊥)
  {κ : Type*} (b : HilbertBasis κ ℂ H) {lam : κ → ℝ}
  (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k)
include hker hb

omit hker in
/-- **The spectral truncation estimate for the negative powers.** Let `A` be self-adjoint with
compact resolvent, with a Hilbert basis `b` of eigenvectors,
`A (b k) = λ k • b k`. For `Λ > 0` and real `s ≥ 0`, the part of `A^{-s}` along the eigenvectors
with eigenvalues greater than `Λ` has norm at most `Λ^{-s}`:
`‖A^{-s} - Π_Λ A^{-s}‖ ≤ Λ^{-s}` for `Π_Λ = b.projection {k | λ k ≤ Λ}`. No positivity is assumed:
when the Green operator is not nonnegative, `A^{-s} = 0` by convention. -/
theorem norm_negPow_sub_projection_mul_negPow_le {Λ : ℝ} (hΛ : 0 < Λ) (s : ℝ≥0) :
    ‖A.negPow hA h s - b.projection {k | lam k ≤ Λ} * A.negPow hA h s‖ ≤ Λ ^ (-(s : ℝ)) := by
  classical
  by_cases hG : 0 ≤ A.greenOperator hA h
  swap
  · simpa [negPow_eq_zero_of_not_nonneg hG] using Real.rpow_nonneg hΛ.le _
  have hpos := (greenOperator_nonneg_iff hA h).mp hG
  -- In the basis `b` the operator is diagonal, with entries `λ^{-s}` above `Λ` and `0` below.
  set c : κ → ℂ := fun k ↦ if lam k ≤ Λ then 0 else ((lam k ^ (-(s : ℝ)) : ℝ) : ℂ)
  have hc (k : κ) : ‖c k‖ ≤ Λ ^ (-(s : ℝ)) := by
    by_cases hk : lam k ≤ Λ
    · simp only [c, hk, ↓reduceIte, norm_zero]
      exact (Real.rpow_pos_of_pos hΛ _).le
    · have hlt := not_le.1 hk
      simp only [c, hk, ↓reduceIte, Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (hΛ.trans hlt) _).le]
      exact Real.rpow_le_rpow_of_nonpos hΛ hlt.le (neg_nonpos.2 s.coe_nonneg)
  set d : ℓ^∞(κ, ℂ) := ⟨c, memℓp_infty_iff.2 ⟨_, Set.forall_mem_range.2 hc⟩⟩
  have hdiag : A.negPow hA h s - b.projection {k | lam k ≤ Λ} * A.negPow hA h s = b.diagonal d := by
    refine b.ext_continuousLinearMap fun k ↦ ?_
    obtain ⟨hk, hAk⟩ := hb k
    have hneg : A.negPow hA h s (b k) = ((lam k ^ (-(s : ℝ)) : ℝ) : ℂ) • b k :=
      negPow_apply_of_apply_eq_smul hpos s ⟨b k, hk⟩ hAk
    have hd : d k = c k := rfl
    by_cases hle : lam k ≤ Λ <;>
      simp [mul_apply_eq_comp, b.diagonal_apply_self, b.projection_apply_self, hneg, hd, c, hle]
  rw [hdiag, b.norm_diagonal]
  exact lp.norm_le_of_forall_le (Real.rpow_pos_of_pos hΛ _).le hc

/-- **The spectral truncation estimate in the domain of `A^s`.** Let `A` be self-adjoint with
compact resolvent and `ker A = 0`, with a Hilbert basis `b` of eigenvectors,
`A (b k) = λ k • b k`. For `Λ > 0` and real `s ≥ 0`, every `u` in the domain of `A^s` differs from
its truncation `Π_Λ u = b.projection {k | λ k ≤ Λ} u` by at most `Λ^{-s} ‖A^s u‖`. No positivity
is assumed: when the Green operator is not nonnegative, the domain of `A^s` is zero. -/
theorem norm_sub_projection_apply_le {Λ : ℝ} (hΛ : 0 < Λ) (s : ℝ≥0)
    (u : (A.posPow hA h s).domain) :
    ‖(u : H) - b.projection {k | lam k ≤ Λ} u‖ ≤ Λ ^ (-(s : ℝ)) * ‖A.posPow hA h s u‖ := by
  by_cases hG : 0 ≤ A.greenOperator hA h
  swap
  · have hu : (u : H) = 0 := by
      have hmem := (posPow_domain (h := h) s).le u.property
      simpa [negPow_eq_zero_of_not_nonneg hG, eq_comm] using hmem
    simpa [hu] using mul_nonneg (Real.rpow_nonneg hΛ.le (-(s : ℝ))) (norm_nonneg _)
  have hu := negPow_posPow ((greenOperator_nonneg_iff hA h).mp hG) hker s u
  calc ‖(u : H) - b.projection {k | lam k ≤ Λ} u‖
      = ‖(A.negPow hA h s - b.projection {k | lam k ≤ Λ} * A.negPow hA h s)
          (A.posPow hA h s u)‖ := by
        rw [_root_.sub_apply, mul_apply_eq_comp, hu]
    _ ≤ Λ ^ (-(s : ℝ)) * ‖A.posPow hA h s u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
          (norm_negPow_sub_projection_mul_negPow_le b hb hΛ s) (norm_nonneg _)

end LinearPMap

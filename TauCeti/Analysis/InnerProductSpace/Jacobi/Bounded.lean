/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Jacobi.Operator
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Shift

/-!
# Jacobi operators with bounded coefficients

For real sequences `a b : ℕ → ℝ` with `|aₙ| ≤ α` and `|bₙ| ≤ β` for all `n`, the Jacobi
expression `(τ u)ₙ = aₙ₋₁ uₙ₋₁ + bₙ uₙ + aₙ uₙ₊₁` (with `a₋₁ u₋₁ = 0`) maps `ℓ²(ℕ, ℂ)` into
itself with `‖τ u‖ ≤ (β + 2α) ‖u‖`: it is `A L + B + R A` with `L` and `R` the left and right
shifts and `A`, `B` the diagonal operators of `a` and `b`. Hence the maximal Jacobi operator is
everywhere defined and bounded. Boundedness of `a` alone already makes the maximal operator
symmetric, since the Wronskian `W(ū, v)ₙ` of two square-summable sequences then tends to `0`;
being the adjoint of the minimal operator, the maximal operator is then self-adjoint, whatever
`b` is. Conversely, a bound `‖T_min u‖ ≤ c ‖u‖` on the minimal domain bounds the coefficients by
`c`, since the coordinates `n` and `n + 1` of `T_min eₙ` are `bₙ` and `aₙ`.

No positivity of `a` is assumed anywhere.

## Main statements

* `TauCeti.JacobiMatrix.memℓp_jacobiExpr`, `TauCeti.JacobiMatrix.jacobiMaxDomain_eq_top`: with
  bounded coefficients the Jacobi expression maps `ℓ²` into `ℓ²`, so the maximal domain is
  everything.
* `TauCeti.JacobiMatrix.norm_jacobiMax_apply_le`: `‖T_max u‖ ≤ (β + 2α) ‖u‖`.
* `TauCeti.JacobiMatrix.tendsto_wronskian_nhds_zero`: for bounded `a`, the Wronskian of a sequence
  tending to `0` and a bounded sequence tends to `0`.
* `TauCeti.JacobiMatrix.jacobiMax_isFormalAdjoint`, `TauCeti.JacobiMatrix.isSelfAdjoint_jacobiMax`:
  for bounded `a` and arbitrary `b`, the maximal operator is symmetric and self-adjoint.
* `TauCeti.JacobiMatrix.jacobiMax_bounded`: the three conclusions together.
* `TauCeti.JacobiMatrix.abs_le_of_norm_jacobiMin_le`: a bounded minimal operator has bounded
  coefficients, `|bₙ| ≤ c` and `|aₙ| ≤ c`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  Proposition 6.21, p. 133 (with the bound `3 max(α, β)` in place of `β + 2α`).
-/

public section

noncomputable section

open Filter Topology
open scoped lp ENNReal ComplexConjugate InnerProductSpace

namespace TauCeti.JacobiMatrix

variable {a b : ℕ → ℝ} {α β : ℝ}

/-! ### Bounded coefficients give a bounded Jacobi expression -/

-- The Jacobi expression of `u ∈ ℓ²` is `A (L u) + B u + R (A u)`, with `L` and `R` the left and
-- right shifts and `A` and `B` the diagonal operators of `a` and `b`.
private theorem exists_coe_eq_jacobiExpr (hα : ∀ n, |a n| ≤ α) (hβ : ∀ n, |b n| ≤ β)
    (u : ℓ²(ℕ, ℂ)) :
    ∃ v : ℓ²(ℕ, ℂ), ⇑v = jacobiExpr a b ⇑u ∧ ‖v‖ ≤ (β + 2 * α) * ‖u‖ := by
  let A : ℓ^∞(ℕ, ℂ) := ⟨fun n ↦ (a n : ℂ),
    memℓp_infty_iff.2 ⟨α, Set.forall_mem_range.2 fun n ↦ by simpa using hα n⟩⟩
  let B : ℓ^∞(ℕ, ℂ) := ⟨fun n ↦ (b n : ℂ),
    memℓp_infty_iff.2 ⟨β, Set.forall_mem_range.2 fun n ↦ by simpa using hβ n⟩⟩
  have hα₀ : 0 ≤ α := (abs_nonneg _).trans (hα 0)
  have hA : ‖A‖ ≤ α := lp.norm_le_of_forall_le hα₀ fun n ↦ by simpa [A] using hα n
  have hB : ‖B‖ ≤ β :=
    lp.norm_le_of_forall_le ((abs_nonneg _).trans (hβ 0)) fun n ↦ by simpa [B] using hβ n
  have hD (d : ℓ^∞(ℕ, ℂ)) (x : ℓ²(ℕ, ℂ)) : ‖lp.diagonalCLM d x‖ ≤ ‖d‖ * ‖x‖ :=
    (lp.diagonalCLM d).le_of_opNorm_le (lp.norm_diagonalCLM d).le x
  refine ⟨lp.diagonalCLM A (lp.leftShift ℂ ℂ 2 u) + lp.diagonalCLM B u +
    lp.rightShift ℂ ℂ 2 (lp.diagonalCLM A u), funext fun n ↦ ?_, ?_⟩
  · rcases n with _ | n <;> simp [A, B, jacobiExpr_apply]
  · calc _ ≤ ‖lp.diagonalCLM A (lp.leftShift ℂ ℂ 2 u)‖ + ‖lp.diagonalCLM B u‖ +
          ‖lp.rightShift ℂ ℂ 2 (lp.diagonalCLM A u)‖ := norm_add₃_le
      _ ≤ α * ‖u‖ + β * ‖u‖ + α * ‖u‖ := by
        rw [lp.norm_rightShift_apply]
        gcongr
        · exact (hD A _).trans (mul_le_mul hA (lp.norm_leftShift_apply_le ℂ ℂ 2 u)
            (norm_nonneg _) hα₀)
        · exact (hD B u).trans (by gcongr)
        · exact (hD A u).trans (by gcongr)
      _ = (β + 2 * α) * ‖u‖ := by ring

/-- With bounded coefficients, `|aₙ| ≤ α` and `|bₙ| ≤ β`, the Jacobi expression maps `ℓ²` into
`ℓ²`. -/
theorem memℓp_jacobiExpr (hα : ∀ n, |a n| ≤ α) (hβ : ∀ n, |b n| ≤ β) (u : ℓ²(ℕ, ℂ)) :
    Memℓp (jacobiExpr a b ⇑u) 2 := by
  obtain ⟨v, hv, -⟩ := exists_coe_eq_jacobiExpr hα hβ u
  exact hv ▸ lp.memℓp v

/-- With bounded coefficients the maximal domain is all of `ℓ²`. -/
theorem jacobiMaxDomain_eq_top (hα : ∀ n, |a n| ≤ α) (hβ : ∀ n, |b n| ≤ β) :
    jacobiMaxDomain a b = ⊤ :=
  eq_top_iff.2 fun u _ ↦ (mem_jacobiMaxDomain a b).2 (memℓp_jacobiExpr hα hβ u)

/-- With bounded coefficients, `|aₙ| ≤ α` and `|bₙ| ≤ β`, the maximal operator is bounded:
`‖T_max u‖ ≤ (β + 2α) ‖u‖`. -/
theorem norm_jacobiMax_apply_le (hα : ∀ n, |a n| ≤ α) (hβ : ∀ n, |b n| ≤ β)
    (u : (jacobiMax a b).domain) :
    ‖jacobiMax a b u‖ ≤ (β + 2 * α) * ‖(u : ℓ²(ℕ, ℂ))‖ := by
  obtain ⟨v, hv, hle⟩ := exists_coe_eq_jacobiExpr hα hβ u
  have h : jacobiMax a b u = v := lp.ext (by rw [coe_jacobiMax_apply, hv])
  rwa [h]

/-! ### Symmetry and self-adjointness -/

/-- For a bounded sequence `a`, `|aₙ| ≤ α`, the Wronskian `W(γ, δ)ₙ` tends to `0` when `γ` tends
to `0` and `δ` is bounded. -/
theorem tendsto_wronskian_nhds_zero (hα : ∀ n, |a n| ≤ α) {γ δ : ℕ → ℂ}
    (hγ : Tendsto γ atTop (𝓝 0)) {C : ℝ} (hδ : ∀ n, ‖δ n‖ ≤ C) :
    Tendsto (wronskian a γ δ) atTop (𝓝 0) := by
  have hδ₀ : IsBoundedUnder (· ≤ ·) atTop ((‖·‖) ∘ δ) := isBoundedUnder_of ⟨C, hδ⟩
  have hδ₁ : IsBoundedUnder (· ≤ ·) atTop ((‖·‖) ∘ fun n ↦ δ (n + 1)) :=
    isBoundedUnder_of ⟨C, fun n ↦ hδ (n + 1)⟩
  have ha : IsBoundedUnder (· ≤ ·) atTop ((‖·‖) ∘ fun n ↦ (a n : ℂ)) :=
    isBoundedUnder_of ⟨α, fun n ↦ by simpa using hα n⟩
  have h : Tendsto (fun n ↦ γ (n + 1) * δ n - γ n * δ (n + 1)) atTop (𝓝 0) := by
    simpa using ((hγ.comp (tendsto_add_atTop_nat 1)).zero_mul_isBoundedUnder_le hδ₀).sub
      (hγ.zero_mul_isBoundedUnder_le hδ₁)
  exact (isBoundedUnder_le_mul_tendsto_zero ha h).congr fun n ↦ (wronskian_def a γ δ n).symm

/-- For a bounded sequence `a` and an arbitrary sequence `b`, the maximal Jacobi operator is
symmetric: `⟪T_max u, v⟫ = ⟪u, T_max v⟫` on the maximal domain. -/
theorem jacobiMax_isFormalAdjoint (hα : ∀ n, |a n| ≤ α) :
    (jacobiMax a b).IsFormalAdjoint (jacobiMax a b) := by
  intro u v
  -- Green's formula: the boundary form is the limit of the Wronskian, which tends to `0`.
  have hu : Tendsto (fun n ↦ conj ((u : ℓ²(ℕ, ℂ)) n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h := (lp.hasSum_norm_sq (u : ℓ²(ℕ, ℂ))).summable.tendsto_atTop_zero.sqrt
    simpa using h
  refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_wronskian a b u v)
    (tendsto_wronskian_nhds_zero hα hu fun n ↦ lp.norm_apply_le_norm two_ne_zero _ n))

/-- For a bounded sequence `a`, `|aₙ| ≤ α`, and an arbitrary sequence `b`, the maximal Jacobi
operator is self-adjoint. -/
theorem isSelfAdjoint_jacobiMax (hα : ∀ n, |a n| ≤ α) : IsSelfAdjoint (jacobiMax a b) := by
  have hle := jacobiMin_le_jacobiMax a b
  refine le_antisymm ?_ ((jacobiMax_isFormalAdjoint hα).le_adjoint
    ((dense_jacobiMin_domain a b).mono hle.1))
  exact (LinearPMap.adjoint_anti hle (dense_jacobiMin_domain a b)).trans_eq (adjoint_jacobiMin a b)

/-- **Bounded Jacobi operators.** If `|aₙ| ≤ α` and `|bₙ| ≤ β` for all `n`, the maximal Jacobi
operator is defined on all of `ℓ²`, satisfies `‖T_max u‖ ≤ (β + 2α) ‖u‖`, and is self-adjoint
(Schmüdgen 2017, Proposition 6.21). -/
theorem jacobiMax_bounded (hα : ∀ n, |a n| ≤ α) (hβ : ∀ n, |b n| ≤ β) :
    (jacobiMax a b).domain = ⊤ ∧
      (∀ u : (jacobiMax a b).domain,
        ‖jacobiMax a b u‖ ≤ (β + 2 * α) * ‖(u : ℓ²(ℕ, ℂ))‖) ∧
      IsSelfAdjoint (jacobiMax a b) :=
  ⟨(jacobiMax_domain a b).trans (jacobiMaxDomain_eq_top hα hβ), norm_jacobiMax_apply_le hα hβ,
    isSelfAdjoint_jacobiMax hα⟩

/-! ### The converse -/

/-- A bounded minimal Jacobi operator has bounded coefficients: if `‖T_min u‖ ≤ c ‖u‖` on the
minimal domain, then `|bₙ| ≤ c` and `|aₙ| ≤ c` for every `n` (Schmüdgen 2017,
Proposition 6.21). This holds for all real sequences `a` and `b`. -/
theorem abs_le_of_norm_jacobiMin_le (a b : ℕ → ℝ) {c : ℝ}
    (hc : ∀ u : (jacobiMin a b).domain, ‖jacobiMin a b u‖ ≤ c * ‖(u : ℓ²(ℕ, ℂ))‖) (n : ℕ) :
    |b n| ≤ c ∧ |a n| ≤ c := by
  -- The coordinates `n` and `n + 1` of `T_min eₙ` are `bₙ` and `aₙ`, and `‖eₙ‖ = 1`.
  have h := hc ⟨lp.single 2 n 1, single_mem_jacobiMin_domain a b n⟩
  rw [lp.norm_single (by norm_num), norm_one, mul_one] at h
  have hk (k : ℕ) : ‖jacobiExpr a b ⇑(lp.single 2 n (1 : ℂ)) k‖ ≤ c := by
    rw [← coe_jacobiMin_apply a b ⟨_, single_mem_jacobiMin_domain a b n⟩]
    exact (lp.norm_apply_le_norm two_ne_zero _ k).trans h
  have hb := hk n
  have ha := hk (n + 1)
  rcases n with _ | n <;> simp_all [lp.single_apply, jacobiExpr_apply]

/-! ### Checks -/

-- Check: for `a ≡ -1` and `b = 0`, the minimal operator is bounded with constant `2`, although
-- `a` is negative.
example (u : (jacobiMin (fun _ ↦ -1) 0).domain) :
    ‖jacobiMin (fun _ ↦ -1) 0 u‖ ≤ 2 * ‖(u : ℓ²(ℕ, ℂ))‖ := by
  rw [jacobiMin_apply]
  simpa using norm_jacobiMax_apply_le (α := 1) (β := 0) (fun _ ↦ by simp) (fun _ ↦ by simp) _

end TauCeti.JacobiMatrix

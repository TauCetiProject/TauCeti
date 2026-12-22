/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.ODE.LinearMultistep.AStability
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.QuadraticBounds
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# G-stability of one-leg methods

The one-leg method of a linear multistep method `m` with `k` steps advances a sequence `Y` by
`∑ j, α j • Y (n + j) = h • f r (∑ j, β j • Y (n + j))`: the field is evaluated once, at the
`β`-weighted combination of the window, instead of being combined from `k + 1` evaluations.

For a real `k × k` matrix `G`, `LinearMultistepMethod.IsGStableWith` says that `G` is positive
definite and that for every real `y 0, …, y k` the `G`-form of the new window
`(y 1, …, y k)` exceeds that of the old window `(y 0, …, y (k - 1))` by at most
`2 (∑ j, β j y j) (∑ j, α j y j)`. Positive definiteness makes
`∑ i, ∑ j, G i j * ⟪e i, e j⟫_ℝ` the square of a norm on windows `e` of vectors in a real inner
product space, the `G`-norm.

* `LinearMultistepMethod.IsGStableWith.sum_mul_inner_sub_le` is the same inequality for windows of
  vectors in a real inner product space, with products replaced by inner products. It follows from
  the scalar one by the Schur product theorem, in the form of
  `Matrix.sum_mul_inner_nonneg_of_quadratic_nonneg`.
* `LinearMultistepMethod.gNorm_le_of_isGStableWith`: a G-stable one-leg method is contractive in
  the `G`-norm on dissipative fields, those with `⟪f r u - f r v, u - v⟫_ℝ ≤ 0`, for every step
  `h ≥ 0`. If two sequences satisfy the one-leg equation at index `n` with the same `r` and `h`,
  the `G`-form of the window of their differences at `n + 1` is at most that at `n`.
* `LinearMultistepMethod.isAStable_of_isGStableWith`: a method with `k ≥ 1` steps that is G-stable
  with some `G` is A-stable. Applied to the geometric window `(1, ζ, …, ζ ^ k)` with complex `ζ`,
  the inequality reads `(‖ζ‖ ^ 2 - 1) Q ≤ 2 ⟪σ(ζ), ρ(ζ)⟫_ℝ`, where `Q > 0` is the `G`-form of
  `(1, ζ, …, ζ ^ (k - 1))`. At a root of `ρ - μ σ` with `re μ < 0` the right side is
  `2 re μ ‖σ(ζ)‖ ^ 2`, so a root with `‖ζ‖ ≥ 1` would be a common root of `ρ` and `σ`; such
  roots lie in the open unit disc
  (`IsGStableWith.norm_lt_one_of_aeval_rho_eq_zero_of_aeval_sigma_eq_zero`).
  The leading coefficient `α k - μ β k` does not vanish because `α k β k > 0`
  (`LinearMultistepMethod.IsGStableWith.α_last_mul_β_last_pos`).

## References

* G. Dahlquist, *G-stability is equivalent to A-stability*, BIT **18** (1978), 384–401.
* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 5, equation (96) and Definition 17 with the argument following it.
* J. C. Butcher, *Thirty years of G-stability*, slides, 2006, page 3.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

namespace LinearMultistepMethod

variable {k : ℕ} (m : LinearMultistepMethod k)

/-- A linear multistep method `m` with `k` steps is G-stable with the real `k × k` matrix `G`
when `G` is positive definite and, for all real `y 0, …, y k`,
`∑ i, ∑ j, G i j y (i + 1) y (j + 1) - ∑ i, ∑ j, G i j y i y j ≤
2 (∑ j, β j y j) (∑ j, α j y j)`. -/
structure IsGStableWith (G : Matrix (Fin k) (Fin k) ℝ) : Prop where
  /-- The matrix `G` is positive definite. -/
  posDef : G.PosDef
  /-- The `G`-form of the new window exceeds that of the old one by at most
  `2 (∑ j, β j y j) (∑ j, α j y j)`. -/
  sum_mul_sub_le : ∀ y : Fin (k + 1) → ℝ,
    ∑ i, ∑ j, G i j * y i.succ * y j.succ - ∑ i, ∑ j, G i j * y i.castSucc * y j.castSucc ≤
      2 * (∑ j, m.β j * y j) * (∑ j, m.α j * y j)

/-- G-stability with `G` unfolds to positive definiteness of `G` and the scalar inequality. -/
theorem isGStableWith_iff {G : Matrix (Fin k) (Fin k) ℝ} :
    m.IsGStableWith G ↔ G.PosDef ∧ ∀ y : Fin (k + 1) → ℝ,
      ∑ i, ∑ j, G i j * y i.succ * y j.succ - ∑ i, ∑ j, G i j * y i.castSucc * y j.castSucc ≤
        2 * (∑ j, m.β j * y j) * (∑ j, m.α j * y j) :=
  ⟨fun h ↦ ⟨h.posDef, h.sum_mul_sub_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable {m}

/-- The G-stability inequality passes from real numbers to vectors of a real inner product space:
for every window `e 0, …, e k`,
`∑ i, ∑ j, G i j ⟪e (i + 1), e (j + 1)⟫_ℝ - ∑ i, ∑ j, G i j ⟪e i, e j⟫_ℝ ≤
2 ⟪∑ j, β j • e j, ∑ j, α j • e j⟫_ℝ`. -/
theorem IsGStableWith.sum_mul_inner_sub_le {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] {G : Matrix (Fin k) (Fin k) ℝ} (hG : m.IsGStableWith G)
    (e : Fin (k + 1) → F) :
    ∑ i, ∑ j, G i j * ⟪e i.succ, e j.succ⟫_ℝ -
        ∑ i, ∑ j, G i j * ⟪e i.castSucc, e j.castSucc⟫_ℝ ≤
      2 * ⟪∑ j, m.β j • e j, ∑ j, m.α j • e j⟫_ℝ := by
  -- The difference of the two sides is the form of `S` on the window, where `S` is
  -- `2 β αᵀ` minus `G` placed at the successor indices plus `G` placed at the cast indices.
  set S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun a b ↦
    2 * m.β a * m.α b -
      (Fin.cons 0 fun i ↦ Fin.cons 0 (G i) : Fin (k + 1) → Fin (k + 1) → ℝ) a b +
      (Fin.snoc (fun i ↦ Fin.snoc (G i) 0) 0 : Fin (k + 1) → Fin (k + 1) → ℝ) a b
  have hS (p : Fin (k + 1) → Fin (k + 1) → ℝ) :
      ∑ a, ∑ b, S a b * p a b =
        2 * ∑ a, ∑ b, m.β a * m.α b * p a b - ∑ i, ∑ j, G i j * p i.succ j.succ +
          ∑ i, ∑ j, G i j * p i.castSucc j.castSucc := by
    have hcons : ∑ a, ∑ b,
        (Fin.cons 0 fun i ↦ Fin.cons 0 (G i) : Fin (k + 1) → Fin (k + 1) → ℝ) a b * p a b =
          ∑ i, ∑ j, G i j * p i.succ j.succ := by
      simp [Fin.sum_univ_succ]
    have hsnoc : ∑ a, ∑ b,
        (Fin.snoc (fun i ↦ Fin.snoc (G i) 0) 0 : Fin (k + 1) → Fin (k + 1) → ℝ) a b * p a b =
          ∑ i, ∑ j, G i j * p i.castSucc j.castSucc := by
      simp [Fin.sum_univ_castSucc]
    rw [← hcons, ← hsnoc, Finset.mul_sum]
    simp only [S, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  have hquad : ∀ y : Fin (k + 1) → ℝ, 0 ≤ ∑ a, ∑ b, S a b * y a * y b := by
    intro y
    have h := hS fun a b ↦ y a * y b
    simp only [← mul_assoc] at h
    rw [h]
    have hprod : ∑ a, ∑ b, m.β a * m.α b * y a * y b =
        (∑ j, m.β j * y j) * ∑ j, m.α j * y j := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    linarith [hG.sum_mul_sub_le y]
  have hinner : ∑ a, ∑ b, m.β a * m.α b * ⟪e a, e b⟫_ℝ =
      ⟪∑ j, m.β j • e j, ∑ j, m.α j • e j⟫_ℝ := by
    simp only [inner_sum_smul_sum_smul, star_trivial]
  have h := S.sum_mul_inner_nonneg_of_quadratic_nonneg hquad e
  rw [hS fun a b ↦ ⟪e a, e b⟫_ℝ, hinner] at h
  linarith

/-- **Contractivity of G-stable one-leg methods.** If `m` is G-stable with `G`, the field `f` is
dissipative (`⟪f r u - f r v, u - v⟫_ℝ ≤ 0` for all `r`, `u`, `v`), `h ≥ 0`, and the sequences
`Y` and `Y'` both satisfy the one-leg equation
`∑ j, α j • Y (n + j) = h • f r (∑ j, β j • Y (n + j))` at index `n` with the same `r` and `h`,
then the `G`-form of the window of differences `Y - Y'` at `n + 1` is at most that at `n`. -/
theorem gNorm_le_of_isGStableWith {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] {G : Matrix (Fin k) (Fin k) ℝ} (hG : m.IsGStableWith G) {f : ℝ → F → F}
    (hf : ∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ 0) {r h : ℝ} (hh : 0 ≤ h) {Y Y' : ℕ → F} {n : ℕ}
    (hY : ∑ j, m.α j • Y (n + j) = h • f r (∑ j, m.β j • Y (n + j)))
    (hY' : ∑ j, m.α j • Y' (n + j) = h • f r (∑ j, m.β j • Y' (n + j))) :
    ∑ i : Fin k, ∑ j : Fin k,
        G i j * ⟪Y (n + 1 + i) - Y' (n + 1 + i), Y (n + 1 + j) - Y' (n + 1 + j)⟫_ℝ ≤
      ∑ i : Fin k, ∑ j : Fin k, G i j * ⟪Y (n + i) - Y' (n + i), Y (n + j) - Y' (n + j)⟫_ℝ := by
  set e : Fin (k + 1) → F := fun j ↦ Y (n + j) - Y' (n + j)
  have hα : ∑ j, m.α j • e j =
      h • (f r (∑ j, m.β j • Y (n + j)) - f r (∑ j, m.β j • Y' (n + j))) := by
    simp only [e, smul_sub, Finset.sum_sub_distrib, hY, hY']
  have hβ : ∑ j, m.β j • e j = ∑ j, m.β j • Y (n + j) - ∑ j, m.β j • Y' (n + j) := by
    simp only [e, smul_sub, Finset.sum_sub_distrib]
  have hright : ⟪∑ j, m.β j • e j, ∑ j, m.α j • e j⟫_ℝ ≤ 0 := by
    rw [hα, hβ, real_inner_smul_right, real_inner_comm]
    exact mul_nonpos_of_nonneg_of_nonpos hh (hf _ _ _)
  have h := hG.sum_mul_inner_sub_le e
  simp only [e, Fin.val_succ, Fin.val_castSucc, ← add_assoc, Nat.add_right_comm n _ 1] at h
  linarith

/-! ### G-stability implies A-stability -/

section AStability

open Matrix Polynomial
open scoped ComplexOrder

variable {G : Matrix (Fin k) (Fin k) ℝ}

/-- The G-stability inequality on the geometric window `(1, ζ, …, ζ ^ k)`: the `G`-form `Q` of
`(1, ζ, …, ζ ^ (k - 1))` satisfies `(‖ζ‖ ^ 2 - 1) Q ≤ 2 ⟪σ(ζ), ρ(ζ)⟫_ℝ`. -/
private theorem IsGStableWith.norm_sq_sub_one_mul_le (hG : m.IsGStableWith G) (ζ : ℂ) :
    (‖ζ‖ ^ 2 - 1) * ∑ i : Fin k, ∑ j : Fin k, G i j * ⟪ζ ^ (i : ℕ), ζ ^ (j : ℕ)⟫_ℝ ≤
      2 * ⟪aeval ζ m.sigma, aeval ζ m.rho⟫_ℝ := by
  have h := hG.sum_mul_inner_sub_le fun j : Fin (k + 1) ↦ ζ ^ (j : ℕ)
  simp only [Fin.val_succ, Fin.val_castSucc, pow_succ' ζ, ← smul_eq_mul (a := ζ),
    real_inner_smul_smul] at h
  rw [aeval_sigma, aeval_rho]
  have hscale : ∑ i : Fin k, ∑ j : Fin k, G i j * (‖ζ‖ ^ 2 * ⟪ζ ^ (i : ℕ), ζ ^ (j : ℕ)⟫_ℝ) =
      ‖ζ‖ ^ 2 * ∑ i : Fin k, ∑ j : Fin k, G i j * ⟪ζ ^ (i : ℕ), ζ ^ (j : ℕ)⟫_ℝ := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- For a positive definite `G` and `0 < k`, the `G`-form of the geometric window
`(1, ζ, …, ζ ^ (k - 1))` is positive: it is the sum of the forms of its real and imaginary
parts, and the real part starts with `1`. -/
private theorem sum_mul_inner_pow_pos (hG : G.PosDef) (hk : 0 < k) (ζ : ℂ) :
    0 < ∑ i : Fin k, ∑ j : Fin k, G i j * ⟪ζ ^ (i : ℕ), ζ ^ (j : ℕ)⟫_ℝ := by
  set V : Fin k → ℂ := fun i ↦ ζ ^ (i : ℕ)
  have hV : V ≠ 0 := fun h ↦ by simpa [V] using congrFun h ⟨0, hk⟩
  have hsum : ∑ i : Fin k, ∑ j : Fin k, G i j * ⟪ζ ^ (i : ℕ), ζ ^ (j : ℕ)⟫_ℝ =
      (star V ⬝ᵥ (G.map ((↑) : ℝ → ℂ) *ᵥ V)).re := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, map_apply, Complex.re_sum,
      Complex.inner, Complex.star_def, V]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (starRingEnd ℂ) (ζ ^ (i : ℕ)) * ((G i j : ℂ) * ζ ^ (j : ℕ)) =
      (G i j : ℂ) * (ζ ^ (j : ℕ) * (starRingEnd ℂ) (ζ ^ (i : ℕ))) by ring, Complex.re_ofReal_mul]
  rw [hsum]
  exact (Complex.pos_iff.mp (hG.map_ofReal.dotProduct_mulVec_pos hV)).1

/-- For a method that is G-stable with `G` and has `0 < k` steps, `α k β k > 0`: at
`y = (0, …, 0, 1)` the scalar inequality reads `G (k - 1) (k - 1) ≤ 2 β k α k`, and the diagonal
entries of a positive definite matrix are positive. -/
theorem IsGStableWith.α_last_mul_β_last_pos (hG : m.IsGStableWith G) (hk : 0 < k) :
    0 < m.α (Fin.last k) * m.β (Fin.last k) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := hG.sum_mul_sub_le (Pi.single (Fin.last (k + 1)) 1)
  simp [Pi.single_apply, Fin.castSucc_ne_last] at h
  have := hG.posDef.diag_pos (i := Fin.last k)
  linarith

/-- A method that is G-stable with some `G` and has `0 < k` steps has no common root of `ρ` and
`σ` on or outside the unit circle. -/
theorem IsGStableWith.norm_lt_one_of_aeval_rho_eq_zero_of_aeval_sigma_eq_zero
    (hG : m.IsGStableWith G) (hk : 0 < k) {ζ : ℂ} (hρ : aeval ζ m.rho = 0)
    (hσ : aeval ζ m.sigma = 0) : ‖ζ‖ < 1 := by
  set Q : ℂ → ℝ := fun z ↦ ∑ i : Fin k, ∑ j : Fin k, G i j * ⟪z ^ (i : ℕ), z ^ (j : ℕ)⟫_ℝ
    with hQ
  have hQpos (z : ℂ) : 0 < Q z := sum_mul_inner_pow_pos hG.posDef hk z
  by_contra! h1
  -- At `ζ` the inequality reads `(‖ζ‖ ^ 2 - 1) Q(ζ) ≤ 0`, so `‖ζ‖ = 1`.
  have hnorm : ‖ζ‖ = 1 := by
    have h := hG.norm_sq_sub_one_mul_le ζ
    rw [hρ, hσ, inner_zero_left, mul_zero] at h
    nlinarith [hQpos ζ, mul_pos (hQpos ζ) (by linarith : (0 : ℝ) < ‖ζ‖ + 1)]
  -- Factor `z - ζ` out of `ρ` and `σ`.
  have hfac (p : ℝ[X]) (hp : aeval ζ p = 0) :
      ∃ q : ℂ[X], ∀ z, aeval z p = (z - ζ) * q.eval z := by
    have hdiv := mul_divByMonic_eq_iff_isRoot.mpr
      (by rwa [IsRoot.def, eval_map_algebraMap] : (p.map (algebraMap ℝ ℂ)).IsRoot ζ)
    exact ⟨_, fun z ↦ by simpa [eval_map_algebraMap] using (congrArg (eval z) hdiv).symm⟩
  obtain ⟨r, hr⟩ := hfac m.rho hρ
  obtain ⟨s, hs⟩ := hfac m.sigma hσ
  -- At `(1 + ε) ζ` with `ε > 0`, dividing the inequality by `ε` gives `F ε ≤ 0`.
  set F : ℝ → ℝ := fun ε ↦ (2 + ε) * Q (((1 + ε : ℝ) : ℂ) * ζ) -
    2 * ε * ⟪s.eval (((1 + ε : ℝ) : ℂ) * ζ), r.eval (((1 + ε : ℝ) : ℂ) * ζ)⟫_ℝ with hF
  have hFc : Continuous F := by
    simp only [hF, hQ]
    fun_prop
  have hFneg (ε : ℝ) (hε : 0 < ε) : F ε ≤ 0 := by
    have h := hG.norm_sq_sub_one_mul_le (((1 + ε : ℝ) : ℂ) * ζ)
    have hsub : ((1 + ε : ℝ) : ℂ) * ζ - ζ = (ε : ℂ) * ζ := by push_cast; ring
    rw [hr, hs, hsub, ← smul_eq_mul (a := (ε : ℂ) * ζ), ← smul_eq_mul (a := (ε : ℂ) * ζ),
      real_inner_smul_smul, norm_mul, norm_mul, hnorm, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hε.le] at h
    have hεF : ε * F ε ≤ ε * 0 := by
      simp only [hF]
      nlinarith
    exact le_of_mul_le_mul_left hεF hε
  -- By continuity `F 0 = 2 Q(ζ) ≤ 0`, a contradiction.
  have h0 : F 0 ≤ 0 := by
    have hIoi : Set.Ioi (0 : ℝ) ⊆ {ε | F ε ≤ 0} := fun ε hε ↦ hFneg ε hε
    exact (isClosed_le hFc continuous_const).closure_subset_iff.mpr hIoi
      (by simp [closure_Ioi])
  simp only [hF, add_zero, Complex.ofReal_one, one_mul, mul_zero, zero_mul,
    sub_zero] at h0
  linarith [hQpos ζ]

/-- **G-stability implies A-stability.** A linear multistep method with `0 < k` steps that is
G-stable with some matrix `G` is A-stable. -/
theorem isAStable_of_isGStableWith (hk : 0 < k) (hG : m.IsGStableWith G) : m.IsAStable := by
  refine (isAStable_iff m).mpr fun μ hμ ↦ (m.mem_stabilityRegion_iff).mpr ⟨fun h ↦ ?_, ?_⟩
  · -- The leading coefficient: `α k = re μ β k` would give `α k β k = re μ β k ^ 2 ≤ 0`.
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_mul_ofReal, Complex.zero_re] at hre
    have hpos := hG.α_last_mul_β_last_pos hk
    have heq : m.α (Fin.last k) * m.β (Fin.last k) = μ.re * m.β (Fin.last k) ^ 2 := by
      rw [show m.α (Fin.last k) = μ.re * m.β (Fin.last k) by linarith]
      ring
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hμ.le (sq_nonneg (m.β (Fin.last k)))]
  · -- A root `z` with `‖z‖ ≥ 1` has `0 ≤ (‖z‖ ^ 2 - 1) Q(z) ≤ 2 re μ ‖σ(z)‖ ^ 2`, so `σ(z) = 0`,
    -- hence `ρ(z) = 0`, and a common root lies in the open unit disc.
    intro z hz
    by_contra! h1
    have h := hG.norm_sq_sub_one_mul_le z
    have hinner : ⟪aeval z m.sigma, aeval z m.rho⟫_ℝ = μ.re * ‖aeval z m.sigma‖ ^ 2 := by
      rw [hz, Complex.real_inner_mul_self_right]
    have hQ := sum_mul_inner_pow_pos hG.posDef hk z
    have hσ : aeval z m.sigma = 0 := by
      have hnn : 0 ≤ (‖z‖ ^ 2 - 1) * ∑ i : Fin k, ∑ j : Fin k,
          G i j * ⟪z ^ (i : ℕ), z ^ (j : ℕ)⟫_ℝ := mul_nonneg (by nlinarith) hQ.le
      have hsq : ‖aeval z m.sigma‖ ^ 2 ≤ 0 := by
        rw [hinner] at h
        have : 0 ≤ μ.re * ‖aeval z m.sigma‖ ^ 2 := by linarith
        nlinarith [sq_nonneg ‖aeval z m.sigma‖]
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm hsq (sq_nonneg _)))
    have hρ : aeval z m.rho = 0 := by rw [hz, hσ, mul_zero]
    exact (hG.norm_lt_one_of_aeval_rho_eq_zero_of_aeval_sigma_eq_zero hk hρ hσ).not_ge h1

end AStability

end LinearMultistepMethod

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DifferentiatedWeitzenbock

/-!
# Coercivity of the differentiated Weitzenböck formulas near the vacuum

On a symplectic four-manifold the components `α` and `β` of a solution of the large-parameter
Seiberg–Witten equations solve a system of Ginzburg–Landau type,

`∇*∇α = (r / 4) (1 - |α|² - |β|²) α + 𝔞`,   `∇*∇β + (r / 4) (1 + |α|² + |β|²) β = 𝔟`.

The gradient bound `|∇α|² ≤ C r w₊ + C` of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DifferentiatedWeitzenbock` uses the
differentiated equations with every term of size `r |∇α|²` estimated by its absolute value. Where
`|α|` is close to `1` these terms have a sign. Differentiating the potential contributes
`-(r / 2) ⟪α, ∇_v α⟫²`, and the divergence of the curvature, which by the curvature equation is the
current `-(r / 2) ⟪J α, ∇_v α⟫ J α` up to smaller terms, contributes `-(r / 2) ⟪J α, ∇_v α⟫²`. On a
complex line the two add up to `-(r / 2) |α|² |∇_v α|²`. So both components of the gradient are
massive, and `S = |∇α|² + |∇β|²` satisfies

`S ≤ (4 / r) Δ S + K q² / r²`,

where `q ≥ 1` bounds `r |1 - |α|²|`, `r |β|` and the curvatures, as long as `K q ≤ r`
(`TauCeti.SeibergWitten.innerCovariantDerivative_add_le_mul_laplaceBeltrami_add`). By the maximum
principle `S` is then of size `q² / r²` up to a term which decays exponentially at the length scale
`r ^ (-1/2)`.

## Main results

* `TauCeti.SeibergWitten.`
  `neg_laplaceBeltrami_innerCovariantDerivative_self_div_two_add_sum_inner_le_of_roughLaplacian_eq`:
  the differentiated equation for one component, with the signed terms.
* `TauCeti.SeibergWitten.innerCovariantDerivative_add_le_mul_laplaceBeltrami_add`: the coercive
  inequality for the system.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Proposition 4.4).
-/

public section

open Bundle CovariantDerivative Module TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.SeibergWitten

/-! ### The arithmetic -/

/-- The terms of the differentiated equations of order at most one in `A = |∇α|`, `G = |∇β|`, in
dimension `n`, are dominated with the constant `P = (1 + n)² (1 + c)²`. Here `X` and `Y` are the
norms of the second derivatives. -/
private theorem error_le {n c q A G X Y : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c) (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hG : 0 ≤ G) :
    q * A ^ 2 + n * (q * (G * A) + c * (Y + A + G + 1) * A) +
        n * (n * (2 * q + c) * A + c * q * (A + G + 1)) * A +
        (n * (q * (A * G) + c * (X + A + G + 1) * G) +
          n * (n * (2 * q + c) * G + c * q * (A + G + 1)) * G) ≤
      X ^ 2 + Y ^ 2 + 3 * ((1 + n) ^ 2 * (1 + c) ^ 2) * q * (A ^ 2 + G ^ 2) +
        ((1 + n) ^ 2 * (1 + c) ^ 2) * q * (A + G) := by
  have h₁ := two_mul_le_add_sq Y (n * c * A / 2)
  have h₂ := two_mul_le_add_sq X (n * c * G / 2)
  have hS : 0 ≤ A ^ 2 + G ^ 2 := by positivity
  have hAG : A * G ≤ (A ^ 2 + G ^ 2) / 2 := by nlinarith [sq_nonneg (A - G)]
  -- The remaining terms, with `1 ≤ q` used to absorb the factors without `q`.
  have hqS : A ^ 2 + G ^ 2 ≤ q * (A ^ 2 + G ^ 2) := le_mul_of_one_le_left hS hq
  have hqL : A + G ≤ q * (A + G) := le_mul_of_one_le_left (by positivity) hq
  have h₃ : (A + G) ^ 2 ≤ 2 * (A ^ 2 + G ^ 2) := by nlinarith [sq_nonneg (A - G)]
  calc _ ≤ X ^ 2 + Y ^ 2 + (n * c) ^ 2 * (A ^ 2 + G ^ 2) / 4 + q * (A ^ 2 + G ^ 2) +
        2 * n * q * (A * G) + n * c * (A + G) ^ 2 + n * c * (A + G) +
        n ^ 2 * (2 * q + c) * (A ^ 2 + G ^ 2) + n * c * q * (A + G) ^ 2 + n * c * q * (A + G) := by
        nlinarith [mul_nonneg (zero_le_one.trans hq) (sq_nonneg G)]
    _ ≤ X ^ 2 + Y ^ 2 + (n * c) ^ 2 * (q * (A ^ 2 + G ^ 2)) / 4 + q * (A ^ 2 + G ^ 2) +
        2 * n * q * ((A ^ 2 + G ^ 2) / 2) + n * c * (2 * (q * (A ^ 2 + G ^ 2))) +
        n * c * (q * (A + G)) + (n ^ 2 * (2 * q) * (A ^ 2 + G ^ 2) +
        n ^ 2 * c * (q * (A ^ 2 + G ^ 2))) + n * c * q * (2 * (A ^ 2 + G ^ 2)) +
        n * c * q * (A + G) := by
        have : n * c * (A + G) ^ 2 ≤ n * c * (2 * (q * (A ^ 2 + G ^ 2))) := by gcongr; linarith
        have : n ^ 2 * (2 * q + c) * (A ^ 2 + G ^ 2) ≤ n ^ 2 * (2 * q) * (A ^ 2 + G ^ 2) +
            n ^ 2 * c * (q * (A ^ 2 + G ^ 2)) := by
          rw [show n ^ 2 * (2 * q + c) * (A ^ 2 + G ^ 2) = n ^ 2 * (2 * q) * (A ^ 2 + G ^ 2) +
            n ^ 2 * c * (A ^ 2 + G ^ 2) by ring]
          gcongr
        have : (n * c) ^ 2 * (A ^ 2 + G ^ 2) ≤ (n * c) ^ 2 * (q * (A ^ 2 + G ^ 2)) := by gcongr
        have : 2 * n * q * (A * G) ≤ 2 * n * q * ((A ^ 2 + G ^ 2) / 2) := by gcongr
        have : n * c * (A + G) ≤ n * c * (q * (A + G)) := by gcongr
        have : n * c * q * (A + G) ^ 2 ≤ n * c * q * (2 * (A ^ 2 + G ^ 2)) := by gcongr
        linarith
    _ = X ^ 2 + Y ^ 2 + ((n * c) ^ 2 / 4 + 1 + n + 4 * (n * c) + 2 * n ^ 2 + n ^ 2 * c) *
          (q * (A ^ 2 + G ^ 2)) + 2 * (n * c) * (q * (A + G)) := by ring
    _ ≤ X ^ 2 + Y ^ 2 + 3 * ((1 + n) ^ 2 * (1 + c) ^ 2) * (q * (A ^ 2 + G ^ 2)) +
        ((1 + n) ^ 2 * (1 + c) ^ 2) * (q * (A + G)) := by
        have h₄ : 0 ≤ 3 * ((1 + n) ^ 2 * (1 + c) ^ 2) -
            ((n * c) ^ 2 / 4 + 1 + n + 4 * (n * c) + 2 * n ^ 2 + n ^ 2 * c) := by
          ring_nf; positivity
        have h₅ : 0 ≤ (1 + n) ^ 2 * (1 + c) ^ 2 - 2 * (n * c) := by ring_nf; positivity
        have h₆ := mul_le_mul_of_nonneg_right (sub_nonneg.1 h₄) (hS.trans hqS)
        have h₇ := mul_le_mul_of_nonneg_right (sub_nonneg.1 h₅) ((add_nonneg hA hG).trans hqL)
        linarith
    _ = _ := by ring

/-- **The absorption.** If `L + (r / 4) S ≤ 3 P q S + P q (A + G)`, with `S = A² + G²` and
`32 P q ≤ r`, then `S ≤ -8 L / r + 128 P² q² / r²`. -/
private theorem le_of_add_le {P q r A G L : ℝ} (hr : 0 < r) (hPq : 32 * P * q ≤ r)
    (h : L + r / 4 * (A ^ 2 + G ^ 2) ≤ 3 * P * q * (A ^ 2 + G ^ 2) + P * q * (A + G)) :
    A ^ 2 + G ^ 2 ≤ 8 / r * -L + 128 * P ^ 2 * (q / r) ^ 2 := by
  have hS : 0 ≤ A ^ 2 + G ^ 2 := by positivity
  have h₁ (x : ℝ) : P * q * x ≤ r / 32 * x ^ 2 + 8 * P ^ 2 * q ^ 2 / r := by
    rw [← sub_nonneg, show r / 32 * x ^ 2 + 8 * P ^ 2 * q ^ 2 / r - P * q * x =
      (r * x - 16 * (P * q)) ^ 2 / (32 * r) by field_simp; ring]
    positivity
  have h₂ : 3 * P * q * (A ^ 2 + G ^ 2) ≤ 3 * r / 32 * (A ^ 2 + G ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hS
  have h₃ : r / 8 * (A ^ 2 + G ^ 2) ≤ -L + 16 * P ^ 2 * q ^ 2 / r := by
    have := h₁ A
    have := h₁ G
    have : 16 * P ^ 2 * q ^ 2 / r = 2 * (8 * P ^ 2 * q ^ 2 / r) := by ring
    linarith
  calc A ^ 2 + G ^ 2 = 8 / r * (r / 8 * (A ^ 2 + G ^ 2)) := by field_simp
    _ ≤ 8 / r * (-L + 16 * P ^ 2 * q ^ 2 / r) := by gcongr
    _ = _ := by field_simp; ring

/-- **The sum of the two differentiated inequalities.** Here `a = |α|`, `b = |β|`, `A = |∇α|`,
`G = |∇β|`, `X` and `Y` are the norms of the second derivatives, and `L₁`, `L₂` stand for
`-Δ A² / 2` and `-Δ G² / 2`. -/
private theorem add_sq_le_of_differentiated {n r c q a b A G X Y L₁ L₂ Da Db : ℝ} (hn : 0 ≤ n)
    (hc : 0 ≤ c) (hq : 1 ≤ q) (hqr : 32 * ((1 + n) ^ 2 * (1 + c) ^ 2) * q ≤ r) (hA : 0 ≤ A)
    (hG : 0 ≤ G) (hb : 0 ≤ b) (ha₁ : r * |1 - a ^ 2| ≤ q) (hb₁ : r * b ≤ q)
    (hDa : Da ≤ c * (Y + A + G + 1)) (hDb : Db ≤ c * (X + A + G + 1))
    (h₁ : L₁ + X ^ 2 + r / 2 * a ^ 2 * A ^ 2 ≤ r / 4 * (1 - a ^ 2 - b ^ 2) * A ^ 2 +
      n * (r / 2 * (a * b) * (G * A) + Da * A) +
        n * (n * (2 * q + c) * A + c * q * (A + G + 1)) * A)
    (h₂ : L₂ + Y ^ 2 ≤ r / 4 * (-1 - b ^ 2 - a ^ 2) * G ^ 2 +
      n * (r / 2 * (b * a) * (A * G) + Db * G) +
        n * (n * (2 * q + c) * G + c * q * (A + G + 1)) * G) :
    A ^ 2 + G ^ 2 ≤ 8 / r * -(L₁ + L₂) +
      128 * ((1 + n) ^ 2 * (1 + c) ^ 2) ^ 2 * (q / r) ^ 2 := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hqr
  -- `|α| ≤ 2`, since `r (|α|² - 1) ≤ q ≤ r`.
  have ha₂ : a ≤ 2 := by
    have hqr' : q ≤ r := le_trans (le_mul_of_one_le_left (by linarith)
      (by nlinarith [sq_nonneg (n * c + n + c)] : (1 : ℝ) ≤ 32 * ((1 + n) ^ 2 * (1 + c) ^ 2))) hqr
    have h₃ : r * (a ^ 2 - 1) ≤ r := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq
      (abs_sub_comm _ _)) hr.le).trans (ha₁.trans hqr')
    have h₄ : a ^ 2 - 1 ≤ 1 := le_of_mul_le_mul_left (h₃.trans_eq (mul_one r).symm) hr
    nlinarith
  -- The coupling `(r / 2) |α| |β|` is at most `q`.
  have hab : r / 2 * (a * b) ≤ q := by
    calc r / 2 * (a * b) ≤ r / 2 * (2 * b) := by gcongr
      _ ≤ q := by linarith
  have hba : r / 2 * (b * a) ≤ q := by rwa [mul_comm b]
  have hc₁ : n * (r / 2 * (a * b) * (G * A) + Da * A) ≤
      n * (q * (G * A) + c * (Y + A + G + 1) * A) := by gcongr
  have hc₂ : n * (r / 2 * (b * a) * (A * G) + Db * G) ≤
      n * (q * (A * G) + c * (X + A + G + 1) * G) := by gcongr
  -- The potential terms.
  have hpot : r / 4 * (1 - a ^ 2 - b ^ 2) * A ^ 2 - r / 2 * a ^ 2 * A ^ 2 ≤
      q * A ^ 2 - r / 4 * A ^ 2 := by
    have h₃ : r * (1 - a ^ 2) ≤ q := (mul_le_mul_of_nonneg_left (le_abs_self _) hr.le).trans ha₁
    rw [← sub_mul, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg A)
    linarith [mul_nonneg hr.le (sq_nonneg b)]
  have hpot' : r / 4 * (-1 - b ^ 2 - a ^ 2) * G ^ 2 ≤ -(r / 4 * G ^ 2) := by
    rw [← neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg G)
    linarith [mul_nonneg hr.le (sq_nonneg b), mul_nonneg hr.le (sq_nonneg a)]
  exact le_of_add_le hr hqr (by linarith [error_le (X := X) (Y := Y) hn hc hq hA hG])

/-! ### The differentiated equations -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, InnerProductSpace ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  [IsContMDiffRiemannianBundle I ∞ F₁ V₁]
  {cov₁ : _root_.CovariantDerivative I F₁ V₁} [ContMDiffCovariantDerivative cov₁ ∞]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, NormedAddCommGroup (V₂ x)] [∀ x, InnerProductSpace ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  [IsContMDiffRiemannianBundle I ∞ F₂ V₂]
  {cov₂ : _root_.CovariantDerivative I F₂ V₂}
  {α 𝔞 : Π x : M, V₁ x} {β 𝔟 : Π x : M, V₂ x} {r κ : ℝ}

local notation "∇ᵀ" => CovariantDerivative.leviCivitaConnection I M

/-- **The differentiated equation, with its signed terms.** Let
`∇*∇α = (r / 4) (κ - |α|² - |β|²) α + 𝔞` with `r ≥ 0`. At a point `x`, with an orthonormal basis
`eᵢ` of `n` elements, suppose `|R(u, v) s| ≤ c_R |u| |v| |s|` for the curvature of the connection on
`α`, `|Rᵀ(u, v) w| ≤ c_T |u| |v| |w|` for the Riemann curvature, `|∇_{eⱼ} 𝔞| ≤ D_𝔞`, and
`|∑ᵢ (∇_{eᵢ}R)(eⱼ, eᵢ) α - Tⱼ| ≤ D` for every `j`. Then, with the Hilbert–Schmidt norms `|∇α|`,
`|∇β|`,

`-Δ|∇α|² / 2 + ∑ᵢⱼ |∇²α(eᵢ, eⱼ)|² + (r / 2) ∑ⱼ ⟪α, ∇_{eⱼ}α⟫² - ∑ⱼ ⟪Tⱼ, ∇_{eⱼ}α⟫ ≤`
`  (r / 4) (κ - |α|² - |β|²) |∇α|² + n ((r / 2) |α| |β| |∇β| |∇α| + D_𝔞 |∇α|) +`
`  n (n (2 c_R + c_T) |∇α| + D) |∇α|`. -/
theorem
    neg_laplaceBeltrami_innerCovariantDerivative_self_div_two_add_sum_inner_le_of_roughLaplacian_eq
    (hcov₁ : cov₁.IsMetricCompatible) (hcov₂ : cov₂.IsMetricCompatible) (hα : CMDiff ∞ (T% α))
    (hβ : CMDiff ∞ (T% β)) (h𝔞 : CMDiff ∞ (T% 𝔞))
    (heq : ∀ y, cov₁.roughLaplacian (∇ᵀ) α y =
      (r / 4 * (κ - ‖α y‖ ^ 2 - ‖β y‖ ^ 2)) • α y + 𝔞 y) (hr : 0 ≤ r) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {cR cT D Da : ℝ}
    {T : ι → V₁ x}
    (hR : ∀ u v s, ‖cov₁.curvatureTensor x u v s‖ ≤ cR * ‖u‖ * ‖v‖ * ‖s‖)
    (hRT : ∀ u v w, ‖(∇ᵀ).curvatureTensor x u v w‖ ≤ cT * ‖u‖ * ‖v‖ * ‖w‖)
    (hD : ∀ j, ‖∑ i, cov₁.derivCurvatureTensor (∇ᵀ) x (b i) (b j) (b i) (α x) - T j‖ ≤ D)
    (hd𝔞 : ∀ j, ‖cov₁ 𝔞 x (b j)‖ ≤ Da) :
    -(laplaceBeltrami I (cov₁.innerCovariantDerivative α α) x / 2) +
        ∑ i, ∑ j, ‖cov₁.secondCovariantDerivative (∇ᵀ) α x (b i) (b j)‖ ^ 2 +
        r / 2 * ∑ j, ⟪α x, cov₁ α x (b j)⟫ ^ 2 - ∑ j, ⟪T j, cov₁ α x (b j)⟫ ≤
      r / 4 * (κ - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) * √(cov₁.innerCovariantDerivative α α x) ^ 2 +
        Fintype.card ι * (r / 2 * (‖α x‖ * ‖β x‖) * (√(cov₂.innerCovariantDerivative β β x) *
          √(cov₁.innerCovariantDerivative α α x)) +
            Da * √(cov₁.innerCovariantDerivative α α x)) +
        Fintype.card ι * (Fintype.card ι * (2 * cR + cT) * √(cov₁.innerCovariantDerivative α α x) +
          D) * √(cov₁.innerCovariantDerivative α α x) := by
  have h := hcov₁.neg_laplaceBeltrami_innerCovariantDerivative_self_div_two_add_le_add_sum_inner
    hα x b hR hRT hD
  have hA₂ : √(cov₁.innerCovariantDerivative α α x) ^ 2 = ∑ j, ‖cov₁ α x (b j)‖ ^ 2 := by
    rw [Real.sq_sqrt (cov₁.innerCovariantDerivative_self_nonneg α x),
      cov₁.innerCovariantDerivative_eq_sum α α x b]
    simp only [real_inner_self_eq_norm_sq]
  set A := √(cov₁.innerCovariantDerivative α α x)
  set G := √(cov₂.innerCovariantDerivative β β x)
  have hj (j : ι) : ⟪cov₁ (cov₁.roughLaplacian (∇ᵀ) α) x (b j), cov₁ α x (b j)⟫ ≤
      r / 4 * (κ - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) * ‖cov₁ α x (b j)‖ ^ 2 -
        r / 2 * ⟪α x, cov₁ α x (b j)⟫ ^ 2 + (r / 2 * (‖α x‖ * ‖β x‖) * (G * A) + Da * A) := by
    have ha : ‖cov₁ α x (b j)‖ ≤ A :=
      cov₁.norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative α x b j
    have hg : ‖cov₂ β x (b j)‖ ≤ G :=
      cov₂.norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative β x b j
    rw [covariantDerivative_roughLaplacian_apply_of_roughLaplacian_eq hcov₁ hcov₂ hα hβ h𝔞 heq,
      inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm (α x)]
    have h₁ : ⟪cov₁ 𝔞 x (b j), cov₁ α x (b j)⟫ ≤ Da * A := (real_inner_le_norm _ _).trans
      (mul_le_mul (hd𝔞 j) ha (norm_nonneg _) ((norm_nonneg _).trans (hd𝔞 j)))
    have h₂ : -(⟪cov₂ β x (b j), β x⟫ * ⟪α x, cov₁ α x (b j)⟫) ≤
        ‖α x‖ * ‖β x‖ * (G * A) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      calc _ ≤ (G * ‖β x‖) * (‖α x‖ * A) := by
            gcongr
            · exact (abs_real_inner_le_norm _ _).trans (by gcongr)
            · exact (abs_real_inner_le_norm _ _).trans (by gcongr)
        _ = _ := by ring
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ r / 2)
    linear_combination h₁ + h₃
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hj j
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hA₂,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

/-- **Coercivity of the differentiated system near the vacuum.** Let `α` and `β` be smooth sections
of Riemannian bundles with metric connections over a Riemannian manifold of dimension `n`, solving

`∇*∇α = (r / 4) (1 - |α|² - |β|²) α + 𝔞`,   `∇*∇β + (r / 4) (1 + |α|² + |β|²) β = 𝔟`.

At a point `x`, let `c ≥ 0` and `q ≥ 1`, and suppose, with the Hilbert–Schmidt norms `|∇α|`, `|∇β|`,
`|∇²α|`, `|∇²β|` and the standard orthonormal basis `eᵢ`:

* `r |1 - |α|²| ≤ q` and `r |β| ≤ q`;
* the curvatures of both connections are at most `q`, and the Riemann curvature is at most `c`;
* `|∇𝔞| ≤ c (|∇²β| + |∇α| + |∇β| + 1)` and `|∇𝔟| ≤ c (|∇²α| + |∇α| + |∇β| + 1)`;
* for a vector `e` with `⟪α, ∇_v α⟫² + ⟪e, ∇_v α⟫² = |α|² |∇_v α|²`, such as `e = J α` on a complex
  line, the divergence of the curvature `R₁` is the current `-(r / 2) ⟪e, ∇α⟫ e` up to a small
  term: `|∑ᵢ (∇_{eᵢ}R₁)(eⱼ, eᵢ) α + (r / 2) ⟪e, ∇_{eⱼ}α⟫ e| ≤ c q (|∇α| + |∇β| + 1)`;
* `|∑ᵢ (∇_{eᵢ}R₂)(eⱼ, eᵢ) β| ≤ c q (|∇α| + |∇β| + 1)`.

If `32 P q ≤ r` for `P = (1 + n)² (1 + c)²`, then `S = |∇α|² + |∇β|²` satisfies at `x`

`S ≤ (4 / r) Δ S + 128 P² (q / r)²`. -/
theorem innerCovariantDerivative_add_le_mul_laplaceBeltrami_add
    [ContMDiffCovariantDerivative cov₂ ∞] (hcov₁ : cov₁.IsMetricCompatible)
    (hcov₂ : cov₂.IsMetricCompatible) (hα : CMDiff ∞ (T% α)) (hβ : CMDiff ∞ (T% β))
    (h𝔞 : CMDiff ∞ (T% 𝔞)) (h𝔟 : CMDiff ∞ (T% 𝔟))
    (heqα : ∀ y, cov₁.roughLaplacian (∇ᵀ) α y =
      (r / 4 * (1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2)) • α y + 𝔞 y)
    (heqβ : ∀ y, cov₂.roughLaplacian (∇ᵀ) β y +
      (r / 4 * (1 + ‖α y‖ ^ 2 + ‖β y‖ ^ 2)) • β y = 𝔟 y)
    {x : M} {c q : ℝ} (hc : 0 ≤ c) (hq : 1 ≤ q)
    (hqr : 32 * ((1 + finrank ℝ E) ^ 2 * (1 + c) ^ 2) * q ≤ r)
    (hα₁ : r * |1 - ‖α x‖ ^ 2| ≤ q) (hβ₁ : r * ‖β x‖ ≤ q)
    (h𝔞₁ : ‖cov₁ 𝔞 x‖ ≤ c * (√(∑ i, ∑ j, ‖cov₂.secondCovariantDerivative (∇ᵀ) β x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I x) j)‖ ^ 2) +
      √(cov₁.innerCovariantDerivative α α x) + √(cov₂.innerCovariantDerivative β β x) + 1))
    (h𝔟₁ : ‖cov₂ 𝔟 x‖ ≤ c * (√(∑ i, ∑ j, ‖cov₁.secondCovariantDerivative (∇ᵀ) α x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I x) j)‖ ^ 2) +
      √(cov₁.innerCovariantDerivative α α x) + √(cov₂.innerCovariantDerivative β β x) + 1))
    (hR₁ : ∀ u v s, ‖cov₁.curvatureTensor x u v s‖ ≤ q * ‖u‖ * ‖v‖ * ‖s‖)
    (hR₂ : ∀ u v s, ‖cov₂.curvatureTensor x u v s‖ ≤ q * ‖u‖ * ‖v‖ * ‖s‖)
    (hRT : ∀ u v w, ‖(∇ᵀ).curvatureTensor x u v w‖ ≤ c * ‖u‖ * ‖v‖ * ‖w‖)
    {e : V₁ x}
    (he : ∀ v, ⟪α x, cov₁ α x v⟫ ^ 2 + ⟪e, cov₁ α x v⟫ ^ 2 = ‖α x‖ ^ 2 * ‖cov₁ α x v‖ ^ 2)
    (hD₁ : ∀ j, ‖∑ i, cov₁.derivCurvatureTensor (∇ᵀ) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) (stdOrthonormalBasis ℝ (TangentSpace I x) j)
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) (α x) +
          (r / 2 * ⟪e, cov₁ α x (stdOrthonormalBasis ℝ (TangentSpace I x) j)⟫) • e‖ ≤
      c * q * (√(cov₁.innerCovariantDerivative α α x) + √(cov₂.innerCovariantDerivative β β x) + 1))
    (hD₂ : ∀ j, ‖∑ i, cov₂.derivCurvatureTensor (∇ᵀ) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) (stdOrthonormalBasis ℝ (TangentSpace I x) j)
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) (β x)‖ ≤
      c * q *
        (√(cov₁.innerCovariantDerivative α α x) + √(cov₂.innerCovariantDerivative β β x) + 1)) :
    cov₁.innerCovariantDerivative α α x + cov₂.innerCovariantDerivative β β x ≤
      4 / r * laplaceBeltrami I
        (cov₁.innerCovariantDerivative α α + cov₂.innerCovariantDerivative β β) x +
        128 * ((1 + finrank ℝ E) ^ 2 * (1 + c) ^ 2) ^ 2 * (q / r) ^ 2 := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hqr
  have h₁ :=
    neg_laplaceBeltrami_innerCovariantDerivative_self_div_two_add_sum_inner_le_of_roughLaplacian_eq
      hcov₁ hcov₂ hα hβ h𝔞 heqα hr.le x b
      (T := fun j ↦ -((r / 2 * ⟪e, cov₁ α x (b j)⟫) • e)) hR₁ hRT
      (by simpa only [sub_neg_eq_add] using hD₁) fun j ↦
        ((cov₁ 𝔞 x).le_opNorm (b j)).trans (by rw [b.orthonormal.1 j, mul_one])
  have heqβ' (y : M) : cov₂.roughLaplacian (∇ᵀ) β y =
      (r / 4 * (-1 - ‖β y‖ ^ 2 - ‖α y‖ ^ 2)) • β y + 𝔟 y := by
    rw [← heqβ y]
    module
  have h₂ :=
    neg_laplaceBeltrami_innerCovariantDerivative_self_div_two_add_sum_inner_le_of_roughLaplacian_eq
      hcov₂ hcov₁ hβ hα h𝔟 heqβ' hr.le x b (T := 0) hR₂ hRT
      (by simpa only [Pi.zero_apply, sub_zero] using hD₂) fun j ↦
        ((cov₂ 𝔟 x).le_opNorm (b j)).trans (by rw [b.orthonormal.1 j, mul_one])
  have hX := Real.sq_sqrt (show 0 ≤ ∑ i, ∑ j,
    ‖cov₁.secondCovariantDerivative (∇ᵀ) α x (b i) (b j)‖ ^ 2 by positivity)
  have hY := Real.sq_sqrt (show 0 ≤ ∑ i, ∑ j,
    ‖cov₂.secondCovariantDerivative (∇ᵀ) β x (b i) (b j)‖ ^ 2 by positivity)
  -- On the line, the signed terms add up to `(r / 2) |α|² |∇α|²`.
  have hline : r / 2 * ∑ j, ⟪α x, cov₁ α x (b j)⟫ ^ 2 -
      ∑ j, ⟪-((r / 2 * ⟪e, cov₁ α x (b j)⟫) • e), cov₁ α x (b j)⟫ =
        r / 2 * ‖α x‖ ^ 2 * √(cov₁.innerCovariantDerivative α α x) ^ 2 := by
    rw [Real.sq_sqrt (cov₁.innerCovariantDerivative_self_nonneg α x),
      cov₁.innerCovariantDerivative_eq_sum α α x b, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linear_combination r / 2 * he (b j)
  rw [← hX] at h₁
  rw [← hY] at h₂
  simp only [Fintype.card_fin, finrank_tangentSpace, Pi.zero_apply, inner_zero_left,
    Finset.sum_const_zero, sub_zero] at h₁ h₂
  have hA₂ := Real.sq_sqrt (cov₁.innerCovariantDerivative_self_nonneg α x)
  have hG₂ := Real.sq_sqrt (cov₂.innerCovariantDerivative_self_nonneg β x)
  rw [laplaceBeltrami_add I ((cov₁.contMDiff_innerCovariantDerivative hα hα).of_le (by simp))
    ((cov₂.contMDiff_innerCovariantDerivative hβ hβ).of_le (by simp)), ← hA₂, ← hG₂]
  set A := √(cov₁.innerCovariantDerivative α α x)
  set G := √(cov₂.innerCovariantDerivative β β x)
  set X := √(∑ i, ∑ j, ‖cov₁.secondCovariantDerivative (∇ᵀ) α x (b i) (b j)‖ ^ 2)
  set Y := √(∑ i, ∑ j, ‖cov₂.secondCovariantDerivative (∇ᵀ) β x (b i) (b j)‖ ^ 2)
  have hsq : 0 ≤ r / 2 * ∑ j, ⟪β x, cov₂ β x (b j)⟫ ^ 2 := by positivity
  have h₁' := (add_sub_assoc _ _ _).symm.trans_le h₁
  rw [hline] at h₁'
  exact (add_sq_le_of_differentiated (Nat.cast_nonneg _) hc hq hqr (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (norm_nonneg (β x)) hα₁ hβ₁ h𝔞₁ h𝔟₁ h₁'
    (le_trans (le_add_of_nonneg_right hsq) h₂)).trans_eq (by ring)

end TauCeti.SeibergWitten

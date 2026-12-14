/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.System
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace

/-!
# First-order bounds on the remainders of Taubes's projected system

Taubes's projected Ginzburg–Landau system for a large-parameter Seiberg–Witten solution
`χ = φ + β`, split by a smooth field `P` of orthogonal projections,

`∇ᴾ*∇ᴾφ = (r / 4) (1 - |φ|² - |β|²) φ + 𝔞`,   `∇ᴾ*∇ᴾβ + (r / 4) (1 + |φ|² + |β|²) β = 𝔟`,

has remainders `𝔞` and `𝔟` of order zero in the other component
(`TauCeti.SeibergWitten.norm_roughLaplacian_projected_sub_smul_le_canonical`,
`TauCeti.SeibergWitten.norm_roughLaplacian_projected_add_smul_le_complement`). Taubes's gradient
bound
(`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`)
also assumes bounds on their first derivatives, of the form
`|∇ᴾ𝔞| ≤ c (|∇ᴾ²β| + |∇ᴾφ| + |∇ᴾβ| + 1)` and `|∇ᴾ𝔟| ≤ c (|∇ᴾ²φ| + |∇ᴾφ| + |∇ᴾβ| + 1)`. This
file proves the bounds

`|∇ᴾ𝔞| ≤ c (|∇ᴾ²β| + |∇ᴾφ| + |∇ᴾβ| + |φ| + |β|)`,
`|∇ᴾ𝔟| ≤ c (|∇ᴾ²φ| + |∇ᴾφ| + |∇ᴾβ| + |φ| + |β|)`,

with `c` independent of `r` and of the solution, which give the hypotheses of the gradient bound
once `|φ|` and `|β|` are bounded. They hold when the vector
equation `∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ρ = 0` holds everywhere
(`TauCeti.SeibergWitten.norm_projected_roughLaplacian_projected_sub_smul_le_canonical`,
`TauCeti.SeibergWitten.norm_projected_roughLaplacian_projected_add_smul_le_complement`). The
constant is `c = 50 (n + 1) (1 + c₁ + c₂ + c₃ + c₄ + K + K₁)³`, where `n` is the dimension of the
manifold and, at the point considered, `|∇P| ≤ c₁`, `|∇∇P| ≤ c₂`, `|∇*∇P| ≤ c₃`, `|∇(∇*∇P)| ≤ c₄`,
`|ρ| ≤ K |χ|` and `|∇ρ| ≤ K₁ (|∇ᴾφ| + |∇ᴾβ| + |φ| + |β|)`. Here `|∇ᴾ²β|` is the Hilbert–Schmidt
norm `(∑ᵢⱼ |∇ᴾ²β(eᵢ, eⱼ)|²)^(1/2)` and `|∇ᴾφ|` that of `∇ᴾφ`, as in the gradient bound, and
`|∇ᴾ𝔞|` is the operator norm.

**Why the parameter drops out.** Differentiating the equation of `φ` directly brings in
`∇((r / 4) (1 - |φ|² - |β|²) φ)`, of size `r`. Instead, the explicit form of the remainder
(`TauCeti.SeibergWitten.roughLaplacian_projected_sub_smul_eq_canonical`),

`𝔞 = (∇*∇P) β - 2 ∑ᵢ (∇ᵢP)(∇ᴾᵢβ) + 2 ∑ᵢ (∇ᵢP)(∇ᵢP) β - P ρ - ∑ᵢ P (∇ᵢP)(∇ᵢP) φ`,

involves `r` nowhere, and it holds at every point. Each term is differentiated by the Leibniz
rule (`CovariantDerivative.norm_covariantDerivative_clm_apply_le`). The sums over an orthonormal
basis are metric traces of bilinear maps such as `(u, w) ↦ (∇_u P)(∇ᴾ_w β)`, which covariant
differentiation commutes with, so their derivatives are the traces of
`(u, w) ↦ (∇_v∇P)(u)(∇ᴾ_w β) + (∇_u P)(∇_v∇ᴾβ)(w)` and its analogues
(in the namespace `CovariantDerivative`,
`IsMetricCompatible.norm_covariantDerivative_metricTrace_compl₂_le` and
`IsMetricCompatible.norm_covariantDerivative_metricTrace_compl₂_flip_le`).
The second derivative of `β` enters only through the first of these, and the passage between `∇`
and `∇ᴾ = ∇ + (∇P)(1 - 2P)` costs `3 |∇P|`
(`CovariantDerivative.norm_hom_apply_sub_two_smul_le`,
`CovariantDerivative.norm_apply_le_sqrt_innerCovariantDerivative_projected_add`). The remainder
of the complementary component is the same expression for the complementary projection `1 - P`,
with the roles of `φ` and `β` exchanged
(`TauCeti.SeibergWitten.roughLaplacian_projected_add_smul_eq_complement`).

## Main results

* `TauCeti.SeibergWitten.norm_projected_roughLaplacian_projected_sub_smul_le_canonical`: the bound
  on `∇ᴾ𝔞`.
* `TauCeti.SeibergWitten.norm_projected_roughLaplacian_projected_add_smul_le_complement`: the bound
  on `∇ᴾ𝔟`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, *The Seiberg–Witten equations and the Weinstein conjecture*, Geom. Topol. 11
  (2007), 2117–2202, Section 2.
-/

public section

open Bundle CovariantDerivative FiberBundle Module
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  {P : Π x : M, V x →L[ℝ] V x}

/-! ### Arithmetic -/

/-- The arithmetic collecting the six contributions to the derivative of a remainder into
`50 (n + 1) Λ³ S w`, for constants dominated by `Λ ≥ 1 + c₁ + c₂ + c₃ + c₄ + K + K₁` and norms at
most `S`. The component whose second derivative enters has norm `m₁` and first derivative `d₁`;
the other has `m₂` and `d₂`. -/
private theorem remainder_derivative_arith
    {n Λ S c₁ c₂ c₃ c₄ K K₁ h d₁ d₂ m₁ m₂ w y₁ y₂ y₃ y₄ y₅ z : ℝ}
    (hn : 0 ≤ n) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hK : 0 ≤ K)
    (hK₁ : 0 ≤ K₁) (hΛ : 1 + c₁ + c₂ + c₃ + c₄ + K + K₁ ≤ Λ) (hh : 0 ≤ h) (hd₁ : 0 ≤ d₁)
    (hd₂ : 0 ≤ d₂) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hS : h + d₁ + d₂ + m₁ + m₂ ≤ S) (hw : 0 ≤ w)
    (h₁ : y₁ ≤ (c₄ * m₁ + c₃ * (d₁ + 3 * c₁ * m₁)) * w)
    (h₂ : y₂ ≤ n * (c₂ * d₁ + c₁ * (h + 3 * c₁ * d₁)) * w)
    (h₃ : y₃ ≤ n * (2 * c₁ * c₂ * m₁ + c₁ ^ 2 * (d₁ + 3 * c₁ * m₁)) * w)
    (h₄ : y₄ ≤ c₁ * w * (K * (m₁ + m₂)) + 2 * (K₁ * (d₁ + d₂ + m₁ + m₂) * w))
    (h₅ : y₅ ≤ c₁ * w * (n * (c₁ ^ 2 * m₂)) +
      2 * (n * (2 * c₁ * c₂ * m₂ + c₁ ^ 2 * (d₂ + 3 * c₁ * m₂)) * w))
    (h₆ : z ≤ 3 * c₁ * w * ((2 * n * c₁ + 2 * n * c₁ ^ 2 + c₃ + K) * (d₁ + m₁ + m₂))) :
    y₁ + 2 * y₂ + 2 * y₃ + y₄ + y₅ + z ≤ 50 * (n + 1) * Λ ^ 3 * S * w := by
  obtain ⟨hΛ₀, l₁, l₂, l₃, l₄, lK, lK₁⟩ : 1 ≤ Λ ∧ c₁ ≤ Λ ∧ c₂ ≤ Λ ∧ c₃ ≤ Λ ∧ c₄ ≤ Λ ∧ K ≤ Λ ∧
      K₁ ≤ Λ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨sh, s₁, s₂, t₁, t₂, u₁, u₂, u₃⟩ : h ≤ S ∧ d₁ ≤ S ∧ d₂ ≤ S ∧ m₁ ≤ S ∧ m₂ ≤ S ∧
      m₁ + m₂ ≤ S ∧ d₁ + d₂ + m₁ + m₂ ≤ S ∧ d₁ + m₁ + m₂ ≤ S := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hS0 : 0 ≤ S := hh.trans sh
  -- Replace every constant by `Λ` and every norm by `S`.
  have g₁ : y₁ ≤ (Λ * S + Λ * (S + 3 * Λ * S)) * w := h₁.trans (by gcongr)
  have g₂ : y₂ ≤ n * (Λ * S + Λ * (S + 3 * Λ * S)) * w := h₂.trans (by gcongr)
  have g₃ : y₃ ≤ n * (2 * Λ * Λ * S + Λ ^ 2 * (S + 3 * Λ * S)) * w := h₃.trans (by gcongr)
  have g₄ : y₄ ≤ Λ * w * (Λ * S) + 2 * (Λ * S * w) := h₄.trans (by gcongr)
  have g₅ : y₅ ≤ Λ * w * (n * (Λ ^ 2 * S)) +
      2 * (n * (2 * Λ * Λ * S + Λ ^ 2 * (S + 3 * Λ * S)) * w) := by
    refine h₅.trans (add_le_add (by gcongr) ?_)
    gcongr
  have g₆ : z ≤ 3 * Λ * w * ((2 * n * Λ + 2 * n * Λ ^ 2 + Λ + Λ) * S) := h₆.trans (by gcongr)
  -- Powers of `Λ ≥ 1` are dominated by `Λ³`.
  have hΛ₁ : Λ ≤ Λ ^ 3 := by nlinarith
  have hΛ₂ : Λ ^ 2 ≤ Λ ^ 3 := by nlinarith
  have e₁ : Λ * S * w ≤ Λ ^ 3 * S * w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ₁ hS0) hw
  have e₂ : Λ ^ 2 * S * w ≤ Λ ^ 3 * S * w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ₂ hS0) hw
  have f₁ := mul_le_mul_of_nonneg_left e₁ hn
  have f₂ := mul_le_mul_of_nonneg_left e₂ hn
  have f₃ : 0 ≤ n * (Λ ^ 3 * S * w) := by positivity
  have f₄ : 0 ≤ Λ ^ 3 * S * w := by positivity
  have r₁ : (Λ * S + Λ * (S + 3 * Λ * S)) * w = 2 * (Λ * S * w) + 3 * (Λ ^ 2 * S * w) := by ring
  have r₂ : n * (Λ * S + Λ * (S + 3 * Λ * S)) * w =
      2 * (n * (Λ * S * w)) + 3 * (n * (Λ ^ 2 * S * w)) := by ring
  have r₃ : n * (2 * Λ * Λ * S + Λ ^ 2 * (S + 3 * Λ * S)) * w =
      3 * (n * (Λ ^ 2 * S * w)) + 3 * (n * (Λ ^ 3 * S * w)) := by ring
  have r₄ : Λ * w * (Λ * S) + 2 * (Λ * S * w) = Λ ^ 2 * S * w + 2 * (Λ * S * w) := by ring
  have r₅ : Λ * w * (n * (Λ ^ 2 * S)) + 2 * (n * (2 * Λ * Λ * S + Λ ^ 2 * (S + 3 * Λ * S)) * w) =
      n * (Λ ^ 3 * S * w) + 6 * (n * (Λ ^ 2 * S * w)) + 6 * (n * (Λ ^ 3 * S * w)) := by ring
  have r₆ : 3 * Λ * w * ((2 * n * Λ + 2 * n * Λ ^ 2 + Λ + Λ) * S) =
      6 * (n * (Λ ^ 2 * S * w)) + 6 * (n * (Λ ^ 3 * S * w)) + 6 * (Λ ^ 2 * S * w) := by ring
  have r₇ : 50 * (n + 1) * Λ ^ 3 * S * w = 50 * (n * (Λ ^ 3 * S * w)) + 50 * (Λ ^ 3 * S * w) := by
    ring
  rw [r₇]
  rw [r₁] at g₁
  rw [r₂] at g₂
  rw [r₃] at g₃
  rw [r₄] at g₄
  rw [r₅] at g₅
  rw [r₆] at g₆
  linarith

/-- The triangle inequality for the combination `a - 2 b + 2 c - d - e` in which the remainders
appear. -/
private theorem norm_combination_le {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (a b c d e : N) :
    ‖a - (2 : ℝ) • b + (2 : ℝ) • c - d - e‖ ≤ ‖a‖ + 2 * ‖b‖ + 2 * ‖c‖ + ‖d‖ + ‖e‖ := by
  have n₂ := norm_sub_le (a - (2 : ℝ) • b + (2 : ℝ) • c - d) e
  have n₃ := norm_sub_le (a - (2 : ℝ) • b + (2 : ℝ) • c) d
  have n₄ := norm_add_le (a - (2 : ℝ) • b) ((2 : ℝ) • c)
  have n₅ := norm_sub_le a ((2 : ℝ) • b)
  simp only [norm_smul, Real.norm_two] at n₄ n₅
  linarith

/-! ### Term-by-term bounds -/

section Terms

variable (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  {c₁ : ℝ} {x : M} (hP₁ : ‖cov.hom cov P x‖ ≤ c₁)

include hP hP₁ in
/-- **The traced term `∑ᵢ (∇ᵢP)(∇ᴾᵢs)`.** For a smooth section `s`, the section
`tr_g ((∇P) ∘ ∇ᴾs)` is differentiable at `x`, and its derivative along `v` is at most
`n (c₂ |∇ᴾs| + c₁ (|∇ᴾ²s| + 3 c₁ |∇ᴾs|)) ‖v‖`, where `‖(∇_u ∇P)(w)‖ ≤ c₂ ‖u‖ ‖w‖` and `|∇ᴾ²s|` is
the Hilbert–Schmidt norm of the second covariant derivative for `∇ᴾ`. -/
private theorem norm_covariantDerivative_metricTrace_compl₂_projected_le
    (hcovT : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) covT)
    (hPP : ∀ u, P x (P x u) = P x u) (hPadj : ∀ u w : V x, ⟪P x u, w⟫ = ⟪u, P x w⟫)
    {s : Π y : M, V y} (hs : CMDiff ∞ (T% s)) {c₂ : ℝ}
    (hP₂ : ∀ u w, ‖covT.hom (cov.hom cov) (cov.hom cov P) x u w‖ ≤ c₂ * ‖u‖ * ‖w‖)
    (v : TangentSpace I x) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    MDiffAt (T% fun y ↦ LinearMap.BilinMap.metricTrace
        ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
          (cov.projected P s y : TangentSpace I y →ₗ[ℝ] V y))) x ∧
      ‖cov (fun y ↦ LinearMap.BilinMap.metricTrace
          ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
            (cov.projected P s y : TangentSpace I y →ₗ[ℝ] V y))) x v‖ ≤
        finrank ℝ E * (c₂ * √((cov.projected P).innerCovariantDerivative s s x) +
          c₁ * (√(∑ i, ∑ j, ‖(cov.projected P).secondCovariantDerivative covT s x
              (stdOrthonormalBasis ℝ (TangentSpace I x) i)
              (stdOrthonormalBasis ℝ (TangentSpace I x) j)‖ ^ 2) +
            3 * c₁ * √((cov.projected P).innerCovariantDerivative s s x))) * ‖v‖ := by
  have := ContMDiffCovariantDerivative.projected cov hP
  set Q := cov.projected P
  set e := stdOrthonormalBasis ℝ (TangentSpace I x)
  set b := √(Q.innerCovariantDerivative s s x)
  set h := √(∑ i, ∑ j, ‖Q.secondCovariantDerivative covT s x (e i) (e j)‖ ^ 2)
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  have hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z →L[ℝ] V z) y (cov.hom cov P y)) x :=
    ((cov.hom cov).contMDiff_covariantDerivative (n := ∞) (by simpa using hP) x).mdifferentiableAt
      (by simp)
  have hS : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (Q s y)) x :=
    (Q.contMDiff_covariantDerivative (n := ∞) (by simpa using hs) x).mdifferentiableAt (by simp)
  -- `∇` and `∇ᴾ` differ on `∇ᴾs` by `(∇P)(1 - 2P)`, and `∇ᴾ(∇ᴾs)` is the second derivative.
  have hrel (w : TangentSpace I x) : covT.hom cov (Q s) x v w =
      Q.secondCovariantDerivative covT s x v w -
        (cov.hom cov P x v (Q s x w) - (2 : ℝ) • cov.hom cov P x v (P x (Q s x w))) := by
    rw [Q.secondCovariantDerivative_eq_toLinearMap₁₂_hom covT hs x,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      hom_apply_eq_extend covT cov hS v w, hom_apply_eq_extend covT Q hS v w,
      cov.projected_apply (P := P) (fun y ↦ Q s y (extend E w y)) x v]
    simp only [extend_apply_self]
    abel
  have hb (i) : ‖covT.hom cov (Q s) x v (e i)‖ ≤ (h + 3 * c₁ * b) * ‖v‖ := by
    have h₁ : ‖Q.secondCovariantDerivative covT s x v (e i)‖ ≤ ‖v‖ * h := by
      simpa only [e.orthonormal.1 i, mul_one] using
        LinearMap.norm_apply_apply_le_mul_mul_sqrt_sum_sum_sq_orthonormalBasis
          (Q.secondCovariantDerivative covT s x) e e v (e i)
    have h₂ : ‖cov.hom cov P x v (Q s x (e i)) - (2 : ℝ) • cov.hom cov P x v (P x (Q s x (e i)))‖ ≤
        3 * c₁ * ‖v‖ * b := by
      have := Q.norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative s x e i
      exact (cov.norm_hom_apply_sub_two_smul_le hPP hPadj v _).trans (by gcongr)
    rw [hrel]
    calc _ ≤ ‖v‖ * h + 3 * c₁ * ‖v‖ * b := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
      _ = _ := by ring
  refine ⟨hA.metricTrace_compl₂ hS,
    (hcovT.norm_covariantDerivative_metricTrace_compl₂_le hA hS hP₂ v e
      (fun i ↦ Q.norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative s x e i) hb).trans
      ?_⟩
  calc _ ≤ finrank ℝ E * (c₂ * ‖v‖ * b + c₁ * ((h + 3 * c₁ * b) * ‖v‖)) := by gcongr
    _ = _ := by ring

include hP₁ in
/-- **The traced term `∑ᵢ (∇ᵢP)(∇ᵢP) s`.** For a smooth section `s`, the section
`tr_g ((∇P) ∘ (∇P)) s` is differentiable at `x`, its value has norm at most `n c₁² ‖s‖`, and its
derivative along `v` is at most `n (2 c₁ c₂ ‖s‖ + c₁² (|∇ᴾs| + 3 c₁ ‖s‖)) ‖v‖`. -/
private theorem norm_covariantDerivative_metricTrace_compl₂_flip_projected_le
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hcovT : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) covT)
    (hPP : ∀ u, P x (P x u) = P x u) (hPadj : ∀ u w : V x, ⟪P x u, w⟫ = ⟪u, P x w⟫)
    {s : Π y : M, V y} (hs : CMDiff ∞ (T% s)) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hP₂ : ∀ u w, ‖covT.hom (cov.hom cov) (cov.hom cov P) x u w‖ ≤ c₂ * ‖u‖ * ‖w‖)
    (v : TangentSpace I x) :
    MDiffAt (T% fun y ↦ LinearMap.BilinMap.metricTrace
        ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
          ((cov.hom cov P y).flip (s y) : TangentSpace I y →ₗ[ℝ] V y))) x ∧
      ‖LinearMap.BilinMap.metricTrace
          ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P x)).compl₂
            ((cov.hom cov P x).flip (s x) : TangentSpace I x →ₗ[ℝ] V x))‖ ≤
        finrank ℝ E * (c₁ ^ 2 * ‖s x‖) ∧
      ‖cov (fun y ↦ LinearMap.BilinMap.metricTrace
          ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
            ((cov.hom cov P y).flip (s y) : TangentSpace I y →ₗ[ℝ] V y))) x v‖ ≤
        finrank ℝ E * (2 * c₁ * c₂ * ‖s x‖ + c₁ ^ 2 *
          (√((cov.projected P).innerCovariantDerivative s s x) + 3 * c₁ * ‖s x‖)) * ‖v‖ := by
  set e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z →L[ℝ] V z) y (cov.hom cov P y)) x :=
    ((cov.hom cov).contMDiff_covariantDerivative (n := ∞) (by simpa using hP) x).mdifferentiableAt
      (by simp)
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  have hs' : MDiffAt (T% s) x := (hs x).mdifferentiableAt (by simp)
  refine ⟨hA.metricTrace_compl₂_flip hs', LinearMap.BilinMap.norm_metricTrace_le _ e fun i ↦ ?_,
    (hcovT.norm_covariantDerivative_metricTrace_compl₂_flip_le hA hs' hP₂ v).trans ?_⟩
  · simp only [LinearMap.compl₂_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply]
    have hAe (w : V x) : ‖cov.hom cov P x (e i) w‖ ≤ c₁ * ‖w‖ :=
      ((cov.hom cov P x).norm_apply_orthonormalBasis_apply_le e i w).trans (by gcongr)
    calc _ ≤ c₁ * ‖cov.hom cov P x (e i) (s x)‖ := hAe _
      _ ≤ c₁ * (c₁ * ‖s x‖) := by gcongr; exact hAe _
      _ = _ := by ring
  · have h₁ : ‖cov s x v‖ ≤
        (√((cov.projected P).innerCovariantDerivative s s x) + 3 * c₁ * ‖s x‖) * ‖v‖ :=
      (cov.norm_apply_le_sqrt_innerCovariantDerivative_projected_add hPP hPadj s v).trans
        (by gcongr)
    calc _ ≤ finrank ℝ E * (2 * c₂ * c₁ * ‖v‖ * ‖s x‖ + c₁ ^ 2 *
          ((√((cov.projected P).innerCovariantDerivative s s x) + 3 * c₁ * ‖s x‖) * ‖v‖)) := by
          gcongr
      _ = _ := by ring

include hP₁ in
/-- **The term `(∇*∇P) s`**: `‖∇_v ((∇*∇P) s)‖ ≤ (c₄ ‖s‖ + c₃ (|∇ᴾs| + 3 c₁ ‖s‖)) ‖v‖`. -/
private theorem norm_covariantDerivative_roughLaplacian_apply_le
    [ContMDiffCovariantDerivative covT ∞] {c₃ c₄ : ℝ} (hPP : ∀ u, P x (P x u) = P x u)
    (hPadj : ∀ u w : V x, ⟪P x u, w⟫ = ⟪u, P x w⟫)
    (hP₃ : ‖(cov.hom cov).roughLaplacian covT P x‖ ≤ c₃)
    (hP₄ : ‖cov.hom cov ((cov.hom cov).roughLaplacian covT P) x‖ ≤ c₄) {s : Π y : M, V y}
    (hs : MDiffAt (T% s) x) (v : TangentSpace I x) :
    MDiffAt (T% fun y ↦ (cov.hom cov).roughLaplacian covT P y (s y)) x ∧
      ‖cov (fun y ↦ (cov.hom cov).roughLaplacian covT P y (s y)) x v‖ ≤
        (c₄ * ‖s x‖ + c₃ * (√((cov.projected P).innerCovariantDerivative s s x) +
          3 * c₁ * ‖s x‖)) * ‖v‖ := by
  have hL : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y
      ((cov.hom cov).roughLaplacian covT P y)) x :=
    ((cov.hom cov).contMDiff_roughLaplacian covT P x).mdifferentiableAt (by simp)
  have hc₃ : 0 ≤ c₃ := (norm_nonneg _).trans hP₃
  have h₁ : ‖cov.hom cov ((cov.hom cov).roughLaplacian covT P) x v‖ ≤ c₄ * ‖v‖ :=
    ((cov.hom cov ((cov.hom cov).roughLaplacian covT P) x).le_opNorm v).trans (by gcongr)
  have h₂ : ‖cov s x v‖ ≤
      (√((cov.projected P).innerCovariantDerivative s s x) + 3 * c₁ * ‖s x‖) * ‖v‖ :=
    (cov.norm_apply_le_sqrt_innerCovariantDerivative_projected_add hPP hPadj s v).trans
      (by gcongr)
  refine ⟨hL.clm_bundle_apply hs, (norm_covariantDerivative_clm_apply_le cov cov hL hs v).trans ?_⟩
  calc _ ≤ c₄ * ‖v‖ * ‖s x‖ + c₃ * ((√((cov.projected P).innerCovariantDerivative s s x) +
        3 * c₁ * ‖s x‖) * ‖v‖) := by gcongr
    _ = _ := by ring

end Terms

/-! ### The derivatives of the remainders -/

section Main

variable [ContMDiffCovariantDerivative covT ∞] {φ β ρ : Π x : M, V x} {r c₁ c₂ c₃ c₄ K K₁ : ℝ}

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ContMDiffCovariantDerivative cov ∞] in
/-- **The projected derivative of a combination of five sections.** If
`σ = f₁ - 2 f₂ + 2 f₃ - f₄ - f₅` with each `fᵢ` differentiable at `x`, then
`‖∇ᴾ_v σ‖ ≤ ‖∇_v f₁‖ + 2 ‖∇_v f₂‖ + 2 ‖∇_v f₃‖ + ‖∇_v f₄‖ + ‖∇_v f₅‖ + 3 c₁ ‖v‖ ‖σ‖`. -/
private theorem norm_projected_apply_le_of_eq {x : M} (hP₁ : ‖cov.hom cov P x‖ ≤ c₁)
    {σ f₁ f₂ f₃ f₄ f₅ : Π y : M, V y} (hσ : σ = f₁ - (2 : ℝ) • f₂ + (2 : ℝ) • f₃ - f₄ - f₅)
    (h₁ : MDiffAt (T% f₁) x) (h₂ : MDiffAt (T% f₂) x) (h₃ : MDiffAt (T% f₃) x)
    (h₄ : MDiffAt (T% f₄) x) (h₅ : MDiffAt (T% f₅) x) (hPP : ∀ u, P x (P x u) = P x u)
    (hPadj : ∀ u w : V x, ⟪P x u, w⟫ = ⟪u, P x w⟫) (v : TangentSpace I x) :
    ‖cov.projected P σ x v‖ ≤ ‖cov f₁ x v‖ + 2 * ‖cov f₂ x v‖ + 2 * ‖cov f₃ x v‖ +
      ‖cov f₄ x v‖ + ‖cov f₅ x v‖ + 3 * c₁ * ‖v‖ * ‖σ x‖ := by
  have h₁₂ := mdifferentiableAt_sub_section h₁ (h₂.smul_const_section (a := (2 : ℝ)))
  have h₁₂₃ := mdifferentiableAt_add_section h₁₂ (h₃.smul_const_section (a := (2 : ℝ)))
  have h₁₂₃₄ := mdifferentiableAt_sub_section h₁₂₃ h₄
  have hcov : cov σ x v = cov f₁ x v - (2 : ℝ) • cov f₂ x v + (2 : ℝ) • cov f₃ x v -
      cov f₄ x v - cov f₅ x v := by
    subst hσ
    rw [cov.isCovariantDerivativeOnUniv.sub h₁₂₃₄ h₅, cov.isCovariantDerivativeOnUniv.sub h₁₂₃ h₄,
      cov.isCovariantDerivativeOnUniv.add h₁₂ (h₃.smul_const_section (a := (2 : ℝ))),
      cov.isCovariantDerivativeOnUniv.sub h₁ (h₂.smul_const_section (a := (2 : ℝ))),
      cov.isCovariantDerivativeOnUniv.smul_const (2 : ℝ) h₂,
      cov.isCovariantDerivativeOnUniv.smul_const (2 : ℝ) h₃]
    simp only [sub_apply, add_apply, smul_apply]
  -- `∇ᴾ = ∇ + (∇P)(1 - 2P)`.
  have hsplit : cov.projected P σ x v = cov σ x v +
      (cov.hom cov P x v (σ x) - (2 : ℝ) • cov.hom cov P x v (P x (σ x))) := by
    rw [cov.projected_apply (P := P)]
    abel
  rw [hsplit, hcov]
  exact (norm_add_le _ _).trans (add_le_add (norm_combination_le _ _ _ _ _)
    ((cov.norm_hom_apply_sub_two_smul_le hPP hPadj v (σ x)).trans (by gcongr)))

variable (cov P) in
/-- **The terms shared by the two remainders.** For sections `σ` and `τ`, where `σ` is the
component whose second derivative enters the remainder, bounds on the derivatives along `v` at `x`
of `(∇*∇P) σ`, `tr_g ((∇P) ∘ ∇ᴾσ)`, `tr_g ((∇P) ∘ (∇P)) σ`, `tr_g ((∇P) ∘ (∇P)) τ`, its projection
by `P`, and of the forcing `ρ` and `P ρ`, through the constants and the norms of `σ`, `τ` and their
projected derivatives, together with the differentiability of the traced terms. -/
private structure RemainderTermBounds [ContMDiffCovariantDerivative (cov.projected P) ∞]
    (σ τ ρ : Π y : M, V y) (x : M) (v : TangentSpace I x) (c₁ c₂ c₃ c₄ K K₁ : ℝ) : Prop where
  /-- `(∇*∇P) σ` is differentiable at `x`. -/
  mdiff_roughLaplacian : MDiffAt (T% fun y ↦ (cov.hom cov).roughLaplacian covT P y (σ y)) x
  /-- The derivative of `(∇*∇P) σ`. -/
  norm_roughLaplacian : ‖cov (fun y ↦ (cov.hom cov).roughLaplacian covT P y (σ y)) x v‖ ≤
    (c₄ * ‖σ x‖ + c₃ * (√((cov.projected P).innerCovariantDerivative σ σ x) +
      3 * c₁ * ‖σ x‖)) * ‖v‖
  /-- `tr_g ((∇P) ∘ ∇ᴾσ)` is differentiable at `x`. -/
  mdiff_trace_projected : MDiffAt (T% fun y ↦ LinearMap.BilinMap.metricTrace
    ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
      (cov.projected P σ y : TangentSpace I y →ₗ[ℝ] V y))) x
  /-- The derivative of `tr_g ((∇P) ∘ ∇ᴾσ)`, the only term involving the second derivative of
  `σ`. -/
  norm_trace_projected : ‖cov (fun y ↦ LinearMap.BilinMap.metricTrace
      ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
        (cov.projected P σ y : TangentSpace I y →ₗ[ℝ] V y))) x v‖ ≤
    finrank ℝ E * (c₂ * √((cov.projected P).innerCovariantDerivative σ σ x) +
      c₁ * (√(∑ i, ∑ j, ‖(cov.projected P).secondCovariantDerivative covT σ x
          (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) j)‖ ^ 2) +
        3 * c₁ * √((cov.projected P).innerCovariantDerivative σ σ x))) * ‖v‖
  /-- `tr_g ((∇P) ∘ (∇P)) σ` is differentiable at `x`. -/
  mdiff_trace_self : MDiffAt (T% fun y ↦ LinearMap.BilinMap.metricTrace
    ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
      ((cov.hom cov P y).flip (σ y) : TangentSpace I y →ₗ[ℝ] V y))) x
  /-- The derivative of `tr_g ((∇P) ∘ (∇P)) σ`. -/
  norm_trace_self : ‖cov (fun y ↦ LinearMap.BilinMap.metricTrace
      ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
        ((cov.hom cov P y).flip (σ y) : TangentSpace I y →ₗ[ℝ] V y))) x v‖ ≤
    finrank ℝ E * (2 * c₁ * c₂ * ‖σ x‖ + c₁ ^ 2 *
      (√((cov.projected P).innerCovariantDerivative σ σ x) + 3 * c₁ * ‖σ x‖)) * ‖v‖
  /-- `tr_g ((∇P) ∘ (∇P)) τ` is differentiable at `x`. -/
  mdiff_trace_other : MDiffAt (T% fun y ↦ LinearMap.BilinMap.metricTrace
    ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
      ((cov.hom cov P y).flip (τ y) : TangentSpace I y →ₗ[ℝ] V y))) x
  /-- The derivative of `tr_g ((∇P) ∘ (∇P)) τ`. -/
  norm_trace_other : ‖cov (fun y ↦ LinearMap.BilinMap.metricTrace
      ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
        ((cov.hom cov P y).flip (τ y) : TangentSpace I y →ₗ[ℝ] V y))) x v‖ ≤
    finrank ℝ E * (2 * c₁ * c₂ * ‖τ x‖ + c₁ ^ 2 *
      (√((cov.projected P).innerCovariantDerivative τ τ x) + 3 * c₁ * ‖τ x‖)) * ‖v‖
  /-- The derivative of `P (tr_g ((∇P) ∘ (∇P)) τ)`. -/
  norm_proj_trace_other : ‖cov (fun y ↦ P y (LinearMap.BilinMap.metricTrace
      ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
        ((cov.hom cov P y).flip (τ y) : TangentSpace I y →ₗ[ℝ] V y)))) x v‖ ≤
    c₁ * ‖v‖ * (finrank ℝ E * (c₁ ^ 2 * ‖τ x‖)) +
      finrank ℝ E * (2 * c₁ * c₂ * ‖τ x‖ + c₁ ^ 2 *
        (√((cov.projected P).innerCovariantDerivative τ τ x) + 3 * c₁ * ‖τ x‖)) * ‖v‖
  /-- The derivative of the forcing `ρ`. -/
  norm_forcing : ‖cov ρ x v‖ ≤ K₁ * (√((cov.projected P).innerCovariantDerivative σ σ x) +
    √((cov.projected P).innerCovariantDerivative τ τ x) + ‖σ x‖ + ‖τ x‖) * ‖v‖
  /-- The derivative of `P ρ`. -/
  norm_proj_forcing : ‖cov (fun y ↦ P y (ρ y)) x v‖ ≤ c₁ * ‖v‖ * (K * (‖σ x‖ + ‖τ x‖)) +
    K₁ * (√((cov.projected P).innerCovariantDerivative σ σ x) +
      √((cov.projected P).innerCovariantDerivative τ τ x) + ‖σ x‖ + ‖τ x‖) * ‖v‖

/-- **The terms shared by the two remainders.** For smooth sections `σ` and `τ`, where `σ` is the
component whose second derivative enters the remainder, the derivatives along `v` of
`(∇*∇P) σ`, `tr_g ((∇P) ∘ ∇ᴾσ)`, `tr_g ((∇P) ∘ (∇P)) σ`, `tr_g ((∇P) ∘ (∇P)) τ`, its projection by
`P`, and of the forcing `ρ` and `P ρ` are bounded through the constants and the norms of `σ`, `τ`
and their projected derivatives (the fields of `RemainderTermBounds`). -/
private theorem norm_covariantDerivative_remainder_terms_le
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hcovT : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) covT)
    {x : M} (hPP : ∀ u, P x (P x u) = P x u) (hPadj : ∀ u w : V x, ⟪P x u, w⟫ = ⟪u, P x w⟫)
    {σ τ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ))
    (hP₁ : ‖cov.hom cov P x‖ ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hP₂ : ∀ u w, ‖covT.hom (cov.hom cov) (cov.hom cov P) x u w‖ ≤ c₂ * ‖u‖ * ‖w‖)
    (hP₃ : ‖(cov.hom cov).roughLaplacian covT P x‖ ≤ c₃)
    (hP₄ : ‖cov.hom cov ((cov.hom cov).roughLaplacian covT P) x‖ ≤ c₄)
    (hρ : MDiffAt (T% ρ) x) (hK : 0 ≤ K) (hρ₀ : ‖ρ x‖ ≤ K * ‖σ x + τ x‖)
    (hρ₁ : ‖cov ρ x‖ ≤ K₁ * (√((cov.projected P).innerCovariantDerivative σ σ x) +
      √((cov.projected P).innerCovariantDerivative τ τ x) + ‖σ x‖ + ‖τ x‖))
    (v : TangentSpace I x) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    RemainderTermBounds cov covT P σ τ ρ x v c₁ c₂ c₃ c₄ K K₁ := by
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  have hPd : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y))
      x := (hP x).mdifferentiableAt (by simp)
  -- `∇_v (P s) ≤ c₁ ‖v‖ ‖s‖ + ‖∇_v s‖`, since `P` is an orthogonal projection.
  have hp := ContinuousLinearMap.isSymmetricProjection_of_apply hPP hPadj
  have hPx : ‖P x‖ ≤ 1 := (P x).opNorm_le_bound zero_le_one fun y ↦ by
    simpa using hp.norm_apply_le y
  have hPv : ‖cov.hom cov P x v‖ ≤ c₁ * ‖v‖ :=
    ((cov.hom cov P x).le_opNorm v).trans (by gcongr)
  have hPs {s : Π y : M, V y} (hs : MDiffAt (T% s) x) {a b : ℝ} (ha : ‖s x‖ ≤ a)
      (hb : ‖cov s x v‖ ≤ b) : ‖cov (fun y ↦ P y (s y)) x v‖ ≤ c₁ * ‖v‖ * a + b :=
    (norm_covariantDerivative_clm_apply_le cov cov hPd hs v).trans (add_le_add
      (mul_le_mul hPv ha (norm_nonneg _) (by positivity))
      ((mul_le_of_le_one_left (norm_nonneg _) hPx).trans hb))
  obtain ⟨m₁, k₁⟩ := norm_covariantDerivative_roughLaplacian_apply_le covT hP₁ hPP hPadj hP₃ hP₄
    ((hσ x).mdifferentiableAt (by simp)) v
  obtain ⟨m₂, k₂⟩ := norm_covariantDerivative_metricTrace_compl₂_projected_le covT hP hP₁ hcovT
    hPP hPadj hσ hP₂ v
  obtain ⟨m₃, -, k₃⟩ := norm_covariantDerivative_metricTrace_compl₂_flip_projected_le covT hP₁ hP
    hcovT hPP hPadj hσ hc₂ hP₂ v
  obtain ⟨m₅, v₅, k₅⟩ := norm_covariantDerivative_metricTrace_compl₂_flip_projected_le covT hP₁ hP
    hcovT hPP hPadj hτ hc₂ hP₂ v
  have k₄ := ((cov ρ x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hρ₁ (norm_nonneg v))
  have := ContMDiffCovariantDerivative.projected cov hP
  exact
    { mdiff_roughLaplacian := m₁, norm_roughLaplacian := k₁
      mdiff_trace_projected := m₂, norm_trace_projected := k₂
      mdiff_trace_self := m₃, norm_trace_self := k₃
      mdiff_trace_other := m₅, norm_trace_other := k₅
      norm_proj_trace_other := hPs m₅ v₅ k₅
      norm_forcing := k₄
      norm_proj_forcing :=
        hPs hρ (hρ₀.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hK)) k₄ }

variable (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPP : ∀ x u, P x (P x u) = P x u) (hPadj : ∀ x (u w : V x), ⟪P x u, w⟫ = ⟪u, P x w⟫)
  (hφ : CMDiff ∞ (T% φ)) (hβ : CMDiff ∞ (T% β))
  (hPφ : ∀ x, P x (φ x) = φ x) (hPβ : ∀ x, P x (β x) = 0)
  (heq : ∀ x, cov.roughLaplacian covT (φ + β) x +
    (r / 4 * (‖φ x + β x‖ ^ 2 - 1)) • (φ x + β x) + (r / 2) • β x + ρ x = 0)

include hPP hPadj hφ hβ hPφ hPβ heq in
omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ContMDiffCovariantDerivative covT ∞] in
/-- The remainder of the canonical component as a combination of five sections, at every point. -/
private theorem remainder_eq_canonical :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (fun y ↦ (cov.projected P).roughLaplacian covT φ y -
        (r / 4 * (1 - ‖φ y‖ ^ 2 - ‖β y‖ ^ 2)) • φ y) =
      (fun y ↦ (cov.hom cov).roughLaplacian covT P y (β y)) - (2 : ℝ) • (fun y ↦
        LinearMap.BilinMap.metricTrace ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
          (cov.projected P β y : TangentSpace I y →ₗ[ℝ] V y))) +
        (2 : ℝ) • (fun y ↦ LinearMap.BilinMap.metricTrace
          ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
            ((cov.hom cov P y).flip (β y) : TangentSpace I y →ₗ[ℝ] V y))) -
        (fun y ↦ P y (ρ y)) -
        (fun y ↦ P y (LinearMap.BilinMap.metricTrace
          ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
            ((cov.hom cov P y).flip (φ y) : TangentSpace I y →ₗ[ℝ] V y)))) := by
  funext y
  rw [roughLaplacian_projected_sub_smul_eq_canonical covT hP hPP hφ hβ hPφ hPβ y (hPadj y)
    (heq y) (stdOrthonormalBasis ℝ (TangentSpace I y))]
  simp only [LinearMap.BilinMap.metricTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y)),
    LinearMap.compl₂_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply, map_sum, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply]

include hPP hPadj hφ hβ hPφ hPβ heq in
omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ContMDiffCovariantDerivative covT ∞] in
/-- The remainder of the complementary component as a combination of five sections, at every
point. -/
private theorem remainder_eq_complement :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (fun y ↦ (cov.projected P).roughLaplacian covT β y +
        (r / 4 * (1 + ‖φ y‖ ^ 2 + ‖β y‖ ^ 2)) • β y) =
      -(fun y ↦ (cov.hom cov).roughLaplacian covT P y (φ y)) - (2 : ℝ) • -(fun y ↦
        LinearMap.BilinMap.metricTrace ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
          (cov.projected P φ y : TangentSpace I y →ₗ[ℝ] V y))) +
        (2 : ℝ) • (fun y ↦ LinearMap.BilinMap.metricTrace
          ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
            ((cov.hom cov P y).flip (φ y) : TangentSpace I y →ₗ[ℝ] V y))) -
        (ρ - fun y ↦ P y (ρ y)) -
        ((fun y ↦ LinearMap.BilinMap.metricTrace
            ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
              ((cov.hom cov P y).flip (β y) : TangentSpace I y →ₗ[ℝ] V y))) -
          fun y ↦ P y (LinearMap.BilinMap.metricTrace
            ((ContinuousLinearMap.toLinearMap₁₂ (cov.hom cov P y)).compl₂
              ((cov.hom cov P y).flip (β y) : TangentSpace I y →ₗ[ℝ] V y)))) := by
  funext y
  rw [roughLaplacian_projected_add_smul_eq_complement covT hP hPP hφ hβ hPφ hPβ y (hPadj y)
    (heq y) (stdOrthonormalBasis ℝ (TangentSpace I y))]
  simp only [LinearMap.BilinMap.metricTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y)),
    LinearMap.compl₂_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply, map_sum,
    Finset.sum_sub_distrib, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_neg,
    sub_neg_eq_add]

include hPP hPadj hφ hβ hPφ hPβ heq
/-- **The derivative of the remainder of the canonical component.** Let `P` be a smooth field of
orthogonal projections, `P φ = φ` and `P β = 0`, and let `χ = φ + β` solve
`∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ρ = 0` everywhere, with `∇ᵀ` a smooth metric connection
on the tangent bundle. At a point where `ρ` is differentiable, `|∇P| ≤ c₁`,
`|(∇_u∇P)(w)| ≤ c₂ |u| |w|`, `|∇*∇P| ≤ c₃`, `|∇(∇*∇P)| ≤ c₄`, `|ρ| ≤ K |χ|` and
`|∇ρ| ≤ K₁ (|∇ᴾφ| + |∇ᴾβ| + |φ| + |β|)`, the remainder
`𝔞 = ∇ᴾ*∇ᴾφ - (r / 4) (1 - |φ|² - |β|²) φ` of the projected connection `∇ᴾ` satisfies

`|∇ᴾ𝔞| ≤ 50 (n + 1) Λ³ (|∇ᴾ²β| + |∇ᴾφ| + |∇ᴾβ| + |φ| + |β|)`,  `Λ = 1 + c₁ + c₂ + c₃ + c₄ + K + K₁`,

with `n = dim M`, the operator norm of `∇ᴾ𝔞` and the Hilbert–Schmidt norms of `∇ᴾ²β`, `∇ᴾφ`, `∇ᴾβ`.
The constant does not depend on `r`. -/
theorem norm_projected_roughLaplacian_projected_sub_smul_le_canonical
    (hcovT : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) covT)
    (x : M) (hρ : MDiffAt (T% ρ) x) (hP₁ : ‖cov.hom cov P x‖ ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hP₂ : ∀ u w, ‖covT.hom (cov.hom cov) (cov.hom cov P) x u w‖ ≤ c₂ * ‖u‖ * ‖w‖)
    (hP₃ : ‖(cov.hom cov).roughLaplacian covT P x‖ ≤ c₃)
    (hP₄ : ‖cov.hom cov ((cov.hom cov).roughLaplacian covT P) x‖ ≤ c₄)
    (hK : 0 ≤ K) (hρ₀ : ‖ρ x‖ ≤ K * ‖φ x + β x‖) (hK₁ : 0 ≤ K₁)
    (hρ₁ : ‖cov ρ x‖ ≤ K₁ * (√((cov.projected P).innerCovariantDerivative φ φ x) +
      √((cov.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖)) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖cov.projected P (fun y ↦ (cov.projected P).roughLaplacian covT φ y -
        (r / 4 * (1 - ‖φ y‖ ^ 2 - ‖β y‖ ^ 2)) • φ y) x‖ ≤
      50 * (finrank ℝ E + 1) * (1 + c₁ + c₂ + c₃ + c₄ + K + K₁) ^ 3 *
        (√(∑ i, ∑ j, ‖(cov.projected P).secondCovariantDerivative covT β x
            (stdOrthonormalBasis ℝ (TangentSpace I x) i)
            (stdOrthonormalBasis ℝ (TangentSpace I x) j)‖ ^ 2) +
          √((cov.projected P).innerCovariantDerivative φ φ x) +
          √((cov.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  have hc₃ : 0 ≤ c₃ := (norm_nonneg _).trans hP₃
  have hc₄ : 0 ≤ c₄ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₄
  have hPd : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y))
      x := (hP x).mdifferentiableAt (by simp)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  -- The five terms of the remainder and their derivatives, with `σ = β` and `τ = φ`.
  have t := norm_covariantDerivative_remainder_terms_le covT hP hcovT (hPP x) (hPadj x) hβ hφ
    hP₁ hc₂ hP₂ hP₃ hP₄ hρ hK (by rwa [add_comm]) (hρ₁.trans_eq (by ring)) v
  refine (norm_projected_apply_le_of_eq hP₁ (remainder_eq_canonical covT hP hPP hPadj hφ hβ hPφ
    hPβ heq) t.mdiff_roughLaplacian t.mdiff_trace_projected t.mdiff_trace_self
    (hPd.clm_bundle_apply hρ) (hPd.clm_bundle_apply t.mdiff_trace_other) (hPP x) (hPadj x)
    v).trans ?_
  have z := mul_le_mul_of_nonneg_left (norm_roughLaplacian_projected_sub_smul_le_canonical covT
    hP hPP hφ hβ hPφ hPβ x (hPadj x) (heq x) hP₁ hP₃ hK hρ₀)
    (mul_nonneg (mul_nonneg zero_le_three hc₁) (norm_nonneg v))
  have h₄ : 0 ≤ K₁ * (√((cov.projected P).innerCovariantDerivative β β x) +
      √((cov.projected P).innerCovariantDerivative φ φ x) + ‖β x‖ + ‖φ x‖) * ‖v‖ := by positivity
  have h₅ : 0 ≤ (finrank ℝ E : ℝ) * (2 * c₁ * c₂ * ‖φ x‖ + c₁ ^ 2 *
      (√((cov.projected P).innerCovariantDerivative φ φ x) + 3 * c₁ * ‖φ x‖)) * ‖v‖ := by
    positivity
  exact remainder_derivative_arith (n := finrank ℝ E) (hn := Nat.cast_nonneg _) (hc₁ := hc₁)
    (hc₂ := hc₂) (hc₃ := hc₃) (hc₄ := hc₄) (hK := hK) (hK₁ := hK₁) (hΛ := le_rfl)
    (hh := Real.sqrt_nonneg _)
    (hd₁ := Real.sqrt_nonneg ((cov.projected P).innerCovariantDerivative β β x))
    (hd₂ := Real.sqrt_nonneg ((cov.projected P).innerCovariantDerivative φ φ x))
    (hm₁ := norm_nonneg (β x)) (hm₂ := norm_nonneg (φ x)) (hS := by linarith)
    (hw := norm_nonneg v) (h₁ := t.norm_roughLaplacian.trans_eq (by ring))
    (h₂ := t.norm_trace_projected) (h₃ := t.norm_trace_self)
    (h₄ := t.norm_proj_forcing.trans (by linarith))
    (h₅ := t.norm_proj_trace_other.trans (by linarith)) (h₆ := z.trans_eq (by ring))

/-- **The derivative of the remainder of the complementary component.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_projected_roughLaplacian_projected_sub_smul_le_canonical`, the remainder
`𝔟 = ∇ᴾ*∇ᴾβ + (r / 4) (1 + |φ|² + |β|²) β` of the projected connection `∇ᴾ` satisfies

`|∇ᴾ𝔟| ≤ 50 (n + 1) Λ³ (|∇ᴾ²φ| + |∇ᴾφ| + |∇ᴾβ| + |φ| + |β|)`,  `Λ = 1 + c₁ + c₂ + c₃ + c₄ + K + K₁`,

with `n = dim M`, the operator norm of `∇ᴾ𝔟` and the Hilbert–Schmidt norms of `∇ᴾ²φ`, `∇ᴾφ`, `∇ᴾβ`.
The constant does not depend on `r`. -/
theorem norm_projected_roughLaplacian_projected_add_smul_le_complement
    (hcovT : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) covT)
    (x : M) (hρ : MDiffAt (T% ρ) x) (hP₁ : ‖cov.hom cov P x‖ ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hP₂ : ∀ u w, ‖covT.hom (cov.hom cov) (cov.hom cov P) x u w‖ ≤ c₂ * ‖u‖ * ‖w‖)
    (hP₃ : ‖(cov.hom cov).roughLaplacian covT P x‖ ≤ c₃)
    (hP₄ : ‖cov.hom cov ((cov.hom cov).roughLaplacian covT P) x‖ ≤ c₄)
    (hK : 0 ≤ K) (hρ₀ : ‖ρ x‖ ≤ K * ‖φ x + β x‖) (hK₁ : 0 ≤ K₁)
    (hρ₁ : ‖cov ρ x‖ ≤ K₁ * (√((cov.projected P).innerCovariantDerivative φ φ x) +
      √((cov.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖)) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖cov.projected P (fun y ↦ (cov.projected P).roughLaplacian covT β y +
        (r / 4 * (1 + ‖φ y‖ ^ 2 + ‖β y‖ ^ 2)) • β y) x‖ ≤
      50 * (finrank ℝ E + 1) * (1 + c₁ + c₂ + c₃ + c₄ + K + K₁) ^ 3 *
        (√(∑ i, ∑ j, ‖(cov.projected P).secondCovariantDerivative covT φ x
            (stdOrthonormalBasis ℝ (TangentSpace I x) i)
            (stdOrthonormalBasis ℝ (TangentSpace I x) j)‖ ^ 2) +
          √((cov.projected P).innerCovariantDerivative φ φ x) +
          √((cov.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  have hc₃ : 0 ≤ c₃ := (norm_nonneg _).trans hP₃
  have hc₄ : 0 ≤ c₄ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₄
  have hPd : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y))
      x := (hP x).mdifferentiableAt (by simp)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  -- The five terms of the remainder and their derivatives, with `σ = φ` and `τ = β`.
  have t := norm_covariantDerivative_remainder_terms_le covT hP hcovT (hPP x) (hPadj x) hφ hβ
    hP₁ hc₂ hP₂ hP₃ hP₄ hρ hK hρ₀ hρ₁ v
  have m₄ := hPd.clm_bundle_apply hρ
  have m₆ := hPd.clm_bundle_apply t.mdiff_trace_other
  refine (norm_projected_apply_le_of_eq hP₁ (remainder_eq_complement covT hP hPP hPadj hφ hβ hPφ
    hPβ heq) (mdifferentiableAt_neg_section t.mdiff_roughLaplacian)
    (mdifferentiableAt_neg_section t.mdiff_trace_projected) t.mdiff_trace_self
    (mdifferentiableAt_sub_section hρ m₄) (mdifferentiableAt_sub_section t.mdiff_trace_other m₆)
    (hPP x) (hPadj x) v).trans ?_
  rw [cov.isCovariantDerivativeOnUniv.neg t.mdiff_roughLaplacian,
    cov.isCovariantDerivativeOnUniv.neg t.mdiff_trace_projected,
    cov.isCovariantDerivativeOnUniv.sub hρ m₄,
    cov.isCovariantDerivativeOnUniv.sub t.mdiff_trace_other m₆]
  simp only [neg_apply, sub_apply, norm_neg]
  have y₄ := (norm_sub_le _ _).trans (add_le_add t.norm_forcing t.norm_proj_forcing)
  have y₅ := (norm_sub_le _ _).trans (add_le_add t.norm_trace_other t.norm_proj_trace_other)
  have z := mul_le_mul_of_nonneg_left (norm_roughLaplacian_projected_add_smul_le_complement covT
    hP hPP hφ hβ hPφ hPβ x (hPadj x) (heq x) hP₁ hP₃ hK hρ₀)
    (mul_nonneg (mul_nonneg zero_le_three hc₁) (norm_nonneg v))
  exact remainder_derivative_arith (n := finrank ℝ E) (hn := Nat.cast_nonneg _) (hc₁ := hc₁)
    (hc₂ := hc₂) (hc₃ := hc₃) (hc₄ := hc₄) (hK := hK) (hK₁ := hK₁) (hΛ := le_rfl)
    (hh := Real.sqrt_nonneg _)
    (hd₁ := Real.sqrt_nonneg ((cov.projected P).innerCovariantDerivative φ φ x))
    (hd₂ := Real.sqrt_nonneg ((cov.projected P).innerCovariantDerivative β β x))
    (hm₁ := norm_nonneg (φ x)) (hm₂ := norm_nonneg (β x)) (hS := by linarith)
    (hw := norm_nonneg v) (h₁ := t.norm_roughLaplacian.trans_eq (by ring))
    (h₂ := t.norm_trace_projected) (h₃ := t.norm_trace_self) (h₄ := y₄.trans (by linarith))
    (h₅ := y₅.trans_eq (by ring)) (h₆ := z.trans_eq (by ring))

end Main

end TauCeti.SeibergWitten

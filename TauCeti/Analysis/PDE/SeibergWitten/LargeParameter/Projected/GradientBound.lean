/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DifferentiatedWeitzenbock
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.RemainderDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Projected
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator

/-!
# Taubes's gradient bound for the projected system of the vector equation

On a symplectic four-manifold Taubes writes the normalized spinor of a solution of the
large-parameter Seiberg–Witten equations as `χ = φ + β`, with `φ = P χ` on the canonical line and
`β = χ - P χ` on its orthogonal complement, for a smooth field `P` of orthogonal projections. The
Dirac and curvature equations give the vector equation

`∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ρ = 0`

(`TauCeti.SeibergWitten.norm_roughLaplacian_add_smul_add_smul_le_of_diracOperator_eq_zero`), and in
the projected connection `∇ᴾ = ∇ + (∇P)(1 - 2P)` (`CovariantDerivative.projected`) it splits into
Taubes's coupled Ginzburg–Landau system

`∇ᴾ*∇ᴾφ = (r / 4) (1 - |φ|² - |β|²) φ + 𝔞`,   `∇ᴾ*∇ᴾβ + (r / 4) (1 + |φ|² + |β|²) β = 𝔟`.

Among Taubes's coarse a priori estimates is the gradient bound

`|∇ᴾφ|² + r |∇ᴾβ|² ≤ C' r w₊ + C'`,   `w₊ = max (1 - |φ|²) 0`,

with `C'` independent of `r` and of the solution. The maximum-principle argument
(`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`)
takes as hypotheses bounds on the remainders `𝔞`, `𝔟` and their first derivatives, and bounds on
the curvature of the connections of the two components and on its divergence. This file derives
all of these for the projected system of the vector equation, so that the gradient bound holds
for its solutions
(`TauCeti.SeibergWitten.innerCovariantDerivative_add_mul_le_of_roughLaplacian_add_eq_zero`).
The hypotheses that remain concern the connection `∇` of the whole spinor bundle, the field `P`
and the forcing `ρ`, besides Taubes's coarse bounds `|φ|² + |β|² ≤ 1 + C / r` and
`|β|² ≤ (C / r) w₊ + C / r²`
(`TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`,
`TauCeti.SeibergWitten.norm_sub_sq_le_div_mul_one_sub_add_div_sq_of_diracOperator_eq_zero`):

* the remainders are bounded by
  `TauCeti.SeibergWitten.norm_roughLaplacian_projected_sub_smul_le_canonical` and its
  complementary version, and their projected derivatives by
  `TauCeti.SeibergWitten.norm_projected_roughLaplacian_projected_sub_smul_le_canonical` and its
  complementary version, from bounds on `P`, `ρ` and their derivatives;
* the curvature of `∇ᴾ` is that of `∇` up to the quadratic term `[∇P, ∇P]` of the Gauss equation
  (`CovariantDerivative.norm_curvatureTensor_projected_le`), so it is `O(r)` when the curvature
  of `∇` is;
* the divergence `∑ᵢ (∇ᴾ_{eᵢ} Rᴾ)(·, eᵢ)` of the curvature of `∇ᴾ` on each summand is that of
  `∇` up to terms of order `|R| |∇P| + |∇P| |∇∇P|`
  (`CovariantDerivative.norm_sum_derivCurvatureTensor_projected_le_of_apply_eq_self`,
  `CovariantDerivative.norm_sum_derivCurvatureTensor_projected_le_of_apply_eq_zero`).

All background quantities are bounded by one constant `c`: `|∇P|`, the second covariant
derivative `∇∇P`, `|∇*∇P|`, `|∇(∇*∇P)|`, the Riemann curvature and the ratio `|ρ| / |χ|`, while
`|∇ρ| ≤ c (|∇ᴾφ| + |∇ᴾβ| + |φ| + |β|)`, the curvature of `∇` is at most `c r` and its divergence
at most `c r (|∇ᴾφ| + |∇ᴾβ| + 1)`. The gradient bound then holds with the explicit constant
`C' = 150 (1 + c' + 4 n² (1 + c') (1 + (1 + C)²) + C)⁵`, `c' = 100 (n + 1) (1 + C) (1 + 6 c)³`,
`n = dim M`, independent of `r` and of the solution.

On a symplectic four-manifold the connection `∇` is the spin connection of `A = A₀ + 2a`, whose
curvature is that of the canonical connection plus the curvature of `a` acting by `i`
(`CovariantDerivative.curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero`). The bounds on
the curvature of `a` and on its divergence, which the curvature equation controls through
`d_∇^* F = 2 d_∇^* F⁺`
(`CovariantDerivative.IsMetricCompatible.sum_derivCurvatureTensor_eq_two_smul_sum_hom_hom`), are
not derived here;
`TauCeti.SeibergWitten.exists_forall_innerCovariantDerivative_add_mul_le_of_diracOperator_eq_zero`
derives them for the solutions of the Dirac and curvature equations.

## Main results

* `TauCeti.SeibergWitten.innerCovariantDerivative_add_mul_le_of_roughLaplacian_add_eq_zero`:
  Taubes's gradient bound `|∇ᴾφ|² + r |∇ᴾβ|² ≤ C' r w₊ + C'` for the components of a solution of
  the vector equation.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, *The Seiberg–Witten equations and the Weinstein conjecture*, Geom. Topol. 11
  (2007), 2117–2202, Section 2.
-/

public section

open Bundle CovariantDerivative Module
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
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {P : Π x : M, V x →L[ℝ] V x} {φ β ρ : Π x : M, V x} {r c C : ℝ}

local notation "∇ᵀ" => CovariantDerivative.leviCivitaConnection I M

/-! ### Arithmetic -/

/-- The common majorant of the constants: `(n + 1) (1 + 18 c + 108 c²)` is at most
`c' = 100 (n + 1) S (1 + 6 c)³` for `S ≥ 1`. -/
private theorem le_gradientConst {n c S : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c) (hS : 1 ≤ S) :
    (n + 1) * (1 + 18 * c + 108 * c ^ 2) ≤ 100 * (n + 1) * S * (1 + 6 * c) ^ 3 := by
  have h1 : 1 + 18 * c + 108 * c ^ 2 ≤ (1 + 6 * c) ^ 3 := by nlinarith [pow_nonneg hc 3]
  have h2 : (1 + 6 * c) ^ 3 ≤ 100 * S * (1 + 6 * c) ^ 3 :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  calc (n + 1) * (1 + 18 * c + 108 * c ^ 2) ≤ (n + 1) * (1 + 6 * c) ^ 3 := by gcongr
    _ ≤ (n + 1) * (100 * S * (1 + 6 * c) ^ 3) := by gcongr
    _ = 100 * (n + 1) * S * (1 + 6 * c) ^ 3 := by ring

/-- The constant of the remainder bounds is dominated by `c' = 100 (n + 1) S (1 + 6 c)³`. -/
private theorem remainder_const_le {n c S : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c) (hS : 1 ≤ S) :
    2 * n * c + 2 * n * c ^ 2 + c + c ≤ 100 * (n + 1) * S * (1 + 6 * c) ^ 3 := by
  nlinarith [le_gradientConst hn hc hS, mul_nonneg hn hc, mul_nonneg hn (sq_nonneg c)]

/-- The constant `c + 6 n c²` of the curvature and divergence bounds is dominated by `c'`. -/
private theorem divergence_const_le {n c S : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c) (hS : 1 ≤ S) :
    c + 6 * n * c ^ 2 ≤ 100 * (n + 1) * S * (1 + 6 * c) ^ 3 := by
  nlinarith [le_gradientConst hn hc hS, mul_nonneg hn hc, mul_nonneg hn (sq_nonneg c)]

/-- The constant of the curvature bound: `c r + 2 c² ≤ c' r` for `r ≥ 1`. -/
private theorem curvature_const_le {n c S r : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c) (hS : 1 ≤ S)
    (hr : 1 ≤ r) : c * r + 2 * c ^ 2 ≤ 100 * (n + 1) * S * (1 + 6 * c) ^ 3 * r := by
  have h : c + 2 * c ^ 2 ≤ 100 * (n + 1) * S * (1 + 6 * c) ^ 3 := by
    nlinarith [le_gradientConst hn hc hS, mul_nonneg hn hc, mul_nonneg hn (sq_nonneg c)]
  nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg c)]

/-- The constant of the divergence bound on a component of norm at most `S`:
`(c + 6 n c²) a ≤ c'` for `0 ≤ a ≤ S`. -/
private theorem divergence_mul_le {n c S a : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (haS : a ≤ S) : (c + 6 * n * c ^ 2) * a ≤ 100 * (n + 1) * S * (1 + 6 * c) ^ 3 := by
  have h₁ : c + 6 * n * c ^ 2 ≤ (n + 1) * (1 + 6 * c) ^ 3 := by
    nlinarith [pow_nonneg hc 3, mul_nonneg hn hc, mul_nonneg hn (sq_nonneg c),
      mul_nonneg hn (pow_nonneg hc 3)]
  have h₂ : 0 ≤ (n + 1) * (1 + 6 * c) ^ 3 * S := by
    have : 0 ≤ S := ha.trans haS
    positivity
  exact (mul_le_mul h₁ haS ha (by positivity)).trans (by nlinarith)

/-- The derivative bounds of the remainders: with norms of the components at most `S ≥ 1`, the sum
`h + d₁ + d₂ + |φ| + |β|` is at most `2 S (h + d₁ + d₂ + 1)`. -/
private theorem remainder_derivative_le {n c S h d₁ d₂ m₁ m₂ T : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c)
    (hS : 1 ≤ S) (hh : 0 ≤ h) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hm₁ : m₁ ≤ S) (hm₂ : m₂ ≤ S)
    (hT : T ≤ 50 * (n + 1) * (1 + c + c + c + c + c + c) ^ 3 * (h + d₁ + d₂ + m₁ + m₂)) :
    T ≤ 100 * (n + 1) * S * (1 + 6 * c) ^ 3 * (h + d₁ + d₂ + 1) := by
  have hsum : h + d₁ + d₂ + m₁ + m₂ ≤ 2 * S * (h + d₁ + d₂ + 1) := by nlinarith
  calc T ≤ 50 * (n + 1) * (1 + 6 * c) ^ 3 * (h + d₁ + d₂ + m₁ + m₂) := hT.trans_eq (by ring)
    _ ≤ 50 * (n + 1) * (1 + 6 * c) ^ 3 * (2 * S * (h + d₁ + d₂ + 1)) := by gcongr
    _ = 100 * (n + 1) * S * (1 + 6 * c) ^ 3 * (h + d₁ + d₂ + 1) := by ring

/-- The remainder bounds and their derivative bounds, with constants collected into
`c' = 100 (n + 1) S (1 + 6 c)³` when both components have norm at most `S ≥ 1`. -/
private theorem remainder_le {n c S X A h d₁ d₂ m₁ m₂ B : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c)
    (hS : 1 ≤ S) (hX : 0 ≤ X) (hh : 0 ≤ h) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hm₁ : m₁ ≤ S)
    (hm₂ : m₂ ≤ S) (hA : A ≤ (2 * n * c + 2 * n * c ^ 2 + c + c) * X)
    (hB : B ≤ 50 * (n + 1) * (1 + c + c + c + c + c + c) ^ 3 * (h + d₁ + d₂ + m₁ + m₂)) :
    A ≤ 100 * (n + 1) * S * (1 + 6 * c) ^ 3 * X ∧
      B ≤ 100 * (n + 1) * S * (1 + 6 * c) ^ 3 * (h + d₁ + d₂ + 1) :=
  ⟨hA.trans (mul_le_mul_of_nonneg_right (remainder_const_le hn hc hS) hX),
    remainder_derivative_le hn hc hS hh hd₁ hd₂ hm₁ hm₂ hB⟩

/-- The divergence bound for one component: if `T ≤ c r (d + 1) a + n (2 (c r) c + 4 c c) a`
with `r ≥ 1`, then `T ≤ (c + 6 n c²) a (r (d + 1))`. -/
private theorem divergence_le {n c r d a T : ℝ} (hn : 0 ≤ n) (hr : 1 ≤ r)
    (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hT : T ≤ c * r * (d + 1) * 1 * a + n * (2 * (c * r) * c + 4 * c * c) * 1 * a) :
    T ≤ (c + 6 * n * c ^ 2) * a * (r * (d + 1)) := by
  have h1 : 2 * (c * r) * c + 4 * c * c ≤ 6 * c ^ 2 * r := by nlinarith [sq_nonneg c]
  have h2 : n * (2 * (c * r) * c + 4 * c * c) * 1 * a ≤ 6 * n * c ^ 2 * r * a * (d + 1) := by
    calc n * (2 * (c * r) * c + 4 * c * c) * 1 * a = n * a * (2 * (c * r) * c + 4 * c * c) := by
          ring
      _ ≤ n * a * (6 * c ^ 2 * r) := by gcongr
      _ = 6 * n * c ^ 2 * r * a * 1 := by ring
      _ ≤ 6 * n * c ^ 2 * r * a * (d + 1) := by gcongr; linarith
  nlinarith

/-! ### The hypotheses of the gradient bound -/

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The remainder `𝔞 = ∇ᴾ*∇ᴾφ - (r / 4) (1 - |φ|² - |β|²) φ` of the canonical component and its
projected derivative, with the constant `c' = 100 (n + 1) (1 + C) (1 + 6 c)³` of the gradient
bound. -/
private theorem remainder_canonical_le
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hPP : ∀ x u, P x (P x u) = P x u) (hPadj : ∀ x (u w : V x), ⟪P x u, w⟫ = ⟪u, P x w⟫)
    (hφ : CMDiff ∞ (T% φ)) (hβ : CMDiff ∞ (T% β))
    (hPφ : ∀ x, P x (φ x) = φ x) (hPβ : ∀ x, P x (β x) = 0)
    (heq : ∀ x, cov.roughLaplacian (∇ᵀ) (φ + β) x +
      (r / 4 * (‖φ x + β x‖ ^ 2 - 1)) • (φ x + β x) + (r / 2) • β x + ρ x = 0)
    (hP₁ : ∀ x : M, ‖cov.hom cov P x‖ ≤ c)
    (hP₂ : ∀ (x : M) (u w : TangentSpace I x),
      ‖(∇ᵀ).hom (cov.hom cov) (cov.hom cov P) x u w‖ ≤ c * ‖u‖ * ‖w‖)
    (hP₃ : ∀ x : M, ‖(cov.hom cov).roughLaplacian (∇ᵀ) P x‖ ≤ c)
    (hP₄ : ∀ x : M, ‖cov.hom cov ((cov.hom cov).roughLaplacian (∇ᵀ) P) x‖ ≤ c)
    (hρ₀ : ∀ x : M, ‖ρ x‖ ≤ c * ‖φ x + β x‖)
    (hρ₁ : ∀ x : M, haveI := ContMDiffCovariantDerivative.projected cov hP
      ‖cov ρ x‖ ≤ c * (√((cov.projected P).innerCovariantDerivative φ φ x) +
        √((cov.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖))
    (hB : ∀ x : M, ‖φ x‖ ≤ 1 + C ∧ ‖β x‖ ≤ 1 + C) (hC : 0 ≤ C) (y : M)
    (hρ : MDiffAt (T% ρ) y) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖(cov.projected P).roughLaplacian (∇ᵀ) φ y - (r / 4 * (1 - ‖φ y‖ ^ 2 - ‖β y‖ ^ 2)) • φ y‖ ≤
        100 * (finrank ℝ E + 1) * (1 + C) * (1 + 6 * c) ^ 3 *
          (√((cov.projected P).innerCovariantDerivative β β y) + ‖φ y‖ + ‖β y‖) ∧
      ‖cov.projected P (fun z ↦ (cov.projected P).roughLaplacian (∇ᵀ) φ z -
          (r / 4 * (1 - ‖φ z‖ ^ 2 - ‖β z‖ ^ 2)) • φ z) y‖ ≤
        100 * (finrank ℝ E + 1) * (1 + C) * (1 + 6 * c) ^ 3 *
          (√(∑ i, ∑ j, ‖(cov.projected P).secondCovariantDerivative (∇ᵀ) β y
              (stdOrthonormalBasis ℝ (TangentSpace I y) i)
              (stdOrthonormalBasis ℝ (TangentSpace I y) j)‖ ^ 2) +
            √((cov.projected P).innerCovariantDerivative φ φ y) +
            √((cov.projected P).innerCovariantDerivative β β y) + 1) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have hn : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  have hc : 0 ≤ c := (ContinuousLinearMap.opNorm_nonneg _).trans (hP₁ y)
  exact remainder_le hn hc (by linarith) (by positivity) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hB y).1 (hB y).2
    (norm_roughLaplacian_projected_sub_smul_le_canonical (∇ᵀ) hP hPP hφ hβ hPφ hPβ y (hPadj y)
      (heq y) (hP₁ y) (hP₃ y) hc (hρ₀ y))
    (norm_projected_roughLaplacian_projected_sub_smul_le_canonical (∇ᵀ) hP hPP hPadj hφ hβ hPφ hPβ
      heq (isMetricCompatible_leviCivitaConnection I) y hρ (hP₁ y) hc (hP₂ y) (hP₃ y) (hP₄ y) hc
      (hρ₀ y) hc (hρ₁ y))

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The remainder `𝔟 = ∇ᴾ*∇ᴾβ + (r / 4) (1 + |φ|² + |β|²) β` of the complementary component and
its projected derivative, with the constant `c' = 100 (n + 1) (1 + C) (1 + 6 c)³` of the gradient
bound. -/
private theorem remainder_complement_le
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hPP : ∀ x u, P x (P x u) = P x u) (hPadj : ∀ x (u w : V x), ⟪P x u, w⟫ = ⟪u, P x w⟫)
    (hφ : CMDiff ∞ (T% φ)) (hβ : CMDiff ∞ (T% β))
    (hPφ : ∀ x, P x (φ x) = φ x) (hPβ : ∀ x, P x (β x) = 0)
    (heq : ∀ x, cov.roughLaplacian (∇ᵀ) (φ + β) x +
      (r / 4 * (‖φ x + β x‖ ^ 2 - 1)) • (φ x + β x) + (r / 2) • β x + ρ x = 0)
    (hP₁ : ∀ x : M, ‖cov.hom cov P x‖ ≤ c)
    (hP₂ : ∀ (x : M) (u w : TangentSpace I x),
      ‖(∇ᵀ).hom (cov.hom cov) (cov.hom cov P) x u w‖ ≤ c * ‖u‖ * ‖w‖)
    (hP₃ : ∀ x : M, ‖(cov.hom cov).roughLaplacian (∇ᵀ) P x‖ ≤ c)
    (hP₄ : ∀ x : M, ‖cov.hom cov ((cov.hom cov).roughLaplacian (∇ᵀ) P) x‖ ≤ c)
    (hρ₀ : ∀ x : M, ‖ρ x‖ ≤ c * ‖φ x + β x‖)
    (hρ₁ : ∀ x : M, haveI := ContMDiffCovariantDerivative.projected cov hP
      ‖cov ρ x‖ ≤ c * (√((cov.projected P).innerCovariantDerivative φ φ x) +
        √((cov.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖))
    (hB : ∀ x : M, ‖φ x‖ ≤ 1 + C ∧ ‖β x‖ ≤ 1 + C) (hC : 0 ≤ C) (y : M)
    (hρ : MDiffAt (T% ρ) y) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖(cov.projected P).roughLaplacian (∇ᵀ) β y + (r / 4 * (1 + ‖φ y‖ ^ 2 + ‖β y‖ ^ 2)) • β y‖ ≤
        100 * (finrank ℝ E + 1) * (1 + C) * (1 + 6 * c) ^ 3 *
          (√((cov.projected P).innerCovariantDerivative φ φ y) + ‖φ y‖ + ‖β y‖) ∧
      ‖cov.projected P (fun z ↦ (cov.projected P).roughLaplacian (∇ᵀ) β z +
          (r / 4 * (1 + ‖φ z‖ ^ 2 + ‖β z‖ ^ 2)) • β z) y‖ ≤
        100 * (finrank ℝ E + 1) * (1 + C) * (1 + 6 * c) ^ 3 *
          (√(∑ i, ∑ j, ‖(cov.projected P).secondCovariantDerivative (∇ᵀ) φ y
              (stdOrthonormalBasis ℝ (TangentSpace I y) i)
              (stdOrthonormalBasis ℝ (TangentSpace I y) j)‖ ^ 2) +
            √((cov.projected P).innerCovariantDerivative φ φ y) +
            √((cov.projected P).innerCovariantDerivative β β y) + 1) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have hn : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  have hc : 0 ≤ c := (ContinuousLinearMap.opNorm_nonneg _).trans (hP₁ y)
  exact remainder_le hn hc (by linarith) (by positivity) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hB y).1 (hB y).2
    (norm_roughLaplacian_projected_add_smul_le_complement (∇ᵀ) hP hPP hφ hβ hPφ hPβ y (hPadj y)
      (heq y) (hP₁ y) (hP₃ y) hc (hρ₀ y))
    (norm_projected_roughLaplacian_projected_add_smul_le_complement (∇ᵀ) hP hPP hPadj hφ hβ hPφ hPβ
      heq (isMetricCompatible_leviCivitaConnection I) y hρ (hP₁ y) hc (hP₂ y) (hP₃ y) (hP₄ y) hc
      (hρ₀ y) hc (hρ₁ y))

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The divergence of the curvature of the projected connection, on either summand: if the
divergence of the curvature of `∇` is at most `c r (d + 1) |u| |s|`, its curvature at most `c r`,
and `|∇P| ≤ c`, `|(∇_u ∇P)(w)| ≤ c |u| |w|`, then for `a` in the image or the kernel of `P`,
`|∑ᵢ (∇ᴾ_{eᵢ} Rᴾ)(eⱼ, eᵢ) a| ≤ (c + 6 n c²) |a| (r (d + 1))` when `r ≥ 1`. -/
private theorem norm_sum_derivCurvatureTensor_projected_le
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hPP : ∀ x u, P x (P x u) = P x u) {y : M} (hPadj : ∀ u w : V y, ⟪P y u, w⟫ = ⟪u, P y w⟫)
    (hr : 1 ≤ r) (hR : ∀ u v s, ‖cov.curvatureTensor y u v s‖ ≤ c * r * ‖u‖ * ‖v‖ * ‖s‖)
    (hP₁ : ‖cov.hom cov P y‖ ≤ c)
    (hP₂ : ∀ u w, ‖(∇ᵀ).hom (cov.hom cov) (cov.hom cov P) y u w‖ ≤ c * ‖u‖ * ‖w‖)
    {d : ℝ} (hd : 0 ≤ d)
    (hD : ∀ u s, ‖∑ i, cov.derivCurvatureTensor (∇ᵀ) y
        (stdOrthonormalBasis ℝ (TangentSpace I y) i) u
        (stdOrthonormalBasis ℝ (TangentSpace I y) i) s‖ ≤ c * r * (d + 1) * ‖u‖ * ‖s‖)
    (j : Fin (finrank ℝ (TangentSpace I y))) {a : V y} (ha : P y a = a ∨ P y a = 0) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖∑ i, (cov.projected P).derivCurvatureTensor (∇ᵀ) y
        (stdOrthonormalBasis ℝ (TangentSpace I y) i) (stdOrthonormalBasis ℝ (TangentSpace I y) j)
        (stdOrthonormalBasis ℝ (TangentSpace I y) i) a‖ ≤
      (c + 6 * finrank ℝ E * c ^ 2) * ‖a‖ * (r * (d + 1)) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  set b := stdOrthonormalBasis ℝ (TangentSpace I y)
  have hb : ‖b j‖ = 1 := b.orthonormal.1 j
  have hcard : (Fintype.card (Fin (finrank ℝ (TangentSpace I y))) : ℝ) = finrank ℝ E := by
    rw [Fintype.card_fin, (tangentSpaceCastModel I y).toLinearEquiv.finrank_eq]
  -- The second covariant derivative of `P`, evaluated on a fibre vector.
  have hP₂' (p q : TangentSpace I y) (e : V y) :
      ‖(∇ᵀ).hom (cov.hom cov) (cov.hom cov P) y p q e‖ ≤ c * ‖p‖ * ‖q‖ * ‖e‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hP₂ p q) (norm_nonneg e))
  have h := ha.elim
    (cov.norm_sum_derivCurvatureTensor_projected_le_of_apply_eq_self (∇ᵀ) hP hPP hPadj hR hP₁
      hP₂' b (b j))
    (cov.norm_sum_derivCurvatureTensor_projected_le_of_apply_eq_zero (∇ᵀ) hP hPP hPadj hR hP₁
      hP₂' b (b j))
  have hD' := hD (b j) a
  rw [hcard, hb] at h
  rw [hb] at hD'
  exact divergence_le (Nat.cast_nonneg _) hr hd (norm_nonneg _) (h.trans (add_le_add_left hD' _))

/-- **Taubes's gradient bound for the projected system of the vector equation.** On a compact
boundaryless Riemannian manifold, let `∇` be a smooth metric connection on a Riemannian vector
bundle, `P` a smooth field of orthogonal projections and `χ = φ + β` with `P φ = φ`, `P β = 0`
a smooth solution of

`∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ρ = 0`

for `r ≥ 1`, with the Levi-Civita connection on the tangent bundle. Suppose that everywhere
`|∇P| ≤ c`, `|(∇_u ∇P)(w)| ≤ c |u| |w|`, `|∇*∇P| ≤ c`, `|∇(∇*∇P)| ≤ c`, the Riemann curvature
is at most `c`, `|ρ| ≤ c |χ|` and `|∇ρ| ≤ c (|∇ᴾφ| + |∇ᴾβ| + |φ| + |β|)`, that the curvature `R`
of `∇` is at most `c r` and its divergence satisfies
`|∑ᵢ (∇_{eᵢ} R)(u, eᵢ) s| ≤ c r (|∇ᴾφ| + |∇ᴾβ| + 1) |u| |s|`, and that Taubes's coarse bounds
`|φ|² + |β|² ≤ 1 + C / r` and `|β|² ≤ (C / r) w₊ + C / r²` hold, `w₊ = max (1 - |φ|²) 0`. Then,
for the projected connection `∇ᴾ` and the Hilbert–Schmidt norms,

`|∇ᴾφ|² + r |∇ᴾβ|² ≤ C' r w₊ + C'`

everywhere, with `C' = 150 (1 + c' + 4 n² (1 + c') (1 + (1 + C)²) + C)⁵`,
`c' = 100 (n + 1) (1 + C) (1 + 6 c)³` and `n = dim M`, independent of `r` and of the solution. -/
theorem innerCovariantDerivative_add_mul_le_of_roughLaplacian_add_eq_zero
    [CompactSpace M] [I.Boundaryless] (hcov : cov.IsMetricCompatible)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hPP : ∀ x u, P x (P x u) = P x u) (hPadj : ∀ x (u w : V x), ⟪P x u, w⟫ = ⟪u, P x w⟫)
    (hφ : CMDiff ∞ (T% φ)) (hβ : CMDiff ∞ (T% β)) (hρ : ∀ x, MDiffAt (T% ρ) x)
    (hPφ : ∀ x, P x (φ x) = φ x) (hPβ : ∀ x, P x (β x) = 0)
    (heq : ∀ x, cov.roughLaplacian (∇ᵀ) (φ + β) x +
      (r / 4 * (‖φ x + β x‖ ^ 2 - 1)) • (φ x + β x) + (r / 2) • β x + ρ x = 0)
    (hr : 1 ≤ r)
    (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c)
    (hP₂ : ∀ x u w, ‖(∇ᵀ).hom (cov.hom cov) (cov.hom cov P) x u w‖ ≤ c * ‖u‖ * ‖w‖)
    (hP₃ : ∀ x, ‖(cov.hom cov).roughLaplacian (∇ᵀ) P x‖ ≤ c)
    (hP₄ : ∀ x, ‖cov.hom cov ((cov.hom cov).roughLaplacian (∇ᵀ) P) x‖ ≤ c)
    (hρ₀ : ∀ x, ‖ρ x‖ ≤ c * ‖φ x + β x‖)
    (hρ₁ : ∀ x, haveI := ContMDiffCovariantDerivative.projected cov hP
      ‖cov ρ x‖ ≤ c * (√((cov.projected P).innerCovariantDerivative φ φ x) +
        √((cov.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖))
    (hR : ∀ x u v s, ‖cov.curvatureTensor x u v s‖ ≤ c * r * ‖u‖ * ‖v‖ * ‖s‖)
    (hRT : ∀ x u v w, ‖(∇ᵀ).curvatureTensor x u v w‖ ≤ c * ‖u‖ * ‖v‖ * ‖w‖)
    (hD : ∀ x u s, haveI := ContMDiffCovariantDerivative.projected cov hP
      ‖∑ i, cov.derivCurvatureTensor (∇ᵀ) x (stdOrthonormalBasis ℝ (TangentSpace I x) i) u
          (stdOrthonormalBasis ℝ (TangentSpace I x) i) s‖ ≤
        c * r * (√((cov.projected P).innerCovariantDerivative φ φ x) +
          √((cov.projected P).innerCovariantDerivative β β x) + 1) * ‖u‖ * ‖s‖)
    (hs : ∀ x, ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + C / r)
    (ht : ∀ x, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖φ x‖ ^ 2) 0 + C / r ^ 2) (x : M) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).innerCovariantDerivative φ φ x +
        r * (cov.projected P).innerCovariantDerivative β β x ≤
      150 * (1 + (100 * (finrank ℝ E + 1) * (1 + C) * (1 + 6 * c) ^ 3 +
          4 * finrank ℝ E ^ 2 * (1 + 100 * (finrank ℝ E + 1) * (1 + C) * (1 + 6 * c) ^ 3) *
            (1 + (1 + C) ^ 2)) + C) ^ 5 * r * max (1 - ‖φ x‖ ^ 2) 0 +
        150 * (1 + (100 * (finrank ℝ E + 1) * (1 + C) * (1 + 6 * c) ^ 3 +
          4 * finrank ℝ E ^ 2 * (1 + 100 * (finrank ℝ E + 1) * (1 + C) * (1 + 6 * c) ^ 3) *
            (1 + (1 + C) ^ 2)) + C) ^ 5 := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have hn : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  have hc : 0 ≤ c := (ContinuousLinearMap.opNorm_nonneg _).trans (hP₁ x)
  have hC : 0 ≤ C := nonneg_of_sq_le_div_mul_max_add_div (by linarith) (ht x)
  have hS : (1 : ℝ) ≤ 1 + C := by linarith
  -- Taubes's coarse bounds bound both components by `1 + C`.
  have hB (y : M) : ‖φ y‖ ≤ 1 + C ∧ ‖β y‖ ≤ 1 + C := by
    have hCr : C / r ≤ C := div_le_self hC hr
    constructor <;> refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2 <;>
      nlinarith [hs y, sq_nonneg ‖φ y‖, sq_nonneg ‖β y‖]
  have hcovP : (cov.projected P).IsMetricCompatible :=
    hcov.projected (fun y ↦ (hP y).mdifferentiableAt (by simp)) hPadj hPP
  have hφ₂ : ContMDiff I 𝓘(ℝ) ∞ fun y ↦ ‖φ y‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hφ.inner_bundle hφ
  have hβ₂ : ContMDiff I 𝓘(ℝ) ∞ fun y ↦ ‖β y‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hβ.inner_bundle hβ
  have hdiv (y : M) (j : Fin (finrank ℝ (TangentSpace I y))) (a : V y)
      (ha : P y a = a ∨ P y a = 0) :=
    norm_sum_derivCurvatureTensor_projected_le hP hPP (hPadj y) hr (hR y) (hP₁ y) (hP₂ y)
      (by positivity) (fun u s ↦ hD y u s) j ha
  have hdiv_const := divergence_const_le hn hc hS
  have hcan (y : M) := remainder_canonical_le hP hPP hPadj hφ hβ hPφ hPβ heq hP₁ hP₂ hP₃ hP₄ hρ₀
    hρ₁ hB hC y (hρ y)
  have hcom (y : M) := remainder_complement_le hP hPP hPadj hφ hβ hPφ hPβ heq hP₁ hP₂ hP₃ hP₄ hρ₀
    hρ₁ hB hC y (hρ y)
  refine innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le
    (cov₁ := cov.projected P) (cov₂ := cov.projected P) hcovP hcovP hφ hβ
    ((contMDiff_roughLaplacian (cov.projected P) (∇ᵀ) φ).sub_section
      ((contMDiff_const.mul ((contMDiff_const.sub hφ₂).sub hβ₂)).smul_section hφ))
    ((contMDiff_roughLaplacian (cov.projected P) (∇ᵀ) β).add_section
      ((contMDiff_const.mul ((contMDiff_const.add hφ₂).add hβ₂)).smul_section hβ))
    (fun y ↦ (add_sub_cancel _ _).symm) (fun y ↦ rfl) (by positivity) hr hs ht
    (fun y ↦ (hcan y).1) (fun y ↦ (hcom y).1) (fun y ↦ (hcan y).2) (fun y ↦ (hcom y).2)
    (fun y u v s ↦ ?_) (fun y u v s ↦ ?_) (fun y u v w ↦ ?_) (fun y j ↦ ?_) (fun y j ↦ ?_) x
  -- The curvature of the projected connection, on both components, and the Riemann curvature.
  iterate 2
    refine (cov.norm_curvatureTensor_projected_le hP hPP (hPadj y) (hR y) (hP₁ y) u v s).trans ?_
    have := curvature_const_le hn hc hS hr
    gcongr
  · refine (hRT y u v w).trans ?_
    have := remainder_const_le hn hc hS
    gcongr
    nlinarith [mul_nonneg hn hc, mul_nonneg hn (sq_nonneg c)]
  -- The divergence of the curvature of the projected connection on the two components.
  · exact (hdiv y j (φ y) (Or.inl (hPφ y))).trans ((mul_le_mul_of_nonneg_right
      (divergence_mul_le hn hc (norm_nonneg _) (hB y).1) (by positivity)).trans_eq (by ring))
  · exact (hdiv y j (β y) (Or.inr (hPβ y))).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiv_const (norm_nonneg _)) (by positivity)).trans_eq (by ring))

end TauCeti.SeibergWitten

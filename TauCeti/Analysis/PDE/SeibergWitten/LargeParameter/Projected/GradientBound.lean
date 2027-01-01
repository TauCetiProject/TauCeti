/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Coercivity
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.RemainderDerivative
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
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

**Near the vacuum** the terms of size `r |∇ᴾφ|²` in the differentiated equations have a sign. The
derivative of the potential contributes `-(r / 2) ⟪φ, ∇ᴾ_v φ⟫²`. If the divergence of the curvature
of `∇` is the current `-(r / 2) ⟪J χ, ∇χ⟫ J` of the curvature equation up to a bounded error, it
contributes `-(r / 2) ⟪J φ, ∇ᴾ_v φ⟫²`. On a complex line the two add up to
`-(r / 2) |φ|² |∇ᴾ_v φ|²`. So where `q ≥ 1` bounds `r |1 - |φ|²|`, `r |β|` and the curvature of `∇`,
the function `S = |∇ᴾφ|² + |∇ᴾβ|²` satisfies `S ≤ (4 / r) Δ S + K (q / r)²`
(`TauCeti.SeibergWitten.`
`innerCovariantDerivative_add_le_mul_laplaceBeltrami_add_of_roughLaplacian_add_eq_zero`), from the
inequality of `TauCeti.SeibergWitten.innerCovariantDerivative_add_le_mul_laplaceBeltrami_add`.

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
* `TauCeti.SeibergWitten.`
  `innerCovariantDerivative_add_le_mul_laplaceBeltrami_add_of_roughLaplacian_add_eq_zero`: the
  coercive inequality `S ≤ (4 / r) Δ S + K (q / r)²` for `S = |∇ᴾφ|² + |∇ᴾβ|²` near the vacuum.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, *The Seiberg–Witten equations and the Weinstein conjecture*, Geom. Topol. 11
  (2007), 2117–2202, Section 2.
-/

public section

open Bundle CovariantDerivative Module TauCeti.Manifold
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

/-! ### Coercivity near the vacuum -/

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [ContMDiffCovariantDerivative cov ∞] in
/-- The derivative of `χ = φ + β` is bounded by the projected derivatives of its components. -/
theorem norm_add_apply_le_projected {x : M} (hPP : ∀ u, P x (P x u) = P x u)
    (hPadj : ∀ u w : V x, ⟪P x u, w⟫ = ⟪u, P x w⟫) {p : ℝ} (hp : ‖cov.hom cov P x‖ ≤ p)
    {φ β : Π y : M, V y} (hφ : MDiffAt (T% φ) x) (hβ : MDiffAt (T% β) x) (v : TangentSpace I x) :
    ‖cov (φ + β) x v‖ ≤ (1 + 3 * p) *
      (√((cov.projected P).innerCovariantDerivative φ φ x) +
        √((cov.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖) * ‖v‖ := by
  have hp₀ : 0 ≤ p := (ContinuousLinearMap.opNorm_nonneg _).trans hp
  have h (s : Π y : M, V y) : ‖cov s x v‖ ≤
      (√((cov.projected P).innerCovariantDerivative s s x) + 3 * p * ‖s x‖) * ‖v‖ :=
    (cov.norm_apply_le_sqrt_innerCovariantDerivative_projected_add hPP hPadj s v).trans
      (by gcongr)
  rw [cov.isCovariantDerivativeOnUniv.add hφ hβ, add_apply]
  refine (norm_add_le _ _).trans ((add_le_add (h φ) (h β)).trans ?_)
  rw [← add_mul]
  gcongr
  have := Real.sqrt_nonneg ((cov.projected P).innerCovariantDerivative φ φ x)
  have := Real.sqrt_nonneg ((cov.projected P).innerCovariantDerivative β β x)
  nlinarith [norm_nonneg (φ x), norm_nonneg (β x), mul_nonneg hp₀ (add_nonneg ‹0 ≤ √_› this)]

omit [FiniteDimensional ℝ E] [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ContMDiffCovariantDerivative cov ∞] in
/-- **The current of a spinor near the vacuum is that of its canonical component.** Let `J` be
skew-adjoint and commute with `P`, and let `P φ = φ`, `P β = 0`. Then the currents `⟪J χ, ∇χ⟫` of
`χ = φ + β` and `⟪J φ, ∇ᴾφ⟫` of `φ` differ by at most `|β| (|∇χ| + |∇P| |φ|)`. -/
private theorem abs_inner_sub_inner_projected_le {J : Π x : M, V x →L[ℝ] V x} {x : M}
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hPadj : ∀ u w : V x, ⟪P x u, w⟫ = ⟪u, P x w⟫) (hJn : ∀ s, ‖J x s‖ = ‖s‖)
    (hPJ : ∀ s, P x (J x s) = J x (P x s)) (hφ : MDiffAt (T% φ) x) (hβ : MDiffAt (T% β) x)
    (hPφ : ∀ y, P y (φ y) = φ y) (hPβ : ∀ y, P y (β y) = 0) (hP₁ : ‖cov.hom cov P x‖ ≤ c)
    (u : TangentSpace I x) :
    |⟪J x ((φ + β) x), cov (φ + β) x u⟫ - ⟪J x (φ x), cov.projected P φ x u⟫| ≤
      ‖β x‖ * (‖cov (φ + β) x u‖ + c * ‖u‖ * ‖φ x‖) := by
  -- On the kernel of `P`, `P ∇β = -(∇P) β`.
  have h₀ : P x (cov β x u) = -cov.hom cov P x u (β x) := by
    have h := covariantDerivative_clm_apply cov cov hP hβ u
    rw [show (fun y ↦ P y (β y)) = 0 from funext hPβ, cov.isCovariantDerivativeOnUniv.zero] at h
    exact (neg_eq_of_add_eq_zero_right (by simpa using h.symm)).symm
  have hφJ (s : V x) : ⟪J x (φ x), s⟫ = ⟪J x (φ x), P x s⟫ := by
    rw [← hPadj, hPJ, hPφ]
  have h₁ : ⟪J x ((φ + β) x), cov (φ + β) x u⟫ - ⟪J x (φ x), cov.projected P φ x u⟫ =
      ⟪J x (β x), cov (φ + β) x u⟫ - ⟪J x (φ x), cov.hom cov P x u (β x)⟫ := by
    rw [cov.projected_apply_of_apply_eq_self hPφ hP hφ, Pi.add_apply, map_add, inner_add_left,
      hφJ (cov (φ + β) x u), cov.isCovariantDerivativeOnUniv.add hφ hβ, add_apply, map_add, h₀,
      inner_add_right, inner_neg_right]
    ring
  rw [h₁]
  have h₂ : ‖cov.hom cov P x u (β x)‖ ≤ c * ‖u‖ * ‖β x‖ :=
    (cov.hom cov P x).le_of_opNorm₂_le_of_le hP₁ le_rfl le_rfl
  calc _ ≤ ‖J x (β x)‖ * ‖cov (φ + β) x u‖ + ‖J x (φ x)‖ * ‖cov.hom cov P x u (β x)‖ :=
        (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
    _ ≤ ‖β x‖ * ‖cov (φ + β) x u‖ + ‖φ x‖ * (c * ‖u‖ * ‖β x‖) := by
        rw [hJn, hJn]; gcongr
    _ = _ := by ring

/-- The arithmetic of the divergence bounds near the vacuum. With `d = |∇ᴾφ| + |∇ᴾβ|` and the
components of norms `a ≤ 2` and `e ≤ q / r`, all the terms are at most `b q (d + 1)` once
`b ≥ 300 (n + 1) (1 + 6 c)³`. -/
private theorem divergence_le_of_near_vacuum {n c q r a e d g b : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c)
    (hq : 1 ≤ q) (hr : 0 ≤ r) (he : 0 ≤ e) (ha₂ : a ≤ 2) (hd : 0 ≤ d)
    (hg : g ≤ (1 + 3 * c) * (d + 4)) (hre : r * e ≤ q) (hb : 300 * (n + 1) * (1 + 6 * c) ^ 3 ≤ b) :
    2 * c + n * (2 * q * c + 4 * c * c) * 2 + r / 2 * (e * (g + c * a)) * 4 ≤
      b * q * (d + 1) := by
  have h₁ : r / 2 * (e * (g + c * a)) * 4 ≤ 2 * q * ((1 + 3 * c) * (d + 4) + c * 2) := by
    calc r / 2 * (e * (g + c * a)) * 4 ≤ r / 2 * (e * ((1 + 3 * c) * (d + 4) + c * 2)) * 4 := by
          gcongr
      _ = 2 * (r * e) * ((1 + 3 * c) * (d + 4) + c * 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : 2 * c + n * (2 * q * c + 4 * c * c) * 2 + 2 * q * ((1 + 3 * c) * (d + 4) + c * 2) ≤
      (2 * c + n * (4 * c + 8 * c ^ 2) + 8 * (1 + 3 * c) + 4 * c) * (q * (d + 1)) := by
    have h₃ : 1 ≤ q * (d + 1) := by nlinarith
    have h₄ : q ≤ q * (d + 1) := by nlinarith
    have h₅ : c * 1 ≤ c * (q * (d + 1)) := by gcongr
    have h₆ : n * c * q ≤ n * c * (q * (d + 1)) := by gcongr
    have h₇ : n * c ^ 2 * 1 ≤ n * c ^ 2 * (q * (d + 1)) := by gcongr
    have h₈ : c * q ≤ c * (q * (d + 1)) := by gcongr
    linarith
  have h₃ : 2 * c + n * (4 * c + 8 * c ^ 2) + 8 * (1 + 3 * c) + 4 * c ≤ b := by
    refine le_trans ?_ hb
    rw [← sub_nonneg]
    ring_nf
    positivity
  calc _ ≤ (2 * c + n * (4 * c + 8 * c ^ 2) + 8 * (1 + 3 * c) + 4 * c) * (q * (d + 1)) := by
        linarith
    _ ≤ b * (q * (d + 1)) := by gcongr
    _ = _ := by ring

section NearVacuum

variable {J : Π x : M, V x →L[ℝ] V x} {q b : ℝ} {x : M}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPP : ∀ x u, P x (P x u) = P x u) (hPadj : ∀ u w : V x, ⟪P x u, w⟫ = ⟪u, P x w⟫)
  (hJn : ∀ s : V x, ‖J x s‖ = ‖s‖) (hφ : MDiffAt (T% φ) x) (hβ : MDiffAt (T% β) x)
  (hPβ : ∀ x, P x (β x) = 0) (hr : 0 ≤ r)
  (hP₁ : ‖cov.hom cov P x‖ ≤ c)
  (hq : 1 ≤ q) (hφ₂ : ‖φ x‖ ≤ 2) (hβ₂ : ‖β x‖ ≤ 2) (hβ₁ : r * ‖β x‖ ≤ q)
  (hb : 300 * (finrank ℝ E + 1) * (1 + 6 * c) ^ 3 ≤ b)

include hPP hPadj hφ hβ hr hP₁ hq hφ₂ hβ₂ hβ₁ hb in
omit [IsContMDiffRiemannianBundle I ∞ F V]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M]
  [ContMDiffCovariantDerivative cov ∞] in
/-- The error terms of the two divergence bounds near the vacuum are at most
`b q (|∇ᴾφ| + |∇ᴾβ| + 1)`. -/
private theorem divergence_error_le (j : Fin (finrank ℝ (TangentSpace I x))) :
    2 * c + finrank ℝ E * (2 * q * c + 4 * c * c) * 2 + r / 2 * (‖β x‖ *
        (‖cov (φ + β) x (stdOrthonormalBasis ℝ (TangentSpace I x) j)‖ + c * ‖φ x‖)) * 4 ≤
      b * q * (√((cov.projected P).innerCovariantDerivative φ φ x) +
        √((cov.projected P).innerCovariantDerivative β β x) + 1) := by
  have hc : 0 ≤ c := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  refine divergence_le_of_near_vacuum (Nat.cast_nonneg _) hc hq hr
    (norm_nonneg (β x)) hφ₂ (by positivity) ?_ hβ₁ hb
  have h := norm_add_apply_le_projected (hPP x) hPadj hP₁ hφ hβ
    (stdOrthonormalBasis ℝ (TangentSpace I x) j)
  rw [(stdOrthonormalBasis ℝ (TangentSpace I x)).orthonormal.1 j, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

include hPP hPadj hJn hφ hβ hPβ hr hP₁ hq hφ₂ hβ₂ hβ₁ hb

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- **The divergence of the curvature on the canonical component near the vacuum.** If the
divergence of the curvature of `∇`, applied to `s`, is the current `-(r / 2) ⟪J χ, ∇χ⟫ J s` of
`χ = φ + β` up to `c |s|`, and `r |β| ≤ q`, then the divergence of the curvature of `∇ᴾ`, applied to
`φ`, is the current `-(r / 2) ⟪J φ, ∇ᴾφ⟫ J φ` of `φ` up to `b q (|∇ᴾφ| + |∇ᴾβ| + 1)`. -/
private theorem norm_sum_derivCurvatureTensor_projected_canonical_le
    (hP₂ : ∀ u w, ‖(∇ᵀ).hom (cov.hom cov) (cov.hom cov P) x u w‖ ≤ c * ‖u‖ * ‖w‖)
    (hR : ∀ u v s, ‖cov.curvatureTensor x u v s‖ ≤ q * ‖u‖ * ‖v‖ * ‖s‖)
    (hD : ∀ u s, ‖∑ i, cov.derivCurvatureTensor (∇ᵀ) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) u
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) s +
          (r / 2 * ⟪J x ((φ + β) x), cov (φ + β) x u⟫) • J x s‖ ≤ c * ‖u‖ * ‖s‖)
    (hPJ : ∀ s, P x (J x s) = J x (P x s)) (hPφ : ∀ x, P x (φ x) = φ x)
    (j : Fin (finrank ℝ (TangentSpace I x))) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖∑ i, (cov.projected P).derivCurvatureTensor (∇ᵀ) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) (stdOrthonormalBasis ℝ (TangentSpace I x) j)
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) (φ x) +
          (r / 2 * ⟪J x (φ x), cov.projected P φ x (stdOrthonormalBasis ℝ (TangentSpace I x) j)⟫) •
            J x (φ x)‖ ≤
      b * q * (√((cov.projected P).innerCovariantDerivative φ φ x) +
        √((cov.projected P).innerCovariantDerivative β β x) + 1) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have hc : 0 ≤ c := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  refine le_trans ?_ (divergence_error_le hPP hPadj hφ hβ hr hP₁ hq hφ₂ hβ₂ hβ₁ hb j)
  set B := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hBj : ‖B j‖ = 1 := B.orthonormal.1 j
  set t := r / 2 * ⟪J x ((φ + β) x), cov (φ + β) x (B j)⟫
  have hDφ := hD (B j) (φ x)
  -- Compare with the image under `P` of the divergence of the curvature of `∇`.
  have h₁ := cov.norm_sum_derivCurvatureTensor_projected_sub_le_of_apply_eq_self (∇ᵀ) hP hPP
    hPadj hR hP₁ (fun p w e ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hP₂ p w) (norm_nonneg e))) B (B j) (hPφ x)
  have h₂ := (ContinuousLinearMap.isSymmetricProjection_of_apply (hPP x) hPadj).norm_apply_le
    (∑ i, cov.derivCurvatureTensor (∇ᵀ) x (B i) (B j) (B i) (φ x) + t • J x (φ x))
  have h₃ := abs_inner_sub_inner_projected_le (hP.mdifferentiableAt (by simp)) hPadj hJn hPJ hφ hβ
    hPφ hPβ hP₁ (B j)
  have hcard : (Fintype.card (Fin (finrank ℝ (TangentSpace I x))) : ℝ) = finrank ℝ E := by
    rw [Fintype.card_fin, finrank_tangentSpace]
  rw [hcard, hBj] at h₁
  rw [hBj, mul_one] at hDφ h₃
  set τ := r / 2 * ⟪J x (φ x), cov.projected P φ x (B j)⟫
  have h₄ : ‖(τ - t) • J x (φ x)‖ ≤
      r / 2 * (‖β x‖ * (‖cov (φ + β) x (B j)‖ + c * ‖φ x‖)) * 2 := by
    rw [norm_smul, hJn, ← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity), norm_sub_rev,
      Real.norm_eq_abs]
    gcongr
  calc _ = ‖(∑ i, (cov.projected P).derivCurvatureTensor (∇ᵀ) x (B i) (B j) (B i) (φ x) -
          P x (∑ i, cov.derivCurvatureTensor (∇ᵀ) x (B i) (B j) (B i) (φ x))) +
        P x (∑ i, cov.derivCurvatureTensor (∇ᵀ) x (B i) (B j) (B i) (φ x) + t • J x (φ x)) +
        (τ - t) • J x (φ x)‖ := by
        congr 1
        rw [map_add, map_smul, hPJ, hPφ]
        module
    _ ≤ finrank ℝ E * (2 * q * c + 4 * c * c) * 1 * ‖φ x‖ + c * ‖φ x‖ +
        r / 2 * (‖β x‖ * (‖cov (φ + β) x (B j)‖ + c * ‖φ x‖)) * 2 :=
      norm_add₃_le.trans (add_le_add_three h₁ (h₂.trans hDφ) h₄)
    _ ≤ finrank ℝ E * (2 * q * c + 4 * c * c) * 1 * 2 + c * 2 +
        r / 2 * (‖β x‖ * (‖cov (φ + β) x (B j)‖ + c * ‖φ x‖)) * 4 := by gcongr; norm_num
    _ = _ := by ring

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- **The divergence of the curvature on the complementary component near the vacuum.** Under the
hypotheses of the bound for the canonical component, the divergence of the curvature of `∇ᴾ`,
applied to `β`, is at most `b q (|∇ᴾφ| + |∇ᴾβ| + 1)`. -/
private theorem norm_sum_derivCurvatureTensor_projected_complement_le
    (hP₂ : ∀ u w, ‖(∇ᵀ).hom (cov.hom cov) (cov.hom cov P) x u w‖ ≤ c * ‖u‖ * ‖w‖)
    (hR : ∀ u v s, ‖cov.curvatureTensor x u v s‖ ≤ q * ‖u‖ * ‖v‖ * ‖s‖)
    (hD : ∀ u s, ‖∑ i, cov.derivCurvatureTensor (∇ᵀ) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) u
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) s +
          (r / 2 * ⟪J x ((φ + β) x), cov (φ + β) x u⟫) • J x s‖ ≤ c * ‖u‖ * ‖s‖)
    (j : Fin (finrank ℝ (TangentSpace I x))) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖∑ i, (cov.projected P).derivCurvatureTensor (∇ᵀ) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) (stdOrthonormalBasis ℝ (TangentSpace I x) j)
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) (β x)‖ ≤
      b * q * (√((cov.projected P).innerCovariantDerivative φ φ x) +
        √((cov.projected P).innerCovariantDerivative β β x) + 1) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have hc : 0 ≤ c := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  refine le_trans ?_ (divergence_error_le hPP hPadj hφ hβ hr hP₁ hq hφ₂ hβ₂ hβ₁ hb j)
  set B := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hBj : ‖B j‖ = 1 := B.orthonormal.1 j
  set t := r / 2 * ⟪J x ((φ + β) x), cov (φ + β) x (B j)⟫
  have hDβ := hD (B j) (β x)
  have h₁ := cov.norm_sum_derivCurvatureTensor_projected_le_of_apply_eq_zero (∇ᵀ) hP hPP
    hPadj hR hP₁ (fun p w e ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hP₂ p w) (norm_nonneg e))) B (B j) (hPβ x)
  have hcard : (Fintype.card (Fin (finrank ℝ (TangentSpace I x))) : ℝ) = finrank ℝ E := by
    rw [Fintype.card_fin, finrank_tangentSpace]
  rw [hcard, hBj] at h₁
  rw [hBj, mul_one] at hDβ
  have h₂ : ‖t • J x (β x)‖ ≤ r / 2 * (‖β x‖ * ‖cov (φ + β) x (B j)‖) * 4 := by
    rw [norm_smul, hJn, norm_mul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ r / 2 * (4 * ‖cov (φ + β) x (B j)‖) * ‖β x‖ := by
          gcongr
          refine (norm_inner_le_norm _ _).trans ?_
          rw [hJn]
          gcongr
          exact (norm_add_le _ _).trans (by linarith)
      _ = _ := by ring
  have h₃ := norm_sub_le (∑ i, cov.derivCurvatureTensor (∇ᵀ) x (B i) (B j) (B i) (β x) +
    t • J x (β x)) (t • J x (β x))
  rw [add_sub_cancel_right] at h₃
  calc _ ≤ (c * ‖β x‖ + r / 2 * (‖β x‖ * ‖cov (φ + β) x (B j)‖) * 4) +
        finrank ℝ E * (2 * q * c + 4 * c * c) * 1 * ‖β x‖ :=
        h₁.trans (by gcongr; exact h₃.trans (add_le_add hDβ h₂))
    _ ≤ (c * 2 + r / 2 * (‖β x‖ * (‖cov (φ + β) x (B j)‖ + c * ‖φ x‖)) * 4) +
        finrank ℝ E * (2 * q * c + 4 * c * c) * 1 * 2 := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

end NearVacuum

/-- The constants of the coercive inequality: for `K ≥ 128 (1 + n)⁴ (1 + b)⁴ b²` and `k ≤ b`, the
bound `K q ≤ r` gives the smallness which the inequality needs, and its error term is at most
`K (q / r)²`. -/
private theorem coercivity_const_le {n b k q r K : ℝ} (hn : 0 ≤ n) (hb : 1 ≤ b) (hk : 0 ≤ k)
    (hkb : k ≤ b) (hq : 1 ≤ q) (hK : 128 * ((1 + n) ^ 2 * (1 + b) ^ 2) ^ 2 * b ^ 2 ≤ K)
    (hKq : K * q ≤ r) :
    32 * ((1 + n) ^ 2 * (1 + b) ^ 2) * (k * q) ≤ r ∧
      128 * ((1 + n) ^ 2 * (1 + b) ^ 2) ^ 2 * (k * q / r) ^ 2 ≤ K * (q / r) ^ 2 := by
  set S := (1 + n) ^ 2 * (1 + b) ^ 2
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (one_le_pow₀ (by linarith))
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right hK (by linarith)).trans hKq)
    have h₁ : S * k ≤ S ^ 2 * b ^ 2 := by
      calc S * k ≤ S * b := by gcongr
        _ ≤ S * b * (S * b) := le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le hS hb)
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ q),
      (by positivity : 0 ≤ S ^ 2 * b ^ 2 * q)]
  · calc 128 * S ^ 2 * (k * q / r) ^ 2 = 128 * S ^ 2 * k ^ 2 * (q / r) ^ 2 := by ring
      _ ≤ 128 * S ^ 2 * b ^ 2 * (q / r) ^ 2 := by gcongr
      _ ≤ K * (q / r) ^ 2 := by gcongr

/-- **Coercivity of the projected system near the vacuum.** Let `∇` be a smooth metric connection on
a Riemannian vector bundle over a Riemannian manifold of dimension `n`, `P` a smooth field of
orthogonal projections and `χ = φ + β` with `P φ = φ`, `P β = 0` a smooth solution of

`∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ρ = 0`,

and suppose that the background bounds of
`TauCeti.SeibergWitten.innerCovariantDerivative_add_mul_le_of_roughLaplacian_add_eq_zero` on `P`,
`ρ` and the Riemann curvature hold with a constant `c`, and that `|φ|, |β| ≤ 2`. Let `J` be an
isometry of the fibre at `x` which commutes with `P`, such that `∇ᴾ_v φ` is in the span of `φ` and
`J φ` if `φ ≠ 0`, as on a complex line: `⟪φ, ∇ᴾ_v φ⟫² + ⟪J φ, ∇ᴾ_v φ⟫² = |φ|² |∇ᴾ_v φ|²`. Suppose
that at `x`, for some `q ≥ 1`,

* `r |1 - |φ|²| ≤ q`, `r |β| ≤ q`, and the curvature `R` of `∇` is at most `q`;
* the divergence of the curvature is the current of the spinor up to a bounded term:
  `|∑ᵢ (∇_{eᵢ} R)(u, eᵢ) s + (r / 2) ⟪J χ, ∇_u χ⟫ J s| ≤ c |u| |s|`.

If `b ≥ 300 (n + 1) (1 + 6 c)³` and `K ≥ 128 (1 + n)⁴ (1 + b)⁴ b²` and `K q ≤ r`, then the function
`S = |∇ᴾφ|² + |∇ᴾβ|²` satisfies at `x`

`S ≤ (4 / r) Δ S + K (q / r)²`. -/
theorem innerCovariantDerivative_add_le_mul_laplaceBeltrami_add_of_roughLaplacian_add_eq_zero
    (hcov : cov.IsMetricCompatible)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hPP : ∀ x u, P x (P x u) = P x u) (hPadj : ∀ x (u w : V x), ⟪P x u, w⟫ = ⟪u, P x w⟫)
    (hφ : CMDiff ∞ (T% φ)) (hβ : CMDiff ∞ (T% β)) (hρ : ∀ x, MDiffAt (T% ρ) x)
    (hPφ : ∀ x, P x (φ x) = φ x) (hPβ : ∀ x, P x (β x) = 0)
    (heq : ∀ x, cov.roughLaplacian (∇ᵀ) (φ + β) x +
      (r / 4 * (‖φ x + β x‖ ^ 2 - 1)) • (φ x + β x) + (r / 2) • β x + ρ x = 0)
    (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c)
    (hP₂ : ∀ x u w, ‖(∇ᵀ).hom (cov.hom cov) (cov.hom cov P) x u w‖ ≤ c * ‖u‖ * ‖w‖)
    (hP₃ : ∀ x, ‖(cov.hom cov).roughLaplacian (∇ᵀ) P x‖ ≤ c)
    (hP₄ : ∀ x, ‖cov.hom cov ((cov.hom cov).roughLaplacian (∇ᵀ) P) x‖ ≤ c)
    (hρ₀ : ∀ x, ‖ρ x‖ ≤ c * ‖φ x + β x‖)
    (hρ₁ : ∀ x, haveI := ContMDiffCovariantDerivative.projected cov hP
      ‖cov ρ x‖ ≤ c * (√((cov.projected P).innerCovariantDerivative φ φ x) +
        √((cov.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖))
    (hB : ∀ x, ‖φ x‖ ≤ 2 ∧ ‖β x‖ ≤ 2) {x : M}
    (hRT : ∀ u v w, ‖(∇ᵀ).curvatureTensor x u v w‖ ≤ c * ‖u‖ * ‖v‖ * ‖w‖)
    {J : Π x : M, V x →L[ℝ] V x} (hJn : ∀ s, ‖J x s‖ = ‖s‖)
    (hPJ : ∀ s, P x (J x s) = J x (P x s))
    (hline : ∀ v, ⟪φ x, cov.projected P φ x v⟫ ^ 2 + ⟪J x (φ x), cov.projected P φ x v⟫ ^ 2 =
      ‖φ x‖ ^ 2 * ‖cov.projected P φ x v‖ ^ 2)
    {q b K : ℝ} (hq : 1 ≤ q) (hφ₁ : r * |1 - ‖φ x‖ ^ 2| ≤ q) (hβ₁ : r * ‖β x‖ ≤ q)
    (hR : ∀ u v s, ‖cov.curvatureTensor x u v s‖ ≤ q * ‖u‖ * ‖v‖ * ‖s‖)
    (hD : ∀ u s, ‖∑ i, cov.derivCurvatureTensor (∇ᵀ) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) u
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) s +
          (r / 2 * ⟪J x ((φ + β) x), cov (φ + β) x u⟫) • J x s‖ ≤ c * ‖u‖ * ‖s‖)
    (hb : 300 * (finrank ℝ E + 1) * (1 + 6 * c) ^ 3 ≤ b)
    (hK : 128 * ((1 + finrank ℝ E) ^ 2 * (1 + b) ^ 2) ^ 2 * b ^ 2 ≤ K) (hKq : K * q ≤ r) :
    (cov.projected P).innerCovariantDerivative φ φ x +
        (cov.projected P).innerCovariantDerivative β β x ≤
      4 / r * laplaceBeltrami I ((cov.projected P).innerCovariantDerivative φ φ +
        (cov.projected P).innerCovariantDerivative β β) x + K * (q / r) ^ 2 := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have hn : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  have hc : 0 ≤ c := (ContinuousLinearMap.opNorm_nonneg _).trans (hP₁ x)
  have hc₃ : 1 + 6 * c ≤ (1 + 6 * c) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hc₂ : 1 + 2 * c ^ 2 ≤ (1 + 6 * c) ^ 3 := by nlinarith [pow_nonneg hc 3]
  have hcb (t : ℝ) (ht : t ≤ (1 + 6 * c) ^ 3) : t ≤ b := by
    refine (ht.trans ?_).trans hb
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hb₁ : 1 ≤ b := hcb 1 (by linarith)
  have hr : 0 ≤ r := le_trans (mul_nonneg (le_trans (by positivity) hK) (by linarith)) hKq
  obtain ⟨hsmall, herr⟩ := coercivity_const_le (n := finrank ℝ E) (k := 1 + 2 * c ^ 2) hn hb₁
    (by positivity) (hcb _ hc₂) hq hK hKq
  have hq' : q ≤ (1 + 2 * c ^ 2) * q := le_mul_of_one_le_left (by linarith) (by nlinarith)
  have hcovP : (cov.projected P).IsMetricCompatible :=
    hcov.projected (fun y ↦ (hP y).mdifferentiableAt (by simp)) hPadj hPP
  have hφ₂ : ContMDiff I 𝓘(ℝ) ∞ fun y ↦ ‖φ y‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hφ.inner_bundle hφ
  have hβ₂ : ContMDiff I 𝓘(ℝ) ∞ fun y ↦ ‖β y‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hβ.inner_bundle hβ
  have hφd := (hφ x).mdifferentiableAt (by simp)
  have hβd := (hβ x).mdifferentiableAt (by simp)
  have hconst : 100 * (finrank ℝ E + 1) * (1 + 1) * (1 + 6 * c) ^ 3 ≤ b := by
    refine le_trans ?_ hb
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ finrank ℝ E + 1) (by positivity :
      0 ≤ (1 + 6 * c) ^ 3)]
  have hB' (y : M) : ‖φ y‖ ≤ 1 + 1 ∧ ‖β y‖ ≤ 1 + 1 := by simpa only [one_add_one_eq_two] using hB y
  have hcan := (remainder_canonical_le hP hPP hPadj hφ hβ hPφ hPβ heq hP₁ hP₂ hP₃ hP₄ hρ₀
    hρ₁ hB' zero_le_one x (hρ x)).2
  have hcom := (remainder_complement_le hP hPP hPadj hφ hβ hPφ hPβ heq hP₁ hP₂ hP₃ hP₄ hρ₀
    hρ₁ hB' zero_le_one x (hρ x)).2
  have hcurv (u v : TangentSpace I x) (s : V x) : ‖(cov.projected P).curvatureTensor x u v s‖ ≤
      (1 + 2 * c ^ 2) * q * ‖u‖ * ‖v‖ * ‖s‖ := by
    refine (cov.norm_curvatureTensor_projected_le hP hPP (hPadj x) hR (hP₁ x) u v s).trans ?_
    gcongr
    nlinarith [sq_nonneg c]
  refine (innerCovariantDerivative_add_le_mul_laplaceBeltrami_add hcovP hcovP hφ hβ
    ((contMDiff_roughLaplacian (cov.projected P) (∇ᵀ) φ).sub_section
      ((contMDiff_const.mul ((contMDiff_const.sub hφ₂).sub hβ₂)).smul_section hφ))
    ((contMDiff_roughLaplacian (cov.projected P) (∇ᵀ) β).add_section
      ((contMDiff_const.mul ((contMDiff_const.add hφ₂).add hβ₂)).smul_section hβ))
    (fun y ↦ (add_sub_cancel _ _).symm) (fun y ↦ rfl) (by linarith) (hq.trans hq') hsmall (hB x).1
    (hφ₁.trans hq') (hβ₁.trans hq') (hcan.trans (by gcongr)) (hcom.trans (by gcongr)) hcurv hcurv
    (fun u v w ↦ (hRT u v w).trans (by gcongr; exact hcb c (by linarith))) hline
    (fun j ↦ ?_) (fun j ↦ ?_)).trans (add_le_add_right herr _)
  · exact (norm_sum_derivCurvatureTensor_projected_canonical_le hP hPP (hPadj x) hJn hφd hβd hPβ
      hr (hP₁ x) hq (hB x).1 (hB x).2 hβ₁ hb (hP₂ x) hR hD hPJ hPφ j).trans (by gcongr)
  · exact (norm_sum_derivCurvatureTensor_projected_complement_le hP hPP (hPadj x) hJn hφd hβd hPβ
      hr (hP₁ x) hq (hB x).1 (hB x).2 hβ₁ hb (hP₂ x) hR hD j).trans (by gcongr)

end TauCeti.SeibergWitten

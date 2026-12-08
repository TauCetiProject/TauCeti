/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DefectBound
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection

/-!
# Taubes's scaled `L²` energy bound for solutions of the large-parameter equations

On a closed symplectic four-manifold Taubes writes a solution of the Seiberg–Witten equations
perturbed by `r ω` through its normalized spinor `χ = φ + β`, with `φ` on the canonical line and
`β` on its orthogonal complement. Among his coarse estimates is the **scaled energy bound**

`‖∇φ‖₂² + ‖∇β‖₂² + r ‖β‖₂² + r ‖1 - |χ|²‖₂² ≤ C`,

together with, in frames compatible with the orientation of the manifold, `r⁻¹ ‖F‖₂² ≤ C` for the
curvature, with `C` independent of `r` and of the solution: the derivatives of the spinor are
bounded in `L²`, the vacuum defect `1 - |χ|²` has `L²` norm `O(r^(-1/2))` and the curvature has `L²`
norm `O(√r)`, the sizes these quantities have when a defect of order one and curvature of order `r`
concentrate in a tube of radius `r^(-1/2)` about a surface.
This file proves these bounds for the solutions of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds`: a Clifford module bundle with a
reference connection `∇`, twisted by a real one-form `θ` to `∇' = ∇ + θ ⊗ J`, whose curvature
two-form `dθ` is read in the frames `τ` as `G : M → ⋀² U`, and a field `Ω` of self-dual two-vectors
of norm `√2` read from a coclosed two-form `ω₀` of `M`. The derivatives are measured in the
Hilbert–Schmidt norm `|∇'σ|² = ⟪∇'σ, ∇'σ⟫` (`CovariantDerivative.innerCovariantDerivative`). Write
`L = (2 (C² + 8 C) + 2 √2 K_η) Vol(M)` for the constant of the `L¹` defect bound
`r ∫ |1 - |χ|²| ≤ L`
(`TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`).

**The gradient of `φ`.** The integrated Weitzenböck inequality for `φ`
(`TauCeti.SeibergWitten.`
`integral_innerCovariantDerivative_le_mul_integral_add_mul_integral_of_diracOperator_eq_zero`)
bounds `∫ |∇'φ|²` by `(r / 4) ∫ (1 - |χ|²) |φ|²`, at most `L / 2`, plus the coupling term
`C ∫ |φ| (|∇'β| + |φ| + |β|)`. The coupling term involves `∇'β`, whose `L²` norm is in turn
bounded by that of `∇'φ`, with the small factor `8 C² / r`
(`TauCeti.SeibergWitten.`
`integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero`).
Splitting `C |φ| |∇'β| ≤ 4 (C² + 1) C² |φ|² / r + r |∇'β|² / (16 (C² + 1))`, the two estimates
close: for `r ≥ max 1 (C² + 8 C)`,

`∫ |∇'φ|² ≤ L + (2 + 6 (C + 1)² + 16 C² (C² + 1)) Vol(M)`

(`TauCeti.SeibergWitten.integral_innerCovariantDerivative_le_of_diracOperator_eq_zero`). The
abstract bound
`TauCeti.SeibergWitten.inv_mul_integral_add_integral_add_integral_add_mul_integral_le` does not
apply to solutions directly: its Weitzenböck inequality for `φ` has a constant right side, which
for solutions is this coupling term.

**The defect.** Since `|χ|² ≤ 1 + (C² + 8 C) / r ≤ 2`, the defect is at most one in absolute
value, so `r ∫ (1 - |χ|²)² ≤ r ∫ |1 - |χ|²| ≤ L`
(`TauCeti.SeibergWitten.mul_integral_one_sub_norm_sq_sq_le_of_diracOperator_eq_zero`).

With the `L²` bound on `β` these give the scaled energy bound, with an explicit constant
depending only on `C`, `K_η` and `Vol(M)`
(`TauCeti.SeibergWitten.`
`integral_add_integral_add_mul_integral_add_mul_integral_le_of_diracOperator_eq_zero`).

**The self-dual curvature.** Squaring the coarse bound `|G⁺| ≤ (r / (4 √2)) w₊ + k`,
`w₊ = max (1 - |φ|²) 0`
(`TauCeti.SeibergWitten.norm_smul_add_hodgeStar_le_of_diracOperator_eq_zero`), and using
`w₊² ≤ w₊ ≤ |1 - |χ|²| + |β|²`, gives `r⁻¹ ∫ |G⁺|² ≤ (L + r ∫ |β|²) / 16 + 2 k² Vol(M)`
(`TauCeti.SeibergWitten.inv_mul_integral_norm_smul_add_hodgeStar_sq_le_of_diracOperator_eq_zero`),
bounded independently of `r` by the energy bound.

**The whole curvature.** The curvature equation prescribes only the self-dual part `G⁺`. But `G`
represents the exact form `dθ`, and when the frames carry the orientation of `M` to that of the
model, its two parts have equal energy, `∫ |G⁻|² = ∫ |G⁺|²`, because `∫_M dθ ∧ dθ = 0`
(`TauCeti.SeibergWitten.`
`integral_norm_smul_sub_hodgeStar_sq_eq_integral_norm_smul_add_hodgeStar_sq`).
So `G⁻` obeys the bound of `G⁺`
(`TauCeti.SeibergWitten.inv_mul_integral_norm_smul_sub_hodgeStar_sq_le_of_diracOperator_eq_zero`),
and with the energy bound on `r ∫ |β|²` the whole curvature satisfies Taubes's bound
`r⁻¹ ∫ |G|² ≤ C`, with `C` independent of `r` and of the solution
(`TauCeti.SeibergWitten.inv_mul_integral_norm_sq_le_of_diracOperator_eq_zero`).

## Main results

* `TauCeti.SeibergWitten.integral_innerCovariantDerivative_le_of_diracOperator_eq_zero`: the `L²`
  bound on `∇'φ`.
* `TauCeti.SeibergWitten.mul_integral_one_sub_norm_sq_sq_le_of_diracOperator_eq_zero`: the `L²`
  bound `r ‖1 - |χ|²‖₂² ≤ L` on the defect.
* `TauCeti.SeibergWitten.`
  `integral_add_integral_add_mul_integral_add_mul_integral_le_of_diracOperator_eq_zero`:
  the scaled energy bound.
* `TauCeti.SeibergWitten.inv_mul_integral_norm_smul_add_hodgeStar_sq_le_of_diracOperator_eq_zero`:
  the `L²` bound on the self-dual curvature.
* `TauCeti.SeibergWitten.inv_mul_integral_norm_smul_sub_hodgeStar_sq_le_of_diracOperator_eq_zero`:
  the `L²` bound on the anti-self-dual curvature.
* `TauCeti.SeibergWitten.inv_mul_integral_norm_sq_le_of_diracOperator_eq_zero`: the scaled `L²`
  bound `r⁻¹ ∫ |G|² ≤ C` on the curvature.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MeasureTheory TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- The Riemannian volume measure needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceEnergyBound :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-! ### Real-variable inequalities -/

/-- The coupling term of the integrated Weitzenböck inequality for `φ` at a point, with `p = |φ|`,
`q = |β|` and `h = |∇'β|`: if `p² + q² ≤ 2` and `r ≥ 1`, then
`C p (h + p + q) ≤ 8 C² (C² + 1) + r h² / (16 (C² + 1)) + 3 (C + 1)²`. -/
private theorem mul_mul_add_add_le {C p q h r : ℝ} (hr : 1 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p ^ 2 + q ^ 2 ≤ 2) :
    C * (p * (h + p + q)) ≤
      8 * C ^ 2 * (C ^ 2 + 1) + r / (16 * (C ^ 2 + 1)) * h ^ 2 + 3 * (C + 1) ^ 2 := by
  have hC1 : 0 < C ^ 2 + 1 := by positivity
  set μ := r / (16 * (C ^ 2 + 1)) with hμ
  -- `C p h ≤ C² p² / (4 μ) + μ h²`, and `C² p² / (4 μ) = 4 C² (C² + 1) p² / r`.
  have h₁ : C * p * h ≤ C ^ 2 * p ^ 2 / (4 * μ) + μ * h ^ 2 := by
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (C * p - 2 * μ * h)]
  have h₂ : C ^ 2 * p ^ 2 / (4 * μ) ≤ 8 * C ^ 2 * (C ^ 2 + 1) := by
    rw [div_le_iff₀ (by positivity), hμ]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg C) hC1.le, sq_nonneg q, sq_nonneg p,
      mul_nonneg (mul_nonneg (sq_nonneg C) hC1.le) (sub_nonneg.2 hr)]
  -- `p (p + q) ≤ 3`, and `C ≤ (C + 1)²`.
  have h₃ : p * (p + q) ≤ 3 := by nlinarith [sq_nonneg (p - q)]
  have h₄ : C * (p * (p + q)) ≤ 3 * (C + 1) ^ 2 := by
    nlinarith [mul_nonneg hp (add_nonneg hp hq), sq_nonneg (C + 1 / 2)]
  nlinarith

/-! ### Integrated inequalities on a closed manifold -/

section Integrals

variable [CompactSpace M]

omit [T2Space M]

/-- **The first term of the integrated Weitzenböck inequality for `φ`.** For continuous `p ≥ 0` and
`q ≥ 0` with `p² + q² ≤ 2` and `r ≥ 0`,
`(r / 4) ∫ (1 - p² - q²) p² ≤ (r / 2) ∫ |1 - (p² + q²)|`. -/
private theorem mul_integral_one_sub_sub_mul_le {p q : M → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hp : Continuous p) (hq : Continuous q) (hpq : ∀ x, p x ^ 2 + q x ^ 2 ≤ 2) :
    r / 4 * ∫ x, (1 - p x ^ 2 - q x ^ 2) * p x ^ 2 ∂riemannianVolume I M ≤
      r / 2 * ∫ x, |1 - (p x ^ 2 + q x ^ 2)| ∂riemannianVolume I M := by
  have hint {g : M → ℝ} (hg : Continuous g) : Integrable g (riemannianVolume I M) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : ∫ x, (1 - p x ^ 2 - q x ^ 2) * p x ^ 2 ∂riemannianVolume I M ≤
      ∫ x, 2 * |1 - (p x ^ 2 + q x ^ 2)| ∂riemannianVolume I M :=
    integral_mono (hint (by fun_prop)) (hint (by fun_prop)) fun x ↦ by
      have := hpq x
      rw [← sub_sub]
      nlinarith [le_abs_self (1 - p x ^ 2 - q x ^ 2), sq_nonneg (p x), sq_nonneg (q x),
        abs_nonneg (1 - p x ^ 2 - q x ^ 2)]
  rw [integral_const_mul] at hle
  nlinarith [mul_le_mul_of_nonneg_left hle hr]

/-- **The coupling term of the integrated Weitzenböck inequality for `φ`.** For continuous `p ≥ 0`,
`q ≥ 0` and `g ≥ 0` with `p² + q² ≤ 2` and `r ≥ 1`,
`C ∫ p (√g + p + q) ≤ (8 C² (C² + 1) + 3 (C + 1)²) Vol(M) + (r / (16 (C² + 1))) ∫ g`. -/
private theorem mul_integral_mul_add_add_le {p q g : M → ℝ} {C r : ℝ} (hr : 1 ≤ r)
    (hp : Continuous p) (hq : Continuous q) (hg : Continuous g) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hg0 : ∀ x, 0 ≤ g x) (hpq : ∀ x, p x ^ 2 + q x ^ 2 ≤ 2) :
    C * ∫ x, p x * (√(g x) + p x + q x) ∂riemannianVolume I M ≤
      (8 * C ^ 2 * (C ^ 2 + 1) + 3 * (C + 1) ^ 2) * riemannianTotalVolume I M +
        r / (16 * (C ^ 2 + 1)) * ∫ x, g x ∂riemannianVolume I M := by
  have hint {f : M → ℝ} (hf : Continuous f) : Integrable f (riemannianVolume I M) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_riemannianVolume,
    ← integral_add (integrable_const _) (hint (by fun_prop))]
  refine integral_mono (hint (by fun_prop)) (hint (by fun_prop)) fun x ↦ ?_
  have h := mul_mul_add_add_le (C := C) (h := √(g x)) hr (hp0 x) (hq0 x) (hpq x)
  rw [Real.sq_sqrt (hg0 x)] at h
  linarith

/-- **Closing the coupled estimates.** If `a, b ≥ 0`, `Vol ≥ 0`, `r ≥ 1`,
`a ≤ L / 2 + (8 C² (C² + 1) + 3 (C + 1)²) Vol + (r / (16 (C² + 1))) b` and
`b ≤ (8 C² / r) (a + 2 Vol)`, then `a ≤ L + (2 + 6 (C + 1)² + 16 C² (C² + 1)) Vol`. -/
private theorem le_add_mul_of_le_add_add_mul {a b vol L C r : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a)
    (hV : 0 ≤ vol)
    (hab : a ≤ L / 2 + (8 * C ^ 2 * (C ^ 2 + 1) + 3 * (C + 1) ^ 2) * vol +
      r / (16 * (C ^ 2 + 1)) * b)
    (hb : b ≤ 8 * C ^ 2 / r * (a + 2 * vol)) :
    a ≤ L + (2 + 6 * (C + 1) ^ 2 + 16 * C ^ 2 * (C ^ 2 + 1)) * vol := by
  -- `(r / (16 (C² + 1))) b ≤ (C² / (2 (C² + 1))) (a + 2 Vol) ≤ (a + 2 Vol) / 2`.
  have h : r / (16 * (C ^ 2 + 1)) * b ≤ (a + 2 * vol) / 2 :=
    calc r / (16 * (C ^ 2 + 1)) * b ≤ r / (16 * (C ^ 2 + 1)) * (8 * C ^ 2 / r * (a + 2 * vol)) := by
          gcongr
      _ = C ^ 2 / (2 * (C ^ 2 + 1)) * (a + 2 * vol) := by field_simp; ring
      _ ≤ 1 / 2 * (a + 2 * vol) :=
          mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; linarith)
            (by linarith)
      _ = (a + 2 * vol) / 2 := by ring
  nlinarith

end Integrals

/-- A symmetric idempotent `p` splits `‖s‖² = ‖p s‖² + ‖s - p s‖²`; this is the splitting
`|φ|² + |β|² = |χ|²` of a spinor into its components below. -/
private theorem norm_sq_add_norm_sq_sub_eq_norm_sq {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {p : G →L[ℝ] G} (hadj : ∀ u v, ⟪p u, v⟫ = ⟪u, p v⟫)
    (hpp : ∀ s, p (p s) = p s) (s : G) : ‖p s‖ ^ 2 + ‖s - p s‖ ^ 2 = ‖s‖ ^ 2 := by
  rw [(⟨LinearMap.ext hpp, hadj⟩ : (p : G →ₗ[ℝ] G).IsSymmetricProjection).norm_sq_eq_add_norm_sq s]
  simp

/-! ### The energy bound for solutions -/

section Solutions

variable [IsContMDiffRiemannianBundle I ∞ F V]
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (hcov : cov.IsMetricCompatible) (θ : SmoothForm I M ℝ 1)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
  (hJp : ∀ x, cov.hom cov J x = 0)
  (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → MDiff (T% (fun y ↦ c y (v y) (s y))))
  (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → ∀ x w, cov (fun y ↦ c y (v y) (s y)) x w =
      c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
  (τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : Π x : M, V x ≃ₗᵢ[ℝ] W)
  (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s) {G : M → ⋀[ℝ]^2 U}
  (hG : ∀ x u v, ⟪G x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = mextDeriv θ.val x ![u, v])
  {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ))
  {χ₀ : M → positiveHalfSpinors o ρ} (hχ₀ : ∀ x, κ x (σ x) = χ₀ x) {r : ℝ}
  {Ω η : M → ⋀[ℝ]^2 U}
  (hF : ∀ x, G x + o.hodgeStar hkl (G x) =
    r • (quadraticTwoForm o ρ hkl (χ₀ x) : ⋀[ℝ]^2 U) - (r / 4) • Ω x + η x)
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫ = ⟪u, P x v⟫) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  (hPκ : ∀ x, κ x (P x (σ x)) = cliffordProjection o ρ (Ω x) (χ₀ x))
  {c₁ c₂ K Kη : ℝ} (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂)
  (hR : ∀ x (s : V x), ‖(2 : ℝ)⁻¹ • ∑ i, ∑ j,
    c x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (c x (stdOrthonormalBasis ℝ (TangentSpace I x) j)
        (cov.curvatureTensor x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) j) s))‖ ≤ K * ‖s‖)
  (hη : ∀ x, ‖η x‖ ≤ Kη)
  (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x = 0)
  (hΩ : ∀ x, o.hodgeStar hkl (Ω x) = Ω x) (hΩ₂ : ∀ x, ‖Ω x‖ ^ 2 = 2)
  (oM : Manifold.Orientation I M (Fin (2 + 2))) {ω₀ : SmoothForm I M ℝ 2}
  (hδ : SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) ω₀ = 0)
  (hΩω : ∀ x u v, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = ω₀.val x ![u, v])
include hQ hkl hρ h₂ hcov hJs hJp hcl hcd hJc hcomp hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁
  hP₂ hR hη hD hΩ hΩ₂ hδ hΩω


variable [CompactSpace M] [I.Boundaryless]

omit [MeasurableSpace M] [BorelSpace M] hΩ hΩ₂ hδ hΩω in
/-- The coarse bound `|φ|² + |β|² = |χ|² ≤ 1 + (C² + 8 C) / r ≤ 2` for `r ≥ C² + 8 C`, `r > 0`. -/
private theorem norm_sq_add_norm_sq_le_two {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r) (hrK : C ^ 2 + 8 * C ≤ r)
    (x : M) : ‖P x (σ x)‖ ^ 2 + ‖σ x - P x (σ x)‖ ^ 2 ≤ 2 := by
  rw [norm_sq_add_norm_sq_sub_eq_norm_sq (hPadj x) (hPP x)]
  have := norm_sq_le_one_add_div_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc
    hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr x
  have : (C ^ 2 + 8 * C) / r ≤ 1 := (div_le_one hr).2 hrK
  linarith

/-- **The `L²` bound on the derivative of `φ` for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`, for
`r ≥ max 1 (C² + 8 C)` the component `φ = P χ` of a solution satisfies

`∫ |∇'φ|² ≤ (2 (C² + 8 C) + 2 √2 K_η) Vol(M) + (2 + 6 (C + 1)² + 16 C² (C² + 1)) Vol(M)`

for the Riemannian volume, the twisted connection `∇' = ∇ + b ⊗ J` and the Hilbert–Schmidt norm
`|∇'φ|² = ⟪∇'φ, ∇'φ⟫`: the bound depends on the geometry and the size of the forcing, not on `r`
or on the solution. -/
theorem integral_innerCovariantDerivative_le_of_diracOperator_eq_zero {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr1 : 1 ≤ r)
    (hrK : C ^ 2 + 8 * C ≤ r) :
    ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
        (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M ≤
      (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη) * riemannianTotalVolume I M +
        (2 + 6 * (C + 1) ^ 2 + 16 * C ^ 2 * (C ^ 2 + 1)) * riemannianTotalVolume I M := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  have hr0 : 0 < r := by linarith
  have hφ : CMDiff ∞ (T% (fun y ↦ P y (σ y))) := hP.clm_bundle_apply hσ
  have hβ : CMDiff ∞ (T% (fun y ↦ σ y - P y (σ y))) := hσ.sub_section hφ
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have hχ := norm_sq_add_norm_sq_le_two o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ
    hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr0 hrK
  -- The integrated Weitzenböck inequality for `φ`, the `L²` bound on `β` and the `L¹` defect bound.
  have hS₂ :=
    integral_innerCovariantDerivative_le_mul_integral_add_mul_integral_of_diracOperator_eq_zero
      o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ
      hP₁ hP₂ hR hη hD (r := r) hC
  have hS₁ := integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero
    o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ
    hP₁ hP₂ hR hη hD hC hr0 (by nlinarith [sq_nonneg C])
  have hL := mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs
    hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ oM
    hδ hΩω hC
    hr0
  simp only [← fun y ↦ norm_sq_add_norm_sq_sub_eq_norm_sq (hPadj y) (hPP y) (σ y)] at hL
  -- The two terms of the integrated inequality for `φ`, and `∫ |φ|² ≤ 2 Vol(M)`.
  have h₁ := mul_integral_one_sub_sub_mul_le (I := I) hr0.le hφ.continuous.norm_bundle
    hβ.continuous.norm_bundle hχ
  have h₂ := mul_integral_mul_add_add_le (I := I) (C := C) hr1 hφ.continuous.norm_bundle
    hβ.continuous.norm_bundle
    (cov'.contMDiff_innerCovariantDerivative hβ hβ).continuous (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) (fun y ↦ cov'.innerCovariantDerivative_self_nonneg _ y) hχ
  have hφ₂ := integral_le_mul_riemannianTotalVolume (I := I) (c := 2)
    (fun y ↦ sq_nonneg ‖P y (σ y)‖)
    fun y ↦ by nlinarith [hχ y, sq_nonneg ‖σ y - P y (σ y)‖]
  beta_reduce at h₁ h₂ hφ₂
  refine le_add_mul_of_le_add_add_mul (b := ∫ x, cov'.innerCovariantDerivative
      (fun z ↦ σ z - P z (σ z)) (fun z ↦ σ z - P z (σ z)) x ∂riemannianVolume I M) hr1
    (integral_nonneg fun y ↦ cov'.innerCovariantDerivative_self_nonneg _ y)
    riemannianTotalVolume_nonneg (by linarith) ?_
  exact (le_add_of_nonneg_right (by positivity)).trans (hS₁.trans (by gcongr))

/-- **Taubes's `L²` bound on the defect for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`, for
`r ≥ C² + 8 C` with `r > 0` the spinor `χ` of a solution satisfies

`r ∫ (1 - |χ|²)² ≤ (2 (C² + 8 C) + 2 √2 K_η) Vol(M)`. -/
theorem mul_integral_one_sub_norm_sq_sq_le_of_diracOperator_eq_zero {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hrK : C ^ 2 + 8 * C ≤ r) :
    r * ∫ x, (1 - ‖σ x‖ ^ 2) ^ 2 ∂riemannianVolume I M ≤
      (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη) * riemannianTotalVolume I M := by
  have hσc : Continuous fun x ↦ ‖σ x‖ ^ 2 := ((contMDiff_norm_sq_bundle I ∞ F V).comp hσ).continuous
  have hint {g : M → ℝ} (hg : Continuous g) : Integrable g (riemannianVolume I M) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine le_trans (mul_le_mul_of_nonneg_left (integral_mono (hint (by fun_prop))
    (hint (g := fun x ↦ |1 - ‖σ x‖ ^ 2|) (by fun_prop)) fun y ↦ ?_) hr.le)
    (mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl
      hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ oM hδ
      hΩω hC hr)
  have := norm_sq_le_one_add_div_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc
    hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr y
  have : (C ^ 2 + 8 * C) / r ≤ 1 := (div_le_one hr).2 hrK
  rw [← sq_abs]
  exact sq_le (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith [sq_nonneg ‖σ y‖]⟩)

/-- **Taubes's `L²` bound on the self-dual curvature for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`, for
`r ≥ max 1 (max (32 C) (C² + 8 C))` the self-dual part `G⁺ = (G + ⋆G) / 2` of the curvature of a
solution satisfies

`r⁻¹ ∫ |G⁺|² ≤ ((2 (C² + 8 C) + 2 √2 K_η) Vol(M) + r ∫ |β|²) / 16 + 2 k² Vol(M)`

with `β = χ - P χ` and `k = (C' + 1) / (2 √2) + K_η / 2`, `C' = 64 (C + 1)⁶`, the constant of the
pointwise bound `TauCeti.SeibergWitten.norm_smul_add_hodgeStar_le_of_diracOperator_eq_zero`. -/
theorem inv_mul_integral_norm_smul_add_hodgeStar_sq_le_of_diracOperator_eq_zero {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr1 : 1 ≤ r) (hr32 : 32 * C ≤ r)
    (hrK : C ^ 2 + 8 * C ≤ r) :
    r⁻¹ * ∫ x, ‖(2⁻¹ : ℝ) • (G x + o.hodgeStar hkl (G x))‖ ^ 2 ∂riemannianVolume I M ≤
      ((2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη) * riemannianTotalVolume I M +
          r * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂riemannianVolume I M) / 16 +
        2 * ((64 * (C + 1) ^ 6 + 1) / (2 * √2) + Kη / 2) ^ 2 * riemannianTotalVolume I M := by
  obtain ⟨k, hk⟩ : ∃ k, k = (64 * (C + 1) ^ 6 + 1) / (2 * √2) + Kη / 2 := ⟨_, rfl⟩
  rw [← hk]
  have hr0 : 0 < r := by linarith
  have hφ : CMDiff ∞ (T% (fun y ↦ P y (σ y))) := hP.clm_bundle_apply hσ
  have hβ : CMDiff ∞ (T% (fun y ↦ σ y - P y (σ y))) := hσ.sub_section hφ
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have hσn := hσ.continuous.norm_bundle
  have hβn := hβ.continuous.norm_bundle
  have hint {g : M → ℝ} (hg : Continuous g) : Integrable g (riemannianVolume I M) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL := mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs
    hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂
    oM hδ hΩω hC hr0
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- At each point, `r⁻¹ |G⁺|² ≤ (r / 16) (|1 - |χ|²| + |β|²) + 2 k²`.
  have hpt (y : M) : r⁻¹ * ‖(2⁻¹ : ℝ) • (G y + o.hodgeStar hkl (G y))‖ ^ 2 ≤
      r / 16 * (|1 - ‖σ y‖ ^ 2| + ‖σ y - P y (σ y)‖ ^ 2) + 2 * k ^ 2 := by
    have hGp := norm_smul_add_hodgeStar_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp
      hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ hC hr1
      hr32 hrK y
    set w := max (1 - ‖P y (σ y)‖ ^ 2) 0
    -- `w² ≤ w ≤ |1 - |χ|²| + |β|²`, since `0 ≤ w ≤ 1` and `|χ|² = |φ|² + |β|²`.
    have hw : w ^ 2 ≤ |1 - ‖σ y‖ ^ 2| + ‖σ y - P y (σ y)‖ ^ 2 := by
      rw [← norm_sq_add_norm_sq_sub_eq_norm_sq (hPadj y) (hPP y)]
      refine (sq_le (le_max_right _ _) (max_le (by linarith [sq_nonneg ‖P y (σ y)‖])
        zero_le_one)).trans (max_le ?_ (by positivity))
      linarith [le_abs_self (1 - (‖P y (σ y)‖ ^ 2 + ‖σ y - P y (σ y)‖ ^ 2))]
    -- `|G⁺|² ≤ (r w / (4 √2) + k)² ≤ r² w² / 16 + 2 k²`.
    have h₁ : ‖(2⁻¹ : ℝ) • (G y + o.hodgeStar hkl (G y))‖ ^ 2 ≤ r ^ 2 * w ^ 2 / 16 + 2 * k ^ 2 := by
      have hGk : ‖(2⁻¹ : ℝ) • (G y + o.hodgeStar hkl (G y))‖ ≤ r / (4 * √2) * w + k := by
        rw [hk]; linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) hGk 2).trans ?_
      have : (r / (4 * √2) * w) ^ 2 = r ^ 2 * w ^ 2 / 32 := by
        rw [div_mul_eq_mul_div, div_pow, mul_pow, mul_pow, hs2]
        ring
      nlinarith [sq_nonneg (r / (4 * √2) * w - k)]
    calc r⁻¹ * ‖(2⁻¹ : ℝ) • (G y + o.hodgeStar hkl (G y))‖ ^ 2
        ≤ r⁻¹ * (r ^ 2 * w ^ 2 / 16 + 2 * k ^ 2) := by gcongr
      _ = r / 16 * w ^ 2 + r⁻¹ * (2 * k ^ 2) := by field_simp
      _ ≤ r / 16 * (|1 - ‖σ y‖ ^ 2| + ‖σ y - P y (σ y)‖ ^ 2) + 2 * k ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
            (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hr1))
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
    (hint (g := fun y ↦ r / 16 * (|1 - ‖σ y‖ ^ 2| + ‖σ y - P y (σ y)‖ ^ 2) + 2 * k ^ 2)
      (by fun_prop)) (.of_forall hpt)).trans ?_
  rw [integral_add (hint (by fun_prop)) (integrable_const _), integral_const_mul,
    integral_add (hint (by fun_prop)) (hint (by fun_prop)), integral_const_riemannianVolume]
  linarith

/-- **Taubes's scaled `L²` energy bound for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`, for
`r ≥ max 1 (C² + 8 C)` the components `φ = P χ` and `β = χ - P χ` of a solution satisfy

`∫ |∇'φ|² + ∫ |∇'β|² + r ∫ |β|² + r ∫ (1 - |χ|²)² ≤ (2 + 128 C²) S`

with `S = (2 (C² + 8 C) + 2 √2 K_η + 4 + 6 (C + 1)² + 16 C² (C² + 1)) Vol(M)`, for the Riemannian
volume, the twisted connection `∇' = ∇ + b ⊗ J` and the Hilbert–Schmidt norms
`|∇'σ|² = ⟪∇'σ, ∇'σ⟫`. The right side depends on the geometry and the size of the forcing, not on
`r` or on the solution. -/
theorem integral_add_integral_add_mul_integral_add_mul_integral_le_of_diracOperator_eq_zero
    {C : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr1 : 1 ≤ r)
    (hrK : C ^ 2 + 8 * C ≤ r) :
    ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
          (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M +
        ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
          (fun z ↦ σ z - P z (σ z)) (fun z ↦ σ z - P z (σ z)) x ∂riemannianVolume I M +
        r * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂riemannianVolume I M +
        r * ∫ x, (1 - ‖σ x‖ ^ 2) ^ 2 ∂riemannianVolume I M ≤
      (2 + 128 * C ^ 2) * ((2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη + 4 + 6 * (C + 1) ^ 2 +
          16 * C ^ 2 * (C ^ 2 + 1)) * riemannianTotalVolume I M) := by
  set vol := riemannianTotalVolume I M
  set L := (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη) * vol
  set A := L + (2 + 6 * (C + 1) ^ 2 + 16 * C ^ 2 * (C ^ 2 + 1)) * vol
  have hr0 : 0 < r := by linarith
  have hV : 0 ≤ vol := riemannianTotalVolume_nonneg
  have hB : 0 ≤ (2 + 6 * (C + 1) ^ 2 + 16 * C ^ 2 * (C ^ 2 + 1)) * vol := by positivity
  -- The bounds on `∇'φ`, on `∇'β` and `β`, and on the defect.
  have ha := integral_innerCovariantDerivative_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs
    hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂
    oM hδ hΩω hC hr1 hrK
  have hb := integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero
    o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ
    hP₁ hP₂ hR hη hD hC hr0 (by nlinarith [sq_nonneg C])
  have hd := mul_integral_one_sub_norm_sq_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs
    hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂
    oM hδ hΩω hC hr0 hrK
  have hL := mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs
    hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂
    oM hδ hΩω hC hr0
  have hL0 : 0 ≤ L := le_trans (mul_nonneg hr0.le (integral_nonneg fun _ ↦ abs_nonneg _)) hL
  have hA : 0 ≤ A + 2 * vol := by positivity
  -- `∫ |φ|² ≤ 2 Vol(M)`, since `|φ|² ≤ |χ|² ≤ 2`.
  have hχ := norm_sq_add_norm_sq_le_two o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ
    hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr0 hrK
  have hφ₂ := integral_le_mul_riemannianTotalVolume (I := I) (c := 2)
    (fun y ↦ sq_nonneg ‖P y (σ y)‖)
    fun y ↦ by nlinarith [hχ y, sq_nonneg ‖σ y - P y (σ y)‖]
  -- `∫ |∇'β|² + r ∫ |β|² ≤ 16 X` with `X = 8 C² (A + 2 Vol(M))`.
  set b := ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
    (fun z ↦ σ z - P z (σ z)) (fun z ↦ σ z - P z (σ z)) x ∂riemannianVolume I M
  set t := ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂riemannianVolume I M
  have hb0 : 0 ≤ b := integral_nonneg fun y ↦ innerCovariantDerivative_self_nonneg _ _ y
  have hX : b + r / 16 * t ≤ 8 * C ^ 2 * (A + 2 * vol) := by
    refine hb.trans ?_
    calc 8 * C ^ 2 / r * (_ + ∫ x, ‖P x (σ x)‖ ^ 2 ∂riemannianVolume I M)
        ≤ 8 * C ^ 2 / r * (A + 2 * vol) := by gcongr
      _ ≤ 8 * C ^ 2 * (A + 2 * vol) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
          nlinarith [mul_nonneg (sq_nonneg C) hA]
  have hbt : b + r * t ≤ 16 * (8 * C ^ 2 * (A + 2 * vol)) := by nlinarith
  have hS : A + 2 * vol = (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη + 4 + 6 * (C + 1) ^ 2 +
      16 * C ^ 2 * (C ^ 2 + 1)) * vol := by ring
  have hAL : L ≤ A := le_add_of_nonneg_right hB
  rw [← hS]
  nlinarith [hbt, hAL]

/-- **Taubes's `L²` bound on the anti-self-dual curvature for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.inv_mul_integral_norm_smul_add_hodgeStar_sq_le_of_diracOperator_eq_zero`,
suppose that the frames `τ x` carry the orientation `oM` of `M` to the orientation `o` of `U`. Then
the anti-self-dual part `G⁻ = (G - ⋆G) / 2` of the curvature obeys the bound of the self-dual part,

`r⁻¹ ∫ |G⁻|² ≤ ((2 (C² + 8 C) + 2 √2 K_η) Vol(M) + r ∫ |β|²) / 16 + 2 k² Vol(M)`

with `β = χ - P χ` and `k = (C' + 1) / (2 √2) + K_η / 2`, `C' = 64 (C + 1)⁶`: the curvature
equation prescribes only `G⁺`, but the two parts of the two-vectors `G`, which represent the exact
form `dθ`, have equal energy (`TauCeti.SeibergWitten.`
`integral_norm_smul_sub_hodgeStar_sq_eq_integral_norm_smul_add_hodgeStar_sq`). -/
theorem inv_mul_integral_norm_smul_sub_hodgeStar_sq_le_of_diracOperator_eq_zero {C : ℝ}
    (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr1 : 1 ≤ r) (hr32 : 32 * C ≤ r)
    (hrK : C ^ 2 + 8 * C ≤ r) :
    r⁻¹ * ∫ x, ‖(2⁻¹ : ℝ) • (G x - o.hodgeStar hkl (G x))‖ ^ 2 ∂riemannianVolume I M ≤
      ((2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη) * riemannianTotalVolume I M +
          r * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂riemannianVolume I M) / 16 +
        2 * ((64 * (C + 1) ^ 6 + 1) / (2 * √2) + Kη / 2) ^ 2 * riemannianTotalVolume I M := by
  rw [integral_norm_smul_sub_hodgeStar_sq_eq_integral_norm_smul_add_hodgeStar_sq o τ θ hkl oM
    hτo hG]
  exact inv_mul_integral_norm_smul_add_hodgeStar_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂
    hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη
    hD hΩ hΩ₂ oM hδ hΩω hC hr1 hr32 hrK

/-- **Taubes's scaled `L²` bound on the curvature for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.inv_mul_integral_norm_smul_sub_hodgeStar_sq_le_of_diracOperator_eq_zero`,
the whole curvature satisfies

`r⁻¹ ∫ |G|² ≤ (L + (2 + 128 C²) S) / 8 + 4 k² Vol(M)`

with `L = (2 (C² + 8 C) + 2 √2 K_η) Vol(M)`, `k = (C' + 1) / (2 √2) + K_η / 2`, `C' = 64 (C + 1)⁶`,
and `S = (2 (C² + 8 C) + 2 √2 K_η + 4 + 6 (C + 1)² + 16 C² (C² + 1)) Vol(M)` the constant of the
scaled energy bound. The right side depends on the geometry and the size of the forcing, not on `r`
or on the solution: the curvature has `L²` norm `O(√r)`. The two-vectors `G`, which represent the
exact form `dθ`, have `∫ |G|² = 2 ∫ |G⁺|²`
(`TauCeti.SeibergWitten.integral_norm_sq_eq_two_mul_integral_norm_smul_add_hodgeStar_sq`), and the
scaled energy bound controls the term `r ∫ |β|²` of the bound on `G⁺`. -/
theorem inv_mul_integral_norm_sq_le_of_diracOperator_eq_zero {C : ℝ}
    (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr1 : 1 ≤ r) (hr32 : 32 * C ≤ r)
    (hrK : C ^ 2 + 8 * C ≤ r) :
    r⁻¹ * ∫ x, ‖G x‖ ^ 2 ∂riemannianVolume I M ≤
      ((2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη) * riemannianTotalVolume I M +
          (2 + 128 * C ^ 2) * ((2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη + 4 + 6 * (C + 1) ^ 2 +
            16 * C ^ 2 * (C ^ 2 + 1)) * riemannianTotalVolume I M)) / 8 +
        4 * ((64 * (C + 1) ^ 6 + 1) / (2 * √2) + Kη / 2) ^ 2 * riemannianTotalVolume I M := by
  have hsd := inv_mul_integral_norm_smul_add_hodgeStar_sq_le_of_diracOperator_eq_zero o hQ hkl hρ
    h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη
    hD hΩ hΩ₂ oM hδ hΩω hC hr1 hr32 hrK
  -- The scaled energy bound bounds `r ∫ |β|²`, since its other three terms are nonnegative.
  have hE := integral_add_integral_add_mul_integral_add_mul_integral_le_of_diracOperator_eq_zero o
    hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁
    hP₂ hR hη hD hΩ hΩ₂ oM hδ hΩω hC hr1 hrK
  have hφ : 0 ≤ ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
      (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M :=
    integral_nonneg fun y ↦ innerCovariantDerivative_self_nonneg _ _ y
  have hβ : 0 ≤ ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
      (fun z ↦ σ z - P z (σ z)) (fun z ↦ σ z - P z (σ z)) x ∂riemannianVolume I M :=
    integral_nonneg fun y ↦ innerCovariantDerivative_self_nonneg _ _ y
  have hd : 0 ≤ r * ∫ x, (1 - ‖σ x‖ ^ 2) ^ 2 ∂riemannianVolume I M :=
    mul_nonneg (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [integral_norm_sq_eq_two_mul_integral_norm_smul_add_hodgeStar_sq o τ θ hkl oM hτo hG,
    mul_left_comm]
  linarith

end Solutions

end TauCeti.SeibergWitten

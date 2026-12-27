/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.L2Bounds
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.Weitzenbock
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.VectorEquation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Taubes's coarse bounds for solutions of the large-parameter equations

On a closed symplectic four-manifold Taubes writes a solution of the Seiberg–Witten equations
perturbed by `r ω` through its normalized spinor `χ = φ + β`, with `φ` on the canonical line and
`β` on its orthogonal complement, and proves the coarse pointwise bounds

`|χ|² ≤ 1 + C / r`,   `|β|² ≤ (4 C² / r) (1 - |φ|²) + O(r⁻²)`,

and the `L²` bound `‖∇β‖₂ + √r ‖β‖₂ ≤ C r^(-1/2) (‖∇φ‖₂ + 1)`, with `C` independent of `r` and of
the solution. This file derives them from the Dirac equation
and the curvature equation, on a closed Riemannian manifold, in the setting of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.VectorEquation`: a Clifford module bundle `V`
with Clifford multiplication `c`, a field `J` of complex structures, a reference connection `∇`,
and the twisted connection `∇' = ∇ + b ⊗ J` of the solution, read at every point in a Clifford
frame `(τ, κ)` of a model Clifford module.

**The vector equation as an estimate.** At each point the Dirac equation `D' χ = 0` and the
curvature equation give Taubes's vector equation
(`TauCeti.SeibergWitten.roughLaplacian_add_smul_add_smul_add_eq_zero_of_diracOperator_eq_zero`).
Its remainder collects the Clifford contraction of the curvature of `∇` and the forcing `η`, so
if the former is bounded by `K |χ|`, then

`|∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) β| ≤ (K + (√2 / 2) |η|) |χ|`

(`TauCeti.SeibergWitten.norm_roughLaplacian_add_smul_add_smul_le_of_diracOperator_eq_zero`). Here
`φ = P χ` for an endomorphism `P` which the frame carries to the Clifford projection `P(Ω)` of the
canonical line, and `β = χ - P χ`.

**The global bounds.** On a closed manifold, let `P` be a smooth field of self-adjoint
projections commuting with `J`, read at every point as `P(Ω)` on the spinor, with `|∇P| ≤ c₁` and
`|∇*∇P| ≤ c₂` for the reference connection `∇`. The estimate above is the hypothesis of the
projected Weitzenböck inequalities
(`TauCeti.SeibergWitten.neg_laplaceBeltrami_norm_sq_div_two_add_le_canonical`) for the twisted
connection `∇'`. Those inequalities differentiate `P` with `∇'`, which depends on the solution;
but `P` commutes with `J`, and `J` is parallel for `∇`, so the derivatives of `P` for `∇'` and
for `∇` agree (`CovariantDerivative.hom_addOneForm_smulRightOneForm`,
`CovariantDerivative.roughLaplacian_hom_addOneForm_smulRightOneForm`). The maximum principle then
gives, for every `C ≥ 2 n c₁ + c₂ + K + (√2 / 2) K_η` with `|η| ≤ K_η` and `n = dim M`,

* `|χ|² ≤ 1 + (C² + 8 C) / r` for every `r > 0`
  (`TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`);
* `|χ - P χ|² ≤ (4 C² / r) (1 - |P χ|²) + (128 C² + 128 C³ + 4 C⁴ + 64 C⁶) / r²` for
  `r ≥ max 1 (max (32 C) (C² + 8 C))`
  (`TauCeti.SeibergWitten.norm_sub_sq_le_div_mul_one_sub_add_div_sq_of_diracOperator_eq_zero`).

**The `L²` bound on `β`.** On a closed manifold the Laplacian of `|β|²` integrates to zero, so
integrating the projected Weitzenböck inequality for `β` over the Riemannian volume gives Taubes's
`L²` bound
(`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_laplaceBeltrami`): for
`0 < r` and `8 C ≤ r`,

`∫ |∇'β|² + (r / 16) ∫ |β|² ≤ (8 C² / r) (∫ |∇'φ|² + ∫ |φ|²)`

(`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero`),
with the Hilbert–Schmidt norm of `∇'φ` on the right; the same holds with the Hilbert–Schmidt norm
of `∇'β` on the left
(`TauCeti.SeibergWitten.`
`integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero`), since the
projected Weitzenböck inequalities hold with Hilbert–Schmidt norms on their left sides. With
`|φ|² ≤ |χ|² ≤ 2` once `C² + 8 C ≤ r`,
this is `‖∇'β‖₂ + √r ‖β‖₂ ≤ (16 C / √r) (‖∇'φ‖₂ + √(2 Vol M))`
(`TauCeti.SeibergWitten.`
`sqrt_integral_norm_sq_add_sqrt_mul_sqrt_integral_norm_sq_le_of_diracOperator_eq_zero`): the
component `β` and its derivative are smaller by `r^(-1/2)` than the derivative of `φ`, in `L²`.
Integrating the projected Weitzenböck inequality for `φ` in the same way gives
`∫ |∇'φ|² ≤ (r / 4) ∫ (1 - |χ|²) |φ|² + C ∫ |φ| (|∇'β| + |φ| + |β|)`
(`TauCeti.SeibergWitten.`
`integral_innerCovariantDerivative_le_mul_integral_add_mul_integral_of_diracOperator_eq_zero`);
together with the `L¹` defect bound these close to Taubes's scaled energy bound
(`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.EnergyBound`).

The constant `C` depends on the geometry (`P`, the curvature of `∇`) and the size of the forcing,
not on `r` or on the connection `∇'` of the solution. The frames, the projection field `P` and the
reference connection are inputs here: on a symplectic four-manifold they come from the canonical
`Spinᶜ` structure, its canonical connection `A₀` and the symplectic form, whose global
construction is not part of this file.

**The curvature bounds.** When `Ω` is self-dual of norm `√2`, as the symplectic form is for a
compatible metric, the Clifford projection `P(Ω)` is an orthogonal projection, so the frame
carries `φ` to `P(Ω) χ₀` on the canonical line and `β` to `χ₀ - P(Ω) χ₀` off it. With `F = -G`,
the curvature equation is then the equation `F + ⋆F = (r / 4) Ω - q(√r χ₀) - η` of the pointwise
curvature bounds of `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature`, and the two
bounds above put their hypotheses in the form those bounds use. With `w₊ = max (1 - |φ|²) 0` and
the single constant `C' = 64 (C + 1)⁶`, for `r ≥ max 1 (max (32 C) (C² + 8 C))`:

* `|β|² ≤ (C' / r) w₊ + C' / r²`
  (`TauCeti.SeibergWitten.norm_sub_sq_le_div_mul_max_add_div_sq_of_diracOperator_eq_zero`);
* the self-dual part of the curvature satisfies
  `|G⁺| ≤ (r / (4 √2)) w₊ + (C' + 1) / (2 √2) + K_η / 2`
  (`TauCeti.SeibergWitten.norm_smul_add_hodgeStar_le_of_diracOperator_eq_zero`);
* the `Ω`-component of the curvature is `-r w₊ / 8` up to a bounded error,
  `|⟪Ω, G⟫ / 2 + r w₊ / 8| ≤ C' / 4 + √2 K_η / 4`
  (`TauCeti.SeibergWitten.abs_inner_div_two_add_le_of_diracOperator_eq_zero`). For `F = -G` this
  is the coefficient `c = ⟪Ω, F⟫ / 2 = r w₊ / 8 + O(1)` of the metric in the Hermitian part of
  `F`, through which a lower bound on the Hermitian part bounds the anti-self-dual part of `F`.

For every `r > 0` the density of Taubes's defect energy is bounded by the `Ω`-component,
`(r / 4) |1 - |χ|²| ≤ -⟪Ω, G⟫ + (C² + 8 C) / 2 + √2 K_η / 2`
(`TauCeti.SeibergWitten.div_mul_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`). When the
frames read `Ω` from a coclosed two-form `ω₀` of `M`, such as a closed self-dual form (as for the
symplectic form), the `Ω`-component integrates to zero over the manifold
(`TauCeti.SeibergWitten.integral_inner_eq_zero_of_codifferential_eq_zero`), which gives Taubes's
`L¹` bound on the defect
(`TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`, in
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DefectBound`).

## Main results

* `TauCeti.SeibergWitten.norm_roughLaplacian_add_smul_add_smul_le_of_diracOperator_eq_zero`:
  Taubes's vector equation at a point, as a bound on `∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) β`,
  and with a uniform constant for solutions on all of `M`
  (`TauCeti.SeibergWitten.`
  `norm_roughLaplacian_add_smul_add_smul_le_mul_norm_of_diracOperator_eq_zero`).
* `TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`: `|χ|² ≤ 1 + O(r⁻¹)`,
  and so `|χ|² ≤ 2` and `|P χ|² ≤ 2` once `r ≥ C² + 8 C`
  (`TauCeti.SeibergWitten.norm_sq_le_two_of_diracOperator_eq_zero`,
  `TauCeti.SeibergWitten.norm_apply_sq_le_two_of_diracOperator_eq_zero`).
* `TauCeti.SeibergWitten.norm_sub_sq_le_div_mul_one_sub_add_div_sq_of_diracOperator_eq_zero`:
  `|β|² ≤ (4 C² / r) (1 - |φ|²) + O(r⁻²)`.
* `TauCeti.SeibergWitten.norm_sub_sq_le_div_mul_max_add_div_sq_of_diracOperator_eq_zero`:
  `|β|² ≤ (C' / r) w₊ + C' / r²`.
* `TauCeti.SeibergWitten.norm_smul_add_hodgeStar_le_of_diracOperator_eq_zero`: the coarse bound
  `|G⁺| ≤ (r / (4 √2)) w₊ + O(1)` on the self-dual part of the curvature.
* `TauCeti.SeibergWitten.abs_inner_div_two_add_le_of_diracOperator_eq_zero`: the `Ω`-component of
  the curvature is `-r w₊ / 8 + O(1)`.
* `TauCeti.SeibergWitten.div_mul_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`: the defect
  density is bounded by the `Ω`-component.
* `TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero`:
  `∫ |∇'β|² + (r / 16) ∫ |β|² ≤ (8 C² / r) (∫ |∇'φ|² + ∫ |φ|²)`, and its Hilbert–Schmidt form
  `TauCeti.SeibergWitten.`
  `integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero`.
* `TauCeti.SeibergWitten.`
  `integral_innerCovariantDerivative_le_mul_integral_add_mul_integral_of_diracOperator_eq_zero`:
  the integrated Weitzenböck inequality for `φ`.
* `TauCeti.SeibergWitten.`
  `sqrt_integral_norm_sq_add_sqrt_mul_sqrt_integral_norm_sq_le_of_diracOperator_eq_zero`:
  `‖∇'β‖₂ + √r ‖β‖₂ ≤ (16 C / √r) (‖∇'φ‖₂ + √(2 Vol M))`, from
  `TauCeti.SeibergWitten.`
  `integral_norm_sq_le_two_mul_riemannianTotalVolume_of_diracOperator_eq_zero`, `∫ |φ|² ≤ 2 Vol M`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2 (Propositions 2.1 and 2.3).
* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module TauCeti.Manifold CovariantDerivative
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

/-! ### The vector equation at a point -/

/-- **Taubes's vector equation at a point, as an estimate.** In the setting of
`TauCeti.SeibergWitten.roughLaplacian_add_smul_add_smul_add_eq_zero_of_diracOperator_eq_zero`,
let `P` be an endomorphism of the fibre at `x` that the frame carries to the Clifford projection
`P(Ω)` on the spinor, `κ (P χ(x)) = P(Ω) χ₀`, and suppose that the Clifford contraction of the
curvature of the reference connection is bounded by `K` at `χ(x)`. Then

`|∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) (χ - P χ)| ≤ (K + (√2 / 2) |η|) |χ|`

at `x`. The bound does not involve `r`, the curvature of the twisted connection, or its
connection form. -/
theorem norm_roughLaplacian_add_smul_add_smul_le_of_diracOperator_eq_zero
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (θ : SmoothForm I M ℝ 1)
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) {x : M}
    (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
    (hJc : ∀ (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
    (hJ : ∀ v, cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v))
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcovT : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
    (htor : covT.torsion x = 0)
    (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
        c x (covT v x w) (s x) + c x (v x) (cov s x w))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s))
    (hκJ : ∀ s, κ (J x s) = Complex.I • κ s) {G : ⋀[ℝ]^2 U}
    (hG : ∀ u v, ⟪G, exteriorPower.ιMulti ℝ 2 ![τ u, τ v]⟫ = mextDeriv θ.val x ![u, v])
    {χ₀ : positiveHalfSpinors o ρ} (hχ₀ : κ (σ x) = χ₀) {r : ℝ} {Ω η : ⋀[ℝ]^2 U}
    (hF : G + o.hodgeStar hkl G =
      r • (quadraticTwoForm o ρ hkl χ₀ : ⋀[ℝ]^2 U) - (r / 4) • Ω + η)
    {P : V x →L[ℝ] V x} (hP : κ (P (σ x)) = cliffordProjection o ρ Ω χ₀)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {K : ℝ}
    (hR : ‖(2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x)))‖ ≤
      K * ‖σ x‖)
    (hD : ∀ᶠ y in 𝓝 x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ y = 0) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian covT σ x +
        (r / 4 * (‖σ x‖ ^ 2 - 1)) • σ x + (r / 2) • (σ x - P (σ x))‖ ≤
      (K + √2 / 2 * ‖η‖) * ‖σ x‖ := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  have h := roughLaplacian_add_smul_add_smul_add_eq_zero_of_diracOperator_eq_zero o hQ hkl hρ h₂ cov
    θ hJs hσ hcl hcd hJc hJ covT hcovT htor hcomp τ κ hκc hκJ hG hχ₀ hF b hD
  -- The component of `χ` off the canonical line, read in the frame, is `P(-Ω) χ₀`.
  have hβ : κ.symm (cliffordProjection o ρ (-Ω) χ₀ : W) = σ x - P (σ x) := by
    rw [cliffordProjection_neg_apply, Submodule.coe_sub, ← hP, ← hχ₀, ← map_sub,
      LinearIsometryEquiv.symm_apply_apply]
  rw [hβ] at h
  rw [eq_neg_of_add_eq_zero_left h, norm_neg]
  exact norm_add_symm_cliffordRestriction_le o hQ hρ κ hχ₀ hR η

/-! ### The coarse bounds on a closed manifold -/

/-- The coarse constants of `TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`
and `TauCeti.SeibergWitten.norm_sub_sq_le_div_mul_one_sub_add_div_sq_of_diracOperator_eq_zero` are
all at most `64 (C + 1)⁶` when `C ≥ 0`. -/
private theorem coarse_constants_le {C : ℝ} (hC : 0 ≤ C) :
    4 * C ^ 2 ≤ 64 * (C + 1) ^ 6 ∧
      128 * C ^ 2 + 128 * C ^ 3 + 4 * C ^ 4 + 64 * C ^ 6 ≤ 64 * (C + 1) ^ 6 ∧
      C ^ 2 + 8 * C ≤ 64 * (C + 1) ^ 6 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [pow_nonneg hC 2, pow_nonneg hC 3, pow_nonneg hC 4, pow_nonneg hC 5, pow_nonneg hC 6]

section Global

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
include hQ hkl hρ h₂ hcov hJs hJp hcl hcd hJc hcomp hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁
  hP₂ hR hη hD

omit [FiniteDimensional ℂ W] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] hQ hkl hρ hcov hJs hJp hcl hcd hJc hcomp hκc hκJ hG hσ
  hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hη hD in
include κ in
/-- The curvature bound `K` of this section is nonnegative, because the fibres are nonzero. -/
private theorem nonneg_of_norm_sum_curvatureTensor_le (x : M) : 0 ≤ K := by
  have : Nontrivial (positiveHalfSpinors o ρ) := Module.nontrivial_of_finrank_eq_succ h₂
  obtain ⟨w, hw⟩ := exists_ne (0 : positiveHalfSpinors o ρ)
  have hs : 0 < ‖(κ x).symm (w : W)‖ := by simpa using hw
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hR x _)) hs

omit [FiniteDimensional ℂ W] [IsContMDiffRiemannianBundle I ∞ F V] hQ hkl hρ hcov hJs hJp hcl hcd
  hJc hcomp hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hD in
include κ in
/-- The constant `C ≥ 2 n c₁ + c₂ + K + (√2 / 2) K_η` of the coarse bounds of this section is
nonnegative. -/
theorem nonneg_of_two_mul_finrank_mul_add_add_le (x : M) {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) : 0 ≤ C := by
  have := nonneg_of_norm_sum_curvatureTensor_le o h₂ κ hR x
  have := (ContinuousLinearMap.opNorm_nonneg _).trans (hP₁ x)
  have := (ContinuousLinearMap.opNorm_nonneg _).trans (hP₂ x)
  have := (norm_nonneg _).trans (hη x)
  refine le_trans ?_ hC
  positivity

omit [IsContMDiffRiemannianBundle I ∞ F V] hcov hP hPadj hPP hPJ hP₁ hP₂ in
/-- **The vector equation for a solution, with a uniform constant.** Let `χ` solve the Dirac
equation of the twisted connection `∇' = ∇ + θ ⊗ J` everywhere, and the curvature equation in a
Clifford frame at every point. If the Clifford contraction of the curvature of `∇` is bounded by `K`
and `|η| ≤ K_η`, then
`|∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) (χ - P χ)| ≤ (K + (√2 / 2) K_η) |χ|` at every point. -/
theorem norm_roughLaplacian_add_smul_add_smul_le_mul_norm_of_diracOperator_eq_zero (y : M) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M) σ y +
        (r / 4 * (‖σ y‖ ^ 2 - 1)) • σ y + (r / 2) • (σ y - P y (σ y))‖ ≤
      (K + √2 / 2 * Kη) * ‖σ y‖ := by
  have hJ := covariantDerivative_clm_apply_of_hom_eq_zero cov cov
    ((hJs y).mdifferentiableAt (by simp)) ((hσ y).mdifferentiableAt (by simp)) (hJp y)
  refine (norm_roughLaplacian_add_smul_add_smul_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ cov θ
    hJs hσ (hcl y) (fun hv hs ↦ hcd hv hs y) (hJc y) hJ (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I)
    (by rw [torsion_leviCivitaConnection_eq_zero]; rfl) (fun hv hs ↦ hcomp hv hs y) (τ y) (κ y)
    (hκc y) (hκJ y) (hG y) (hχ₀ y) (hF y) (hPκ y) _ (hR y (σ y))
    (Filter.Eventually.of_forall hD)).trans ?_
  gcongr
  exact hη y

/-- **The projected Weitzenböck inequalities for a solution, with Hilbert–Schmidt norms.** Under
the hypotheses of this section, with `φ = P χ`, `β = χ - P χ` and
`C ≥ 2 n c₁ + c₂ + K + (√2 / 2) K_η`: `C ≥ 0` (given a point `x`), `|φ|²` and `|β|²` are `C²`, and
the two scalar inequalities hold everywhere for the twisted connection, with the squared
Hilbert–Schmidt norms `⟪∇'φ, ∇'φ⟫` and `⟪∇'β, ∇'β⟫` on the left. -/
private theorem projected_inequalities_innerCovariantDerivative {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (x : M) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    0 ≤ C ∧ ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖P y (σ y)‖ ^ 2) ∧
    ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖σ y - P y (σ y)‖ ^ 2) ∧
    (∀ y, -laplaceBeltrami I (fun z ↦ ‖P z (σ z)‖ ^ 2) y / 2 +
        (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative (fun z ↦ P z (σ z))
          (fun z ↦ P z (σ z)) y +
        r / 4 * (‖P y (σ y)‖ ^ 2 + ‖σ y - P y (σ y)‖ ^ 2 - 1) * ‖P y (σ y)‖ ^ 2 ≤
      C * ‖P y (σ y)‖ * (‖cov.addOneForm (smulRightOneForm θ J) (fun z ↦ σ z - P z (σ z)) y‖ +
        ‖P y (σ y)‖ + ‖σ y - P y (σ y)‖)) ∧
    (∀ y, -laplaceBeltrami I (fun z ↦ ‖σ z - P z (σ z)‖ ^ 2) y / 2 +
        (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
          (fun z ↦ σ z - P z (σ z)) (fun z ↦ σ z - P z (σ z)) y +
        r / 4 * (‖P y (σ y)‖ ^ 2 + ‖σ y - P y (σ y)‖ ^ 2 + 1) * ‖σ y - P y (σ y)‖ ^ 2 ≤
      C * ‖σ y - P y (σ y)‖ * (‖cov.addOneForm (smulRightOneForm θ J) (fun z ↦ P z (σ z)) y‖ +
        ‖P y (σ y)‖ + ‖σ y - P y (σ y)‖)) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  set LC := leviCivitaConnection I M
  -- The twisted connection is metric, and it differentiates `P` as the reference connection does.
  have hcov' : cov'.IsMetricCompatible :=
    hcov.addOneForm_smulRightOneForm θ fun y ↦
      inner_apply_eq_neg_inner_apply_of_isometry (κ y).toLinearIsometry (hκJ y)
  have hP₁' (y : M) : ‖cov'.hom cov' P y‖ ≤ c₁ := by
    rw [hom_addOneForm_smulRightOneForm cov θ J ((hP y).mdifferentiableAt (by simp)) (hPJ y)]
    exact hP₁ y
  have hP₂' (y : M) : ‖(cov'.hom cov').roughLaplacian LC P y‖ ≤ c₂ := by
    rw [roughLaplacian_hom_addOneForm_smulRightOneForm cov LC θ hJs hJp hP hPJ]
    exact hP₂ y
  -- The splitting `χ = φ + β`.
  have hφ : CMDiff ∞ (T% (fun y ↦ P y (σ y))) := hP.clm_bundle_apply hσ
  have hβ : CMDiff ∞ (T% (fun y ↦ σ y - P y (σ y))) := hσ.sub_section hφ
  have hsum : (fun y ↦ P y (σ y)) + (fun y ↦ σ y - P y (σ y)) = σ :=
    funext fun y ↦ add_sub_cancel _ _
  have hPβ (y : M) : P y (σ y - P y (σ y)) = 0 := by rw [map_sub, hPP, sub_self]
  -- The vector equation, with remainder `-(∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) β)`.
  set R : Π y : M, V y := fun y ↦ -(cov'.roughLaplacian LC σ y +
    (r / 4 * (‖σ y‖ ^ 2 - 1)) • σ y + (r / 2) • (σ y - P y (σ y)))
  have heq (y : M) : cov'.roughLaplacian LC ((fun y ↦ P y (σ y)) + (fun y ↦ σ y - P y (σ y))) y +
      (r / 4 * (‖P y (σ y) + (σ y - P y (σ y))‖ ^ 2 - 1)) • (P y (σ y) + (σ y - P y (σ y))) +
      (r / 2) • (σ y - P y (σ y)) + R y = 0 := by
    rw [hsum, add_sub_cancel]
    exact add_neg_cancel _
  have hR' (y : M) : ‖R y‖ ≤ (K + √2 / 2 * Kη) * ‖P y (σ y) + (σ y - P y (σ y))‖ := by
    rw [norm_neg, add_sub_cancel]
    exact norm_roughLaplacian_add_smul_add_smul_le_mul_norm_of_diracOperator_eq_zero o hQ hkl hρ h₂
      θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hPκ hR hη hD y
  -- The constants are nonnegative.
  have hK := nonneg_of_norm_sum_curvatureTensor_le o h₂ κ hR x
  have hKη : 0 ≤ Kη := (norm_nonneg _).trans (hη x)
  refine ⟨nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x hC,
    ((contMDiff_norm_sq_bundle I ∞ F V).comp hφ).of_le (by simp),
    ((contMDiff_norm_sq_bundle I ∞ F V).comp hβ).of_le (by simp), fun y ↦ ?_, fun y ↦ ?_⟩
  · refine (neg_laplaceBeltrami_norm_sq_div_two_add_le_canonical hcov' hP hPadj hP₁' hP₂' hφ hβ
      (fun y ↦ hPP y (σ y)) hPβ (by positivity) hR' heq y).trans ?_
    gcongr
  · refine (neg_laplaceBeltrami_norm_sq_div_two_add_le_complement hcov' hP hPadj hP₁' hP₂' hφ hβ
      (fun y ↦ hPP y (σ y)) hPβ (by positivity) hR' heq y).trans ?_
    gcongr

/-- **The projected Weitzenböck inequalities for a solution.** Under the hypotheses of this section,
with `φ = P χ`, `β = χ - P χ` and `C ≥ 2 n c₁ + c₂ + K + (√2 / 2) K_η`, the hypotheses of the
maximum-principle bounds of `TauCeti.Analysis.PDE.SeibergWitten.PointwiseBounds` hold for the
twisted connection: `C ≥ 0` (given a point `x`), `|φ|²` and `|β|²` are `C²`, and the two scalar
inequalities hold everywhere. -/
private theorem projected_inequalities {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (x : M) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    0 ≤ C ∧ ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖P y (σ y)‖ ^ 2) ∧
    ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖σ y - P y (σ y)‖ ^ 2) ∧
    (∀ y, -laplaceBeltrami I (fun z ↦ ‖P z (σ z)‖ ^ 2) y / 2 +
        ‖cov.addOneForm (smulRightOneForm θ J) (fun z ↦ P z (σ z)) y‖ ^ 2 +
        r / 4 * (‖P y (σ y)‖ ^ 2 + ‖σ y - P y (σ y)‖ ^ 2 - 1) * ‖P y (σ y)‖ ^ 2 ≤
      C * ‖P y (σ y)‖ * (‖cov.addOneForm (smulRightOneForm θ J) (fun z ↦ σ z - P z (σ z)) y‖ +
        ‖P y (σ y)‖ + ‖σ y - P y (σ y)‖)) ∧
    (∀ y, -laplaceBeltrami I (fun z ↦ ‖σ z - P z (σ z)‖ ^ 2) y / 2 +
        ‖cov.addOneForm (smulRightOneForm θ J) (fun z ↦ σ z - P z (σ z)) y‖ ^ 2 +
        r / 4 * (‖P y (σ y)‖ ^ 2 + ‖σ y - P y (σ y)‖ ^ 2 + 1) * ‖σ y - P y (σ y)‖ ^ 2 ≤
      C * ‖σ y - P y (σ y)‖ * (‖cov.addOneForm (smulRightOneForm θ J) (fun z ↦ P z (σ z)) y‖ +
        ‖P y (σ y)‖ + ‖σ y - P y (σ y)‖)) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  obtain ⟨hC0, hα₂, hβ₂, hWα, hWβ⟩ := projected_inequalities_innerCovariantDerivative o hQ hkl hρ h₂
    hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD
    hC x
  -- The squared operator norm is at most the squared Hilbert–Schmidt norm.
  refine ⟨hC0, hα₂, hβ₂, fun y ↦ le_trans ?_ (hWα y), fun y ↦ le_trans ?_ (hWβ y)⟩ <;>
    gcongr <;> exact norm_sq_le_innerCovariantDerivative _ _ y

/-- **Taubes's bound `|χ|² ≤ 1 + O(1 / r)` for solutions.** On a closed Riemannian manifold, let
the smooth spinor `χ` solve the Dirac equation of the twisted connection `∇ + b ⊗ J` and, in a
Clifford frame at every point, the large-parameter curvature equation
`G + ⋆G = r q(χ₀) - (r / 4) Ω + η` for the two-vector `G` of `db`. Let `P` be a smooth field of
self-adjoint projections commuting with the parallel field `J`, carried by the frames to the
Clifford projection `P(Ω)` on the spinor, with `|∇P| ≤ c₁` and `|∇*∇P| ≤ c₂` for the reference
connection `∇`. If the Clifford contraction of the curvature of `∇` is bounded by `K` and
`|η| ≤ K_η`, then for every `C ≥ 2 n c₁ + c₂ + K + (√2 / 2) K_η`, `n = dim M`, and every
`r > 0`, `|χ|² ≤ 1 + (C² + 8 C) / r` everywhere. -/
theorem norm_sq_le_one_add_div_of_diracOperator_eq_zero [CompactSpace M] [I.Boundaryless] {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r) (x : M) :
    ‖σ x‖ ^ 2 ≤ 1 + (C ^ 2 + 8 * C) / r := by
  obtain ⟨hC0, hα₂, hβ₂, hWα, hWβ⟩ := projected_inequalities o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd
    hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC x
  -- `χ = P χ + (χ - P χ)` is an orthogonal splitting.
  have horth : ⟪P x (σ x), σ x - P x (σ x)⟫ = 0 := by
    rw [hPadj, map_sub, hPP, sub_self, inner_zero_right]
  have hsplit : ‖σ x‖ ^ 2 = ‖P x (σ x)‖ ^ 2 + ‖σ x - P x (σ x)‖ ^ 2 := by
    rw [← add_sub_cancel (P x (σ x)) (σ x), norm_add_sq_real, horth, add_sub_cancel]
    ring
  rw [hsplit]
  exact norm_sq_add_norm_sq_le_one_add_div
    (Dα := cov.addOneForm (smulRightOneForm θ J) (fun z ↦ P z (σ z)))
    (Dβ := cov.addOneForm (smulRightOneForm θ J) (fun z ↦ σ z - P z (σ z))) hC0 hr hα₂ hβ₂ hWα hWβ x

/-- **The coarse bound `|χ|² ≤ 2` for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`, `|χ|² ≤ 2` everywhere
once `r ≥ C² + 8 C`. -/
theorem norm_sq_le_two_of_diracOperator_eq_zero [CompactSpace M] [I.Boundaryless] {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hrK : C ^ 2 + 8 * C ≤ r) (x : M) : ‖σ x‖ ^ 2 ≤ 2 := by
  have := norm_sq_le_one_add_div_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc
    hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr x
  have : (C ^ 2 + 8 * C) / r ≤ 1 := (div_le_one hr).2 hrK
  linarith

/-- **The coarse bound `|P χ|² ≤ 2` for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`, the component `φ = P χ`
on the canonical line satisfies `|φ|² ≤ |χ|² ≤ 2` everywhere once `r ≥ C² + 8 C`. -/
theorem norm_apply_sq_le_two_of_diracOperator_eq_zero [CompactSpace M] [I.Boundaryless] {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hrK : C ^ 2 + 8 * C ≤ r) (x : M) : ‖P x (σ x)‖ ^ 2 ≤ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousLinearMap.isSymmetricProjection_of_apply (hPP x) (hPadj x)).norm_apply_le (σ x))
    2).trans
    (norm_sq_le_two_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ
      hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr hrK x)

/-- **Taubes's bound `|β|² ≤ (4 C² / r) (1 - |φ|²) + O(r⁻²)` for solutions.** Under the
hypotheses of `TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`, the
components `φ = P χ` on the canonical line and `β = χ - P χ` off it satisfy, for
`r ≥ max 1 (max (32 C) (C² + 8 C))`,
`|β|² ≤ (4 C² / r) (1 - |φ|²) + (128 C² + 128 C³ + 4 C⁴ + 64 C⁶) / r²` everywhere. -/
theorem norm_sub_sq_le_div_mul_one_sub_add_div_sq_of_diracOperator_eq_zero [CompactSpace M]
    [I.Boundaryless] {C : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C)
    (hr1 : 1 ≤ r) (hr32 : 32 * C ≤ r) (hrK : C ^ 2 + 8 * C ≤ r) (x : M) :
    ‖σ x - P x (σ x)‖ ^ 2 ≤ 4 * C ^ 2 / r * (1 - ‖P x (σ x)‖ ^ 2) +
      (128 * C ^ 2 + 128 * C ^ 3 + 4 * C ^ 4 + 64 * C ^ 6) / r ^ 2 := by
  obtain ⟨hC0, hα₂, hβ₂, hWα, hWβ⟩ := projected_inequalities o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd
    hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC x
  exact norm_sq_le_div_mul_one_sub_add_div_sq
    (Dα := cov.addOneForm (smulRightOneForm θ J) (fun z ↦ P z (σ z)))
    (Dβ := cov.addOneForm (smulRightOneForm θ J) (fun z ↦ σ z - P z (σ z))) hC0 hr1 hr32 hrK hα₂ hβ₂
    hWα hWβ x

/-- **Taubes's bound `|β|² ≤ (C' / r) w₊ + C' / r²` for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_sub_sq_le_div_mul_one_sub_add_div_sq_of_diracOperator_eq_zero`, the
components `φ = P χ` and `β = χ - P χ` satisfy, for `r ≥ max 1 (max (32 C) (C² + 8 C))`,
`|β|² ≤ (C' / r) max (1 - |φ|²) 0 + C' / r²` with `C' = 64 (C + 1)⁶`. -/
theorem norm_sub_sq_le_div_mul_max_add_div_sq_of_diracOperator_eq_zero [CompactSpace M]
    [I.Boundaryless] {C : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C)
    (hr1 : 1 ≤ r) (hr32 : 32 * C ≤ r) (hrK : C ^ 2 + 8 * C ≤ r) (x : M) :
    ‖σ x - P x (σ x)‖ ^ 2 ≤ 64 * (C + 1) ^ 6 / r * max (1 - ‖P x (σ x)‖ ^ 2) 0 +
      64 * (C + 1) ^ 6 / r ^ 2 := by
  have hβ := norm_sub_sq_le_div_mul_one_sub_add_div_sq_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov
    θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC
    hr1 hr32 hrK x
  obtain ⟨h4, h128, -⟩ := coarse_constants_le (projected_inequalities o hQ hkl hρ h₂ hcov θ hJs hJp
    hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC x).1
  have hr : 0 < r := by linarith
  refine hβ.trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg (by positivity) hr.le)).trans
      (mul_le_mul_of_nonneg_right (by gcongr) (le_max_right _ _))
  · gcongr

/-! ### The `L²` bound on `β` -/

section L2

open MeasureTheory

variable [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]

local instance instIsContinuousRiemannianBundleSolutionBounds :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- **Taubes's `L²` bound on `β` for solutions, with Hilbert–Schmidt norms.** Under the hypotheses
of `TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`, on a compact manifold
without boundary, the components `φ = P χ` and `β = χ - P χ` of the solution satisfy, for
`0 < r` and `8 C ≤ r`,

`∫ |∇'β|² + (r / 16) ∫ |β|² ≤ (8 C² / r) (∫ |∇'φ|² + ∫ |φ|²)`

for the Riemannian volume and the twisted connection `∇' = ∇ + b ⊗ J`, where `|∇'φ|²` and
`|∇'β|²` are the squared Hilbert–Schmidt norms `⟪∇'φ, ∇'φ⟫` and `⟪∇'β, ∇'β⟫`
(`CovariantDerivative.innerCovariantDerivative`). -/
theorem integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero
    {C : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : 8 * C ≤ r) :
    ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
          (fun z ↦ σ z - P z (σ z)) (fun z ↦ σ z - P z (σ z)) x ∂riemannianVolume I M +
      r / 16 * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂riemannianVolume I M ≤
      8 * C ^ 2 / r *
        (∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
            (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M +
          ∫ x, ‖P x (σ x)‖ ^ 2 ∂riemannianVolume I M) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · simp [integral_of_isEmpty]
  have hφ : CMDiff ∞ (T% (fun y ↦ P y (σ y))) := hP.clm_bundle_apply hσ
  obtain ⟨hC0, -, hβ₂, -, hWβ⟩ := projected_inequalities_innerCovariantDerivative o hQ hkl hρ h₂
    hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD
    hC x
  have h := integral_norm_sq_add_mul_integral_norm_sq_le_of_laplaceBeltrami
    (Dα := fun y ↦ √(cov'.innerCovariantDerivative (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) y))
    (Dβ := fun y ↦
      √(cov'.innerCovariantDerivative (fun z ↦ σ z - P z (σ z)) (fun z ↦ σ z - P z (σ z)) y))
    hr hCr ((contMDiff_norm_sq_bundle I ∞ F V).comp hφ).continuous hβ₂
    (by simpa only [cov'.norm_sqrt_innerCovariantDerivative_self_sq] using
      (cov'.contMDiff_innerCovariantDerivative hφ hφ).continuous)
    fun y ↦ ?_
  · simpa only [cov'.norm_sqrt_innerCovariantDerivative_self_sq] using h
  -- The projected Weitzenböck inequality for `β`, with `|∇'φ|` bounded by its
  -- Hilbert–Schmidt norm.
  rw [cov'.norm_sqrt_innerCovariantDerivative_self_sq]
  refine (hWβ y).trans ?_
  gcongr
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact cov'.norm_le_sqrt_innerCovariantDerivative _ y

/-- **Taubes's `L²` bound on `β` for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`, on a compact manifold
without boundary, the components `φ = P χ` and `β = χ - P χ` of the solution satisfy, for
`0 < r` and `8 C ≤ r`,

`∫ |∇'β|² + (r / 16) ∫ |β|² ≤ (8 C² / r) (∫ |∇'φ|² + ∫ |φ|²)`

for the Riemannian volume and the twisted connection `∇' = ∇ + b ⊗ J`. On the left `|∇'β|` is
the operator norm of the covariant derivative; on the right `|∇'φ|²` is the squared
Hilbert–Schmidt norm `⟪∇'φ, ∇'φ⟫` (`CovariantDerivative.innerCovariantDerivative`), which bounds
the squared operator norm. The same bound holds with the Hilbert–Schmidt norm on the left as well
(`TauCeti.SeibergWitten.`
`integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero`). -/
theorem integral_norm_sq_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r) (hCr : 8 * C ≤ r) :
    ∫ x, ‖cov.addOneForm (smulRightOneForm θ J) (fun z ↦ σ z - P z (σ z)) x‖ ^ 2
        ∂riemannianVolume I M +
      r / 16 * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂riemannianVolume I M ≤
      8 * C ^ 2 / r *
        (∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
            (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M +
          ∫ x, ‖P x (σ x)‖ ^ 2 ∂riemannianVolume I M) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  have hβ : CMDiff ∞ (T% (fun y ↦ σ y - P y (σ y))) := hσ.sub_section (hP.clm_bundle_apply hσ)
  -- The squared operator norm is at most the squared Hilbert–Schmidt norm, which is continuous.
  refine le_trans (add_le_add_left (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
    ((cov'.contMDiff_innerCovariantDerivative hβ hβ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (.of_forall fun y ↦ cov'.norm_sq_le_innerCovariantDerivative _ y)) _) ?_
  exact integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero o hQ
    hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂
    hR hη hD hC hr hCr

/-- **The integrated Weitzenböck inequality for the canonical component of solutions.** Under the
hypotheses of `TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`, on a compact
manifold without boundary, the components `φ = P χ` and `β = χ - P χ` of the solution satisfy

`∫ |∇'φ|² ≤ (r / 4) ∫ (1 - |φ|² - |β|²) |φ|² + C ∫ |φ| (|∇'β| + |φ| + |β|)`

for the Riemannian volume and the twisted connection `∇' = ∇ + b ⊗ J`, with the Hilbert–Schmidt
norms `|∇'φ|² = ⟪∇'φ, ∇'φ⟫` and `|∇'β| = √⟪∇'β, ∇'β⟫`
(`CovariantDerivative.innerCovariantDerivative`). The Laplacian of `|φ|²` integrates to zero. -/
theorem integral_innerCovariantDerivative_le_mul_integral_add_mul_integral_of_diracOperator_eq_zero
    {C : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) :
    ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
        (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M ≤
      r / 4 * ∫ x, (1 - ‖P x (σ x)‖ ^ 2 - ‖σ x - P x (σ x)‖ ^ 2) * ‖P x (σ x)‖ ^ 2
          ∂riemannianVolume I M +
        C * ∫ x, ‖P x (σ x)‖ *
          (√((cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
              (fun z ↦ σ z - P z (σ z)) (fun z ↦ σ z - P z (σ z)) x) +
            ‖P x (σ x)‖ + ‖σ x - P x (σ x)‖) ∂riemannianVolume I M := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · simp [integral_of_isEmpty]
  have hφ : CMDiff ∞ (T% (fun y ↦ P y (σ y))) := hP.clm_bundle_apply hσ
  have hβ : CMDiff ∞ (T% (fun y ↦ σ y - P y (σ y))) := hσ.sub_section hφ
  obtain ⟨hC0, hα₂, -, hWα, -⟩ := projected_inequalities_innerCovariantDerivative o hQ hkl hρ h₂
    hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD
    hC x
  have hsq : Continuous fun y ↦ √(cov'.innerCovariantDerivative (fun z ↦ σ z - P z (σ z))
      (fun z ↦ σ z - P z (σ z)) y) :=
    (cov'.contMDiff_innerCovariantDerivative hβ hβ).continuous.sqrt
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have hφn := hφ.continuous.norm_bundle
  have hβn := hβ.continuous.norm_bundle
  have hint {g : M → ℝ} (hg : Continuous g) : Integrable g (riemannianVolume I M) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint (by fun_prop))
    (hint (by fun_prop))]
  refine integral_le_integral_of_neg_laplaceBeltrami_div_two_add_le hα₂
    (HasCompactSupport.of_compactSpace _)
    (hint (cov'.contMDiff_innerCovariantDerivative hφ hφ).continuous) (hint (by fun_prop))
    fun y ↦ ?_
  -- The projected Weitzenböck inequality for `φ`, with `|∇'β|` bounded by its Hilbert–Schmidt
  -- norm.
  have hle := mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right
    (cov'.norm_le_sqrt_innerCovariantDerivative (fun z ↦ σ z - P z (σ z)) y) ‖P y (σ y)‖)
      ‖σ y - P y (σ y)‖) (mul_nonneg hC0 (norm_nonneg (P y (σ y))))
  nlinarith [hWα y]

/-- **The `L²` norm of the canonical component of solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`, on a compact manifold
without boundary, for `0 < r` and `C² + 8 C ≤ r` the component `φ = P χ` satisfies
`∫ |φ|² ≤ 2 Vol M`, integrating the coarse bound `|φ|² ≤ 2`
(`TauCeti.SeibergWitten.norm_apply_sq_le_two_of_diracOperator_eq_zero`). -/
theorem integral_norm_sq_le_two_mul_riemannianTotalVolume_of_diracOperator_eq_zero {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hrK : C ^ 2 + 8 * C ≤ r) :
    ∫ x, ‖P x (σ x)‖ ^ 2 ∂riemannianVolume I M ≤ 2 * riemannianTotalVolume I M :=
  integral_le_mul_riemannianTotalVolume (fun _ ↦ by positivity)
    (norm_apply_sq_le_two_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp
      τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr hrK)

/-- **Taubes's `L²` bound on `β` for solutions, in norms.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero`,
with `0 < r` and `C² + 8 C ≤ r`,

`‖∇'β‖₂ + √r ‖β‖₂ ≤ (16 C / √r) (‖∇'φ‖₂ + √(2 Vol M))`,

with `‖∇'φ‖₂` the `L²` norm of the Hilbert–Schmidt norm of `∇'φ`. This is Taubes's estimate
`‖∇β‖₂ + √r ‖β‖₂ ≤ C' r^(-1/2) (‖∇_a α‖₂ + 1)` with `C' = 16 C max 1 √(2 Vol M)`: the coarse
bound `|χ|² ≤ 1 + (C² + 8 C) / r ≤ 2` bounds `‖φ‖₂²` by `2 Vol M`. -/
theorem sqrt_integral_norm_sq_add_sqrt_mul_sqrt_integral_norm_sq_le_of_diracOperator_eq_zero
    {C : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hrK : C ^ 2 + 8 * C ≤ r) :
    √(∫ x, ‖cov.addOneForm (smulRightOneForm θ J) (fun z ↦ σ z - P z (σ z)) x‖ ^ 2
        ∂riemannianVolume I M) +
      √r * √(∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂riemannianVolume I M) ≤
      16 * C / √r *
        (√(∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
            (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M) +
          √(2 * riemannianTotalVolume I M)) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · simp [integral_of_isEmpty]
  obtain ⟨hC0, -⟩ := projected_inequalities o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd
    hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC x
  have hCr : 8 * C ≤ r := by nlinarith [sq_nonneg C]
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  have h := sqrt_integral_norm_sq_add_sqrt_mul_sqrt_integral_norm_sq_le
    (α := fun y ↦ P y (σ y)) (β := fun y ↦ σ y - P y (σ y))
    (Dα := fun y ↦ √(cov'.innerCovariantDerivative (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) y))
    (Dβ := fun y ↦ cov' (fun z ↦ σ z - P z (σ z)) y) hr hC0 <| by
      simpa only [cov'.norm_sqrt_innerCovariantDerivative_self_sq] using
        integral_norm_sq_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ
          hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD
          hC hr hCr
  simp only [cov'.norm_sqrt_innerCovariantDerivative_self_sq] at h
  refine h.trans ?_
  gcongr
  exact integral_norm_sq_le_two_mul_riemannianTotalVolume_of_diracOperator_eq_zero o hQ hkl hρ h₂
    hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD
    hC hr hrK

end L2

variable (hΩ : ∀ x, o.hodgeStar hkl (Ω x) = Ω x) (hΩ₂ : ∀ x, ‖Ω x‖ ^ 2 = 2)
include hΩ hΩ₂

omit [TopologicalSpace M] [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V] h₂ hcov hJs hJp hcl hcd
  hJc hcomp hκc hκJ hG hσ hP hPadj hPP hPJ hP₁ hP₂ hR hη hD in
/-- **The splitting of a solution in the frame.** With `φ₀ = P(Ω) χ₀` and `β₀ = χ₀ - φ₀`, the frame
carries `P χ` to `φ₀` and `χ - P χ` to `β₀`, `|χ|² = |φ₀|² + |β₀|²`, `φ₀` lies on the canonical
line and `β₀` off it, and `-G` satisfies the large-parameter curvature equation of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature` for `√r (φ₀ + β₀)`. -/
private theorem splitting (hr : 0 ≤ r) (x : M) :
    ‖P x (σ x)‖ = ‖cliffordProjection o ρ (Ω x) (χ₀ x)‖ ∧
      ‖σ x - P x (σ x)‖ = ‖χ₀ x - cliffordProjection o ρ (Ω x) (χ₀ x)‖ ∧
      ‖σ x‖ ^ 2 = ‖cliffordProjection o ρ (Ω x) (χ₀ x)‖ ^ 2 +
        ‖χ₀ x - cliffordProjection o ρ (Ω x) (χ₀ x)‖ ^ 2 ∧
      cliffordProjection o ρ (Ω x) (cliffordProjection o ρ (Ω x) (χ₀ x)) =
        cliffordProjection o ρ (Ω x) (χ₀ x) ∧
      cliffordProjection o ρ (Ω x) (χ₀ x - cliffordProjection o ρ (Ω x) (χ₀ x)) = 0 ∧
      -G x + o.hodgeStar hkl (-G x) = (r / 4) • Ω x - (quadraticTwoForm o ρ hkl
        (((√r : ℝ) : ℂ) • (cliffordProjection o ρ (Ω x) (χ₀ x) +
          (χ₀ x - cliffordProjection o ρ (Ω x) (χ₀ x)))) : ⋀[ℝ]^2 U) - η x := by
  have hPP' := cliffordProjection_cliffordProjection_apply o ρ hQ hkl (hΩ x) (hΩ₂ x) (χ₀ x)
  refine ⟨?_, ?_, ?_, hPP', by rw [map_sub, hPP', sub_self], ?_⟩
  · rw [← (κ x).norm_map, hPκ x, Submodule.norm_coe]
  · rw [← (κ x).norm_map, map_sub, hPκ x, hχ₀ x, ← Submodule.coe_sub, Submodule.norm_coe]
  · rw [← (κ x).norm_map, hχ₀ x, Submodule.norm_coe,
      norm_sq_eq_add_norm_sq_cliffordProjection o hQ hkl (hΩ x) (hΩ₂ x) hρ,
      cliffordProjection_neg_apply]
  · rw [add_sub_cancel, quadraticTwoForm_sqrt_smul o ρ hkl hr, Submodule.coe_smul, map_neg,
      ← neg_add, hF x]
    abel

/-- The hypotheses of the pointwise curvature bounds of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature` at a point of a solution, for
`φ₀ = P(Ω) χ₀`, `β₀ = χ₀ - φ₀` and `C' = 64 (C + 1)⁶`: the splitting, the curvature equation for
`-G`, and the coarse bounds `|β₀|² ≤ (C' / r) max (1 - |φ₀|²) 0 + C' / r²` and
`|φ₀|² + |β₀|² ≤ 1 + C' / r`. -/
private theorem curvature_hypotheses [CompactSpace M] [I.Boundaryless] {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr1 : 1 ≤ r) (hr32 : 32 * C ≤ r)
    (hrK : C ^ 2 + 8 * C ≤ r) (x : M) :
    ‖P x (σ x)‖ = ‖cliffordProjection o ρ (Ω x) (χ₀ x)‖ ∧
      cliffordProjection o ρ (Ω x) (cliffordProjection o ρ (Ω x) (χ₀ x)) =
        cliffordProjection o ρ (Ω x) (χ₀ x) ∧
      cliffordProjection o ρ (Ω x) (χ₀ x - cliffordProjection o ρ (Ω x) (χ₀ x)) = 0 ∧
      -G x + o.hodgeStar hkl (-G x) = (r / 4) • Ω x - (quadraticTwoForm o ρ hkl
        (((√r : ℝ) : ℂ) • (cliffordProjection o ρ (Ω x) (χ₀ x) +
          (χ₀ x - cliffordProjection o ρ (Ω x) (χ₀ x)))) : ⋀[ℝ]^2 U) - η x ∧
      ‖χ₀ x - cliffordProjection o ρ (Ω x) (χ₀ x)‖ ^ 2 ≤
        64 * (C + 1) ^ 6 / r * max (1 - ‖cliffordProjection o ρ (Ω x) (χ₀ x)‖ ^ 2) 0 +
          64 * (C + 1) ^ 6 / r ^ 2 ∧
      ‖cliffordProjection o ρ (Ω x) (χ₀ x)‖ ^ 2 +
        ‖χ₀ x - cliffordProjection o ρ (Ω x) (χ₀ x)‖ ^ 2 ≤ 1 + 64 * (C + 1) ^ 6 / r := by
  obtain ⟨hφn, hβn, hσn, hφ, hβ, hFG⟩ := splitting o hQ hkl hρ κ hχ₀ hF hPκ hΩ hΩ₂ (by linarith) x
  have hβK := norm_sub_sq_le_div_mul_max_add_div_sq_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ
    hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr1
    hr32 hrK x
  have hφβ := norm_sq_le_one_add_div_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd
    hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC (by linarith) x
  obtain ⟨-, -, h8⟩ := coarse_constants_le (projected_inequalities o hQ hkl hρ h₂ hcov θ hJs hJp
    hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC x).1
  rw [hφn, hβn] at hβK
  rw [hσn] at hφβ
  exact ⟨hφn, hφ, hβ, hFG, hβK, hφβ.trans (by gcongr)⟩

/-- **Taubes's self-dual curvature bound for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_sub_sq_le_div_mul_one_sub_add_div_sq_of_diracOperator_eq_zero`, if
`Ω` is self-dual of norm `√2`, then for `r ≥ max 1 (max (32 C) (C² + 8 C))` the self-dual part
`G⁺ = (G + ⋆G) / 2` of the curvature satisfies
`|G⁺| ≤ (r / (4 √2)) max (1 - |φ|²) 0 + (C' + 1) / (2 √2) + K_η / 2`, where `φ = P χ` and
`C' = 64 (C + 1)⁶`. -/
theorem norm_smul_add_hodgeStar_le_of_diracOperator_eq_zero [CompactSpace M] [I.Boundaryless]
    {C : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr1 : 1 ≤ r)
    (hr32 : 32 * C ≤ r) (hrK : C ^ 2 + 8 * C ≤ r) (x : M) :
    ‖(2⁻¹ : ℝ) • (G x + o.hodgeStar hkl (G x))‖ ≤
      r / (4 * √2) * max (1 - ‖P x (σ x)‖ ^ 2) 0 + (64 * (C + 1) ^ 6 + 1) / (2 * √2) +
        Kη / 2 := by
  obtain ⟨hφn, hφ, hβ, hFG, hβK, hφβ⟩ := curvature_hypotheses o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd
    hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ hC hr1 hr32
    hrK x
  have h := norm_smul_add_hodgeStar_le hQ hkl (hΩ x) (hΩ₂ x) hφ hβ hρ h₂ hr1 hβK hφβ hFG
  rw [map_neg, ← neg_add, smul_neg, norm_neg] at h
  rw [hφn]
  exact h.trans (by gcongr; exact hη x)

/-- **The `Ω`-component of the curvature of solutions is `-r w₊ / 8` up to a bounded error.**
Under the hypotheses of `TauCeti.SeibergWitten.norm_smul_add_hodgeStar_le_of_diracOperator_eq_zero`,
for `r ≥ max 1 (max (32 C) (C² + 8 C))`,
`|⟪Ω, G⟫ / 2 + (r / 8) max (1 - |φ|²) 0| ≤ C' / 4 + √2 K_η / 4`, where `φ = P χ` and
`C' = 64 (C + 1)⁶`. For the curvature form `F = -G` this says
`c = ⟪Ω, F⟫ / 2 = r w₊ / 8 + O(1)`. -/
theorem abs_inner_div_two_add_le_of_diracOperator_eq_zero [CompactSpace M] [I.Boundaryless]
    {C : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr1 : 1 ≤ r)
    (hr32 : 32 * C ≤ r) (hrK : C ^ 2 + 8 * C ≤ r) (x : M) :
    |⟪Ω x, G x⟫ / 2 + r / 8 * max (1 - ‖P x (σ x)‖ ^ 2) 0| ≤
      64 * (C + 1) ^ 6 / 4 + √2 * Kη / 4 := by
  obtain ⟨hφn, hφ, hβ, hFG, hβK, hφβ⟩ := curvature_hypotheses o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd
    hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ hC hr1 hr32
    hrK x
  have h := abs_inner_div_two_sub_le hQ hkl (hΩ x) (hΩ₂ x) hφ hβ hr1 hβK hφβ hFG
  rw [inner_neg_right, ← hφn, show -⟪Ω x, G x⟫ / 2 - r / 8 * max (1 - ‖P x (σ x)‖ ^ 2) 0 =
    -(⟪Ω x, G x⟫ / 2 + r / 8 * max (1 - ‖P x (σ x)‖ ^ 2) 0) by ring, abs_neg] at h
  exact h.trans (by gcongr; exact hη x)

/-- **The defect density of solutions is bounded by the `Ω`-component.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_smul_add_hodgeStar_le_of_diracOperator_eq_zero`, for every `r > 0`
the density of Taubes's defect energy satisfies
`(r / 4) |1 - |χ|²| ≤ -⟪Ω, G⟫ + (C² + 8 C) / 2 + √2 K_η / 2`. When the frames read `Ω` from a
coclosed two-form of `M`, such as a closed self-dual form, the `Ω`-component integrates to zero
over the manifold, which gives Taubes's `L¹` bound on the defect
(`TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`). -/
theorem div_mul_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero [CompactSpace M] [I.Boundaryless]
    {C : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r) (x : M) :
    r / 4 * |1 - ‖σ x‖ ^ 2| ≤ -⟪Ω x, G x⟫ + (C ^ 2 + 8 * C) / 2 + √2 * Kη / 2 := by
  obtain ⟨-, -, hσn, hφ, hβ, hFG⟩ := splitting o hQ hkl hρ κ hχ₀ hF hPκ hΩ hΩ₂ hr.le x
  have hφβ := norm_sq_le_one_add_div_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd
    hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr x
  have hC0 := (projected_inequalities o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG
    hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC x).1
  rw [hσn] at hφβ ⊢
  rw [← sub_sub]
  have h := div_mul_abs_one_sub_sub_le_inner_add hQ hkl (hΩ x) (hΩ₂ x) hφ hβ hr (by positivity) hφβ
    hFG
  rw [inner_neg_right] at h
  refine h.trans ?_
  gcongr
  exact hη x

end Global

end TauCeti.SeibergWitten

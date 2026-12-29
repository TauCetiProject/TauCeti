/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.CliffordTwoForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.AlternatingForm.SkewEndomorphism
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.HodgeStar.SkewEndomorphism
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DensityBarrier
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Bochner
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.CliffordTwoForm.Codifferential
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.ScalarOneForm

/-!
# The anti-self-dual curvature of large-parameter Seiberg–Witten solutions

On a symplectic four-manifold with a compatible metric, consider the Seiberg–Witten equations
perturbed by `r ω`, for the normalized spinor `χ` and the connection `∇' = ∇ + θ ⊗ J` on the spinor
bundle, where `∇` is a fixed reference connection and `J` is the multiplication by `i`. With
`F = dθ` and the Clifford two-form `σ_χ(u, w) = ⟪χ, c(u) c(w) J χ⟫`, they are

`D' χ = 0` and `F + ⋆F = (r / 4) σ_χ + ζ`,

where `ζ = η - (r / 4) ω` collects the terms without `χ`. The curvature equation bounds the
self-dual part `F⁺` by the spinor, but says nothing direct about `F⁻`. Taubes shows that `F⁻` is
nevertheless controlled by the same quantity as `F⁺`, up to a constant independent of `r`:

`|F⁻| ≤ (r / (4 √2)) (1 - |χ|²) + C`

(`TauCeti.SeibergWitten.exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le`). In
particular `|F⁻|` is bounded where `|χ|` is close to `1`, and near the zeros of the component
`α = P χ` on the canonical line, where the right side has size `r`, the coefficient `1 / (4 √2)` is
the one of the vortex on the plane. The convergence of the zero sets of `α` to pseudo-holomorphic
curves depends on this coefficient.

## The argument

Since `dF = 0`, `d*F` is determined by `F + ⋆F`, and for a solution of the Dirac equation it is
`-(r / 2)` times the current `⟪J χ, ∇'χ⟫`, up to `d*ζ`. Differentiating the current gives

`d d* F(a, b) = -r ⟪J ∇'_a χ, ∇'_b χ⟫ - (r / 2) ⟪J χ, R'(a, b) χ⟫ + d d* ζ(a, b)`,

and the curvature `R' = R + F ⊗ J` contributes the damping term `-(r / 2) |χ|² F`. The quadratic
term pairs with `F⁻` to at most `(r / (2 √2)) |∇'χ|² |F⁻|`, because the endomorphism of an
anti-self-dual form is a multiple of an isometry. The Bochner inequality for `F⁻` then reads, up to
errors of size `r`,

`-Δ |F⁻| + (r / 2) |χ|² |F⁻| ≤ (r / (2 √2)) |∇'χ|²`.

By the vector equation for `χ`, the function `(r / (4 √2)) (1 - |χ|²)` satisfies the opposite
inequality with the same source `(r / (2 √2)) |∇'χ|²`. The difference `q` of the two, with `|F⁻|`
replaced by `√(|F⁻|² + 1)`, satisfies `-Δ q + (r / 2) |χ|² q ≤ K r + c q`
(`TauCeti.SeibergWitten.neg_laplaceBeltrami_add_mul_le_of_diracOperator_eq_zero`).

Away from the zeros of `α` the maximum principle bounds `q`. At the zeros the damping term
degenerates, and the bound comes from the density barrier of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DensityBarrier`: the region where `|α|` is small
is two-dimensional at scales above `r^(-1/2)`, as measured by the energy of the solution.

## What is assumed

The bound is uniform over all `θ`, `ζ` and `χ` satisfying the hypotheses for a given set of
constants. Besides the equations these are: `|ζ|` and `|d d* ζ|` of size `r`, which holds for
`ζ = η - (r / 4) ω` with `η` fixed since `ω` is coclosed; the bound `|χ|² ≤ 2`; and the estimate
form of the vector equation. The last two are conclusions of
`TauCeti.SeibergWitten.norm_sq_le_two_of_diracOperator_eq_zero` and
`TauCeti.SeibergWitten.norm_roughLaplacian_add_smul_add_smul_le_of_diracOperator_eq_zero`. The lower
and upper density bounds for the measure `μ`, which is the energy of the solution in the
application, are hypotheses here. On a closed symplectic four-manifold, `TauCeti.SeibergWitten.`
`exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_isClosed_kahlerTwoForm` replaces
them by the bound `r ∫ |1 - |χ|²| ≤ A`, the coarse estimates that do not involve `F⁻` (on `|χ|²`,
`|χ - Pχ|²`, `F⁺` and the `ω`-component of `F`) and the growth bound for `|Pχ|`. It derives the
coarse bound on `|F⁻|` from the first of these, and then the density bounds for the defect energy.
The curvature of `M` and of the reference connection is bounded because `M` is compact.

## Main results

* `TauCeti.SeibergWitten.codifferential_apply_eq_of_add_hodgeStar_eq`,
  `TauCeti.SeibergWitten.mextDerivₗ_codifferential_apply_eq_of_add_hodgeStar_eq`: the formulas
  for `d* F` and `d d* F`.
* `TauCeti.SeibergWitten.alternatingFormInner_mextDerivₗ_codifferential_antiSelfDualPart_le`: the
  bound on its pairing with `F⁻`.
* `TauCeti.SeibergWitten.sqrt_alternatingFormInner_self_le_add_antiSelfDualPart`: the bound on `|F|`
  by `|χ|²`, `ζ` and `|F⁻|`.
* `TauCeti.SeibergWitten.neg_laplaceBeltrami_add_mul_le_of_diracOperator_eq_zero`: the differential
  inequality for the excess `q`.
* `TauCeti.SeibergWitten.neg_laplaceBeltrami_add_mul_le_of_addOneForm_smulRightOneForm`: the same
  inequality for the connection `∇ + θ ⊗ J`, with hypotheses on the reference connection `∇`.
* `TauCeti.SeibergWitten.neg_mul_sub_mul_le_laplaceBeltrami_norm_sq`: the lower bound for `Δ |χ|²`
  from the vector equation.
* `TauCeti.SeibergWitten.exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le`: the uniform
  bound on `|F⁻|`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 2 and 3 (Proposition 3.4, Lemmas 3.5 and 3.6).
-/

public section

noncomputable section

open Bundle CovariantDerivative Module
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.SeibergWitten

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A multiple of the squared norm of a smooth section is of class `C²`. -/
private theorem contMDiff_const_smul_norm_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle I ∞ F V]
    {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ)) (u : ℝ) :
    ContMDiff I 𝓘(ℝ) 2 (u • fun y ↦ ‖χ y‖ ^ 2) := by
  have h : ContMDiff I 𝓘(ℝ) 2 fun y ↦ ‖χ y‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using (hχ.inner_bundle hχ).of_le (by simp)
  simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := u)).mul h

/-- The function to which the barrier is applied, the excess of `√(|φ|² + 1)` over a multiple of
`1 - |χ|²`, is of class `C²`. -/
private theorem contMDiff_excess [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle I ∞ F V]
    (φ : SmoothForm I M ℝ 2) {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ)) (u : ℝ) :
    ContMDiff I 𝓘(ℝ) 2 fun y ↦
      √(alternatingFormInner (TangentSpace I y) 2 (φ.val y) (φ.val y) + 1) -
        u * (1 - ‖χ y‖ ^ 2) := by
  have h := (((φ.isSmoothForm.contMDiff_sqrt_alternatingFormInner_add one_pos).of_le (by simp)).add
    (contMDiff_const_smul_norm_sq hχ u)).add (contMDiff_const (c := -u))
  convert h using 1
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Regularity

section DifferentialInequality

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
  {c : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {J : Π y : M, V y →L[ℝ] V y}
  {χ : Π y : M, V y}
  (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
  (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫)
  (hJJ : ∀ x (s : V x), J x (J x s) = -s)
  (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0) (hχ : CMDiff ∞ (T% χ))
  (hD : ∀ x, cov.diracOperator c χ x = 0)
  (o : Manifold.Orientation I M (Fin (2 + 2))) {G ζ : SmoothForm I M ℝ 2}
  (hG : mextDerivₗ I 2 G = 0) {r : ℝ} (hr : 0 < r)
  (hF : ∀ x (u w : TangentSpace I x), (G + SmoothForm.hodgeStar o rfl G).val x ![u, w] =
    r / 4 * cliffordTwoForm c J χ x u w + ζ.val x ![u, w])

include hG hF in
omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] in
/-- If the closed two-form `G` satisfies `G + ⋆G = (r / 4) σ_χ + ζ` with `r = 0`, then
`d*G = d*ζ`. -/
private theorem codifferential_eq_of_add_hodgeStar_eq_of_eq_zero (hr : r = 0) :
    SmoothForm.codifferential o rfl G = SmoothForm.codifferential o rfl ζ := by
  subst hr
  refine SmoothForm.codifferential_eq_of_add_hodgeStar_eq o rfl hG
    (Subtype.ext (funext fun y ↦ ContinuousAlternatingMap.ext fun v ↦ ?_))
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, hF y (v 0) (v 1), zero_div, zero_mul, zero_add]

include hG hF in
omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] in
/-- If the closed two-form `G` satisfies `G + ⋆G = (r / 4) σ_χ + ζ` with `r ≠ 0`, then the
Clifford two-form `σ_χ` is a smooth form `S`, and `d*G = (r / 4) d*S + d*ζ`. -/
private theorem exists_codifferential_eq_of_add_hodgeStar_eq (hr : r ≠ 0) :
    ∃ S : SmoothForm I M ℝ 2,
    (∀ y (u w : TangentSpace I y), S.val y ![u, w] = cliffordTwoForm c J χ y u w) ∧
      SmoothForm.codifferential o rfl G =
        (r / 4) • SmoothForm.codifferential o rfl S + SmoothForm.codifferential o rfl ζ := by
  refine ⟨(4 / r) • (G + SmoothForm.hodgeStar o rfl G - ζ), fun y u w ↦ ?_, ?_⟩
  · have h := hF y u w
    simp only [SetLike.val_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_apply,
      _root_.sub_apply, smul_eq_mul, h]
    field_simp
    ring
  · rw [← map_smul, ← map_add]
    refine SmoothForm.codifferential_eq_of_add_hodgeStar_eq o rfl hG ?_
    rw [smul_smul, show r / 4 * (4 / r) = 1 by field_simp, one_smul, sub_add_cancel]

include hcov hcomp hcd hskew hcl hJskew hJc hJs hJp hχ hD hG hF

open SmoothForm in
omit [ContMDiffCovariantDerivative cov ∞] in
/-- **The codifferential of the curvature.** Let `χ` solve the Dirac equation of the connection `∇`,
and let the closed two-form `G` satisfy the curvature equation `G + ⋆G = (r / 4) σ_χ + ζ`. Then
`(d*G)(a) = (d*ζ)(a) - (r / 2) ⟪J χ, ∇_a χ⟫`. -/
theorem codifferential_apply_eq_of_add_hodgeStar_eq (x : M) (a : TangentSpace I x) :
    (SmoothForm.codifferential o rfl G).val x ![a] =
      (SmoothForm.codifferential o rfl ζ).val x ![a] - r / 2 * ⟪J x (χ x), cov χ x a⟫ := by
  rcases eq_or_ne r 0 with hr | hr
  · rw [codifferential_eq_of_add_hodgeStar_eq_of_eq_zero o hG hF hr, hr, zero_div, zero_mul,
      sub_zero]
  obtain ⟨S, hS, hdG⟩ := exists_codifferential_eq_of_add_hodgeStar_eq o hG hF hr
  have h := codifferential_cliffordTwoForm_apply_eq_neg_two_mul_phaseForm_of_diracOperator_eq_zero
    hcov hcomp hcd hskew hcl hJskew hJc hJs hJp hχ hD o rfl hS x a
  rw [hdG]
  simp only [Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply, _root_.add_apply,
    smul_apply, smul_eq_mul]
  rw [h, phaseForm_apply]
  ring

/-- **The Hodge Laplacian of the curvature.** Let `χ` solve the Dirac equation of the connection
`∇`, with curvature `R`, and let the closed two-form `G` satisfy the curvature equation
`G + ⋆G = (r / 4) σ_χ + ζ`. Then
`(d d* G)(a, b) = -r ⟪J ∇_a χ, ∇_b χ⟫ - (r / 2) ⟪J χ, R(a, b) χ⟫ + (d d* ζ)(a, b)`. -/
theorem mextDerivₗ_codifferential_apply_eq_of_add_hodgeStar_eq (x : M)
    (a b : TangentSpace I x) :
    (mextDerivₗ I 1 (SmoothForm.codifferential o rfl G)).val x ![a, b] =
      -r * ⟪J x (cov χ x a), cov χ x b⟫ -
        r / 2 * ⟪J x (χ x), cov.curvatureTensor x a b (χ x)⟫ +
        (mextDerivₗ I 1 (SmoothForm.codifferential o rfl ζ)).val x ![a, b] := by
  rcases eq_or_ne r 0 with hr | hr
  · rw [codifferential_eq_of_add_hodgeStar_eq_of_eq_zero o hG hF hr, hr]
    ring
  obtain ⟨S, hS, hdG⟩ := exists_codifferential_eq_of_add_hodgeStar_eq o hG hF hr
  have h := SmoothForm.mextDerivₗ_codifferential_cliffordTwoForm_apply_eq_of_diracOperator_eq_zero
    hcov hcomp hcd hskew hcl hJskew hJc hJs hJp hχ hD o rfl hS x a b
  rw [hdG]
  simp only [map_add, map_smul, Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
    _root_.add_apply, smul_apply, smul_eq_mul]
  rw [h]
  ring

include hr

include hJJ in
/-- **The part of `dd*F` without derivatives of the spinor.** Apart from the quadratic term
`-r ⟪J ∇_u χ, ∇_w χ⟫` and the damping term `-(r / 2) |χ|² F`, the form `dd*F` is bounded by the
curvature of the untwisted connection and by `dd*ζ`. -/
private theorem abs_mextDerivₗ_codifferential_add_le (x : M) {Cᵥ Z : ℝ}
    (hR : ∀ (u w : TangentSpace I x) (s : V x),
      ‖cov.curvatureTensor x u w s - G.val x ![u, w] • J x s‖ ≤ Cᵥ * ‖u‖ * ‖w‖ * ‖s‖)
    (hζ : ∀ u w : TangentSpace I x,
      |(mextDerivₗ I 1 (SmoothForm.codifferential o rfl ζ)).val x ![u, w]| ≤ Z * ‖u‖ * ‖w‖)
    (u w : TangentSpace I x) :
    |(mextDerivₗ I 1 (SmoothForm.codifferential o rfl G)).val x ![u, w] +
        r * ⟪J x (cov χ x u), cov χ x w⟫ + r / 2 * ‖χ x‖ ^ 2 * G.val x ![u, w]| ≤
      (r / 2 * Cᵥ * ‖χ x‖ ^ 2 + Z) * ‖u‖ * ‖w‖ := by
  have hJn := norm_apply_of_skew_of_sq_neg_id (hJskew x) (hJJ x)
  have hval : (mextDerivₗ I 1 (SmoothForm.codifferential o rfl G)).val x ![u, w] +
        r * ⟪J x (cov χ x u), cov χ x w⟫ + r / 2 * ‖χ x‖ ^ 2 * G.val x ![u, w] =
      (mextDerivₗ I 1 (SmoothForm.codifferential o rfl ζ)).val x ![u, w] -
        r / 2 * ⟪J x (χ x), cov.curvatureTensor x u w (χ x) - G.val x ![u, w] • J x (χ x)⟫ := by
    rw [mextDerivₗ_codifferential_apply_eq_of_add_hodgeStar_eq hcov hcomp hcd hskew hcl hJskew
      hJc hJs hJp hχ hD o hG hF x u w, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hJn]
    ring
  have hin := (abs_real_inner_le_norm (J x (χ x)) (cov.curvatureTensor x u w (χ x) -
    G.val x ![u, w] • J x (χ x))).trans (mul_le_mul_of_nonneg_left (hR u w (χ x)) (norm_nonneg _))
  rw [hJn] at hin
  rw [hval]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (half_pos hr)]
  nlinarith [hζ u w, mul_le_mul_of_nonneg_left hin (half_pos hr).le]

include hJJ in
/-- **The Hodge Laplacian of the curvature against its anti-self-dual part.** At a solution of the
Dirac equation and the curvature equation `G + ⋆G = (r / 4) σ_χ + ζ`, suppose that at `x` the
curvature `R` of `∇` differs from `G ⊗ J` by at most `Cᵥ`, and `|d d* ζ| ≤ Z`. Then
`⟨d d* G, G⁻⟩ ≤ -(r / 2) |χ|² |G⁻|² +
  ((r / (2 √2)) |∇χ|² + √6 ((r / 2) Cᵥ |χ|² + Z)) |G⁻|` at `x`. -/
theorem alternatingFormInner_mextDerivₗ_codifferential_antiSelfDualPart_le (x : M) {Cᵥ Z : ℝ}
    (hCᵥ : 0 ≤ Cᵥ) (hZ : 0 ≤ Z)
    (hR : ∀ (u w : TangentSpace I x) (s : V x),
      ‖cov.curvatureTensor x u w s - G.val x ![u, w] • J x s‖ ≤ Cᵥ * ‖u‖ * ‖w‖ * ‖s‖)
    (hζ : ∀ u w : TangentSpace I x,
      |(mextDerivₗ I 1 (SmoothForm.codifferential o rfl ζ)).val x ![u, w]| ≤ Z * ‖u‖ * ‖w‖) :
    alternatingFormInner (TangentSpace I x) 2
        ((mextDerivₗ I 1 (SmoothForm.codifferential o rfl G)).val x)
        ((SmoothForm.antiSelfDualPart o G).val x) ≤
      -(r / 2) * ‖χ x‖ ^ 2 * alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart o G).val x) ((SmoothForm.antiSelfDualPart o G).val x) +
        (r / (2 * √2) * cov.innerCovariantDerivative χ χ x + √6 * (r / 2 * Cᵥ * ‖χ x‖ ^ 2 + Z)) *
          √(alternatingFormInner (TangentSpace I x) 2
            ((SmoothForm.antiSelfDualPart o G).val x)
            ((SmoothForm.antiSelfDualPart o G).val x)) := by
  have hdim : finrank ℝ (TangentSpace I x) = 4 := (o.fact_finrank_tangentSpace x).out
  have : Fact (finrank ℝ (TangentSpace I x) = 4) := ⟨hdim⟩
  obtain ⟨φ, hφ⟩ := ContinuousAlternatingMap.exists_apply_vecCons_eq_inner_apply_apply (hJskew x)
    (cov χ x)
  set D := (mextDerivₗ I 1 (SmoothForm.codifferential o rfl G)).val x
  have hGψ := (RoughForm.alternatingFormInner_antiSelfDualPart_of_mem_antiSelfDualForms o G.val
    ((RoughForm.isProj_antiSelfDualPart o even_two).map_mem G.val) x).symm
  rw [← SmoothForm.coe_antiSelfDualPart] at hGψ
  have hψ := congrFun (RoughForm.hodgeStar_antiSelfDualPart o even_two G.val) x
  rw [← SmoothForm.coe_antiSelfDualPart, RoughForm.hodgeStar_apply, Pi.neg_apply] at hψ
  set ψ := (SmoothForm.antiSelfDualPart o G).val x
  set P := cov.innerCovariantDerivative χ χ x
  -- The remainder `D + r φ + (r / 2) |χ|² G` contains no derivative of `χ`.
  let R : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := D + r • φ + (r / 2 * ‖χ x‖ ^ 2) • G.val x
  have hRb (u w : TangentSpace I x) :
      |R ![u, w]| ≤ (r / 2 * Cᵥ * ‖χ x‖ ^ 2 + Z) * ‖u‖ * ‖w‖ := by
    have h := abs_mextDerivₗ_codifferential_add_le hcov hcomp hcd hskew hcl hJskew hJJ hJc hJs hJp
      hχ hD o hG hr hF x hR hζ u w
    simpa only [R, _root_.add_apply, smul_apply, smul_eq_mul, hφ] using h
  have hRn := ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le_of_forall_abs_apply_le
    (by positivity) hRb
  rw [hdim, show Nat.choose 4 2 = 6 by decide, Nat.cast_ofNat] at hRn
  have hquad := ContinuousAlternatingMap.abs_alternatingFormInner_le_hilbertSchmidtInner_mul_sqrt
    (o.orientationAt x) hdim.symm (Or.inr hψ)
    (fun t ↦ (norm_apply_of_skew_of_sq_neg_id (hJskew x) (hJJ x) t).le) hφ
  have hrest := (ContinuousAlternatingMap.abs_alternatingFormInner_le_sqrt_mul_sqrt R ψ).trans
    (mul_le_mul_of_nonneg_right hRn (Real.sqrt_nonneg _))
  have hsplit : alternatingFormInner (TangentSpace I x) 2 D ψ =
      alternatingFormInner (TangentSpace I x) 2 R ψ -
        r * alternatingFormInner (TangentSpace I x) 2 φ ψ -
        r / 2 * ‖χ x‖ ^ 2 * alternatingFormInner (TangentSpace I x) 2 ψ ψ := by
    simp only [R, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hGψ]
    ring
  rw [← cov.innerCovariantDerivative_def] at hquad
  rw [hsplit]
  have h1 := (abs_le.1 hquad).1
  have h2 := (abs_le.1 hrest).2
  have h3 := mul_le_mul_of_nonneg_left (neg_le.1 h1) hr.le
  have h4 : r * (P * √(alternatingFormInner (TangentSpace I x) 2 ψ ψ) / (2 * √2)) =
      r / (2 * √2) * P * √(alternatingFormInner (TangentSpace I x) 2 ψ ψ) := by ring
  linarith

omit hcov hcomp hcd hJc hJs hJp hχ hD hG [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] in
include hJJ in
/-- **The curvature is bounded by the spinor and its anti-self-dual part.** If
`G + ⋆G = (r / 4) σ_χ + ζ` and `|ζ(u, w)| ≤ Z |u| |w|` at `x`, then
`|G| ≤ (√6 / 2) ((r / 4) |χ|² + Z) + |G⁻|` at `x`. -/
theorem sqrt_alternatingFormInner_self_le_add_antiSelfDualPart (x : M) {Z : ℝ} (hZ : 0 ≤ Z)
    (hζ : ∀ u w : TangentSpace I x, |ζ.val x ![u, w]| ≤ Z * ‖u‖ * ‖w‖) :
    √(alternatingFormInner (TangentSpace I x) 2 (G.val x) (G.val x)) ≤
      √6 / 2 * (r / 4 * ‖χ x‖ ^ 2 + Z) +
        √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart o G).val x)
          ((SmoothForm.antiSelfDualPart o G).val x)) := by
  have hdim : finrank ℝ (TangentSpace I x) = 4 := (o.fact_finrank_tangentSpace x).out
  have hplus (u w : TangentSpace I x) : |(SmoothForm.selfDualPart o G).val x ![u, w]| ≤
      (1 / 2 * (r / 4 * ‖χ x‖ ^ 2 + Z)) * ‖u‖ * ‖w‖ := by
    have hval : (SmoothForm.selfDualPart o G).val x ![u, w] =
        1 / 2 * (r / 4 * cliffordTwoForm c J χ x u w + ζ.val x ![u, w]) := by
      rw [← hF, SmoothForm.coe_selfDualPart, RoughForm.selfDualPart_apply, Submodule.coe_add,
        SmoothForm.coe_hodgeStar, Pi.smul_apply, smul_apply, smul_eq_mul, one_div]
    have hσ : |cliffordTwoForm c J χ x u w| ≤ ‖χ x‖ ^ 2 * ‖u‖ * ‖w‖ :=
      abs_cliffordTwoForm_apply_le (hskew x) (hcl x) (hJskew x) (hJJ x) u w
    rw [hval, abs_mul, abs_of_pos one_half_pos]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add_left (abs_mul _ _).le _)) one_half_pos.le).trans ?_
    rw [abs_of_pos (by positivity : 0 < r / 4)]
    nlinarith [hζ u w, mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ r / 4)]
  have hn := ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le_of_forall_abs_apply_le
    (by positivity) hplus
  rw [hdim, show Nat.choose 4 2 = 6 by decide, Nat.cast_ofNat] at hn
  rw [RoughForm.alternatingFormInner_self_eq_add o G.val x]
  refine (Real.sqrt_add_le_add_sqrt _ _).trans ?_
  rw [← SmoothForm.coe_selfDualPart, ← SmoothForm.coe_antiSelfDualPart]
  linarith

omit hcov hcomp hcd hskew hcl hJskew hJc hJs hJp hχ hD hG hr hF in
/-- The arithmetic behind the differential inequality for the excess. Here `u` is `r / (4 √2)`,
`n = |F⁻|`, `f = √(|F⁻|² + 1)`, `m = |F|`, `t = |χ|²`, `p = |∇χ|²`, `w = ⟪∇*∇χ, χ⟫`, `D` is the
pairing of `dd*F` with `F⁻` and `L = Δ f`. -/
private theorem excess_arith {r u L D n f m t p w C_R Cᵥ Λ e : ℝ} (hr : 0 < r) (hu : 0 ≤ u)
    (hur : 4 * u ≤ r) (he : 0 ≤ e) (hf : 1 ≤ f) (hnf : f ^ 2 = n ^ 2 + 1)
    (ht : 0 ≤ t) (ht₂ : t ≤ 2) (hp : 0 ≤ p) (hC_R : 0 ≤ C_R) (hCᵥ : 0 ≤ Cᵥ) (hΛ : 0 ≤ Λ)
    (hpair : D ≤ -(r / 2) * t * n ^ 2 + (2 * u * p + e * (r / 2 * Cᵥ * t + Λ * r)) * n)
    (hlap : -L ≤ D / f + 16 * e * C_R * m) (hm : m ≤ e / 2 * (r / 4 * t + Λ * r) + n)
    (hw : w ≤ r / 4 * (1 - t) * t + Λ * t) :
    -(L + u * (2 * p - 2 * w)) + r / 2 * t * (f - u * (1 - t)) ≤
      (1 + Λ + e * (Cᵥ + Λ) + 16 * e * C_R * (e / 2 * (1 / 2 + Λ) + 1)) * r +
        16 * e * C_R * (f - u * (1 - t)) := by
  have hf0 : 0 < f := one_pos.trans_le hf
  have hnf' : n ≤ f := abs_le_of_sq_le_sq' (by linarith) hf0.le |>.2
  set X := 2 * u * p + e * (r / 2 * Cᵥ * t + Λ * r) with hX_def
  have hX : 0 ≤ X := by positivity
  -- Dividing the pairing by `f` turns `|F⁻|²` into `f` up to a bounded error.
  have h1 : D / f ≤ -(r / 2) * t * f + r / 2 * t + X := by
    rw [div_le_iff₀ hf0]
    have ha : r / 2 * t * 1 ≤ r / 2 * t * f := by gcongr
    have hb : X * n ≤ X * f := by gcongr
    have hc : n ^ 2 = f ^ 2 - 1 := by linarith
    rw [hc] at hpair
    linarith
  have h2 : m ≤ (e / 2 * (1 / 2 + Λ) + 1) * r + (f - u * (1 - t)) := by
    have ha : e / 2 * (r / 4 * t + Λ * r) ≤ e / 2 * (r / 4 * 2 + Λ * r) := by gcongr
    have hb : 0 ≤ u * t := by positivity
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 16 * e * C_R)
  have h4 : r / 2 * t ≤ r / 2 * 2 := by gcongr
  have h5 : e * (r / 2 * Cᵥ * t + Λ * r) ≤ e * (r / 2 * Cᵥ * 2 + Λ * r) := by gcongr
  have h6 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * u)
  have h7 : 2 * u * (Λ * t) ≤ 2 * u * (Λ * 2) := by gcongr
  have h8 : 4 * u * Λ ≤ r * Λ := by gcongr
  rw [hX_def] at h1
  linarith

include hJJ in
/-- **The differential inequality for the excess of the anti-self-dual curvature.** Let `χ` solve
the Dirac equation of `∇`, let the closed two-form `G` satisfy `G + ⋆G = (r / 4) σ_χ + ζ`, and put
`q = √(|G⁻|² + 1) - (r / (4 √2)) (1 - |χ|²)`. Suppose that at `x`: `|χ|² ≤ 2`; the Riemann curvature
is bounded by `C_R`; the curvature of `∇` differs from `G ⊗ J` by at most `Cᵥ`; `ζ` and `d d* ζ`
are bounded by `Λ r`; and `⟪∇*∇χ, χ⟫ ≤ (r / 4) (1 - |χ|²) |χ|² + Λ |χ|²`. Then
`-Δ q + (r / 2) |χ|² q ≤ K r + c q` at `x`, with `K` and `c = 16 √6 C_R` depending only on `C_R`,
`Cᵥ` and `Λ`. The energy density `|∇χ|²` does not appear, since it cancels between the two terms
of `q`. -/
theorem neg_laplaceBeltrami_add_mul_le_of_diracOperator_eq_zero {C_R Cᵥ Λ : ℝ} (hC_R : 0 ≤ C_R)
    (hCᵥ : 0 ≤ Cᵥ) (hΛ : 0 ≤ Λ) (x : M) (hχ₂ : ‖χ x‖ ^ 2 ≤ 2)
    (hRT : ∀ u w z : TangentSpace I x,
      ‖(leviCivitaConnection I M).curvatureTensor x u w z‖ ≤ C_R * ‖u‖ * ‖w‖ * ‖z‖)
    (hR : ∀ (u w : TangentSpace I x) (s : V x),
      ‖cov.curvatureTensor x u w s - G.val x ![u, w] • J x s‖ ≤ Cᵥ * ‖u‖ * ‖w‖ * ‖s‖)
    (hζ : ∀ u w : TangentSpace I x, |ζ.val x ![u, w]| ≤ Λ * r * ‖u‖ * ‖w‖)
    (hdζ : ∀ u w : TangentSpace I x,
      |(mextDerivₗ I 1 (SmoothForm.codifferential o rfl ζ)).val x ![u, w]| ≤ Λ * r * ‖u‖ * ‖w‖)
    (hW : ⟪cov.roughLaplacian (leviCivitaConnection I M) χ x, χ x⟫ ≤
      r / 4 * (1 - ‖χ x‖ ^ 2) * ‖χ x‖ ^ 2 + Λ * ‖χ x‖ ^ 2) {q : M → ℝ}
    (hq : ∀ y, q y = √(alternatingFormInner (TangentSpace I y) 2
      ((SmoothForm.antiSelfDualPart o G).val y) ((SmoothForm.antiSelfDualPart o G).val y) + 1) -
        r / (4 * √2) * (1 - ‖χ y‖ ^ 2)) :
    -Manifold.laplaceBeltrami I q x + r / 2 * ‖χ x‖ ^ 2 * q x ≤
      (1 + Λ + √6 * (Cᵥ + Λ) + 16 * √6 * C_R * (√6 / 2 * (1 / 2 + Λ) + 1)) * r +
        16 * √6 * C_R * q x := by
  have hpair := alternatingFormInner_mextDerivₗ_codifferential_antiSelfDualPart_le hcov hcomp hcd
    hskew hcl hJskew hJJ hJc hJs hJp hχ hD o hG hr hF x hCᵥ (by positivity) hR hdζ
  have hlap := SmoothForm.neg_laplaceBeltrami_sqrt_alternatingFormInner_antiSelfDualPart_add_le
    o G hG one_pos x hC_R hRT
  have hGn := sqrt_alternatingFormInner_self_le_add_antiSelfDualPart hskew hcl hJskew hJJ o hr hF x
    (by positivity) hζ
  set N : M → ℝ := fun y ↦ alternatingFormInner (TangentSpace I y) 2
    ((SmoothForm.antiSelfDualPart o G).val y) ((SmoothForm.antiSelfDualPart o G).val y)
  have hN (y : M) : 0 ≤ N y := alternatingFormInner_self_nonneg _
  have hfs : ContMDiff I 𝓘(ℝ) 2 fun y ↦ √(N y + 1) :=
    ((SmoothForm.antiSelfDualPart o G).isSmoothForm.contMDiff_sqrt_alternatingFormInner_add
      one_pos).of_le (by simp)
  have hχs := contMDiff_const_smul_norm_sq hχ 1
  simp only [one_smul] at hχs
  -- `q` is `f + u |χ|²` up to a constant, with `f = √(|F⁻|² + 1)` and `u = r / (4 √2)`.
  have hqf : q = fun y ↦ ((fun y ↦ √(N y + 1)) + (r / (4 * √2)) • fun y ↦ ‖χ y‖ ^ 2) y +
      -(r / (4 * √2)) := by
    funext y
    rw [hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hP : ∑ i, ‖cov χ x (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2 =
      cov.innerCovariantDerivative χ χ x := by
    simpa only [real_inner_self_eq_norm_sq] using
      (cov.innerCovariantDerivative_eq_sum χ χ x (stdOrthonormalBasis ℝ _)).symm
  have hΔ : Manifold.laplaceBeltrami I q x = Manifold.laplaceBeltrami I (fun y ↦ √(N y + 1)) x +
      r / (4 * √2) * (2 * cov.innerCovariantDerivative χ χ x -
        2 * ⟪cov.roughLaplacian (leviCivitaConnection I M) χ x, χ x⟫) := by
    rw [hqf, I.laplaceBeltrami_add_const, Manifold.laplaceBeltrami_add I hfs
      (contMDiff_const_smul_norm_sq hχ _), Manifold.laplaceBeltrami_smul I _ hχs,
      hcov.laplaceBeltrami_norm_sq hχ x (stdOrthonormalBasis ℝ _), hP]
  have hsqrt : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  rw [hΔ, hq]
  refine excess_arith (n := √(N x)) hr (by positivity) ?_ (Real.sqrt_nonneg 6)
    (Real.one_le_sqrt.2 (by linarith [hN x])) ?_ (sq_nonneg _) hχ₂
    (cov.innerCovariantDerivative_self_nonneg χ x) hC_R hCᵥ hΛ ?_ hlap hGn hW
  · rw [← mul_div_assoc, mul_div_mul_left _ _ four_ne_zero]
    exact div_le_self hr.le hsqrt
  · rw [Real.sq_sqrt (by linarith [hN x]), Real.sq_sqrt (hN x)]
  · rw [Real.sq_sqrt (hN x)]
    refine hpair.trans_eq ?_
    ring

end DifferentialInequality

section Pointwise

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
  {c : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {J P : Π y : M, V y →L[ℝ] V y}

/-- Pairing the vector equation of the normalized spinor with the spinor: the term with the
component `s - p s` off the canonical line has a sign. -/
private theorem inner_le_of_norm_add_smul_add_smul_le {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {p : U →L[ℝ] U} (hp : ∀ s t, ⟪p s, t⟫ = ⟪s, p t⟫)
    (hpp : ∀ s, p (p s) = p s) {r Λ : ℝ} (hr : 0 < r) {L s : U}
    (h : ‖L + (r / 4 * (‖s‖ ^ 2 - 1)) • s + (r / 2) • (s - p s)‖ ≤ Λ * ‖s‖) :
    ⟪L, s⟫ ≤ r / 4 * (1 - ‖s‖ ^ 2) * ‖s‖ ^ 2 + Λ * ‖s‖ ^ 2 := by
  have hsign : 0 ≤ ⟪s - p s, s⟫ := by
    have : ⟪s - p s, s⟫ = ‖s - p s‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right (s - p s), inner_sub_left s (p s) (p s),
        hp s (p s), hpp, sub_self, sub_zero]
    exact this ▸ sq_nonneg _
  have hle := (real_inner_le_norm _ s).trans (mul_le_mul_of_nonneg_right h (norm_nonneg s))
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hle
  nlinarith [mul_nonneg hr.le hsign]

/-- **The squared norm of the spinor as a subsolution.** If the vector equation of the normalized
spinor `χ` holds at `x` up to `Λ |χ|`, then
`Δ |χ|² ≥ -(r / 2) (1 - |χ|²) |χ|² - 2 Λ |χ|²` at `x`. -/
theorem neg_mul_sub_mul_le_laplaceBeltrami_norm_sq (hcov : cov.IsMetricCompatible) {x : M}
    (hPadj : ∀ s t : V x, ⟪P x s, t⟫ = ⟪s, P x t⟫) (hPP : ∀ s : V x, P x (P x s) = P x s)
    {r Λ : ℝ} (hr : 0 < r) {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ))
    (hW : ‖cov.roughLaplacian (leviCivitaConnection I M) χ x +
      (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤ Λ * ‖χ x‖) :
    -(r / 2 * (1 - ‖χ x‖ ^ 2) * ‖χ x‖ ^ 2) - 2 * Λ * ‖χ x‖ ^ 2 ≤
      Manifold.laplaceBeltrami I (fun y ↦ ‖χ y‖ ^ 2) x := by
  rw [hcov.laplaceBeltrami_norm_sq hχ x (stdOrthonormalBasis ℝ _)]
  have h := inner_le_of_norm_add_smul_add_smul_le hPadj hPP hr hW
  have h' : 0 ≤ ∑ i, ‖cov χ x (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2 := by positivity
  linarith

/-- **The differential inequality for the excess, for the connection `∇ + θ ⊗ J`.** The inequality
`TauCeti.SeibergWitten.neg_laplaceBeltrami_add_mul_le_of_diracOperator_eq_zero` for a solution `χ`
of the equations for `∇' = ∇ + θ ⊗ J` and `F = dθ`, in terms of the reference connection `∇`: the
curvature bound is one on `∇`, and the vector equation is assumed up to `Λ |χ|`. -/
theorem neg_laplaceBeltrami_add_mul_le_of_addOneForm_smulRightOneForm
    (o : Manifold.Orientation I M (Fin (2 + 2)))
    (hcov : cov.IsMetricCompatible)
    (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
    (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
    (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫)
    (hJJ : ∀ x (s : V x), J x (J x s) = -s)
    (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hJp : ∀ x, cov.hom cov J x = 0) {x : M}
    (hPadj : ∀ s t : V x, ⟪P x s, t⟫ = ⟪s, P x t⟫) (hPP : ∀ s : V x, P x (P x s) = P x s)
    {C_R Cᵥ Λ : ℝ} (hC_R : 0 ≤ C_R) (hCᵥ : 0 ≤ Cᵥ) (hΛ : 0 ≤ Λ)
    (hRT : ∀ u w z : TangentSpace I x,
      ‖(leviCivitaConnection I M).curvatureTensor x u w z‖ ≤ C_R * ‖u‖ * ‖w‖ * ‖z‖)
    (hR : ∀ (u w : TangentSpace I x) (t : V x),
      ‖cov.curvatureTensor x u w t‖ ≤ Cᵥ * ‖u‖ * ‖w‖ * ‖t‖)
    {r : ℝ} (hr : 0 < r) {θ : SmoothForm I M ℝ 1} {ζ : SmoothForm I M ℝ 2} {χ : Π y : M, V y}
    (hχ : CMDiff ∞ (T% χ))
    (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0)
    (hF : ∀ x (u w : TangentSpace I x),
      (mextDerivₗ I 1 θ + SmoothForm.hodgeStar o rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
        r / 4 * cliffordTwoForm c J χ x u w + ζ.val x ![u, w])
    (hζ : ∀ u w : TangentSpace I x, |ζ.val x ![u, w]| ≤ Λ * r * ‖u‖ * ‖w‖)
    (hdζ : ∀ u w : TangentSpace I x,
      |(mextDerivₗ I 1 (SmoothForm.codifferential o rfl ζ)).val x ![u, w]| ≤ Λ * r * ‖u‖ * ‖w‖)
    (hχ₂ : ‖χ x‖ ^ 2 ≤ 2)
    (hW :
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M) χ x +
          (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤ Λ * ‖χ x‖)
    {q : M → ℝ}
    (hq : ∀ y, q y = √(alternatingFormInner (TangentSpace I y) 2
      ((SmoothForm.antiSelfDualPart o (mextDerivₗ I 1 θ)).val y)
      ((SmoothForm.antiSelfDualPart o (mextDerivₗ I 1 θ)).val y) + 1) -
        r / (4 * √2) * (1 - ‖χ y‖ ^ 2)) :
    -Manifold.laplaceBeltrami I q x + r / 2 * ‖χ x‖ ^ 2 * q x ≤
      (1 + Λ + √6 * (Cᵥ + Λ) + 16 * √6 * C_R * (√6 / 2 * (1 / 2 + Λ) + 1)) * r +
        16 * √6 * C_R * q x := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  have hcov' := hcov.addOneForm_smulRightOneForm θ hJskew
  have hcomp' (y : M) : (cov.addOneForm (smulRightOneForm θ J)).IsCliffordCompatibleAt
      (leviCivitaConnection I M) c y :=
    (isCliffordCompatibleAt_iff _ _ _).2 fun Y t hY ht v ↦
      addOneForm_smulRightOneForm_clifford_apply θ (hJc y)
        ((isCliffordCompatibleAt_iff _ _ _).1 (hcomp y) hY ht v)
  have hJp' (y : M) : (cov.addOneForm (smulRightOneForm θ J)).hom
      (cov.addOneForm (smulRightOneForm θ J)) J y = 0 := by
    rw [hom_addOneForm_smulRightOneForm_apply cov θ J ((hJs y).mdifferentiableAt (by simp)) rfl]
    exact hJp y
  refine neg_laplaceBeltrami_add_mul_le_of_diracOperator_eq_zero hcov' hcomp' hcd
    hskew hcl hJskew hJJ hJc hJs hJp' hχ hD o
    (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) θ) hr hF hC_R hCᵥ hΛ x hχ₂ hRT
    (fun u w t ↦ ?_) hζ hdζ (inner_le_of_norm_add_smul_add_smul_le hPadj hPP hr hW) hq
  rw [curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero cov θ hJs x (hJp x),
    mextDerivₗ_apply, add_sub_cancel_right]
  exact hR u w t

end Pointwise

section Global

open MeasureTheory Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {c : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {J P : Π y : M, V y →L[ℝ] V y}

/-- **Taubes's bound on the anti-self-dual curvature.** Let `M` be a closed oriented Riemannian
four-manifold and `V` a bundle of Clifford modules over `M` with a smooth metric connection `∇`
compatible with the Clifford multiplication, a parallel complex structure `J` commuting with it, and
a field `P` of orthogonal projections, such as the projection to the canonical line. Then there are
constants `C` and `r₀` such that for every `r ≥ r₀` the following holds. Let `∇' = ∇ + θ ⊗ J`, with
`F = dθ`, and let `χ` solve `D' χ = 0` and `F + ⋆F = (r / 4) σ_χ + ζ`, where `ζ` and `d d* ζ` are
bounded by `Λ r`. Suppose that `|χ|² ≤ 2`, that the vector equation holds up to `Λ |χ|`, and that a
measure `μ` gives mass at least `a / r` to the balls of radius `c₀ / √r` about the points where
`|P χ| < s`, and mass at most `b σ ^ 2` to the balls of radius `σ` with `c₀ / √r ≤ σ ≤ σ₀`. Then

`|F⁻| ≤ (r / (4 √2)) (1 - |χ|²) + C` on all of `M`.

The constants do not depend on `r`, `θ`, `ζ`, `χ` and `μ`, so the bound is uniform along sequences
of solutions with `r → ∞`. -/
theorem exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le
    (o : Manifold.Orientation I M (Fin (2 + 2)))
    (hcov : cov.IsMetricCompatible)
    (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
    (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
    (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫)
    (hJJ : ∀ x (s : V x), J x (J x s) = -s)
    (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hJp : ∀ x, cov.hom cov J x = 0)
    (hPadj : ∀ x (s t : V x), ⟪P x s, t⟫ = ⟪s, P x t⟫) (hPP : ∀ x (s : V x), P x (P x s) = P x s)
    {a b c₀ σ₀ s Λ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc₀ : 0 < c₀) (hσ₀ : 0 < σ₀)
    (hs : 0 < s) (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, r₀ ≤ r →
      ∀ (θ : SmoothForm I M ℝ 1) (ζ : SmoothForm I M ℝ 2) (χ : Π y : M, V y) (μ : Measure M),
      CMDiff ∞ (T% χ) →
      (∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0) →
      (∀ x (u w : TangentSpace I x),
        (mextDerivₗ I 1 θ + SmoothForm.hodgeStar o rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
          r / 4 * cliffordTwoForm c J χ x u w + ζ.val x ![u, w]) →
      (∀ x (u w : TangentSpace I x), |ζ.val x ![u, w]| ≤ Λ * r * ‖u‖ * ‖w‖) →
      (∀ x (u w : TangentSpace I x),
        |(mextDerivₗ I 1 (SmoothForm.codifferential o rfl ζ)).val x ![u, w]| ≤
          Λ * r * ‖u‖ * ‖w‖) →
      (∀ x, ‖χ x‖ ^ 2 ≤ 2) →
      (haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
       ∀ x, ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M) χ x +
          (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤ Λ * ‖χ x‖) →
      (∀ x, ‖P x (χ x)‖ < s → ENNReal.ofReal (a / r) ≤ μ (closedBall x (c₀ / √r))) →
      (∀ x σ, c₀ / √r ≤ σ → σ ≤ σ₀ → μ (closedBall x σ) ≤ ENNReal.ofReal (b * σ ^ 2)) →
      ∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart o (mextDerivₗ I 1 θ)).val x)
          ((SmoothForm.antiSelfDualPart o (mextDerivₗ I 1 θ)).val x)) ≤
        r / (4 * √2) * (1 - ‖χ x‖ ^ 2) + C := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x ↦ isEmptyElim x⟩
  -- Compactness bounds the curvature of `M` and of `∇`.
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨C_R, hC_R, hRT⟩ := exists_norm_curvatureTensor_le_of_isCompact (F := E)
    (V := fun x : M ↦ TangentSpace I x) (leviCivitaConnection I M) isCompact_univ
  obtain ⟨Cᵥ, hCᵥ, hR⟩ := cov.exists_norm_curvatureTensor_le_of_isCompact isCompact_univ
  obtain ⟨C, hC, r₀, hr₀, hbound⟩ :=
    exists_forall_le_of_neg_laplaceBeltrami_add_norm_sq_mul_le_add_mul (I := I) (V := V)
      (o.fact_finrank_tangentSpace x₀).out ha hb hc₀ hσ₀ hs one_half_pos
      (K := 1 + Λ + √6 * (Cᵥ + Λ) + 16 * √6 * C_R * (√6 / 2 * (1 / 2 + Λ) + 1)) (by positivity)
      (c := 16 * √6 * C_R) (by positivity)
  refine ⟨C, hC, r₀, hr₀,
    fun r hr θ ζ χ μ hχ hD hF hζ hdζ hχ₂ hW hlower hupper x ↦ ?_⟩
  have hr0 : 0 < r := hr₀.trans_le hr
  set G := mextDerivₗ I 1 θ
  set q : M → ℝ := fun y ↦ √(alternatingFormInner (TangentSpace I y) 2
    ((SmoothForm.antiSelfDualPart o G).val y) ((SmoothForm.antiSelfDualPart o G).val y) + 1) -
      r / (4 * √2) * (1 - ‖χ y‖ ^ 2) with hq_def
  have hq : ContMDiff I 𝓘(ℝ) 2 q := contMDiff_excess (SmoothForm.antiSelfDualPart o G) hχ _
  have hle := hbound r hr μ (fun y ↦ P y (χ y)) q hlower hupper hq.continuous
    (fun y _ ↦ hq y) (fun y hy ↦ ?_) x
  · have hmono : √(alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.antiSelfDualPart o G).val x) ((SmoothForm.antiSelfDualPart o G).val x)) ≤
        √(alternatingFormInner (TangentSpace I x) 2 ((SmoothForm.antiSelfDualPart o G).val x)
          ((SmoothForm.antiSelfDualPart o G).val x) + 1) := Real.sqrt_le_sqrt (by linarith)
    simp only [hq_def] at hle
    linarith
  · refine le_trans ?_ (neg_laplaceBeltrami_add_mul_le_of_addOneForm_smulRightOneForm o hcov hcomp
      hcd hskew hcl hJskew hJJ hJc hJs hJp (hPadj y) (hPP y) hC_R hCᵥ hΛ
      (hRT y (Set.mem_univ y)) (hR y (Set.mem_univ y)) hr0 hχ hD hF (hζ y) (hdζ y) (hχ₂ y) (hW y)
      fun _ ↦ rfl)
    rw [one_div_mul_eq_div]
    gcongr
    exact LinearMap.IsSymmetricProjection.norm_apply_le (p := (P y).toLinearMap)
      ⟨LinearMap.ext (hPP y), hPadj y⟩ (χ y)

end Global

end TauCeti.SeibergWitten

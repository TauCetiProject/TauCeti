/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import Mathlib.LinearAlgebra.Basis.Prod
import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# Ricci curvature of a connection

The Ricci tensor of a `C¹` connection on the tangent bundle is the bilinear form
`Ric(u,v) = trace (w ↦ R(w,u)v)`. The trace makes this definition independent of a choice
of basis. Applying it to the Levi-Civita connection gives Riemannian Ricci curvature.
A general connection need not have symmetric Ricci curvature. The connection is Ricci-flat
(`CovariantDerivative.IsRicciFlat`) if this tensor vanishes everywhere.

We work with a `RiemannianBundle` on the tangent bundle for the orthonormal-basis formulas.
The connection need not preserve this metric or be torsion free,
and the metric need not vary smoothly. Compactness and absence of boundary are not required.

We give the coordinate formula in any basis and the inner-product formula in an
orthonormal basis, including contraction in factor bases on a product manifold.
The constant-curvature calculation fixes the sign convention:
`R(w,u)v = κ (⟪u,v⟫ w - ⟪w,v⟫ u)` gives `Ric = (dim - 1) κ g`.
The calculation is stated for any bilinear form in place of `κ g`, and then specialised
to `κ g`.

The Ricci coefficients of a smooth connection in a chart-local frame are smooth on the chart, so
the Ricci tensor pairs vector fields differentiable (respectively smooth) at a point to a function
differentiable (respectively smooth) there.
The tensor is itself a smooth bilinear-form bundle section; evaluating it twice on the
tautological tangent vector is continuous
(`CovariantDerivative.continuous_ricciTensor_apply_self_tangentBundle`).
This supplies the continuity hypothesis for compact-bundle coercivity, which turns pointwise
positive Ricci curvature into a uniform lower bound.

The bundle-smoothness proof originated in
[`ColdingMinicozziTheory`](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/dc053c9/ForTauCeti/Geometry/Manifold/Riemannian/Curvature/Ricci/Continuity.lean).

The convention follows J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed.,
Springer GTM 176 (2018), Chapter 7. The curvature tensor being contracted is
`CovariantDerivative.curvatureTensor`, with convention
`R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`.
-/

public section

open Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

section Contraction

variable [ContMDiffCovariantDerivative cov 1]

local notation "curvature" => cov.curvatureTensor (I := I) (M := M) (F := E)
  (V := TangentSpace I)

/-- The Ricci tensor of a `C¹` connection on the tangent bundle, defined by
`Ric(u,v) = trace (w ↦ R(w,u)v)`. Metric compatibility and vanishing torsion are not
assumed; symmetry is not asserted for an arbitrary connection. -/
def ricciTensor (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (LinearMap.lflip.toLinearMap.comp (curvature x).flip).compr₂
    (LinearMap.trace ℝ (TangentSpace I x))

/-- The defining trace formula for Ricci curvature. The two flips leave the first
curvature argument free, so it is this argument that is traced against the output. -/
@[simp]
theorem ricciTensor_apply (x : M) (u v : TangentSpace I x) :
    cov.ricciTensor x u v =
      LinearMap.trace ℝ (TangentSpace I x) (((curvature x).flip u).flip v) :=
  (rfl)

/-- A `C¹` connection on the tangent bundle is **Ricci-flat** if its Ricci tensor vanishes. No
metric is involved. -/
def IsRicciFlat : Prop :=
  ∀ x, cov.ricciTensor x = 0

/-- Unfolds `CovariantDerivative.IsRicciFlat`. -/
theorem isRicciFlat_iff : cov.IsRicciFlat ↔ ∀ x, cov.ricciTensor x = 0 :=
  Iff.rfl

/-- Ricci curvature in an arbitrary basis: sum the diagonal coefficients of
`w ↦ R(w,u)v`. The basis need not be orthogonal. -/
theorem ricciTensor_eq_sum {ι : Type*} [Fintype ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    cov.ricciTensor x u v = ∑ i, b.repr (curvature x (b i) u v) i := by
  classical
  rw [ricciTensor_apply, LinearMap.trace_eq_matrix_trace ℝ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

/-- In an orthonormal basis, Ricci curvature is the sum of the corresponding inner
products for the given fibre metric. -/
theorem ricciTensor_eq_sum_inner {ι : Type*} [Fintype ι]
    [RiemannianBundle (TangentSpace I : M → Type _)] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    cov.ricciTensor x u v = ∑ i, inner ℝ (b i) (curvature x (b i) u v) := by
  rw [ricciTensor_apply, LinearMap.trace_eq_sum_inner _ b]
  rfl

/-- The Ricci tensor at `x` is symmetric if, for some nondegenerate bilinear form `B` on the tangent
space, the curvature is skew for `B` and `B(R(u, v)w, z)` is unchanged when the pairs `(u, v)` and
`(w, z)` are interchanged. -/
theorem ricciTensor_comm_of_nondegenerate {x : M} {B : LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hB : B.Nondegenerate)
    (hskew : ∀ u v w z, B (curvature x u v w) z = -B w (curvature x u v z))
    (hswap : ∀ u v w z, B (curvature x u v w) z = B (curvature x w z u) v)
    (u v : TangentSpace I x) : cov.ricciTensor x u v = cov.ricciTensor x v u := by
  rw [cov.ricciTensor_apply, cov.ricciTensor_apply]
  -- `w ↦ R(w, u)v` and `w ↦ R(w, v)u` are adjoint with respect to `B`.
  refine LinearMap.trace_eq_of_charpoly_eq
    (LinearMap.IsAdjointPair.charpoly_eq hB fun w z ↦ ?_).symm
  simp only [LinearMap.flip_apply]
  rw [hswap, hskew, cov.curvatureTensor_antisymm x v z, LinearMap.neg_apply, map_neg, neg_neg]

/-- The Ricci tensor of a metric-compatible torsion-free connection is symmetric. -/
theorem IsMetricCompatible.ricciTensor_comm
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0)
    (x : M) (u v : TangentSpace I x) :
    cov.ricciTensor x u v = cov.ricciTensor x v u := by
  refine cov.ricciTensor_comm_of_nondegenerate (B := innerₗ (TangentSpace I x))
    TauCeti.nondegenerate_inner (fun u v w z ↦ ?_) (fun u v w z ↦ ?_) u v
  · simpa only [innerₗ_apply_apply] using hcov.inner_curvatureTensor_eq_neg x u v w z
  · simpa only [innerₗ_apply_apply] using hcov.inner_curvatureTensor_swap_pairs ht x u v w z

/-- The Ricci tensor of a metric-compatible torsion-free connection is a symmetric bilinear
form. -/
theorem IsMetricCompatible.ricciTensor_isSymm
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0) (x : M) :
    (cov.ricciTensor x).IsSymm :=
  ⟨IsMetricCompatible.ricciTensor_comm (cov := cov) hcov ht x⟩

/-- A point with zero curvature tensor has zero Ricci tensor. -/
@[simp]
theorem ricciTensor_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : curvature x = 0) : cov.ricciTensor x = 0 := by
  ext u v
  have hz : ((curvature x).flip u).flip v = 0 := by
    ext w
    simp [h]
  rw [ricciTensor_apply, hz, map_zero]
  rfl

/-- A `C¹` connection on a manifold of dimension at most one has zero Ricci tensor. -/
@[simp]
theorem ricciTensor_eq_zero_of_finrank_le_one (x : M)
    (h : Module.finrank ℝ E ≤ 1) : cov.ricciTensor x = 0 :=
  cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x
    (cov.curvatureTensor_eq_zero_of_finrank_le_one x
      (by simpa only [TauCeti.finrank_tangentSpace] using h))

/-- Contracting curvature of the form `R(w,u)v = B(u,v)w - B(w,v)u` gives
`Ric = (dim - 1) B`. In particular, the constant-curvature model with `B = κ g`
has Ricci tensor `(dim - 1) κ g`, with the sign fixed by the curvature convention. -/
theorem ricciTensor_eq_of_curvatureTensor_eq_smul_sub (x : M)
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (h : ∀ w u v, curvature x w u v = B u v • w - B w v • u) :
    cov.ricciTensor x = (Module.finrank ℝ (TangentSpace I x) - 1 : ℝ) • B := by
  ext u v
  have hmap : ((curvature x).flip u).flip v =
      B u v • LinearMap.id - (B.flip v).smulRight u := by
    ext w
    exact h w u v
  rw [ricciTensor_apply, hmap, map_sub, map_smul, LinearMap.trace_id,
    LinearMap.trace_smulRight]
  simp only [LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
  ring

/-- The Ricci tensor of the constant-curvature model `R(w,u)v = κ (⟪u,v⟫ w - ⟪w,v⟫ u)` is
`(dim - 1) κ g`. -/
theorem ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub
    [RiemannianBundle (TangentSpace I : M → Type _)] (x : M) (k : ℝ)
    (h : ∀ w u v, curvature x w u v =
      k • (inner ℝ u v • w - inner ℝ w v • u)) :
    cov.ricciTensor x =
      ((Module.finrank ℝ (TangentSpace I x) - 1 : ℝ) * k) • innerₗ (TangentSpace I x) := by
  rw [cov.ricciTensor_eq_of_curvatureTensor_eq_smul_sub x (k • innerₗ (TangentSpace I x)),
    smul_smul]
  intro w u v
  rw [h w u v]
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_sub, smul_smul, smul_eq_mul]

end Contraction

section Smooth

variable [ContMDiffCovariantDerivative cov ∞]

open Riemannian.Tensor in
/-- The Ricci coefficients `Ric(eᵢ, eⱼ)` of a smooth connection on the tangent bundle in the
chart-local frame at `a` are smooth on the chart source. No metric is involved. -/
theorem contMDiffOn_ricciTensor_chartLocalFrame (a : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x ↦ cov.ricciTensor x (chartLocalFrame (I := I) a i x)
        (chartLocalFrame (I := I) a j x))
      (chartAt H a).source := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let e := trivializationAt E (TangentSpace I : M → Type _) a
  let b := Module.finBasis ℝ E
  have hsource : (chartAt H a).source = e.baseSet :=
    (TangentBundle.trivializationAt_baseSet (I := I) a).symm
  intro x₀ hx₀
  rw [hsource] at hx₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  -- Cut off the frame by a bump function equal to one near `x₀`. This gives globally smooth
  -- vector fields, to which the curvature operator applies, agreeing with the frame near `x₀`.
  have hnhds : e.baseSet ∈ 𝓝 x₀ := e.open_baseSet.mem_nhds hx₀
  obtain ⟨ρ, hρ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hnhds).mem_iff.mp hnhds
  let X (k : Fin (Module.finrank ℝ E)) : Π y : M, TangentSpace I y :=
    (ρ : M → ℝ) • chartLocalFrame (I := I) a k
  have hX (k : Fin (Module.finrank ℝ E)) : CMDiff ∞ (T% (X k)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρ
      (contMDiffOn_chartLocalFrame (I := I) a k)
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ k, e.localFrameCoeff I b k y (cov.curvatureOperator (X k) (X i) (X j) y)) x₀ :=
    contMDiffAt_finsetSum fun k _ ↦ contMDiffAt_localFrameCoeff b hx₀
      (cov.contMDiff_curvatureOperator (hX k) (hX i) (hX j) x₀) k
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [ρ.eventuallyEq_one, hnhds] with y hρy hy
  have hXy (k : Fin (Module.finrank ℝ E)) : X k y = chartLocalFrame (I := I) a k y := by
    simp only [X, Pi.smul_apply', hρy, Pi.one_apply, one_smul]
  -- Trace `w ↦ R(w, eᵢ)eⱼ` in the trivialization basis, which is the chart-local frame.
  have hb (k : Fin (Module.finrank ℝ E)) : e.basisAt b hy k = chartLocalFrame (I := I) a k y :=
    (chartLocalFrame_apply_of_mem_chart_source (I := I) a (hsource ▸ hy) k).symm
  rw [cov.ricciTensor_eq_sum y (e.basisAt b hy)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [e.localFrameCoeff_apply_of_mem_baseSet b hy (cov.curvatureOperator (X k) (X i) (X j)) k,
    ← curvatureTensor_apply cov y (hX k) (hX i) (hX j), hXy, hXy, hXy, hb]

open Riemannian.Tensor in
/-- The Ricci tensor of a smooth connection pairs two vector fields differentiable at `x` to a
function differentiable at `x`. No metric is involved. -/
theorem mdifferentiableAt_ricciTensor_apply {σ τ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ cov.ricciTensor y (σ y) (τ y)) x := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hfin {f : Fin (Module.finrank ℝ E) → M → ℝ} (hf : ∀ i, MDiffAt (f i) x) :
      MDiffAt (fun y ↦ ∑ i, f i y) x := by
    simpa only [Finset.sum_fn] using MDifferentiableAt.sum (t := Finset.univ) fun i _ ↦ hf i
  -- Expand both fields in the chart-local frame at `x`, whose Ricci coefficients are smooth.
  have hsum : MDiffAt (fun y ↦ ∑ i, ∑ j, e.localFrameCoeff I b i y (σ y) *
      e.localFrameCoeff I b j y (τ y) *
        cov.ricciTensor y (chartLocalFrame (I := I) x i y) (chartLocalFrame (I := I) x j y)) x :=
    hfin fun i ↦ hfin fun j ↦
      ((mdifferentiableAt_localFrameCoeff b hx hσ i).mul
        (mdifferentiableAt_localFrameCoeff b hx hτ j)).mul
      (((cov.contMDiffOn_ricciTensor_chartLocalFrame x i j).contMDiffAt
        ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))).mdifferentiableAt
          (by simp))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [e.eventually_eq_localFrame_sum_coeff_smul (I := I) b (s := σ) hx,
    e.eventually_eq_localFrame_sum_coeff_smul (I := I) b (s := τ) hx] with y hσy hτy
  conv_lhs => rw [hσy, hτy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    chartLocalFrame_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

open Riemannian.Tensor in
/-- The Ricci tensor of a smooth connection pairs two vector fields that are `C^∞` at `x` to a
function that is `C^∞` at `x`. No metric is involved. -/
theorem contMDiffAt_ricciTensor_apply {σ τ : Π x : M, TangentSpace I x} {x : M}
    (hσ : CMDiffAt ∞ (T% σ) x) (hτ : CMDiffAt ∞ (T% τ) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ cov.ricciTensor y (σ y) (τ y)) x := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  -- Expand both fields in the chart-local frame at `x`, whose Ricci coefficients are smooth.
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ ∑ i, ∑ j, e.localFrameCoeff I b i y (σ y) *
      e.localFrameCoeff I b j y (τ y) *
        cov.ricciTensor y (chartLocalFrame (I := I) x i y) (chartLocalFrame (I := I) x j y)) x :=
    contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_finsetSum fun j _ ↦
      ((contMDiffAt_localFrameCoeff b hx hσ i).mul (contMDiffAt_localFrameCoeff b hx hτ j)).mul
      ((cov.contMDiffOn_ricciTensor_chartLocalFrame x i j).contMDiffAt
        ((chartAt H x).open_source.mem_nhds (mem_chart_source H x)))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [e.eventually_eq_localFrame_sum_coeff_smul (I := I) b (s := σ) hx,
    e.eventually_eq_localFrame_sum_coeff_smul (I := I) b (s := τ) hx] with y hσy hτy
  conv_lhs => rw [hσy, hτy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    chartLocalFrame_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Ricci tensor of a smooth tangent connection is a smooth bilinear-form bundle section. -/
theorem contMDiff_ricciTensor :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        (cov.ricciTensor x).toContinuousBilinearMap) := by
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2
  intro σ hσ
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2
  intro τ hτ
  apply Bundle.Trivial.contMDiff_mk_iff.2
  refine ⟨contMDiff_id, fun x ↦ ?_⟩
  simpa only [LinearMap.toContinuousBilinearMap_apply] using
    (cov.contMDiffAt_ricciTensor_apply (hσ x) (hτ x))

/-- Evaluating the Ricci tensor on the tautological tangent vector twice gives a continuous
function on the tangent bundle. -/
theorem continuous_ricciTensor_apply_self_tangentBundle :
    Continuous (fun v : TangentBundle I M ↦ cov.ricciTensor v.proj v.snd v.snd) := by
  have hπ := FiberBundle.continuous_proj E (TangentSpace I : M → Type _)
  -- Reconstructing a total-space point from its base and fibre is the identity.
  have hv : Continuous (fun v : TangentBundle I M ↦ TotalSpace.mk' E v.proj v.snd) :=
    continuous_id
  -- The second coordinate in the trivial-bundle product is the evaluated scalar.
  have h : Continuous (fun v : TangentBundle I M ↦
      (cov.ricciTensor v.proj).toContinuousBilinearMap v.snd v.snd) :=
    continuous_snd.comp ((Trivial.homeomorphProd M ℝ).continuous.comp
      ((cov.contMDiff_ricciTensor.continuous.comp hπ).clm_bundle_apply₂
        (F₁ := E) (F₂ := E) (E₃ := Trivial M ℝ) hv hv))
  simpa only [LinearMap.toContinuousBilinearMap_apply] using h

/-- Evaluating Ricci on the within-domain velocity of a C¹ curve twice is continuous
on a parameter set with unique manifold derivatives. -/
theorem continuousOn_ricciTensor_curveVelocityWithin {γ : ℝ → M} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s) (hs : UniqueMDiffOn 𝓘(ℝ) s) :
    ContinuousOn (fun t ↦ cov.ricciTensor (γ t) (TauCeti.Manifold.curveVelocityWithin I γ s t)
      (TauCeti.Manifold.curveVelocityWithin I γ s t)) s := by
  refine (cov.continuous_ricciTensor_apply_self_tangentBundle.comp_continuousOn
    (hγ.continuousOn_curveVelocityLiftWithin hs)).congr fun t _ ↦ ?_
  rw [Function.comp_apply, TauCeti.Manifold.curveVelocityLiftWithin_apply]

/-- The Ricci tensor evaluated twice on the velocity of a C¹ curve is continuous on an
open set of parameters. -/
theorem continuousOn_ricciTensor_curveVelocity {γ : ℝ → M} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s) (hs : IsOpen s) :
    ContinuousOn (fun t ↦ cov.ricciTensor (γ t) (TauCeti.Manifold.curveVelocity I γ t)
      (TauCeti.Manifold.curveVelocity I γ t)) s := by
  exact (cov.continuousOn_ricciTensor_curveVelocityWithin hγ hs.uniqueMDiffOn).congr fun t ht ↦ by
    simp only [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht)]

end Smooth

section Prod

open TauCeti.Manifold

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Contract the curvature of any `C¹` connection on a product manifold in the standard
orthonormal bases of the factors. Ricci is an ordinary trace, so no metric on the product,
metric compatibility, or torsion assumption is needed. -/
theorem ricciTensor_eq_sum_factor_basis
    (covProd : CovariantDerivative (I.prod J) (E × F) (TangentSpace (I.prod J) : M × N → Type _))
    [ContMDiffCovariantDerivative covProd 1] (p : M × N)
    (u v : TangentSpace (I.prod J) p) :
    covProd.ricciTensor p u v =
      (∑ i, inner ℝ (stdOrthonormalBasis ℝ (TangentSpace I p.1) i)
        (tangentSpaceProdEquiv p
          (covProd.curvatureTensor p
            ((tangentSpaceProdEquiv p).symm (stdOrthonormalBasis ℝ (TangentSpace I p.1) i, 0))
            u v)).1) +
      ∑ j, inner ℝ (stdOrthonormalBasis ℝ (TangentSpace J p.2) j)
        (tangentSpaceProdEquiv p
          (covProd.curvatureTensor p
            ((tangentSpaceProdEquiv p).symm (0, stdOrthonormalBasis ℝ (TangentSpace J p.2) j))
            u v)).2 := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I p.1)
  set c := stdOrthonormalBasis ℝ (TangentSpace J p.2)
  rw [ricciTensor_eq_sum _ p
    ((b.toBasis.prod c.toBasis).map (tangentSpaceProdEquiv p).symm.toLinearEquiv),
    Fintype.sum_sum_type]
  simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Module.Basis.map_repr,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.symm_symm,
    Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis]

end Prod

end CovariantDerivative

namespace Bundle.ContMDiffRiemannianMetric

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- The Ricci tensor of a smooth Riemannian metric is that of its Levi-Civita connection. -/
def ricciTensor (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  (CovariantDerivative.leviCivitaConnection I M).ricciTensor x

/-- The Ricci tensor of `g` is that of its Levi-Civita connection with `g` installed on the
tangent fibres. -/
theorem ricciTensor_def (x : M) :
    g.ricciTensor x =
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x :=
  (rfl)

variable {g} in
/-- A metric of constant curvature `k` has Ricci tensor `(dim - 1) k` times its inner product. -/
theorem IsConstantCurvatureTensor.ricciTensor_eq_smul_inner {k : ℝ}
    (hk : g.IsConstantCurvatureTensor k) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x =
      (((Module.finrank ℝ E : ℝ) - 1) * k) • innerₗ (TangentSpace I x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [CovariantDerivative.ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub
    (CovariantDerivative.leviCivitaConnection I M) x k (hk.curvatureTensor_eq g k x),
    TauCeti.finrank_tangentSpace]

/-- The Ricci tensor of a smooth metric as a smooth bilinear section. -/
def ricciBilinearSection :
    TauCeti.Manifold.BilinearSection I E (TangentSpace I : M → Type _) ℝ ∞ := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine ⟨fun x ↦ (g.ricciTensor x).toContinuousBilinearMap, ?_⟩
  simpa only [ricciTensor_def] using
    (CovariantDerivative.leviCivitaConnection I M).contMDiff_ricciTensor

/-- Evaluating the smooth Ricci section gives the Ricci tensor on the fibre. -/
@[simp]
theorem ricciBilinearSection_apply (x : M) (u v : TangentSpace I x) :
    g.ricciBilinearSection x u v = g.ricciTensor x u v :=
  (rfl)

/-- The smooth Ricci section is symmetric. -/
theorem ricciBilinearSection_comm (x : M) (u v : TangentSpace I x) :
    g.ricciBilinearSection x u v = g.ricciBilinearSection x v u := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simp only [ricciBilinearSection_apply, ricciTensor_def]
  exact IsMetricCompatible.ricciTensor_comm (cov := CovariantDerivative.leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I)
    (torsion_leviCivitaConnection_eq_zero I) x u v

/-- With the metric installed on the tangent fibres, its Ricci tensor is computed using the
canonical Levi-Civita connection. -/
theorem ricciTensor_eq_ricciTensor_leviCivitaConnection
    [inst : RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (hg : RiemannianBundle.g = g.toRiemannianMetric) (x : M) :
    g.ricciTensor x = (CovariantDerivative.leviCivitaConnection I M).ricciTensor x := by
  obtain ⟨_⟩ := inst
  subst hg
  rfl

end Bundle.ContMDiffRiemannianMetric

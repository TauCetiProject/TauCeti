/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.SecondDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Reaction
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.RicciFlow.ConnectionVariation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.RicciVariation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# The Ricci tensor evolution equation

For metric velocity `-2 Ric + a g` with spatially constant `a`, metric and connection variation
and contracted Bianchi give the fixed-input Ricci equation. The parallel term `a g` leaves
the Ricci velocity unchanged, and `a = 0` gives unforced Ricci flow. The heat term is the
negative of the positive rough Laplacian. The reaction is twice the curvature–Ricci
contraction minus twice the square of Ricci.

## References

* P. Topping, *Lectures on the Ricci Flow*, CUP (2006), Proposition 2.5.4.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public noncomputable section

open Bundle FiberBundle CovariantDerivative
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {t : ℝ}
  [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞] in
/-- The spatial derivative of the actual Ricci-flow connection velocity is the
corresponding combination of native second Ricci derivatives. -/
private theorem inner_hom_deriv_difference_of_ricciFlow
    [CovariantDerivative.ContMDiffCovariantDerivative (cov t) ∞]
    (a₀ : ℝ)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * (cov t).ricciTensor y u v + a₀ * g (t, y) u v) t)
    (x : M) (a u v w : TangentSpace I x) :
    let H := (cov t).secondCovariantDerivativeRicciTensor x
    let C := fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t
    inner ℝ ((cov t).hom ((cov t).hom (cov t)) C x a u v) w =
      -H a v u w - H a u v w + H a w v u := by
  let B := fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap
  let C := fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)) :=
    (cov t).contMDiff_ricciTensor
  have hC := g.contMDiff_deriv_difference_of_isLeviCivitaConnection
    (c := id) (t := t) mdifferentiableAt_id hcov
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner hcov.self_of_nhds hg
  have hpair (y : M) (a b c : TangentSpace I y) :
      inner ℝ (C y a b) c = -(cov t).bilinear B y b a c -
        (cov t).bilinear B y a b c + (cov t).bilinear B y c a b := by
    rw [← hg]
    rw [g.apply_deriv_difference_eq_neg_derivRicciTensor_sub_add_of_ricciFlow_add_metric
      a₀ hcov hflow]
    simp only [B, bilinear_ricciTensor_apply]
    rw [hLC.isMetricCompatible.derivRicciTensor_comm hLC.torsion y b a]
  have hh := hLC.isMetricCompatible.inner_hom_hom_eq_neg_secondCovariantDerivative_bilinear_sub_add
    hB hC hpair x a u v w
  simp only [B, ← secondCovariantDerivativeRicciTensor_def] at hh
  rw [hLC.isMetricCompatible.secondCovariantDerivativeRicciTensor_tensor_slots_comm
    hLC.torsion x a w u v] at hh
  exact hh

/-- The actual metric-lowered curvature tensor under Ricci flow has the six second Ricci
derivatives of the connection-variation formula and the correction from the moving metric.
The four tangent inputs are fixed in time. -/
theorem hasDerivAt_metric_apply_curvatureTensor_of_ricciFlow
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) (u v w z : TangentSpace I x) :
    HasDerivAt (fun s ↦ g (s, x) ((cov s).curvatureTensor x u v w) z)
      (-2 * (cov t).ricciTensor x ((cov t).curvatureTensor x u v w) z -
        (cov t).secondCovariantDerivativeRicciTensor x u v w z -
        (cov t).secondCovariantDerivativeRicciTensor x u w v z +
        (cov t).secondCovariantDerivativeRicciTensor x u z v w +
        (cov t).secondCovariantDerivativeRicciTensor x v u w z +
        (cov t).secondCovariantDerivativeRicciTensor x v w u z -
        (cov t).secondCovariantDerivativeRicciTensor x v z u w) t := by
  let B := fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap
  let C := fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t
  have hf := g.hasDerivAt_add_zero_mul_metric_of_ricciFlow hflow
  have hDu := g.inner_hom_deriv_difference_of_ricciFlow 0 hcov hg hf x u w v z
  have hDv := g.inner_hom_deriv_difference_of_ricciFlow 0 hcov hg hf x v w u z
  have hBR (a b : TangentSpace I x) : B x a b = (cov t).ricciTensor x a b :=
    LinearMap.toContinuousBilinearMap_apply _ a b
  have hR := g.hasDerivAt_curvatureTensor_of_isLeviCivitaConnection
    (c := id) (t := t) contMDiffAt_id hcov x u v w
  have hG : HasDerivAt (fun s ↦ g (s, x)) ((-2 : ℝ) • B x) t := by
    apply hasDerivAt_clm_apply₂.mpr
    intro a b
    refine (hflow x a b).congr_deriv ?_
    -- Scalar evaluation agrees for the model and the tangent-space operator norms.
    change -2 * (cov t).ricciTensor x a b = -2 * B x a b
    exact congrArg (fun q : ℝ ↦ -2 * q) (hBR a b).symm
  let G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ g (s, x)
  let X : ℝ → E := fun s ↦ (cov s).curvatureTensor x u v w
  let dX : E := (cov t).hom ((cov t).hom (cov t)) C x u w v -
    (cov t).hom ((cov t).hom (cov t)) C x v w u
  have hX : HasDerivAt X dX t := hR
  let R : E →L[ℝ] E →L[ℝ] ℝ := B x
  let dG : E →L[ℝ] E →L[ℝ] ℝ := (-2 : ℝ) • R
  have hG' : HasDerivAt G dG t := hG
  have hdG (a b : E) : dG a b = -2 * R a b := by
    simp only [dG, smul_apply, smul_eq_mul]
  let zE : E := z
  have hd := (hG'.clm_apply hX).clm_apply (hasDerivAt_const t zE)
  refine hd.congr_deriv ?_
  -- Normalize the fixed-space bilinear product before comparing the metric at `t`
  -- with the Riemannian fibre metric; their norm instances do not coincide syntactically.
  simp only [add_apply, map_zero, add_zero]
  rw [hdG]
  have hRX : R (X t) zE = (cov t).ricciTensor x (X t) z := hBR (X t) z
  rw [hRX]
  have hmetric : G t dX zE = @inner ℝ (TangentSpace I x) _ dX z := hg x dX z
  rw [hmetric]
  dsimp only [X, dX]
  rw [inner_sub_left]
  linarith only [hDu, hDv]

/-- Substituting the Ricci-flow connection velocity into Palatini gives the rough
second derivative of Ricci and the two contractions of the derivative commutator. -/
private theorem hasDerivAt_ricciTensor_of_ricciFlow_sum_secondDerivative
    (a : ℝ)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * (cov t).ricciTensor y u v + a * g (t, y) u v) t)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    let H := (cov t).secondCovariantDerivativeRicciTensor x
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v)
      ((∑ i, H (b i) (b i) u v) +
        2 * (∑ i, ∑ j, (cov t).ricciTensor x (b i) (b j) *
          inner ℝ ((cov t).curvatureTensor x u (b i) (b j)) v) -
        2 * ∑ i, (cov t).ricciTensor x u (b i) * (cov t).ricciTensor x (b i) v) t := by
  let H := (cov t).secondCovariantDerivativeRicciTensor x
  let C := fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner hcov.self_of_nhds hg
  -- Insert the spatial derivative of the actual connection velocity in Palatini.
  have hvel (i : ι) :
      inner ℝ (b i) ((cov t).hom ((cov t).hom (cov t)) C x (b i) v u -
        (cov t).hom ((cov t).hom (cov t)) C x u v (b i)) =
      H (b i) (b i) u v - H (b i) u v (b i) - H (b i) v u (b i) +
        H u v (b i) (b i) := by
    rw [← real_inner_comm (b i), inner_sub_left,
      g.inner_hom_deriv_difference_of_ricciFlow a hcov hg hflow,
      g.inner_hom_deriv_difference_of_ricciFlow a hcov hg hflow]
    rw [hLC.isMetricCompatible.secondCovariantDerivativeRicciTensor_tensor_slots_comm
      hLC.torsion x u (b i) v (b i)]
    dsimp only [H]
    ring
  have hd := g.hasDerivAt_ricciTensor_sum_of_isLeviCivitaConnection
    (c := id) contMDiffAt_id hcov x b.toBasis u v
  refine hd.congr_deriv ?_
  simp only [b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hvel i)
  dsimp only [C, H] at hsum
  rw [hsum]
  exact hLC.sum_palatini_secondCovariantDerivativeRicciTensor_eq_sum_add_sub x b u v

/-- A spatially constant metric forcing preserves the Ricci tensor evolution. Its derivative
is the negative of the positive rough Laplacian, twice the trace
pairing of raised Ricci with the raised curvature slice, and minus twice the lowered square
of the Ricci endomorphism. -/
theorem hasDerivAt_ricciTensor_of_ricciFlow_add_metric (a : ℝ)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * (cov t).ricciTensor y u v + a * g (t, y) u v) t)
    (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v)
      (-((cov t).bilinear.roughLaplacian (cov t)
          (fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap) x) u v +
        2 * LinearMap.trace ℝ (TangentSpace I x)
          (((cov t).ricciEndomorphism (g.metric t) x).toLinearMap ∘ₗ
            TauCeti.bilinFormToEnd ((cov t).riemannCurvatureTensorMiddleSlice x u v)) -
        2 * ⟪(((cov t).ricciEndomorphism (g.metric t) x).toLinearMap ^ 2) u, v⟫) t := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner hcov.self_of_nhds hg
  have hmetric := g.metric_apply_eq_inner_of_apply_eq_inner hg x
  have hRicci := IsMetricCompatible.ricciTensor_comm (cov := cov t)
    hLC.isMetricCompatible hLC.torsion x
  -- The family instance required by roughLaplacian_eq_sum times out in typeclass search.
  -- For each fixed tangent fibre, the dual already has continuous addition.
  let : ∀ y : M, ContinuousAdd (TangentSpace I y →L[ℝ] ℝ) := fun _ ↦ inferInstance
  refine (g.hasDerivAt_ricciTensor_of_ricciFlow_sum_secondDerivative
    a hcov hg hflow x b u v).congr_deriv ?_
  rw [(cov t).bilinear.roughLaplacian_eq_sum (cov t)
      (fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap) x b,
    (cov t).trace_ricciEndomorphism_comp_riemannCurvatureTensorMiddleSlice_eq_sum
      (g.metric t) x hmetric b u v,
    (cov t).inner_ricciEndomorphism_sq_eq_sum (g.metric t) x hmetric b u v]
  simp only [neg_apply, sum_apply, neg_neg, secondCovariantDerivativeRicciTensor_def, hRicci]

/-- The Ricci tensor evolves by the negative of the positive rough Laplacian, twice the trace
pairing of raised Ricci with the raised curvature slice, and minus twice the lowered square
of the Ricci endomorphism. -/
theorem hasDerivAt_ricciTensor_of_ricciFlow
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v)
      (-((cov t).bilinear.roughLaplacian (cov t)
          (fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap) x) u v +
        2 * LinearMap.trace ℝ (TangentSpace I x)
          (((cov t).ricciEndomorphism (g.metric t) x).toLinearMap ∘ₗ
            TauCeti.bilinFormToEnd ((cov t).riemannCurvatureTensorMiddleSlice x u v)) -
        2 * ⟪(((cov t).ricciEndomorphism (g.metric t) x).toLinearMap ^ 2) u, v⟫) t :=
  g.hasDerivAt_ricciTensor_of_ricciFlow_add_metric 0 hcov hg
    (g.hasDerivAt_add_zero_mul_metric_of_ricciFlow hflow) x u v

/-- The Ricci tensor evolution equation with the reaction terms expanded in an orthonormal
basis. -/
theorem hasDerivAt_ricciTensor_sum_of_ricciFlow
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v)
      (-((cov t).bilinear.roughLaplacian (cov t)
          (fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap) x) u v +
        2 * (∑ i, ∑ j, (cov t).ricciTensor x (b i) (b j) *
          inner ℝ ((cov t).curvatureTensor x u (b i) (b j)) v) -
        2 * ∑ i, (cov t).ricciTensor x u (b i) * (cov t).ricciTensor x (b i) v) t := by
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner hcov.self_of_nhds hg
  have hmetric := g.metric_apply_eq_inner_of_apply_eq_inner hg x
  have hRicci := IsMetricCompatible.ricciTensor_comm (cov := cov t)
    hLC.isMetricCompatible hLC.torsion x
  refine (g.hasDerivAt_ricciTensor_of_ricciFlow hcov hg hflow x u v).congr_deriv ?_
  rw [(cov t).trace_ricciEndomorphism_comp_riemannCurvatureTensorMiddleSlice_eq_sum
      (g.metric t) x hmetric b u v,
    (cov t).inner_ricciEndomorphism_sq_eq_sum (g.metric t) x hmetric b u v]
  simp only [hRicci]

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

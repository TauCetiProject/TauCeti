/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Acoustical
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.TimeSpace
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Acoustical metrics of sound-cone fields on Euclidean space

Let `E` be a finite-dimensional real inner product space. A *sound-cone field* on an open subset `U`
of the Galilean spacetime `ℝ × E` is a map `F = (c, v)` to `ℝ × E`, a sound speed and a velocity at
each point. If `F` is of class `C^k` and `c ≠ 0` on `U`, its acoustical metric

`-c² dt² + |dx - v dt|²`

is a Lorentzian metric of class `C^k` on `U`, time oriented by the material field `∂_t + v`. It is
the acoustical metric `Bundle.ContMDiffRiemannianMetric.acousticalMetric` over the Euclidean metric
of `E`. This file states its values and its future-directed vectors in terms of components in
`ℝ × E`, where they are given by the algebraic form `LinearMap.BilinForm.acousticalForm`. The field
of a fluid flow is `TauCeti.CompressibleEuler.EquationOfState.acousticalCone`; the metric of a
constant field is `TauCeti.Manifold.uniformAcousticalMetric`, which is flat.

## Main definitions

* `TauCeti.Manifold.euclideanAcousticalMetric` and
  `TauCeti.Manifold.euclideanAcousticalTimeOrientation`: the acoustical metric of a sound-cone field
  and its time orientation.

## Main results

* `TauCeti.Manifold.euclideanAcousticalMetric_def` and
  `TauCeti.Manifold.euclideanAcousticalTimeOrientation_def`: they are the acoustical metric over the
  Euclidean metric and its time orientation.
* `TauCeti.Manifold.euclideanAcousticalMetric_apply`: the values of the metric.
* `TauCeti.Manifold.isFutureCausal_euclideanAcousticalTimeOrientation_iff` and
  `TauCeti.Manifold.isFutureTimelike_euclideanAcousticalTimeOrientation_iff`: the future sound cone.

## References

* D. Christodoulou, *The Formation of Shocks in 3-Dimensional Fluids*, EMS, 2007.
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ∞ω}
  {F : ℝ × E → ℝ × E} {U : Opens (ℝ × E)}

/-- The sound speed of a `C^k` sound-cone field is `C^k`. -/
theorem contMDiffOn_fst_soundConeField (hF : ContDiffOn ℝ k F U) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) k (fun p ↦ (F p).1) U :=
  contMDiffOn_prod_modelWithCornersSelf_iff.mpr hF.fst.contMDiffOn

/-- The velocity of a `C^k` sound-cone field is a `C^k` time-dependent vector field. -/
theorem contMDiffOn_snd_soundConeField (hF : ContDiffOn ℝ k F U) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent k
      (fun p : ℝ × E ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) p.2
        ((NormedSpace.fromTangentSpace p.2).symm (F (p.1, p.2)).2)) U := fun _ hp ↦
  (contMDiffAt_tangentBundle_mk_modelSpace contMDiffAt_snd <|
    (contMDiffOn_prod_modelWithCornersSelf_iff.mpr hF.snd.contMDiffOn).contMDiffAt
      (U.isOpen.mem_nhds hp)).contMDiffWithinAt

variable [FiniteDimensional ℝ E] (hF : ContDiffOn ℝ k F U) (hF₀ : ∀ p ∈ U, (F p).1 ≠ 0)

/-- The **acoustical metric of a sound-cone field** `F = (c, v)` on an open subset `U` of `ℝ × E`,
for a Euclidean space `E`: the metric `-c² dt² + |dx - v dt|²`, of the class of `F`. -/
def euclideanAcousticalMetric : LorentzianMetric (𝓘(ℝ).prod 𝓘(ℝ, E)) U k :=
  ((riemannianMetricVectorSpace E).ofLE le_top).acousticalMetric (c := fun p ↦ (F p).1)
    (v := fun t x ↦ (NormedSpace.fromTangentSpace x).symm (F (t, x)).2)
    (contMDiffOn_fst_soundConeField hF) (contMDiffOn_snd_soundConeField hF) hF₀

/-- The time orientation `[∂_t + v]` of the acoustical metric of a sound-cone field. -/
def euclideanAcousticalTimeOrientation : (euclideanAcousticalMetric hF hF₀).TimeOrientation :=
  ((riemannianMetricVectorSpace E).ofLE le_top).acousticalTimeOrientation (c := fun p ↦ (F p).1)
    (v := fun t x ↦ (NormedSpace.fromTangentSpace x).symm (F (t, x)).2)
    (contMDiffOn_fst_soundConeField hF) (contMDiffOn_snd_soundConeField hF) hF₀

/-- The acoustical metric of a sound-cone field `F = (c, v)` is the acoustical metric over the
Euclidean metric of `E`, for the sound speed `c` and the velocity `v`. -/
theorem euclideanAcousticalMetric_def :
    euclideanAcousticalMetric hF hF₀ =
      ((riemannianMetricVectorSpace E).ofLE le_top).acousticalMetric (c := fun p ↦ (F p).1)
        (v := fun t x ↦ (NormedSpace.fromTangentSpace x).symm (F (t, x)).2)
        (contMDiffOn_fst_soundConeField hF) (contMDiffOn_snd_soundConeField hF) hF₀ :=
  (rfl)

/-- The time orientation of the acoustical metric of a sound-cone field is that of the acoustical
metric over the Euclidean metric of `E`, transported along `euclideanAcousticalMetric_def`. -/
theorem euclideanAcousticalTimeOrientation_def :
    euclideanAcousticalTimeOrientation hF hF₀ =
      (euclideanAcousticalMetric_def hF hF₀).symm ▸
        ((riemannianMetricVectorSpace E).ofLE le_top).acousticalTimeOrientation
          (c := fun p ↦ (F p).1)
          (v := fun t x ↦ (NormedSpace.fromTangentSpace x).symm (F (t, x)).2)
          (contMDiffOn_fst_soundConeField hF) (contMDiffOn_snd_soundConeField hF) hF₀ :=
  (rfl)

/-- The acoustical metric of `F = (c, v)` pairs `(a, X)` and `(b, Y)` to
`-c² a b + ⟪X - a v, Y - b v⟫`. -/
theorem euclideanAcousticalMetric_apply (p : U) (u w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    euclideanAcousticalMetric hF hF₀ p u w =
      LinearMap.BilinForm.acousticalForm (innerₗ E) (F p).1 (F p).2
        (openTangentSpaceModelSpaceEquiv p u) (openTangentSpaceModelSpaceEquiv p w) := by
  rw [euclideanAcousticalMetric, ContMDiffRiemannianMetric.acousticalMetric_apply,
    ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner,
    LinearMap.BilinForm.acousticalForm_apply, openTangentSpaceModelSpaceEquiv_apply,
    openTangentSpaceModelSpaceEquiv_apply, innerₗ_apply_apply]
  simp only [map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply]

/-- The acoustical metric of a sound-cone field, evaluated on vectors given by their components in
`ℝ × E`, is the acoustical form. -/
@[simp]
theorem euclideanAcousticalMetric_apply_symm (p : U) (u w : ℝ × E) :
    euclideanAcousticalMetric hF hF₀ p ((openTangentSpaceModelSpaceEquiv p).symm u)
        ((openTangentSpaceModelSpaceEquiv p).symm w) =
      LinearMap.BilinForm.acousticalForm (innerₗ E) (F p).1 (F p).2 u w := by
  rw [euclideanAcousticalMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
/-- The square of `X - a v` for the Euclidean metric is `‖X - a v‖²`. -/
private theorem riemannianMetricVectorSpace_inner_sub_smul_symm_self (x v : E) (a : ℝ)
    (X : TangentSpace 𝓘(ℝ, E) x) :
    (riemannianMetricVectorSpace E).inner x
        (X - a • (NormedSpace.fromTangentSpace x).symm v)
        (X - a • (NormedSpace.fromTangentSpace x).symm v) =
      ‖NormedSpace.fromTangentSpace x X - a • v‖ ^ 2 := by
  rw [riemannianMetricVectorSpace_inner, real_inner_self_eq_norm_sq, map_sub, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]

variable {p : U} {w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p}

/-- **The future sound cone.** A vector `(a, X)` is future-directed causal for the acoustical metric
of `F = (c, v)` exactly when `0 < a` and `‖X - a v‖ ≤ |c| a`. -/
theorem isFutureCausal_euclideanAcousticalTimeOrientation_iff :
    (euclideanAcousticalTimeOrientation hF hF₀).IsFutureCausal w ↔
      0 < (openTangentSpaceModelSpaceEquiv p w).1 ∧
        ‖(openTangentSpaceModelSpaceEquiv p w).2 -
            (openTangentSpaceModelSpaceEquiv p w).1 • (F p).2‖ ^ 2 ≤
          ((F p).1 * (openTangentSpaceModelSpaceEquiv p w).1) ^ 2 := by
  rw [openTangentSpaceModelSpaceEquiv_apply]
  refine (ContMDiffRiemannianMetric.isFutureCausal_acousticalTimeOrientation_iff ..).trans ?_
  rw [ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner_sub_smul_symm_self]

/-- A vector `(a, X)` is future-directed timelike for the acoustical metric of `F = (c, v)` exactly
when `0 < a` and `‖X - a v‖ < |c| a`. -/
theorem isFutureTimelike_euclideanAcousticalTimeOrientation_iff :
    (euclideanAcousticalTimeOrientation hF hF₀).IsFutureTimelike w ↔
      0 < (openTangentSpaceModelSpaceEquiv p w).1 ∧
        ‖(openTangentSpaceModelSpaceEquiv p w).2 -
            (openTangentSpaceModelSpaceEquiv p w).1 • (F p).2‖ ^ 2 <
          ((F p).1 * (openTangentSpaceModelSpaceEquiv p w).1) ^ 2 := by
  rw [openTangentSpaceModelSpaceEquiv_apply]
  refine (ContMDiffRiemannianMetric.isFutureTimelike_acousticalTimeOrientation_iff ..).trans ?_
  rw [ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner_sub_smul_symm_self]

end TauCeti.Manifold

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.HolomorphicTangentBundle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Congr
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Connection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Connections on the holomorphic tangent bundle

Let `M` be a complex manifold with almost complex structure `J`. The connections on its holomorphic
tangent bundle, as a real vector bundle, are the connections on the tangent bundle of the underlying
real manifold (`CovariantDerivative.holomorphicTangentEquiv`). Under this identification

* a connection on the holomorphic tangent bundle is complex linear at a point exactly when `J` is
  parallel there for the connection on the real tangent bundle
  (`CovariantDerivative.hom_ofComplexManifold_eq_zero_iff`);
* if a torsion-free connection on the real tangent bundle has `∇J = 0` at a point, then the
  `(0,1)`-part of the connection on the holomorphic tangent bundle is there the Cauchy–Riemann
  operator `∂bar` (`CovariantDerivative.IsTorsionFree.zeroOnePart_holomorphicTangentEquiv_symm`).

For the second statement, both sides are real Cauchy–Riemann operators, so they only need to be
compared on vector fields `W` with constant coordinates in a holomorphic chart, where `∂bar W = 0`.
For two such fields `V` and `W` torsion-freeness gives `∇_V W = ∇_W V`, so
`∇_V W + J ∇_{J V} W = ∇_W V + J ∇_W (J V) = ∇_W V + J J ∇_W V = 0`.

For the Levi-Civita connection of a Kähler metric this identifies it with the Chern connection of
the holomorphic tangent bundle, in `TauCeti.Geometry.Manifold.Complex.KahlerMetric.ChernConnection`.

## References

* W. Ballmann, *Lectures on Kähler Manifolds*, Theorem 4.17, pp. 47–48,
  <https://people.maths.ox.ac.uk/joyce/Nairobi2019/BallmannKahlerManifolds.pdf>.
-/

public section

noncomputable section

open Bundle FiberBundle Filter TangentSpace TauCeti
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

section Equiv

variable [IsManifold 𝓘(ℂ, E) 1 M] [VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _)]

variable (E M) in
/-- **Connections on the holomorphic tangent bundle** of a complex manifold, as a real vector
bundle, are connections on the tangent bundle of the underlying real manifold. The bijection is the
transport (`CovariantDerivative.congr`) along `TangentSpace.complexToRealEquiv`. -/
def holomorphicTangentEquiv :
    _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℂ, E) : M → Type _) ≃
      _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
  congr (fun x ↦ complexToRealEquiv x)
    ((contMDiff_complexToRealEquiv (n := 1)).mdifferentiable one_ne_zero)
    ((contMDiff_complexToRealEquiv_symm (n := 1)).mdifferentiable one_ne_zero)

variable (E M) in
/-- The bijection between the connections on the holomorphic and on the real tangent bundle is the
transport along `TangentSpace.complexToRealEquiv`. -/
theorem holomorphicTangentEquiv_def :
    holomorphicTangentEquiv E M = congr (fun x ↦ complexToRealEquiv x)
      ((contMDiff_complexToRealEquiv (n := 1)).mdifferentiable one_ne_zero)
      ((contMDiff_complexToRealEquiv_symm (n := 1)).mdifferentiable one_ne_zero) :=
  (rfl)

@[simp]
theorem holomorphicTangentEquiv_apply
    (cov : _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℂ, E) : M → Type _))
    (σ : Π x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    holomorphicTangentEquiv E M cov σ x v =
      complexToRealEquiv x (cov (fun y ↦ (complexToRealEquiv y).symm (σ y)) x v) :=
  congr_apply _ _ cov σ x v

@[simp]
theorem holomorphicTangentEquiv_symm_apply
    (cov : _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (σ : Π x : M, TangentSpace 𝓘(ℂ, E) x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (holomorphicTangentEquiv E M).symm cov σ x v =
      (complexToRealEquiv x).symm (cov (fun y ↦ complexToRealEquiv y (σ y)) x v) :=
  congr_symm_apply _ _ cov σ x v

end Equiv

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _)]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)} {x : M}

/-- **Complex linear connections are those for which `J` is parallel.** The covariant derivative of
the almost complex structure of a complex manifold vanishes at a point exactly when the
corresponding connection on the holomorphic tangent bundle commutes there with multiplication by
`i`. -/
theorem hom_ofComplexManifold_eq_zero_iff :
    cov.hom cov (ofComplexManifold E M).toEndomorphism x = 0 ↔
      ∀ ⦃σ : Π y : M, TangentSpace 𝓘(ℂ, E) y⦄,
        MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% σ) x →
        (holomorphicTangentEquiv E M).symm cov (Complex.I • σ) x =
          Complex.I • (holomorphicTangentEquiv E M).symm cov σ x := by
  have hJ := (ofComplexManifold E M).mdifferentiableAt_toEndomorphism x
  refine ⟨fun h σ hσ ↦ ?_, fun h ↦ ?_⟩
  · ext v
    have hv := hom_apply cov cov hJ (mdifferentiableAt_complexToRealEquiv_apply hσ) v
    rw [h, zero_apply, zero_apply, eq_comm, sub_eq_zero] at hv
    simp only [holomorphicTangentEquiv_symm_apply, Pi.smul_apply, complexToRealEquiv_I_smul,
      smul_apply]
    exact (congrArg _ hv).trans (complexToRealEquiv_symm_ofComplexManifold x _)
  · ext v w
    have hw : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% (extend E w)) x :=
      mdifferentiableAt_extend 𝓘(ℝ, E) E w
    have hv := congrArg (fun L ↦ complexToRealEquiv x (L v))
      (h (mdifferentiableAt_complexToRealEquiv_symm_apply hw))
    simp only [holomorphicTangentEquiv_symm_apply, Pi.smul_apply, complexToRealEquiv_I_smul,
      smul_apply, ContinuousLinearEquiv.apply_symm_apply] at hv
    rw [hom_apply_eq_extend cov cov hJ, zero_apply, zero_apply, sub_eq_zero]
    exact hv

omit [VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _)] in
/-- Let `∇J = 0` at `x`, and let `V` be the vector field with value `v` at `x` and constant
coordinates in the holomorphic chart there. The field with value `J v` and constant coordinates is
`J V` near `x`, so its covariant derivative at `x` is `J ∇V`. -/
theorem apply_extend_ofComplexManifold
    (hJ : cov.hom cov (ofComplexManifold E M).toEndomorphism x = 0)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    cov (extend E (ofComplexManifold E M x v)) x w =
      ofComplexManifold E M x (cov (extend E v) x w) := by
  have hd (u : TangentSpace 𝓘(ℝ, E) x) :
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% (extend E u)) x :=
    mdifferentiableAt_extend 𝓘(ℝ, E) E u
  have h := hom_apply cov cov ((ofComplexManifold E M).mdifferentiableAt_toEndomorphism x) (hd v) w
  rw [hJ, zero_apply, zero_apply, eq_comm, sub_eq_zero] at h
  rw [← cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((ofComplexManifold E M).mdifferentiableAt_apply (hd v)) (hd (ofComplexManifold E M x v))
    univ_mem (SmoothAlmostComplexStructure.extend_I_smul_eventuallyEq x v)]
  exact h

omit [VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _)] in
/-- Let `cov` be torsion-free with `∇J = 0` at `x`, and let `W` be the vector field with value `w`
at `x` and constant coordinates in the holomorphic chart there. Then `∇_v W + J ∇_{J v} W = 0`. -/
private theorem apply_extend_add_eq_zero (ht : cov.IsTorsionFree)
    (hJ : cov.hom cov (ofComplexManifold E M).toEndomorphism x = 0)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    cov (extend E w) x v +
      ofComplexManifold E M x (cov (extend E w) x (ofComplexManifold E M x v)) = 0 := by
  have hd (u : TangentSpace 𝓘(ℝ, E) x) :
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% (extend E u)) x :=
    mdifferentiableAt_extend 𝓘(ℝ, E) E u
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  -- Vector fields with constant coordinates commute, so `∇_u W = ∇_w U`.
  have hsymm (u : TangentSpace 𝓘(ℝ, E) x) :
      cov (extend E w) x u = cov (extend E u) x w := by
    have h := (isTorsionFree_iff cov).1 ht (hd u) (hd w)
    rwa [TauCeti.Manifold.mlieBracket_extend_extend_self, extend_apply_self, extend_apply_self,
      sub_eq_zero] at h
  rw [hsymm, hsymm, apply_extend_ofComplexManifold hJ, SmoothAlmostComplexStructure.apply_apply,
    add_neg_cancel]

/-- **The `(0,1)`-part of a torsion-free connection with `∇J = 0` is `∂bar`.** Let `cov` be a
torsion-free connection on the real tangent bundle of a complex manifold whose covariant derivative
of the almost complex structure vanishes at `x`. Then the `(0,1)`-part at `x` of the corresponding
connection on the holomorphic tangent bundle is the Cauchy–Riemann operator `∂bar` of that
holomorphic bundle. No metric is involved. -/
theorem IsTorsionFree.zeroOnePart_holomorphicTangentEquiv_symm (ht : cov.IsTorsionFree)
    (hJ : cov.hom cov (ofComplexManifold E M).toEndomorphism x = 0)
    {σ : Π y : M, TangentSpace 𝓘(ℂ, E) y}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% σ) x) :
    (ofComplexManifold E M).zeroOnePart ((holomorphicTangentEquiv E M).symm cov σ x) =
      dbarSection E E σ x := by
  set cov' := (holomorphicTangentEquiv E M).symm cov with hcov'
  have hD := cov'.isCovariantDerivativeOnUniv.isRealCauchyRiemannOperator_zeroOnePart
    (ofComplexManifold E M)
  have hD' := isRealCauchyRiemannOperator_dbarSection (E := E) (M := M) (F := E)
    (V := (TangentSpace 𝓘(ℂ, E) : M → Type _))
  -- Both sides are real Cauchy–Riemann operators, so it is enough to compare them on the vector
  -- field `W` with constant coordinates and the value `σ x`.
  have hW : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, E)) (T% (extend E (σ x))) x :=
    mdifferentiableAt_extend 𝓘(ℂ, E) E (σ x)
  have hWℝ := hW.restrictScalars_section_modelWithCornersSelf ℝ
  suffices h : (ofComplexManifold E M).zeroOnePart (cov' (extend E (σ x)) x) = 0 by
    have h₁ := hD.difference_apply hD' hσ
    have h₂ := hD.difference_apply hD' hWℝ
    rw [extend_apply_self, h₁, h, hW.dbarSection_eq_zero, sub_zero] at h₂
    exact sub_eq_zero.1 h₂
  have hc : cov (fun y ↦ complexToRealEquiv y (extend E (σ x) y)) x =
      cov (extend E (complexToRealEquiv x (σ x))) x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (mdifferentiableAt_complexToRealEquiv_apply hWℝ)
      (mdifferentiableAt_extend 𝓘(ℝ, E) E _) univ_mem
      (eventually_of_mem (chart_source_mem_nhds E x) fun y hy ↦ complexToRealEquiv_extend hy _)
  ext v
  rw [SmoothAlmostComplexStructure.zeroOnePart_apply, hcov', holomorphicTangentEquiv_symm_apply,
    holomorphicTangentEquiv_symm_apply, hc, ← complexToRealEquiv_symm_ofComplexManifold,
    ← map_add, apply_extend_add_eq_zero ht hJ, map_zero, smul_zero, zero_apply]

end CovariantDerivative

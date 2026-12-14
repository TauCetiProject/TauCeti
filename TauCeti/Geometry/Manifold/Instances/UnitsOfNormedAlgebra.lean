/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Topology.Algebra.Module.Star
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-!
# The units of a normed algebra: derivative of the inclusion and smooth star

The inclusion of the units of a complete normed algebra has identity derivative in their native
open-submanifold charts, at every unit. Since that inclusion is the chart of the units at `1`,
composing an immersion into the units with it gives an immersion into the algebra.

For a complete normed star algebra over a field with trivial star, the star operation on the
group of units is smooth at every regularity order. This applies in particular to conjugate
transpose on invertible real or complex matrices, viewed as a real smooth map.

## Main results

* `Units.mvfderiv_val`: the vector-valued derivative of the units inclusion is the identity.
* `Units.hasMFDerivAt_val`: the units inclusion has the identity as derivative.
* `Units.isInvertible_mfderiv_val`: the derivative of the units inclusion is invertible.
* `Units.isLocalDiffeomorph_val`: the inclusion is a local diffeomorphism.
* `Units.isImmersion_val_comp`: an immersion into the units stays an immersion into the algebra.
* `Units.contMDiff_star`: star is smooth on the group of units.

## References

* `Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra`, for the open-submanifold charts.
* `Mathlib.Geometry.Manifold.MFDeriv.Atlas`, for `mfderiv_extChartAt_self`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Chapter 7 (Lie Groups), Basic Definitions, for smooth group operations.
-/

public section

open scoped ContDiff Manifold

namespace Units

section Deriv

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜]
  [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]

/-- The extended chart at any unit is the inclusion into the ambient algebra. -/
theorem coe_extChartAt (u : Rˣ) : (extChartAt 𝓘(𝕜, R) u : Rˣ → R) = val := by
  funext g
  simp only [extChartAt_coe, Function.comp_apply, Units.chartAt_apply, modelWithCornersSelf_coe,
    id_eq]

/-- The inclusion of the units into a complete normed algebra is a local diffeomorphism. -/
theorem isLocalDiffeomorph_val {n : ℕ∞ω} :
    IsLocalDiffeomorph 𝓘(𝕜, R) 𝓘(𝕜, R) n (val : Rˣ → R) := by
  intro u
  rw [← coe_extChartAt (𝕜 := 𝕜) u]
  exact TauCeti.isLocalDiffeomorphAt_extChartAt_self u

/-- The derivative of the units inclusion is the identity in the ambient algebra coordinates. -/
@[simp]
theorem mvfderiv_val (u : Rˣ) :
    mvfderiv 𝓘(𝕜, R) (val : Rˣ → R) u = ContinuousLinearMap.id 𝕜 R := by
  ext v
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, ← coe_extChartAt (𝕜 := 𝕜) u, mfderiv_extChartAt_self]
  exact ContinuousLinearMap.id_apply v

/-- The units inclusion has the identity as derivative at every unit. -/
theorem hasMFDerivAt_val (u : Rˣ) :
    HasMFDerivAt 𝓘(𝕜, R) 𝓘(𝕜, R) (val : Rˣ → R) u (ContinuousLinearMap.id 𝕜 R) := by
  refine ((contMDiff_val (n := 1)).mdifferentiableAt one_ne_zero (x := u)).hasMFDerivAt
    |>.congr_mfderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  -- The tangent space `TangentSpace 𝓘(𝕜, R) u` is `R`, so both sides are `v`.
  rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, mvfderiv_val]
  rfl

/-- The derivative of the units inclusion is invertible at every unit. -/
theorem isInvertible_mfderiv_val (u : Rˣ) :
    (mfderiv 𝓘(𝕜, R) 𝓘(𝕜, R) (val : Rˣ → R) u).IsInvertible := by
  rw [← coe_extChartAt (𝕜 := 𝕜) u]
  exact isInvertible_mfderiv_extChartAt (mem_extChartAt_source u)

end Deriv

section Immersion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

/-- Composing an immersion into the units of a complete normed algebra with the inclusion into the
algebra gives an immersion, since that inclusion is the chart of the units at `1`. -/
theorem isImmersion_val_comp {f : M → Rˣ} (hf : Manifold.IsImmersion I 𝓘(𝕜, R) n f) :
    Manifold.IsImmersion I 𝓘(𝕜, R) n (val ∘ f) :=
  -- `chartAt R (1 : Rˣ)` is defined to be `Units.val` on `Set.univ`.
  TauCeti.isImmersion_isLocalDiffeomorphAt_comp (k := chartAt R (1 : Rˣ))
    (fun _ ↦ (chartAt R (1 : Rˣ)).isLocalDiffeomorphAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (1 : Rˣ)) (by simp)) hf

end Immersion

section Star

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [StarRing 𝕜] [TrivialStar 𝕜]
  [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R] [StarRing R] [ContinuousStar R]
  [StarModule 𝕜 R] {k : ℕ∞ω}

/-- Star on the units of a complete normed star algebra is smooth over a field with trivial star. -/
theorem contMDiff_star : ContMDiff 𝓘(𝕜, R) 𝓘(𝕜, R) k (star : Rˣ → Rˣ) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  exact (starL' 𝕜 : R ≃L[𝕜] R).contDiff.contMDiff.comp contMDiff_val

end Star

end Units

section FiniteCoordinates

open scoped Matrix Matrix.Norms.Operator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} {ι : Type*} [Fintype ι]

/-- A `C^n` family of invertible endomorphisms of a finite coordinate space has `C^n` inverses.
The adjugate formula works over any nontrivially normed field. -/
theorem ContMDiff.units_inv_pi {u : M → ((ι → 𝕜) →L[𝕜] ι → 𝕜)ˣ}
    (hu : ContMDiff I 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun x ↦ (u x).val) :
    ContMDiff I 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun x ↦ (u x)⁻¹.val := by
  classical
  let T : ((ι → 𝕜) →L[𝕜] ι → 𝕜) →+* Matrix ι ι 𝕜 :=
    LinearMap.toMatrixAlgEquiv'.toRingHom.comp ContinuousLinearMap.toLinearMapRingHom
  let U (x : M) := Units.map T.toMonoidHom (u x)
  let A (x : M) := (U x).val
  let C := (Matrix.ofContinuousLinearEquiv 𝕜 : (ι → ι → 𝕜) ≃L[𝕜] Matrix ι ι 𝕜)
  have he (i j : ι) : ContMDiff I 𝓘(𝕜) n fun x ↦ A x i j := by
    have h := (ContinuousLinearMap.proj i : (ι → 𝕜) →L[𝕜] 𝕜).contMDiff.comp
      (hu.clm_apply (contMDiff_const (c := (Pi.single j 1 : ι → 𝕜))))
    refine h.congr fun x ↦ ?_
    exact LinearMap.toMatrixAlgEquiv'_apply (u x).val.toLinearMap i j
  have hA : ContMDiff I 𝓘(𝕜, ι → ι → 𝕜) n (fun x i j ↦ A x i j) :=
    contMDiff_pi_module_iff.2 fun i ↦ contMDiff_pi_module_iff.2 (he i)
  have hdet : ContMDiff 𝓘(𝕜, ι → ι → 𝕜) 𝓘(𝕜) n
      (fun a : ι → ι → 𝕜 ↦ (Matrix.of a).det) := by
    apply contMDiff_iff_contDiff.2
    simpa only [C, Matrix.coe_ofContinuousLinearEquiv, Function.comp_def] using
      Matrix.contDiff_det (r := n) |>.comp C.contDiff
  have hd : ContMDiff I 𝓘(𝕜) n fun x ↦ (A x).det⁻¹ :=
    (hdet.comp hA).inv₀ fun x ↦ (Matrix.isUnits_det_units (U x)).ne_zero
  have hadj : ContMDiff I 𝓘(𝕜, ι → ι → 𝕜) n (fun x i j ↦ (A x).adjugate i j) := by
    refine contMDiff_pi_module_iff.2 fun i ↦ contMDiff_pi_module_iff.2 fun j ↦ ?_
    simp only [Matrix.adjugate_apply]
    have hrow : ContMDiff I 𝓘(𝕜, ι → ι → 𝕜) n
        (fun x k l ↦ (A x).updateRow j (Pi.single i 1) k l) := by
      refine contMDiff_pi_module_iff.2 fun k ↦ contMDiff_pi_module_iff.2 fun l ↦ ?_
      by_cases h : k = j
      · subst k
        simpa only [Matrix.updateRow_apply, ite_true] using
          (contMDiff_const (c := (Pi.single i (1 : 𝕜) : ι → 𝕜) l) : ContMDiff I 𝓘(𝕜) n _)
      · simpa only [Matrix.updateRow_apply, h, Bool.false_eq_true, ite_false] using he k l
    exact hdet.comp hrow
  let hmul := Matrix.isBoundedBilinearMap_mulVec (𝕜 := 𝕜) (α := 𝕜) (m := ι) (n := ι)
  let L := hmul.toContinuousLinearMap
  refine ((L.comp C.toContinuousLinearMap).contMDiff.comp (hd.smul hadj)).congr fun x ↦ ?_
  -- Coercion from matrix units identifies the adjugate formula with inversion of operators.
  have hU : ((A x)⁻¹ : Matrix ι ι 𝕜) = T (u x)⁻¹.val := by
    rw [← Matrix.coe_units_inv (U x)]
    exact (congrArg Units.val (map_inv (Units.map T.toMonoidHom) (u x))).symm
  ext v : 1
  symm
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    L, IsBoundedBilinearMap.toContinuousLinearMap_apply, C, Matrix.coe_ofContinuousLinearEquiv]
  change ((A x).det⁻¹ • (A x).adjugate) *ᵥ v = (u x)⁻¹.val v
  rw [← Ring.inverse_eq_inv, ← Matrix.inv_def, hU]
  exact LinearMap.toMatrix'_mulVec _ _

end FiniteCoordinates

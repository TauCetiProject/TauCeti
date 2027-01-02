/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Algebra
public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv

/-!
# The forms `log |u|²` and `dlog u` of a pseudoholomorphic function

For a nowhere vanishing smooth complex function `u` on a manifold, `d log |u|²` is the sum of
`dlog u` and its conjugate (`TauCeti.SmoothForm.mextDerivₗ_logNormSq`). If the manifold carries an
almost complex structure for which `u` is pseudoholomorphic, for instance if `u` is a holomorphic
function on a complex manifold, then `dlog u` has type `(1,0)`, and the two summands are
`∂ log |u|²` and `∂bar log |u|²`. In particular `log |u|²` is pluriharmonic: `∂ ∂bar log |u|² = 0`.
When `u` is a coordinate function on the complement of its zeros, these are the forms `log |z|²`,
`dz / z` and `d(conj z) / conj z`, in terms of which forms with logarithmic singularities along the
hypersurface `z = 0` are classically defined.

No integrability of the almost complex structure is needed.

## Main results

* `TauCeti.SmoothForm.isOfType_mlogDeriv`: `dlog u` has type `(1,0)`.
* `TauCeti.SmoothForm.del_logNormSq`, `TauCeti.SmoothForm.delBar_logNormSq`: `∂ log |u|² = dlog u`,
  and `∂bar log |u|²` is its conjugate.
* `TauCeti.SmoothForm.del_mlogDeriv`, `TauCeti.SmoothForm.delBar_mlogDeriv`: `dlog u` is killed by
  `∂` and `∂bar`, and so is its conjugate (`TauCeti.SmoothForm.del_mapCoeff_conj_mlogDeriv`,
  `TauCeti.SmoothForm.delBar_mapCoeff_conj_mlogDeriv`).
* `TauCeti.SmoothForm.del_delBar_logNormSq`: `log |u|²` is pluriharmonic.
-/

public section

noncomputable section

open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothForm

open SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {u : M → ℂ} {J : SmoothAlmostComplexStructure I M}
  (hJ : IsPseudoholomorphic J (ofComplexManifold ℂ ℂ) u)

include hJ in
/-- The logarithmic derivative of a nowhere vanishing pseudoholomorphic function has type
`(1,0)`. -/
theorem isOfType_mlogDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    (mlogDeriv u hu hu₀).IsOfType J 1 0 :=
  isOfType_one_zero_iff.2 fun x v ↦ by
    have h := (J.dbarFunction_eq_zero_iff u x).1
      ((J.dbarFunction_eq_zero_iff_isPseudoholomorphicAt (hJ.mdifferentiable x)).2
        (hJ.isPseudoholomorphicAt x)) v
    rw [coe_mlogDeriv, mlogDeriv_apply, mlogDeriv_apply, Matrix.cons_val_zero, Matrix.cons_val_zero,
      h, mul_smul_comm]

include hJ in
/-- The conjugate of the logarithmic derivative of a nowhere vanishing pseudoholomorphic function
has type `(0,1)`. -/
theorem isOfType_mapCoeff_conj_mlogDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (mlogDeriv u hu hu₀)).IsOfType J 0 1 :=
  (isOfType_mlogDeriv hJ hu hu₀).mapCoeff_of_map_smul_conj (by simp)

include hJ in
/-- For a nowhere vanishing pseudoholomorphic function `u`, `∂ log |u|² = dlog u`. -/
@[simp]
theorem del_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.del (logNormSq u hu hu₀) = mlogDeriv u hu hu₀ := by
  rw [(isOfType_zero_zero _ J).del_eq, mextDerivₗ_logNormSq, map_add,
    (isOfType_mlogDeriv hJ hu hu₀).typeProjection_self,
    (isOfType_mapCoeff_conj_mlogDeriv hJ hu hu₀).typeProjection_of_ne (by simp), add_zero]

include hJ in
/-- For a nowhere vanishing pseudoholomorphic function `u`, `∂bar log |u|²` is the conjugate of
`dlog u`. -/
@[simp]
theorem delBar_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.delBar (logNormSq u hu hu₀) =
      mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (mlogDeriv u hu hu₀) := by
  rw [(isOfType_zero_zero _ J).delBar_eq, mextDerivₗ_logNormSq, map_add,
    (isOfType_mapCoeff_conj_mlogDeriv hJ hu hu₀).typeProjection_self,
    (isOfType_mlogDeriv hJ hu hu₀).typeProjection_of_ne (by simp)]
  exact zero_add _

include hJ in
/-- The logarithmic derivative of a nowhere vanishing pseudoholomorphic function is `∂`-closed. -/
@[simp]
theorem del_mlogDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.del (mlogDeriv u hu hu₀) = 0 := by
  rw [(isOfType_mlogDeriv hJ hu hu₀).del_eq, mextDerivₗ_mlogDeriv, map_zero]

include hJ in
/-- The logarithmic derivative of a nowhere vanishing pseudoholomorphic function is
`∂bar`-closed. -/
@[simp]
theorem delBar_mlogDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.delBar (mlogDeriv u hu hu₀) = 0 := by
  rw [(isOfType_mlogDeriv hJ hu hu₀).delBar_eq, mextDerivₗ_mlogDeriv, map_zero]

include hJ in
/-- The conjugate of the logarithmic derivative of a nowhere vanishing pseudoholomorphic function is
`∂`-closed. -/
@[simp]
theorem del_mapCoeff_conj_mlogDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.del (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (mlogDeriv u hu hu₀)) = 0 := by
  rw [← mapCoeff_delBar_of_map_smul_conj J (by simp), delBar_mlogDeriv hJ, map_zero]

include hJ in
/-- The conjugate of the logarithmic derivative of a nowhere vanishing pseudoholomorphic function is
`∂bar`-closed. -/
@[simp]
theorem delBar_mapCoeff_conj_mlogDeriv (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.delBar (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (mlogDeriv u hu hu₀)) = 0 := by
  rw [← mapCoeff_del_of_map_smul_conj J (by simp), del_mlogDeriv hJ, map_zero]

include hJ in
/-- The function `log |u|²` of a nowhere vanishing pseudoholomorphic function is pluriharmonic. -/
theorem del_delBar_logNormSq (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu₀ : ∀ x, u x ≠ 0) :
    J.del (J.delBar (logNormSq u hu hu₀)) = 0 := by
  rw [delBar_logNormSq hJ, del_mapCoeff_conj_mlogDeriv hJ]

end TauCeti.SmoothForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Convolution on the positive definite cone

Let `𝕜` be `ℝ` or `ℂ`, let `Ω` be the open cone of positive definite matrices in the real space of
self-adjoint `m × m` matrices over `𝕜`, and let `dX` be the coordinate measure
`TauCeti.SelfAdjointMatrix.coordVolume`. The following declarations are in
`TauCeti.SelfAdjointMatrix`.

* `coneConv f g X = ∫_{0 < Y < X} f (X - Y) g Y dY` is the convolution of the zero extensions.
* `coneConv_eq_zero` shows that the convolution vanishes outside `Ω` by additive closure.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped Convolution TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
  (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  (f g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ)

/-- Convolution on the cone, integrating over the open matrix interval. -/
def coneConv (f g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℂ :=
  ∫ Y in coneInterval X, f (X - Y) * g Y ∂coordVolume 𝕜 m

/-- The defining integral for cone convolution. -/
theorem coneConv_apply :
    coneConv f g X = ∫ Y in coneInterval X, f (X - Y) * g Y ∂coordVolume 𝕜 m := (rfl)

/-- The cone convolution vanishes outside the positive definite cone. -/
@[simp] theorem coneConv_eq_zero {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : X ∉ posCone 𝕜 (Fin m)) : coneConv f g X = 0 := by
  rw [coneConv_apply, coneInterval_eq_empty hX, setIntegral_empty]

/-- Cone convolution is the ordinary convolution of the two zero extensions. -/
theorem coneConv_eq_convolution :
    coneConv f g = (posCone 𝕜 (Fin m)).indicator g ⋆[(ContinuousLinearMap.mul ℂ ℂ).flip,
      coordVolume 𝕜 m] (posCone 𝕜 (Fin m)).indicator f := by
  funext X
  have hm := measurableSet_coneInterval X
  rw [coneInterval_eq_inter] at hm
  simp only [coneConv_apply, coneInterval_eq_inter, convolution_indicator hm.nullMeasurableSet,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']

/-- Cone convolution is commutative, by commutativity of convolution of zero extensions. -/
theorem coneConv_comm : coneConv f g = coneConv g f := by
  have : (coordVolume 𝕜 m).IsNegInvariant :=
    Measure.isNegInvariant_of_isAddRightInvariant _
  rw [coneConv_eq_convolution, coneConv_eq_convolution]
  exact convolution_symm _ (by simp)

/-- Convolving zero with any function gives zero. -/
@[simp] theorem coneConv_zero_left : coneConv 0 g = 0 := by
  funext X
  simp [coneConv_apply]

/-- Convolving any function with zero gives zero. -/
@[simp] theorem coneConv_zero_right : coneConv f 0 = 0 := by
  rw [coneConv_comm, coneConv_zero_left]

/-- A complex constant factors out of the first argument of cone convolution. -/
theorem coneConv_const_mul_left (c : ℂ) :
    coneConv (fun Y ↦ c * f Y) g = fun X ↦ c * coneConv f g X := by
  funext X
  simp only [coneConv_apply, mul_assoc, integral_const_mul]

/-- A complex constant factors out of the second argument of cone convolution. -/
theorem coneConv_const_mul_right (c : ℂ) :
    coneConv f (fun Y ↦ c * g Y) = fun X ↦ c * coneConv f g X := by
  rw [coneConv_comm, coneConv_const_mul_left, coneConv_comm g f]

section

variable {f g X} {f' g' : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ}

/-- Cone convolution distributes over a sum on the left when both integrands are integrable. -/
theorem coneConv_add_left
    (hf : IntegrableOn (fun Y ↦ f (X - Y) * g Y) (coneInterval X) (coordVolume 𝕜 m))
    (hf' : IntegrableOn (fun Y ↦ f' (X - Y) * g Y) (coneInterval X) (coordVolume 𝕜 m)) :
    coneConv (f + f') g X = coneConv f g X + coneConv f' g X := by
  simp only [coneConv_apply, Pi.add_apply, add_mul]
  exact integral_add hf hf'

/-- Cone convolution distributes over a sum on the right when both integrands are integrable. -/
theorem coneConv_add_right
    (hg : IntegrableOn (fun Y ↦ f (X - Y) * g Y) (coneInterval X) (coordVolume 𝕜 m))
    (hg' : IntegrableOn (fun Y ↦ f (X - Y) * g' Y) (coneInterval X) (coordVolume 𝕜 m)) :
    coneConv f (g + g') X = coneConv f g X + coneConv f g' X := by
  simp only [coneConv_apply, Pi.add_apply, mul_add]
  exact integral_add hg hg'

/-- Changing either input on a null set in the cone preserves convolution at every point. -/
theorem coneConv_congr (hf : f =ᵐ[(coordVolume 𝕜 m).restrict (posCone 𝕜 (Fin m))] f')
    (hg : g =ᵐ[(coordVolume 𝕜 m).restrict (posCone 𝕜 (Fin m))] g') :
    coneConv f g = coneConv f' g' := by
  rw [coneConv_eq_convolution, coneConv_eq_convolution]
  exact convolution_congr _
    ((ae_eq_restrict_iff_indicator_ae_eq isOpen_posCone.measurableSet).mp hg)
    ((ae_eq_restrict_iff_indicator_ae_eq isOpen_posCone.measurableSet).mp hf)

end

end TauCeti.SelfAdjointMatrix

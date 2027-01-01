/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

/-!
# The logarithms of the infinite components of an idele

Let `K` be a number field. This file defines the continuous homomorphism
`𝕀_K → ℝ^{InfinitePlace K}` sending an idele `x` to the vector of the logarithms
`log ‖x_w‖_w` of the normalized absolute values of its infinite components
(`TauCeti.GlobalNumberFields.ideleInfiniteLog`). It keeps all infinite places. The logarithmic maps
to Mathlib's `logSpace`, which omits a distinguished place
(`TauCeti.GlobalNumberFields.ideleLog`), and to the hyperplane of vectors with coordinate sum zero
(`TauCeti.GlobalNumberFields.ideleHyperplaneLog`) are its compositions with linear maps.

## Main declarations

* `TauCeti.GlobalNumberFields.ideleInfiniteLog`: the vector of logarithms.
* `TauCeti.GlobalNumberFields.continuous_ideleInfiniteLog`: it is continuous.
* `TauCeti.GlobalNumberFields.ideleInfiniteLog_unitEmbedding`: its value on a principal idele.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The vector of the logarithms of the normalized absolute values of the infinite components of an
idele, over all infinite places. -/
def ideleInfiniteLog : Additive (IdeleGroup (𝓞 K) K) →+ (InfinitePlace K → ℝ) where
  toFun x w := Real.log (completionNormalizedAbsValue w (w.ideleInfiniteCoord x.toMul))
  map_zero' := by ext w; simp
  map_add' x y := by
    ext w
    simp only [toMul_add, map_mul, Units.val_mul, Pi.add_apply]
    exact Real.log_mul ((map_ne_zero _).mpr (Units.ne_zero _))
      ((map_ne_zero _).mpr (Units.ne_zero _))

/-- The coordinates of `ideleInfiniteLog`. -/
@[simp]
theorem ideleInfiniteLog_apply (x : IdeleGroup (𝓞 K) K) (w : InfinitePlace K) :
    ideleInfiniteLog (Additive.ofMul x) w =
      Real.log (completionNormalizedAbsValue w (w.ideleInfiniteCoord x)) :=
  (rfl)

/-- The vector of logarithms of the infinite components is continuous. -/
@[fun_prop]
theorem continuous_ideleInfiniteLog : Continuous (ideleInfiniteLog (K := K)) :=
  continuous_pi fun w ↦
    ((continuous_completionNormalizedAbsValue w).comp (Units.continuous_val.comp
      ((continuous_ideleInfiniteCoord w).comp continuous_toMul))).log
        fun _ ↦ (map_ne_zero _).mpr (Units.ne_zero _)

/-- The logarithm at `w` of the principal idele of `x` is `m_w log |x|_w`, where `m_w` is the
multiplicity of `w`. -/
theorem ideleInfiniteLog_unitEmbedding (x : Kˣ) (w : InfinitePlace K) :
    ideleInfiniteLog (Additive.ofMul (IdeleGroup.unitEmbedding (𝓞 K) K x)) w =
      w.mult * Real.log (w x) := by
  rw [ideleInfiniteLog_apply, ideleInfiniteCoord_unitEmbedding]
  simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
    completionNormalizedAbsValue_algebraMap, Real.log_pow]

end TauCeti.GlobalNumberFields

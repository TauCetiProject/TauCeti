/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.BaseChange.Prod

/-!
# Checks for base change of orthogonal sums of hermitian vector bundles

* At a complex embedding `τ` of `L`, `‖(a ⊗ x, a ⊗ y)‖_τ² = |τ a|² (‖x‖_{τ|K}² + ‖y‖_{τ|K}²)` in
  `E_{𝓞 L} ⊕ F_{𝓞 L}`, the square norm of `a ⊗ (x, y)` in `(E ⊕ F)_{𝓞 L}`.
* The inverse isometry sends `(a ⊗ x, a ⊗ y)` back to `a ⊗ (x, y)`.
-/

public section

namespace TauCeti.Examples.HermitianBaseChangeProd

open TauCeti HermitianMetric NumberField
open scoped TensorProduct

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E] [AddCommGroup F] [Module (𝓞 K) F]
  (h : HermitianMetric K E) (h' : HermitianMetric K F)

/-- The square norm of `(a ⊗ x, a ⊗ y)` is `|τ a|² (‖x‖² + ‖y‖²)`. -/
example (τ : L →+* ℂ) (a : 𝓞 L) (x : E) (y : F) :
    (h.baseChange.prod h'.baseChange).norm τ (1 ⊗ₜ (a ⊗ₜ x, a ⊗ₜ y)) ^ 2 =
      ‖τ a‖ ^ 2 * (h.norm (τ.comp (algebraMap K L)) (1 ⊗ₜ x) ^ 2 +
        h'.norm (τ.comp (algebraMap K L)) (1 ⊗ₜ y) ^ 2) := by
  rw [show ((a ⊗ₜ x, a ⊗ₜ y) : (𝓞 L ⊗[𝓞 K] E) × (𝓞 L ⊗[𝓞 K] F)) =
      h.isometryEquivBaseChangeProd h' (a ⊗ₜ (x, y)) from
        (isometryEquivBaseChangeProd_tmul h h' a (x, y)).symm,
    (h.isometryEquivBaseChangeProd h').norm_tmul_map, norm_baseChange_tmul_tmul, mul_pow,
    norm_prod_tmul_sq]

/-- The inverse sends `(a ⊗ x, a ⊗ y)` to `a ⊗ (x, y)`. -/
example (a : 𝓞 L) (x : E) (y : F) :
    (h.isometryEquivBaseChangeProd h').symm (a ⊗ₜ x, a ⊗ₜ y) = a ⊗ₜ (x, y) :=
  (HermitianMetric.IsometryEquiv.symm_apply_eq _).2
    (isometryEquivBaseChangeProd_tmul h h' a (x, y)).symm

end TauCeti.Examples.HermitianBaseChangeProd

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.BaseChange.Dual

/-!
# Checks for base change of duals of hermitian vector bundles

* The isometry sends `a ⊗ f` to the functional `b ⊗ x ↦ a b f(x)`; on `1 ⊗ f` this is the base
  change `Module.Dual.baseChange` of `f`.
* At a complex embedding `τ` of `L`, the dual norm of the base change of `f` in `(E_{𝓞 L})^∨` is
  the dual norm of `f` at `τ|K`, and the dual norm of the image of `a ⊗ f` is
  `|τ a| ‖f‖^∨_{τ|K}`.
-/

public section

namespace TauCeti.Examples.HermitianBaseChangeDual

open TauCeti HermitianMetric NumberField
open scoped TensorProduct

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {E : Type*} [AddCommGroup E] [Module (𝓞 K) E] [Module.Finite (𝓞 K) E]
  [Module.Projective (𝓞 K) E] (h : HermitianMetric K E)

/-- The image of `1 ⊗ f` is the base change of `f`. -/
example (f : Module.Dual (𝓞 K) E) :
    h.isometryEquivBaseChangeDual (L := L) (1 ⊗ₜ f) = Module.Dual.baseChange (𝓞 L) f := by
  ext x
  simp [Algebra.algebraMap_eq_smul_one]

/-- The dual norm of the base change of `f` is the dual norm of `f` at `τ|K`. -/
example (τ : L →+* ℂ) (f : Module.Dual (𝓞 K) E) :
    h.baseChange.dual.norm τ (1 ⊗ₜ Module.Dual.baseChange (𝓞 L) f) =
      h.dual.norm (τ.comp (algebraMap K L)) (1 ⊗ₜ f) := by
  have hf : h.isometryEquivBaseChangeDual (L := L) (1 ⊗ₜ f) = Module.Dual.baseChange (𝓞 L) f := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one]
  rw [← hf, IsometryEquiv.norm_tmul_map, norm_baseChange_tmul_tmul]
  simp

/-- The dual norm of the image of `a ⊗ f` is `|τ a| ‖f‖^∨_{τ|K}`. -/
example (τ : L →+* ℂ) (a : 𝓞 L) (f : Module.Dual (𝓞 K) E) :
    h.baseChange.dual.norm τ (1 ⊗ₜ h.isometryEquivBaseChangeDual (a ⊗ₜ f)) =
      ‖τ a‖ * h.dual.norm (τ.comp (algebraMap K L)) (1 ⊗ₜ f) := by
  rw [IsometryEquiv.norm_tmul_map, norm_baseChange_tmul_tmul]

end TauCeti.Examples.HermitianBaseChangeDual

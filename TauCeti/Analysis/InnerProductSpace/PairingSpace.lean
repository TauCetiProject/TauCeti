/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.SesquilinearForm

/-!
# The inner product space of a positive definite sesquilinear form

Over `𝕜 = ℝ` or `ℂ`, a sesquilinear form `P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜` is **positive definite**
(`LinearMap.IsPosDef`) if it is hermitian (`LinearMap.IsSymm`) with `0 < re P(x, x)` for `x ≠ 0`.
The type synonym `LinearMap.PairingSpace P` of `W` is then an inner product space with inner
product `P` (`LinearMap.PairingSpace.inner_def`), through `LinearMap.IsSymm.innerProductCore`, and
a linear map preserving `P` is a linear isometry of it
(`LinearMap.PairingSpace.linearIsometry`).

For `Θ`, `Ξ`, `Ξ'` in `W`, the **line pairing** `P(Ξ, Θ) P(Θ, Ξ') / P(Θ, Θ)`
(`LinearMap.linePairing`) is the pairing of the orthogonal projections of `Ξ` and `Ξ'` to the line
of `Θ` (`LinearMap.PairingSpace.inner_starProjection`). This lets results on projections to a line
in inner product spaces apply to a pairing such as that of algebraic modular forms, which is a
sesquilinear form on a space without a chosen norm.

## Main definitions

* `LinearMap.IsPosDef`: hermitian positive definite sesquilinear forms.
* `LinearMap.PairingSpace`: the inner product space of a positive definite form.
* `LinearMap.PairingSpace.linearIsometry`: the linear isometry of a map preserving the form.
* `LinearMap.linePairing`: the pairing through the line of a vector.

## Main results

* `LinearMap.PairingSpace.inner_def`: the inner product is `P`.
* `LinearMap.PairingSpace.inner_starProjection`: the pairing of the projections to the line of `Θ`
  is the line pairing.

## Attribution

The formula `⟨pr Ξ, pr Ξ'⟩ = ⟨Ξ, φ⟩⟨φ, Ξ'⟩/‖φ‖²` is the step `h_norm` of the private lemma
`New.Data.norm_inv_ratio_le_four_factor` in
`src/New/OneLift/HeckeValues/TwistedValueHeights.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), where the forms
carry an inner product; here it is stated for any positive definite hermitian form.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace LinearMap

variable {𝕜 W : Type*} [RCLike 𝕜] [AddCommMonoid W] [Module 𝕜 W]

/-- The pairing `P(Ξ, Θ) P(Θ, Ξ') / P(Θ, Θ)` of `Ξ` and `Ξ'` through the line of `Θ`. -/
def linePairing (P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜) (Θ Ξ Ξ' : W) : 𝕜 :=
  P Ξ Θ * P Θ Ξ' / P Θ Θ

theorem linePairing_def (P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜) (Θ Ξ Ξ' : W) :
    linePairing P Θ Ξ Ξ' = P Ξ Θ * P Θ Ξ' / P Θ Θ :=
  (rfl)

/-- A sesquilinear form is **positive definite** if it is hermitian and `0 < re P(v, v)` for
`v ≠ 0`, the hypotheses of `LinearMap.IsSymm.innerProductCore`. -/
class IsPosDef (P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜) : Prop where
  isSymm : P.IsSymm
  re_apply_self_pos (v : W) : v ≠ 0 → 0 < RCLike.re (P v v)

variable (P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜)

/-- The type synonym of `W` carrying the inner product `P`. -/
def PairingSpace (_P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜) : Type _ := W

namespace PairingSpace

instance : AddCommMonoid (PairingSpace P) := inferInstanceAs (AddCommMonoid W)

instance : Module 𝕜 (PairingSpace P) := inferInstanceAs (Module 𝕜 W)

instance : AddCommGroup (PairingSpace P) := Module.addCommMonoidToAddCommGroup 𝕜

/-- The identity from `W` to the pairing space, as a linear equivalence. -/
def equiv : W ≃ₗ[𝕜] PairingSpace P := LinearEquiv.refl 𝕜 W

variable [P.IsPosDef]

/-- The form `P` on the pairing space. -/
private def form : PairingSpace P →ₗ⋆[𝕜] PairingSpace P →ₗ[𝕜] 𝕜 := P

/-- The inner product space core of a positive definite form
(`LinearMap.IsSymm.innerProductCore`). -/
@[instance_reducible]
def core : InnerProductSpace.Core 𝕜 (PairingSpace P) :=
  IsSymm.innerProductCore (h := form P) (IsPosDef.isSymm (P := P))
    (IsPosDef.re_apply_self_pos (P := P))

instance : NormedAddCommGroup (PairingSpace P) :=
  @InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _ (core P)

instance : InnerProductSpace 𝕜 (PairingSpace P) := InnerProductSpace.ofCore (core P).toCore

/-- The inner product of the pairing space is `P`. -/
@[simp]
theorem inner_def (x y : W) : ⟪equiv P x, equiv P y⟫_𝕜 = P x y :=
  IsSymm.innerProductCore_inner (h := form P) _ _ x y

/-- The pairing of the projections to the line of `Θ` is the line pairing. -/
theorem inner_starProjection (Θ Ξ Ξ' : W) :
    ⟪(𝕜 ∙ equiv P Θ).starProjection (equiv P Ξ), (𝕜 ∙ equiv P Θ).starProjection (equiv P Ξ')⟫_𝕜 =
      linePairing P Θ Ξ Ξ' := by
  rw [linePairing_def, ← inner_def, ← inner_def, ← inner_def,
    Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem ..),
    Submodule.starProjection_singleton, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [field]

/-- A linear map of `W` preserving `P` is a linear isometry of the pairing space. -/
def linearIsometry (f : W →ₗ[𝕜] W) (hf : ∀ x y, P (f x) (f y) = P x y) :
    PairingSpace P →ₗᵢ[𝕜] PairingSpace P :=
  ((equiv P).toLinearMap ∘ₗ f ∘ₗ (equiv P).symm.toLinearMap).isometryOfInner fun x y ↦ by
    have h := hf ((equiv P).symm x) ((equiv P).symm y)
    rw [← inner_def, ← inner_def, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact h

/-- The linear isometry of `f` acts as `f`. -/
@[simp]
theorem linearIsometry_apply (f : W →ₗ[𝕜] W) (hf : ∀ x y, P (f x) (f y) = P x y) (x : W) :
    linearIsometry P f hf (equiv P x) = equiv P (f x) := by
  rw [linearIsometry, LinearMap.coe_isometryOfInner, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

end PairingSpace

end LinearMap

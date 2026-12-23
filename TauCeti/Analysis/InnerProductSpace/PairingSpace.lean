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

A sesquilinear form `P : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ` is an **inner pairing** (`LinearMap.IsInnerPairing`)
if it is hermitian (`LinearMap.IsSymm`) with `0 < re P(x, x)` for `x ≠ 0`. The type synonym
`LinearMap.PairingSpace P` of `W` is then a complex inner product space with inner product `P`
(`LinearMap.PairingSpace.inner_def`), through `LinearMap.IsSymm.innerProductCore`, and a linear
map preserving `P` is a linear isometry of it (`LinearMap.PairingSpace.isometry`).

For `Θ`, `Ξ`, `Ξ'` in `W`, the **line pairing** `P(Ξ, Θ) P(Θ, Ξ') / P(Θ, Θ)`
(`LinearMap.linePairing`) is the pairing of the orthogonal projections of `Ξ` and `Ξ'` to the line
of `Θ` (`LinearMap.PairingSpace.inner_starProjection`). This lets results on projections to a line
in inner product spaces apply to a pairing such as that of algebraic modular forms, which is a
sesquilinear form on a space without a chosen norm.

## Main definitions

* `LinearMap.IsInnerPairing`: hermitian positive definite sesquilinear forms.
* `LinearMap.PairingSpace`: the inner product space of an inner pairing.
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

variable {W : Type*} [AddCommMonoid W] [Module ℂ W]

/-- The pairing `P(Ξ, Θ) P(Θ, Ξ') / P(Θ, Θ)` of `Ξ` and `Ξ'` through the line of `Θ`. -/
def linePairing (P : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (Θ Ξ Ξ' : W) : ℂ :=
  P Ξ Θ * P Θ Ξ' / P Θ Θ

theorem linePairing_def (P : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (Θ Ξ Ξ' : W) :
    linePairing P Θ Ξ Ξ' = P Ξ Θ * P Θ Ξ' / P Θ Θ :=
  (rfl)

/-- A sesquilinear form is an **inner pairing** if it is hermitian and positive definite, the
hypotheses of `LinearMap.IsSymm.innerProductCore`. -/
class IsInnerPairing (P : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) : Prop where
  isSymm : P.IsSymm
  re_apply_self_pos (v : W) : v ≠ 0 → 0 < RCLike.re (P v v)

variable (P : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)

/-- The type synonym of `W` carrying the inner product `P`. -/
@[nolint unusedArguments]
def PairingSpace (_P : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) : Type _ := W

namespace PairingSpace

instance : AddCommMonoid (PairingSpace P) := inferInstanceAs (AddCommMonoid W)

instance : Module ℂ (PairingSpace P) := inferInstanceAs (Module ℂ W)

instance : AddCommGroup (PairingSpace P) := Module.addCommMonoidToAddCommGroup ℂ

/-- The identity from `W` to the pairing space, as a linear equivalence. -/
def equiv : W ≃ₗ[ℂ] PairingSpace P := LinearEquiv.refl ℂ W

variable [P.IsInnerPairing]

/-- The form `P` on the pairing space. -/
def form : PairingSpace P →ₗ⋆[ℂ] PairingSpace P →ₗ[ℂ] ℂ := P

/-- The inner product space core of an inner pairing (`LinearMap.IsSymm.innerProductCore`). -/
@[instance_reducible]
def core : InnerProductSpace.Core ℂ (PairingSpace P) :=
  IsSymm.innerProductCore (h := form P) (IsInnerPairing.isSymm (P := P))
    (IsInnerPairing.re_apply_self_pos (P := P))

instance : NormedAddCommGroup (PairingSpace P) :=
  @InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _ (core P)

instance : InnerProductSpace ℂ (PairingSpace P) := InnerProductSpace.ofCore (core P).toCore

theorem inner_def (x y : W) : ⟪equiv P x, equiv P y⟫_ℂ = P x y :=
  IsSymm.innerProductCore_inner (h := form P) _ _ x y

/-- The pairing of the projections to the line of `Θ` is the line pairing. -/
theorem inner_starProjection (Θ Ξ Ξ' : W) :
    ⟪(ℂ ∙ equiv P Θ).starProjection (equiv P Ξ), (ℂ ∙ equiv P Θ).starProjection (equiv P Ξ')⟫_ℂ =
      linePairing P Θ Ξ Ξ' := by
  rw [linePairing_def, ← inner_def, ← inner_def, ← inner_def,
    Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem ..),
    Submodule.starProjection_singleton, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [field]

/-- A linear map of `W` preserving `P` is a linear isometry of the pairing space. -/
def isometry (f : W →ₗ[ℂ] W) (hf : ∀ x y, P (f x) (f y) = P x y) :
    PairingSpace P →ₗᵢ[ℂ] PairingSpace P :=
  ((equiv P).toLinearMap ∘ₗ f ∘ₗ (equiv P).symm.toLinearMap).isometryOfInner fun x y ↦ by
    have h := hf ((equiv P).symm x) ((equiv P).symm y)
    rw [← inner_def, ← inner_def, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact h

theorem isometry_apply (f : W →ₗ[ℂ] W) (hf : ∀ x y, P (f x) (f y) = P x y) (x : W) :
    isometry P f hf (equiv P x) = equiv P (f x) := by
  rw [isometry, LinearMap.coe_isometryOfInner, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

end PairingSpace

end LinearMap

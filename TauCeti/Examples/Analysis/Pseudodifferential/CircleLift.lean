/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Circle

/-!
# Check: lifting a path of principal symbols from a prescribed initial operator

On a compact manifold, a continuous family `σ_t` of principal symbols of order `m` lifts to a
continuous family of classical pseudodifferential operators starting at a prescribed operator `P₀`
with principal symbol `σ_0`: for a linear quantization `Q` of principal symbols the lift is

`P_t = Q(σ_t) + P₀ - Q(σ_0)`

(`TauCeti.exists_classicalPrincipalSymbol_eq_and_continuous_chartSobolevExtension`). This file
works the formula out on the unit circle `S¹ ⊂ ℂ`, in the angle `z = e^(ix)`.

* **The operator `D = -i ∂ₓ`.** Differentiation along the rotation field `∂ₓ`
  (`TauCeti.circleRotationField`), complexified and multiplied by `-i`, is the operator `D`
  (`circleD`). It is a classical pseudodifferential operator of order `1`
  (`circleD_mem_classicalPseudodifferentialOperators`), whose principal symbol in the
  angular-frequency convention `σ(∂ⱼ) = i ξⱼ` is `σ₁(D)(z, ξ) = ξ(∂ₓ)`
  (`classicalPrincipalSymbol_circleD`): in the angle, the symbol `ξ` of `D`. It is elliptic
  (`isClassicalElliptic_circleD`), and the Fourier modes are its eigenfunctions,
  `D e^(ikx) = k e^(ikx)` (`circleD_mode`).
* **The lift.** Take `m = 1`, the path `a_t(z, ξ) = (1 + t) ξ(∂ₓ)` and its quantization
  `Q(a_t) = (1 + t) D` (`circleQuantization`, with principal symbol `a_t` by
  `classicalPrincipalSymbol_circleQuantization`), and the initial operator `P₀ = D + 2 Id`
  (`circleInitial`), whose principal symbol is `a_0`. The lift `Q(a_t) + P₀ - Q(a_0)`
  (`circleLift`) is `(1 + t) D + 2 Id` (`circleLift_eq`). It is a classical pseudodifferential
  operator of order `1` with principal symbol `a_t` (`classicalPrincipalSymbol_circleLift`), and
  its value at `t = 0` is `P₀` (`circleLift_zero`). Dropping the correction `P₀ - Q(a_0)` would
  start at `Q(a_0) = D`, which is not `P₀` (`circleQuantization_zero_ne_circleInitial`): the two
  differ by `2 Id`, of lower order, so the principal symbol cannot tell them apart, but the
  constant function `1` can.

## References

* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Proposition 5.2 and its proof,
  (5.35)–(5.36) (the quantization of principal symbols).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5 (continuous families of symbols and operators).
-/

public section

noncomputable section

open Metric
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.CircleLiftExample

attribute [local instance] finrank_real_complex_fact'

/-- The operator `D = -i ∂ₓ` on the complex-valued smooth functions on the unit circle: the
derivative along the rotation field `∂ₓ` (`TauCeti.circleRotationField`), the derivative `d / dx`
in the angle `z = e^(ix)`, applied to the real and imaginary parts and multiplied by `-i`. -/
def circleD : C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (-Complex.I) • ContMDiffMap.complexifyLinearMap (vectorFieldDerivation circleRotationField :
    C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; ℝ⟯)

/-- `D u = -i (∂ₓ Re u + i ∂ₓ Im u)`. -/
theorem circleD_apply (u : C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; 𝓘(ℝ, ℂ), ℂ⟯)
    (z : sphere (0 : ℂ) 1) :
    circleD u z = -Complex.I *
      (mvfderiv 𝓘(ℝ, CoordinateSpace 1) u.re z (circleRotationField z) +
        Complex.I * mvfderiv 𝓘(ℝ, CoordinateSpace 1) u.im z (circleRotationField z)) := by
  simp [circleD, ContMDiffMap.ofReal_apply, ContMDiffSection.vectorFieldDerivation_apply_apply]
  ring

/-- The complexified derivative `∂ₓ` has order `1`. -/
private theorem complexifyLinearMap_mem_classicalPseudodifferentialOperators_one :
    ContMDiffMap.complexifyLinearMap (vectorFieldDerivation circleRotationField :
      C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; ℝ⟯) ∈
      classicalPseudodifferentialOperators 1 := by
  exact_mod_cast complexifyLinearMap_mem_classicalPseudodifferentialOperators
    (vectorFieldDerivation circleRotationField).mem_differentialOperators_one

/-- **`D` is a classical pseudodifferential operator of order `1`**, as the complexification of a
derivation, times a constant. -/
theorem circleD_mem_classicalPseudodifferentialOperators :
    circleD ∈ classicalPseudodifferentialOperators 1 :=
  Submodule.smul_mem _ _ complexifyLinearMap_mem_classicalPseudodifferentialOperators_one

/-- **The principal symbol of `D = -i ∂ₓ`** is `σ₁(D)(z, ξ) = ξ(∂ₓ)`: in the angle `z = e^(ix)`,
the angular frequency `ξ`. The complexified derivative `∂ₓ` has principal symbol `i ξ(∂ₓ)`. -/
theorem classicalPrincipalSymbol_circleD (z : sphere (0 : ℂ) 1)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 1) z →L[ℝ] ℝ) :
    classicalPrincipalSymbol 1 circleD z ξ = ξ (circleRotationField z) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have h := classicalPrincipalSymbol_complexifyLinearMap
    (vectorFieldDerivation circleRotationField).mem_differentialOperators_one z hξ
  rw [Nat.cast_one, smoothPrincipalSymbol_vectorFieldDerivation, pow_one] at h
  rw [circleD, classicalPrincipalSymbol_smul
      complexifyLinearMap_mem_classicalPseudodifferentialOperators_one, h, ← mul_assoc, neg_mul,
    Complex.I_mul_I, neg_neg, one_mul]

/-- **`D` is elliptic.** The rotation field spans every tangent line of the circle, so a covector
vanishing on it is zero. -/
theorem isClassicalElliptic_circleD : IsClassicalElliptic 1 circleD :=
    isClassicalElliptic_iff.2 fun z ↦ isClassicalEllipticAt_iff.2 fun ξ hξ ↦ by
  rw [classicalPrincipalSymbol_circleD, Ne, Complex.ofReal_eq_zero]
  refine fun h ↦ hξ (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [eq_inner_circleRotationField_smul z v, map_smul, h, smul_zero, zero_apply]

/-- The Fourier mode `e^(ikx)`, that is `z ↦ z ^ k` on the unit circle, as a smooth function. -/
def mode (k : ℕ) : C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun z ↦ (z : ℂ) ^ k, contMDiff_clm_pow_coe_circle (ContinuousLinearMap.id ℝ ℂ) k⟩

@[simp]
theorem mode_apply (k : ℕ) (z : sphere (0 : ℂ) 1) : mode k z = (z : ℂ) ^ k :=
  (rfl)

/-- **The Fourier modes are eigenfunctions of `D`:** `D e^(ikx) = k e^(ikx)`. This fixes the sign
of `D = -i ∂ₓ` against its principal symbol `ξ`. -/
theorem circleD_mode (k : ℕ) : circleD (mode k) = (k : ℂ) • mode k := by
  ext z
  have hre := mvfderiv_clm_pow_coe_circleRotationField Complex.reCLM k z
  have him := mvfderiv_clm_pow_coe_circleRotationField Complex.imCLM k z
  have hre' : (mode k).re = fun q : sphere (0 : ℂ) 1 ↦ Complex.reCLM ((q : ℂ) ^ k) := by
    ext q
    simp [ContMDiffMap.re_apply]
  have him' : (mode k).im = fun q : sphere (0 : ℂ) 1 ↦ Complex.imCLM ((q : ℂ) ^ k) := by
    ext q
    simp [ContMDiffMap.im_apply]
  rw [circleD_apply, hre', him', hre, him]
  apply Complex.ext <;> simp

/-! ### The prescribed-initial-value lift -/

/-- The quantization `Q(a_t) = (1 + t) D` of the path of principal symbols
`a_t(z, ξ) = (1 + t) ξ(∂ₓ)`. -/
def circleQuantization (t : ℝ) : C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ((1 + t : ℝ) : ℂ) • circleD

/-- The prescribed initial operator `P₀ = D + 2 Id`. -/
def circleInitial : C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; 𝓘(ℝ, ℂ), ℂ⟯ :=
  circleD + (2 : ℂ) • LinearMap.id

/-- The lift `P_t = Q(a_t) + P₀ - Q(a_0)` of the path `a_t` starting at `P₀`. -/
def circleLift (t : ℝ) : C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; 𝓘(ℝ, ℂ), ℂ⟯ :=
  circleQuantization t + circleInitial - circleQuantization 0

/-- `Q(a_t) = (1 + t) D` is a classical pseudodifferential operator of order `1`. -/
theorem circleQuantization_mem_classicalPseudodifferentialOperators (t : ℝ) :
    circleQuantization t ∈ classicalPseudodifferentialOperators 1 :=
  Submodule.smul_mem _ _ circleD_mem_classicalPseudodifferentialOperators

/-- `Q(a_t)` quantizes `a_t`: its principal symbol is `(1 + t) ξ(∂ₓ)`. -/
theorem classicalPrincipalSymbol_circleQuantization (t : ℝ) (z : sphere (0 : ℂ) 1)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 1) z →L[ℝ] ℝ) :
    classicalPrincipalSymbol 1 (circleQuantization t) z ξ =
      ((1 + t : ℝ) : ℂ) * ξ (circleRotationField z) := by
  rw [circleQuantization,
    classicalPrincipalSymbol_smul circleD_mem_classicalPseudodifferentialOperators,
    classicalPrincipalSymbol_circleD]

/-- `2 Id` has order `0 = 1 - 1`, so it does not contribute to principal symbols of order `1`. -/
private theorem two_smul_id_mem_classicalPseudodifferentialOperators :
    ((2 : ℂ) • LinearMap.id : C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace 1), sphere (0 : ℂ) 1; 𝓘(ℝ, ℂ), ℂ⟯) ∈
      classicalPseudodifferentialOperators (1 - 1) := by
  rw [sub_self]
  exact Submodule.smul_mem _ _ id_mem_classicalPseudodifferentialOperators

/-- The initial operator `P₀ = D + 2 Id` is a classical pseudodifferential operator of order
`1`. -/
theorem circleInitial_mem_classicalPseudodifferentialOperators :
    circleInitial ∈ classicalPseudodifferentialOperators 1 :=
  add_mem circleD_mem_classicalPseudodifferentialOperators
    (classicalPseudodifferentialOperators_le 1 (by norm_num)
      two_smul_id_mem_classicalPseudodifferentialOperators)

/-- The initial operator `P₀ = D + 2 Id` has the principal symbol `a_0 = ξ(∂ₓ)` of `D`. -/
theorem classicalPrincipalSymbol_circleInitial (z : sphere (0 : ℂ) 1)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 1) z →L[ℝ] ℝ) :
    classicalPrincipalSymbol 1 circleInitial z ξ = ξ (circleRotationField z) := by
  rw [circleInitial, classicalPrincipalSymbol_add_of_mem_sub_one
      two_smul_id_mem_classicalPseudodifferentialOperators, classicalPrincipalSymbol_circleD]

/-- **The lift is `(1 + t) D + 2 Id`.** -/
theorem circleLift_eq (t : ℝ) :
    circleLift t = ((1 + t : ℝ) : ℂ) • circleD + (2 : ℂ) • LinearMap.id := by
  rw [circleLift, circleQuantization, circleQuantization, circleInitial]
  push_cast
  module

/-- The lift is a classical pseudodifferential operator of order `1`. -/
theorem circleLift_mem_classicalPseudodifferentialOperators (t : ℝ) :
    circleLift t ∈ classicalPseudodifferentialOperators 1 :=
  sub_mem (add_mem (circleQuantization_mem_classicalPseudodifferentialOperators t)
    circleInitial_mem_classicalPseudodifferentialOperators)
    (circleQuantization_mem_classicalPseudodifferentialOperators 0)

/-- **The lift has principal symbol `a_t = (1 + t) ξ(∂ₓ)`.** -/
theorem classicalPrincipalSymbol_circleLift (t : ℝ) (z : sphere (0 : ℂ) 1)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 1) z →L[ℝ] ℝ) :
    classicalPrincipalSymbol 1 (circleLift t) z ξ =
      ((1 + t : ℝ) : ℂ) * ξ (circleRotationField z) := by
  rw [circleLift_eq, classicalPrincipalSymbol_add_of_mem_sub_one
      two_smul_id_mem_classicalPseudodifferentialOperators,
    ← circleQuantization, classicalPrincipalSymbol_circleQuantization]

/-- **The lift starts at the prescribed operator:** at `t = 0` it is `P₀ = D + 2 Id`. -/
theorem circleLift_zero : circleLift 0 = circleInitial :=
  add_sub_cancel_left _ _

/-- **Without the correction the path starts at the wrong operator:** `Q(a_0) = D` is not
`P₀ = D + 2 Id`, although both have the principal symbol `a_0`. On the constant function `1`,
`D 1 = 0` while `P₀ 1 = 2`. -/
theorem circleQuantization_zero_ne_circleInitial : circleQuantization 0 ≠ circleInitial := by
  intro h
  have h₁ := congrArg (fun P ↦ P (mode 0) (⟨1, by simp⟩ : sphere (0 : ℂ) 1)) h
  simp only [circleQuantization, circleInitial, LinearMap.smul_apply, LinearMap.add_apply,
    circleD_mode, LinearMap.id_apply] at h₁
  simp at h₁

end TauCeti.CircleLiftExample

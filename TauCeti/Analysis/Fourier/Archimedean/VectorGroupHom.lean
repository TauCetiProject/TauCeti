/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.UnitaryAddChar
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Continuous homomorphisms from a real vector space to a torus

Let `E` be a real topological vector space, written multiplicatively as `Multiplicative E` so that
it can be the source of a continuous homomorphism into the multiplicative circle. Every continuous
homomorphism `φ : E → 𝕋` is `x ↦ Circle.exp (ℓ x)` for exactly one real linear form `ℓ`
(`ContinuousMonoidHom.existsUnique_apply_eq_circleExp`), and every continuous homomorphism
`φ : E → 𝕋^ι` into a torus is `x ↦ (Circle.exp (L x i))ᵢ` for exactly one real linear map
`L : E → ℝ^ι` (`ContinuousMonoidHom.existsUnique_apply_apply_eq_circleExp`). For `E = ℝⁿ` and
`ι = Fin m` these are the continuous homomorphisms `ℝⁿ → 𝕋^m`. No finiteness of dimension and no
continuity of `ℓ` is involved: when `E` is finite-dimensional, `ℓ` is automatically continuous.

The linear form is the one `AddChar.exists_linearMap_eq_exp_mul_I` attaches to `φ`, read as a
unitary character of `E`; it is unique because a linear form is determined by its exponentials
(`LinearMap.ext_circleExp`).

## References

* N. Bourbaki, *General Topology*, Chapter VII, §2 (continuous homomorphisms of `ℝⁿ` and its
  quotient groups).
-/

public section

namespace ContinuousMonoidHom

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- **Continuous homomorphisms from a real vector space to the circle.** Every continuous
homomorphism `φ` from a real topological vector space `E`, written multiplicatively, to the
circle is `x ↦ Circle.exp (ℓ x)` for exactly one real linear form `ℓ` on `E`. -/
theorem existsUnique_apply_eq_circleExp (φ : Multiplicative E →ₜ* Circle) :
    ∃! ℓ : E →ₗ[ℝ] ℝ, ∀ x, φ (.ofAdd x) = Circle.exp (ℓ x) := by
  -- `φ` as a unitary additive character of `E`.
  let χ : AddChar E ℂ :=
    { toFun x := φ (.ofAdd x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' x y := by simp [ofAdd_add] }
  obtain ⟨ℓ, hℓ⟩ := χ.exists_linearMap_eq_exp_mul_I
    (continuous_subtypeVal.comp (φ.continuous.comp continuous_ofAdd)) fun _ ↦ Circle.norm_coe _
  have hφ (x : E) : φ (.ofAdd x) = Circle.exp (ℓ x) :=
    Circle.ext ((hℓ x).trans (Circle.coe_exp _).symm)
  exact ⟨ℓ, hφ, fun ℓ' hℓ' ↦ LinearMap.ext_circleExp fun x ↦ (hℓ' x).symm.trans (hφ x)⟩

/-- **Continuous homomorphisms from a real vector space to a torus.** Every continuous
homomorphism `φ` from a real topological vector space `E`, written multiplicatively, to the
torus `ι → Circle` is `x ↦ (Circle.exp (L x i))ᵢ` for exactly one real linear map
`L : E → (ι → ℝ)`. For `E = ℝⁿ` and `ι = Fin m` these are the continuous homomorphisms
`ℝⁿ → 𝕋^m`. -/
theorem existsUnique_apply_apply_eq_circleExp {ι : Type*}
    (φ : Multiplicative E →ₜ* (ι → Circle)) :
    ∃! L : E →ₗ[ℝ] ι → ℝ, ∀ x i, φ (.ofAdd x) i = Circle.exp (L x i) := by
  choose ℓ hℓ using fun i ↦ ((proj i).comp φ).existsUnique_apply_eq_circleExp.exists
  refine ⟨LinearMap.pi ℓ, fun x i ↦ by simpa using hℓ i x, fun L hL ↦ ?_⟩
  have hi (i : ι) : (LinearMap.proj i).comp L = ℓ i :=
    LinearMap.ext_circleExp fun x ↦ by simpa [hL] using hℓ i x
  exact LinearMap.ext fun x ↦ funext fun i ↦ LinearMap.congr_fun (hi i) x

end ContinuousMonoidHom

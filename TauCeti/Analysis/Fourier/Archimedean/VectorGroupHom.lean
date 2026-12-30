/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Analysis.Fourier.Archimedean.PontryaginDual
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

Restricted to the line through `x`, `φ` is a continuous character of `ℝ`, hence of the form
`t ↦ Circle.exp (t * s x)` (`Real.exists_eq_mulShift_fourierChar`). The exponent `s x` is unique
(`Circle.eq_of_forall_exp_mul_eq`), and uniqueness makes `s` real linear. Consequently two linear
forms with the same exponentials are equal (`LinearMap.ext_circleExp`).

## References

* N. Bourbaki, *General Topology*, Chapter VII, §1.
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis I*, §9.
-/

public section

open Real

namespace Circle

/-- **Exponents of one-parameter subgroups of the circle are unique.** If
`Circle.exp (t * a) = Circle.exp (t * b)` for every real `t`, then `a = b`. -/
theorem eq_of_forall_exp_mul_eq {a b : ℝ} (h : ∀ t : ℝ, exp (t * a) = exp (t * b)) : a = b := by
  by_contra hab
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  -- At `t = π / (a - b)` the two exponents differ by `π`, and `Circle.exp π ≠ 1`.
  have hπ : exp π = 1 := by
    have ht := h (π / (a - b))
    rwa [← div_eq_one, ← exp_sub, ← mul_sub, div_mul_cancel₀ _ hd] at ht
  obtain ⟨n, hn⟩ := exp_eq_one.mp hπ
  have h2 : ((2 * n - 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
  have h3 : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast (mul_eq_zero.mp h2).resolve_right pi_ne_zero
  omega

end Circle

namespace LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Real linear forms are determined by their exponentials.** Two real linear forms `ℓ` and
`ℓ'` with `Circle.exp (ℓ x) = Circle.exp (ℓ' x)` for every `x` are equal. -/
theorem ext_circleExp {ℓ ℓ' : E →ₗ[ℝ] ℝ} (h : ∀ x, Circle.exp (ℓ x) = Circle.exp (ℓ' x)) :
    ℓ = ℓ' :=
  ext fun x ↦ Circle.eq_of_forall_exp_mul_eq fun t ↦ by
    simpa only [map_smul, smul_eq_mul] using h (t • x)

end LinearMap

namespace ContinuousMonoidHom

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- **Continuous homomorphisms from a real vector space to the circle.** Every continuous
homomorphism `φ` from a real topological vector space `E`, written multiplicatively, to the
circle is `x ↦ Circle.exp (ℓ x)` for exactly one real linear form `ℓ` on `E`. -/
theorem existsUnique_apply_eq_circleExp (φ : Multiplicative E →ₜ* Circle) :
    ∃! ℓ : E →ₗ[ℝ] ℝ, ∀ x, φ (.ofAdd x) = Circle.exp (ℓ x) := by
  -- Along the line through `x`, `φ` is a continuous character `t ↦ Circle.exp (t * s x)` of `ℝ`.
  have hline (x : E) : ∃ c : ℝ, ∀ t : ℝ, φ (.ofAdd (t • x)) = Circle.exp (t * c) := by
    let χ : AddChar ℝ Circle :=
      { toFun t := φ (.ofAdd (t • x))
        map_zero_eq_one' := by simp
        map_add_eq_mul' s t := by simp [add_smul, ofAdd_add] }
    obtain ⟨a, ha⟩ := Real.exists_eq_mulShift_fourierChar (χ := χ)
      (φ.continuous.comp (continuous_ofAdd.comp (continuous_id.smul continuous_const)))
    refine ⟨2 * π * a, fun t ↦ ?_⟩
    have ht := DFunLike.congr_fun ha t
    rw [AddChar.mulShift_apply, Real.fourierChar_apply'] at ht
    -- `χ t` is `φ (.ofAdd (t • x))` by the definition of `χ`.
    rw [show t * (2 * π * a) = 2 * π * (a * t) by ring, ← ht]
    rfl
  choose s hs using hline
  -- The exponent along each line is unique, which makes `s` linear.
  have huniq {x : E} {c : ℝ} (h : ∀ t : ℝ, φ (.ofAdd (t • x)) = Circle.exp (t * c)) : s x = c :=
    Circle.eq_of_forall_exp_mul_eq fun t ↦ (hs x t).symm.trans (h t)
  let ℓ : E →ₗ[ℝ] ℝ :=
    { toFun := s
      map_add' x y := huniq fun t ↦ by
        rw [smul_add, ofAdd_add, map_mul, hs, hs, ← Circle.exp_add, mul_add]
      map_smul' c x := huniq fun t ↦ by
        rw [smul_smul, hs, RingHom.id_apply, smul_eq_mul, mul_assoc] }
  have hℓ (x : E) : φ (.ofAdd x) = Circle.exp (ℓ x) := by simpa [ℓ] using hs x 1
  exact ⟨ℓ, hℓ, fun ℓ' hℓ' ↦ LinearMap.ext_circleExp fun x ↦ (hℓ' x).symm.trans (hℓ x)⟩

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

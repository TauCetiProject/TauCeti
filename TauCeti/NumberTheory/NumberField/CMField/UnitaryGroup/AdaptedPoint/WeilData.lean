/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm

/-!
# Adapted points from Weil data

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`. Adapted
points exist (`TauCeti.IsotropicSplitting.exists_isAdapted`) once there are integral finite adeles
`c` and `ε` with `conj c · c = -1` and `ε + conj ε = 1`. When the CM field `E` contains primitive
fourth and seventh roots of unity, `c` is supplied by
`NumberField.IsCMField.exists_star_mul_self_eq_neg_one`, and Weil data `W` of `E` supply `ε` as the
image of their trace-one element (`TauCeti.WeilData.traceOne`). So adapted points exist for every
`t ∈ GL_p(𝔸)`, with no constants to choose.

## Main results

* `TauCeti.IsotropicSplitting.exists_isAdapted_of_isPrimitiveRoot`: adapted points, with their
  frame data and integral constants, exist for Weil data with primitive fourth and seventh roots
  of unity.

## References

Ported from the construction of adapted points in `src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)

include W in
/-- **Adapted points exist** for a CM field with Weil data containing primitive fourth and seventh
roots of unity: for every `t ∈ GL_p(𝔸)` there are integral finite adeles `c` and `ε` with
`conj c · c = -1` and `ε + conj ε = 1`, a point `γ ∈ G(s)` adapted to `t` and a bijection
`e : (p ⊕ p) ⊕ n₀ ≃ n` such that `s ∘ e` is the sign vector of `H_p ⊕ V₀` and the matrix of `γ`
with columns reordered by `e` is `(x⁻¹ l (t⁻¹)*, x⁻¹ k t, x⁻¹ ι x₀) · diag(x_H, 1)`, with `x_H`
the adelic frame of the hyperbolic space `H_p` of `c` and `ε`. -/
theorem exists_isAdapted_of_isPrimitiveRoot {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    ∃ (c ε : 𝔸ᶠ[E]) (hc : star c * c = -1) (hε : ε + star ε = 1),
      c ∈ IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E ∧
      ε ∈ IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E ∧
      ∃ γ : adelicUnitaryGroup E s, D.IsAdapted γ t ∧
      ∃ e : (p ⊕ p) ⊕ n₀ ≃ n, s ∘ e = Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀ ∧
        (D.adelicFramesAt 1 t).1 *
            fromBlocks (FramedHermitianSpace.hyperbolic p hc hε).frame.1 0 0
              (1 : Matrix n₀ n₀ (InfiniteAdeleRing E)) =
          (γ.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e ∧
        (D.adelicFramesAt 1 t).2 *
            fromBlocks (FramedHermitianSpace.hyperbolic p hc hε).frame.2 0 0
              (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) =
          (γ.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e := by
  obtain ⟨ν, hν⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  have hε : algebraMap E 𝔸ᶠ[E] W.traceOne + star (algebraMap E 𝔸ᶠ[E] W.traceOne) = 1 := by
    rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one]
  have hνO := (ν : IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E).property
  exact ⟨_, _, _, hε, hνO, W.algebraMap_traceOne_mem_integralAdeles,
    D.exists_isAdapted (IsCMField.coe_star_mul_self_eq_neg_one hν) hε hνO
      W.algebraMap_traceOne_mem_integralAdeles t⟩

end TauCeti.IsotropicSplitting

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
import TauCeti.Analysis.InnerProductSpace.Reproducing

/-!
# Reproducing kernel spaces and separating feature maps

A feature map of a scalar kernel `K` on `X` is a map `φ` from `X` to a Hilbert space `E` with
`K(x, y) = ⟪φ x, φ y⟫`. If the vectors `φ x` separate the points of `E`, then `E`, with `v` read as
the function `x ↦ ⟪φ x, v⟫`, is a reproducing kernel Hilbert space with kernel `K`. Since a kernel
determines its space, every reproducing kernel Hilbert space with kernel `K` is isometric to `E`,
compatibly with the values of the functions. This describes the functions and the norm of a space
that is given only by its kernel.

## Main results

* `RKHS.exists_linearIsometryEquiv_apply_eq_inner`: the isometry `e` from a reproducing kernel
  Hilbert space onto the feature space, with `f x = ⟪φ x, e f⟫`.
-/

public section

open scoped InnerProductSpace

namespace RKHS

variable {𝕜 H E X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [RKHS 𝕜 H X 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- **A separating feature map gives a model of the space.** Let `φ : X → E` be a feature map of
the kernel of `H`, that is `K(x, y) = ⟪φ x, φ y⟫`, such that only `0` is orthogonal to all the
vectors `φ x`. Then there is a linear isometry `e` from `H` onto `E` with `f x = ⟪φ x, e f⟫` for
all `f` and `x`. -/
theorem exists_linearIsometryEquiv_apply_eq_inner {φ : X → E}
    (hφ : ∀ x y, kernel H x y 1 = ⟪φ x, φ y⟫_𝕜) (hsep : ∀ v, (∀ x, ⟪φ x, v⟫_𝕜 = 0) → v = 0) :
    ∃ e : H ≃ₗᵢ[𝕜] E, ∀ (f : H) (x : X), f x = ⟪φ x, e f⟫_𝕜 := by
  let : RKHS 𝕜 E X 𝕜 :=
    { coeCLM := ContinuousLinearMap.pi fun x ↦ innerSL 𝕜 (φ x)
      coeCLM_injective := fun v w hvw ↦ sub_eq_zero.1 <| hsep _ fun x ↦ by
        rw [inner_sub_right, sub_eq_zero]
        exact congrFun hvw x }
  -- The function of `v` is `x ↦ ⟪φ x, v⟫`, by the definition of the instance.
  have happly (v : E) (x : X) : v x = ⟪φ x, v⟫_𝕜 := rfl
  have hker (y : X) : kerFun E y 1 = φ y :=
    ext_inner_right 𝕜 fun v ↦ by rw [kerFun_one_inner, happly]
  have hK : kernel H = kernel E := by
    ext x y
    rw [hφ, ← kerFun_apply, hker, happly]
  exact ⟨equiv hK, fun f x ↦ by rw [← happly, coe_equiv]⟩

end RKHS

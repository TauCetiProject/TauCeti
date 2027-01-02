/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Decomposition
import TauCeti.LinearAlgebra.Trace.Submodule

/-!
# The Killing form on `𝔭` as a trace over `𝔭`

Let `θ` be an involutive automorphism of a finite-dimensional Lie algebra `L` over a field in which
`2` is invertible, with fixed subalgebra `𝔨` and `-1`-eigenspace `𝔭`. For `x, y ∈ 𝔭` the
endomorphism `ad x ∘ ad y` preserves `𝔨` and `𝔭`, because `[𝔭, 𝔭] ⊆ 𝔨` and `[𝔨, 𝔭] ⊆ 𝔭`. Its
trace over `𝔨` is the trace of `ad y ∘ ad x` over `𝔭`, so

`B(x, y) = tr_𝔭 (ad x ∘ ad y) + tr_𝔭 (ad y ∘ ad x)`

for the Killing form `B`. This is the identity behind the factor `1/2` in the Ricci curvature of a
symmetric space.

## Main definitions

* `LieEquiv.adAdCartanP`: the endomorphism `z ↦ ⁅x, ⁅y, z⁆⁆` of `𝔭`, for `x, y ∈ 𝔭`.

## Main results

* `LieEquiv.trace_adAdCartanP_add_trace_adAdCartanP`: the formula for the Killing form.
-/

public section

noncomputable section

open Module

namespace LieEquiv

section Ring

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (θ : L ≃ₗ⁅R⁆ L)

/-- The endomorphism `z ↦ ⁅x, ⁅y, z⁆⁆` of the `-1`-eigenspace `𝔭`, for `x, y ∈ 𝔭`. -/
def adAdCartanP (x y : θ.cartanP) : θ.cartanP →ₗ[R] θ.cartanP :=
  (LieAlgebra.ad R L x ∘ₗ LieAlgebra.ad R L y).restrict fun z hz ↦ by
    have h := neg_mem (lie_lie_mem_cartanP y.property hz x.property)
    rwa [lie_skew] at h

/-- `LieEquiv.adAdCartanP` is `z ↦ ⁅x, ⁅y, z⁆⁆`. -/
@[simp]
theorem coe_adAdCartanP_apply (x y z : θ.cartanP) :
    (θ.adAdCartanP x y z : L) = ⁅(x : L), ⁅(y : L), (z : L)⁆⁆ :=
  (rfl)

end Ring

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {θ : L ≃ₗ⁅K⁆ L}

/-- **The Killing form on `𝔭` as a trace over `𝔭`**: for an involution `θ` with `-1`-eigenspace `𝔭`
and `x, y ∈ 𝔭`, `tr_𝔭 (ad x ∘ ad y) + tr_𝔭 (ad y ∘ ad x) = B(x, y)`. -/
theorem trace_adAdCartanP_add_trace_adAdCartanP (h2 : IsUnit (2 : K)) (hθ : Function.Involutive θ)
    (x y : θ.cartanP) :
    LinearMap.trace K θ.cartanP (θ.adAdCartanP x y) +
      LinearMap.trace K θ.cartanP (θ.adAdCartanP y x) = killingForm K L x y := by
  -- `ad x` and `ad y` exchange `𝔨` and `𝔭`.
  have hkp (z : θ.cartanP) : ∀ w ∈ θ.toLieHom.fixedSubalgebra.toSubmodule,
      LieAlgebra.ad K L z w ∈ θ.cartanP := fun w hw ↦ by
    have h := neg_mem (lie_mem_cartanP hw z.property)
    rwa [lie_skew] at h
  have hpk (z : θ.cartanP) : ∀ w ∈ θ.cartanP,
      LieAlgebra.ad K L z w ∈ θ.toLieHom.fixedSubalgebra.toSubmodule := fun w hw ↦
    lie_mem_fixedSubalgebra_of_mem_cartanP z.property hw
  have hp : ∀ w ∈ θ.cartanP, (LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y) w ∈ θ.cartanP :=
    fun w hw ↦ hkp x _ (hpk y w hw)
  have hk : ∀ w ∈ θ.toLieHom.fixedSubalgebra.toSubmodule,
      (LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y) w ∈ θ.toLieHom.fixedSubalgebra.toSubmodule :=
    fun w hw ↦ hpk x _ (hkp y w hw)
  -- Over `𝔨` the restriction of `ad x ∘ ad y` is the composite of `ad y : 𝔨 → 𝔭` and
  -- `ad x : 𝔭 → 𝔨`, whose composite in the other order is `adAdCartanP y x`.
  have htrace : LinearMap.trace K θ.toLieHom.fixedSubalgebra.toSubmodule
      ((LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y).restrict hk) =
      LinearMap.trace K θ.cartanP (θ.adAdCartanP y x) := by
    rw [LinearMap.restrict_comp (hkp y) (hpk x), LinearMap.trace_comp_comm', adAdCartanP,
      LinearMap.restrict_comp (hpk x) (hkp y)]
  -- Over `𝔭` the restriction of `ad x ∘ ad y` is `adAdCartanP x y` by definition.
  rw [killingForm_apply_apply, LinearMap.trace_eq_trace_restrict_add_trace_restrict
    (θ.isCompl_fixedSubalgebra_cartanP h2 hθ).symm _ hp hk, htrace, adAdCartanP]

end LieEquiv

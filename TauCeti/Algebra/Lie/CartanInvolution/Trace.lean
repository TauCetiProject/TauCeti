/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Decomposition
import Mathlib.Algebra.DirectSum.LinearMap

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
  -- `𝔭` and `𝔨`, indexed by `Bool`.
  let N : Bool → Submodule K L := fun b ↦ cond b θ.cartanP θ.toLieHom.fixedSubalgebra.toSubmodule
  have hN : DirectSum.IsInternal N :=
    (DirectSum.isInternal_submodule_iff_isCompl N (i := true) (j := false) (by simp)
      (by ext b; cases b <;> simp)).2 (θ.isCompl_fixedSubalgebra_cartanP h2 hθ).symm
  -- `ad x` and `ad y` exchange `𝔨` and `𝔭`.
  have hkp (z : θ.cartanP) : ∀ w ∈ θ.toLieHom.fixedSubalgebra.toSubmodule,
      LieAlgebra.ad K L z w ∈ θ.cartanP := fun w hw ↦ by
    have h := neg_mem (lie_mem_cartanP hw z.property)
    rwa [lie_skew] at h
  have hpk (z : θ.cartanP) : ∀ w ∈ θ.cartanP,
      LieAlgebra.ad K L z w ∈ θ.toLieHom.fixedSubalgebra.toSubmodule := fun w hw ↦
    lie_mem_fixedSubalgebra_of_mem_cartanP z.property hw
  have hmaps : ∀ b, Set.MapsTo (LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y) (N b) (N b) := by
    rintro (_ | _) w hw
    · exact hpk x _ (hkp y w hw)
    · exact hkp x _ (hpk y w hw)
  -- Over `N true = 𝔭` the restriction of `ad x ∘ ad y` is `adAdCartanP x y` by definition.
  have htrue : LinearMap.trace K (N true)
      ((LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y).restrict (hmaps true)) =
      LinearMap.trace K θ.cartanP (θ.adAdCartanP x y) :=
    congrArg (LinearMap.trace K θ.cartanP) (LinearMap.ext fun _ ↦ Subtype.ext rfl)
  -- Over `N false = 𝔨` it is the composite of `ad y : 𝔨 → 𝔭` and `ad x : 𝔭 → 𝔨`, whose composite
  -- in the other order is `adAdCartanP y x`.
  have hfalse : LinearMap.trace K (N false)
      ((LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y).restrict (hmaps false)) =
      LinearMap.trace K θ.cartanP (θ.adAdCartanP y x) := by
    have hk : (LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y).restrict (hmaps false) =
        (LieAlgebra.ad K L x).restrict (hpk x) ∘ₗ (LieAlgebra.ad K L y).restrict (hkp y) :=
      LinearMap.ext fun _ ↦ Subtype.ext rfl
    have hp : (LieAlgebra.ad K L y).restrict (hkp y) ∘ₗ (LieAlgebra.ad K L x).restrict (hpk x) =
        θ.adAdCartanP y x :=
      LinearMap.ext fun _ ↦ Subtype.ext rfl
    exact (congrArg _ hk).trans ((LinearMap.trace_comp_comm' _ _).trans (congrArg _ hp))
  rw [killingForm_apply_apply, LinearMap.trace_eq_sum_trace_restrict hN hmaps, Fintype.sum_bool,
    htrue, hfalse]

end LieEquiv

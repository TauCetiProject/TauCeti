/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.QuasiENorm.Basic
import TauCeti.Analysis.Normed.MulAction

/-!
# The image of a quasi-norm under a linear map

Let `N` be a quasi-norm on `Y` and `ι : Y → X` a linear map. The *image* of `N` under `ι` is the
quasi-norm `x ↦ ⨅ y, ι y = x, N y` on `X` (`TauCeti.QuasiENorm.map`), which is `∞` off the range of
`ι`. For an injective `ι` it is `N`, transported to the range of `ι` and extended by `∞`
(`TauCeti.QuasiENorm.map_apply_of_injective`); for a surjective `ι` it is the quotient quasi-norm.
So a space `Y` that maps linearly to `X` can be handled through a second quasi-norm on `X` itself,
as in the real interpolation of the couple `(X, ι Y)`.

## Main definitions

* `TauCeti.QuasiENorm.map`: the image of a quasi-norm under a linear map.

## Main results

* `TauCeti.QuasiENorm.le_map_iff`, `TauCeti.QuasiENorm.le_mul_map_iff`,
  `TauCeti.QuasiENorm.map_lt_iff`: the characterization of the image as an infimum over the fibres
  of the linear map.
* `TauCeti.QuasiENorm.finiteSubmodule_map`: the space on which the image of `N` is finite is the
  image of the space on which `N` is finite.
* `TauCeti.QuasiENorm.K_map_le`: the quasi-triangle constant does not increase.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti.QuasiENorm

variable {𝕜 X Y : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y]
  [Module 𝕜 Y] (N : QuasiENorm 𝕜 Y) (ι : Y →ₗ[𝕜] X)

private theorem iInf_fibre_smul_le (c : 𝕜) (x : X) :
    ⨅ (y : Y) (_ : ι y = c • x), N y ≤ ‖c‖ₑ * ⨅ (y : Y) (_ : ι y = x), N y := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact (iInf₂_le (0 : Y) (by simp)).trans (by simp)
  simp only [ENNReal.mul_iInf_of_ne (eNorm_ne_zero.2 hc) eNorm_ne_top]
  refine le_iInf₂ fun y hy ↦ ?_
  rw [← N.map_smul_eq_mul]
  exact iInf₂_le _ (by rw [map_smul, hy])

private theorem iInf_fibre_add_le (x x' : X) :
    ⨅ (y : Y) (_ : ι y = x + x'), N y ≤
      N.K * ((⨅ (y : Y) (_ : ι y = x), N y) + ⨅ (y : Y) (_ : ι y = x'), N y) := by
  simp only [ENNReal.iInf_add, ENNReal.add_iInf,
    ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 N.K_pos.ne') ENNReal.coe_ne_top]
  refine le_iInf₂ fun y hy ↦ le_iInf₂ fun y' hy' ↦ ?_
  exact (iInf₂_le _ (by rw [map_add, hy, hy'])).trans (N.add_le _ _)

/-- The **image** of a quasi-norm `N` on `Y` under a linear map `ι : Y → X`: the quasi-norm
`x ↦ ⨅ y, ι y = x, N y` on `X`. It takes the value `∞` off the range of `ι`. -/
def map : QuasiENorm 𝕜 X where
  toFun x := ⨅ (y : Y) (_ : ι y = x), N y
  map_smul' := map_smul_eq_eNorm_mul_of_le (f := fun x ↦ ⨅ (y : Y) (_ : ι y = x), N y)
    (N.iInf_fibre_smul_le ι)
  exists_add_le' := ⟨N.K, N.iInf_fibre_add_le ι⟩

theorem map_apply (x : X) : N.map ι x = ⨅ (y : Y) (_ : ι y = x), N y :=
  (rfl)

variable {N ι} {x : X} {r : ℝ≥0∞}

theorem le_map_iff : r ≤ N.map ι x ↔ ∀ y, ι y = x → r ≤ N y := by
  rw [map_apply, le_iInf₂_iff]

theorem map_lt_iff : N.map ι x < r ↔ ∃ y, ι y = x ∧ N y < r := by
  simp only [map_apply, iInf_lt_iff, exists_prop]

/-- The characterization of the image quasi-norm, for a multiple of it: a bound by `c * N.map ι x`
can be checked on the fibre over `x`. -/
theorem le_mul_map_iff {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) :
    r ≤ c * N.map ι x ↔ ∀ y, ι y = x → r ≤ c * N y := by
  simp only [map_apply, ENNReal.mul_iInf_of_ne hc₀ hc, le_iInf_iff]

variable (N ι)

/-- The image quasi-norm of `ι y` is at most the quasi-norm of `y`. -/
theorem map_apply_le (y : Y) : N.map ι (ι y) ≤ N y :=
  le_map_iff.1 le_rfl y rfl

/-- For an injective linear map the image quasi-norm of `ι y` is the quasi-norm of `y`. -/
@[simp]
theorem map_apply_of_injective (hι : Function.Injective ι) (y : Y) : N.map ι (ι y) = N y :=
  le_antisymm (N.map_apply_le ι y) (le_map_iff.2 fun _ h ↦ (congrArg N (hι h)).ge)

/-- The image quasi-norm is `∞` off the range of the linear map. -/
@[simp]
theorem map_apply_of_notMem_range (hx : x ∉ Set.range ι) : N.map ι x = ∞ :=
  top_le_iff.1 <| le_map_iff.2 fun y hy ↦ (hx ⟨y, hy⟩).elim

/-- The image of a quasi-norm under the identity map is the quasi-norm itself. -/
@[simp]
theorem map_id : N.map LinearMap.id = N :=
  ext fun y ↦ N.map_apply_of_injective LinearMap.id Function.injective_id y

/-- The elements of finite image quasi-norm are the images of the elements of finite quasi-norm. -/
@[simp]
theorem finiteSubmodule_map : (N.map ι).finiteSubmodule = N.finiteSubmodule.map ι := by
  ext x
  simp only [mem_finiteSubmodule, map_lt_iff, Submodule.mem_map, and_comm]

/-- The quasi-triangle constant of the image of `N` is at most that of `N`. -/
theorem K_map_le : (N.map ι).K ≤ N.K :=
  ENNReal.coe_le_coe.1 <|
    (N.map ι).K_le (by exact_mod_cast N.one_le_K) (N.iInf_fibre_add_le ι)

end TauCeti.QuasiENorm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Continuous linear maps with values in a space included in another

Let `ι : Y → Z` be an injective linear map from a seminormed module, for example the inclusion of a
normed space `Y` of functions or distributions in the space `Z` of all of them; `Z` needs no
topology. A linear map
`f : X → Z` such that every `f x` is `ι y` for some `y` with `‖y‖ ≤ C ‖x‖` factors through a
continuous linear map `X → Y`. It is `LinearMap.mkContinuousCodRestrictOfInjective`, the continuous
version of `LinearMap.codRestrictOfInjective`. It is the only continuous linear map whose composite
with `ι` is `f` (`LinearMap.mkContinuousCodRestrictOfInjective_comp`,
`LinearMap.eq_mkContinuousCodRestrictOfInjective`), and it satisfies the same bound
(`LinearMap.norm_mkContinuousCodRestrictOfInjective_apply_le`), so that its operator norm is at most
`C` (`LinearMap.norm_mkContinuousCodRestrictOfInjective_le`).
-/

public section

noncomputable section

namespace LinearMap

variable {R X Y Z : Type*} [CommRing R] [SeminormedAddCommGroup X] [Module R X]
  [SeminormedAddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
  (f : X →ₗ[R] Z) (ι : Y →ₗ[R] Z) (hι : Function.Injective ι)
  (h : ∃ C : ℝ, ∀ x, ∃ y, ι y = f x ∧ ‖y‖ ≤ C * ‖x‖)

/-- The continuous linear map `X → Y` through which a linear map `f : X → Z` factors, when
`ι : Y → Z` is an injective linear map and every `f x` is `ι y` for some `y` with `‖y‖ ≤ C ‖x‖`. -/
def mkContinuousCodRestrictOfInjective : X →L[R] Y :=
  (f.codRestrictOfInjective ι hι fun x ↦
    mem_range.2 ((h.choose_spec x).imp fun _ hy ↦ hy.1)).mkContinuousOfExistsBound <|
      h.imp fun C hC x ↦ by
        obtain ⟨y, hy, hyC⟩ := hC x
        rwa [← hι (hy.trans (codRestrictOfInjective_comp_apply f ι hι _ x).symm)]

/-- Applying `ι` after the factored map gives `f`. -/
@[simp]
theorem mkContinuousCodRestrictOfInjective_comp_apply (x : X) :
    ι (f.mkContinuousCodRestrictOfInjective ι hι h x) = f x := by
  rw [mkContinuousCodRestrictOfInjective, mkContinuousOfExistsBound_apply,
    codRestrictOfInjective_comp_apply]

/-- The composite of `ι` with the factored map is `f`. -/
@[simp]
theorem mkContinuousCodRestrictOfInjective_comp :
    ι ∘ₗ (f.mkContinuousCodRestrictOfInjective ι hι h : X →ₗ[R] Y) = f :=
  LinearMap.ext (f.mkContinuousCodRestrictOfInjective_comp_apply ι hι h)

/-- The factorization of `f` through `ι` is unique. -/
theorem eq_mkContinuousCodRestrictOfInjective (g : X →L[R] Y) (hg : ∀ x, ι (g x) = f x) :
    g = f.mkContinuousCodRestrictOfInjective ι hι h :=
  ContinuousLinearMap.ext fun x ↦
    hι ((hg x).trans (f.mkContinuousCodRestrictOfInjective_comp_apply ι hι h x).symm)

/-- If every `f x` is `ι y` for some `y` with `‖y‖ ≤ C ‖x‖`, then the continuous linear map through
which `f` factors has the same bound. -/
theorem norm_mkContinuousCodRestrictOfInjective_apply_le {C : ℝ}
    (hC : ∀ x, ∃ y, ι y = f x ∧ ‖y‖ ≤ C * ‖x‖) (x : X) :
    ‖f.mkContinuousCodRestrictOfInjective ι hι ⟨C, hC⟩ x‖ ≤ C * ‖x‖ := by
  obtain ⟨y, hy, hyC⟩ := hC x
  rwa [← hι (hy.trans (f.mkContinuousCodRestrictOfInjective_comp_apply ι hι ⟨C, hC⟩ x).symm)]

/-- If every `f x` is `ι y` for some `y` with `‖y‖ ≤ C ‖x‖`, where `0 ≤ C`, then the continuous
linear map through which `f` factors has operator norm at most `C`. -/
theorem norm_mkContinuousCodRestrictOfInjective_le {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [AddCommGroup Z] [Module 𝕜 Z] (f : X →ₗ[𝕜] Z) (ι : Y →ₗ[𝕜] Z) (hι : Function.Injective ι)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x, ∃ y, ι y = f x ∧ ‖y‖ ≤ C * ‖x‖) :
    ‖f.mkContinuousCodRestrictOfInjective ι hι ⟨C, hC⟩‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC₀
    (f.norm_mkContinuousCodRestrictOfInjective_apply_le ι hι hC)

end LinearMap

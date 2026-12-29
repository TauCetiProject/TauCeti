/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Curves in a closed interval

A differentiable curve `β : ℝ → [a, b]` in the manifold with boundary `[a, b]` has, at every
parameter, a derivative `mfderiv β s` between one-dimensional tangent spaces. It sends the unit
vector of `ℝ` to the ordinary derivative of `β`, read in `ℝ`, times the unit tangent vector `1` of
the interval (`TauCeti.mfderiv_Icc_apply_one_eq_deriv_smul`), also at the endpoints, where the
preferred chart of the interval is a reflection. Likewise a differentiable map `g : [a, b] → [c, d]`
between closed intervals sends the unit tangent vector `1` of `[a, b]` to the derivative of `g`
within `[a, b]`, read in `ℝ`, times the unit tangent vector `1` of `[c, d]`
(`TauCeti.mfderiv_Icc_Icc_apply_one_eq_derivWithin_smul`). That derivative is nonnegative for a
monotone map (`Monotone.derivWithin_projIcc_nonneg`) and is `-1` for the reflection of the unit
interval (`unitInterval.derivWithin_symm_projIcc`). The derivative of a curve vanishes
wherever the curve meets an endpoint, since such a parameter is an extremum of `β`
(`TauCeti.deriv_coe_eq_zero_of_coe_notMem_Ioo`). In particular a curve that sits at `a` before a
parameter `s₀` and at `b` after a parameter `s₁` has derivative `0` outside `(s₀, s₁)`
(`TauCeti.deriv_coe_eq_zero_of_notMem_Ioo`).

Such curves reparametrize the time of a diffeotopy, as for the continuation maps of Floer theory,
where a cutoff `β` runs from `0` to `1`: the chain rule through `β` then reads the time derivative
of the diffeotopy against `β'`.
-/

public section

noncomputable section

open Set
open scoped Manifold

namespace TauCeti

variable {a b : ℝ} [hab : Fact (a < b)]

/-- The derivative of a curve `β` in `[a, b]` sends the unit vector of `ℝ` to the derivative of
`β`, read in `ℝ`, times the unit tangent vector `1` of the interval, including at the endpoints. -/
theorem mfderiv_Icc_apply_one_eq_deriv_smul {β : ℝ → Icc a b} {s : ℝ}
    (hβ : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) β s) :
    mfderiv 𝓘(ℝ) (𝓡∂ 1) β s 1 =
      deriv (fun σ ↦ (β σ : ℝ)) s • (1 : TangentSpace (𝓡∂ 1) (β s)) := by
  -- Compare both sides after the injective derivative of the inclusion `[a, b] → ℝ`.
  obtain ⟨e, he⟩ := isInvertible_mfderiv_subtypeVal_Icc (β s)
  refine e.injective ?_
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) (β s) :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  rw [← e.coe_coe, map_smul, he, ← mfderiv_comp_apply (hg := hval) (hf := hβ),
    mfderiv_subtypeVal_Icc_one]
  have hd : HasDerivAt (Subtype.val ∘ β) (deriv (fun σ ↦ (β σ : ℝ)) s) s :=
    (mdifferentiableAt_iff_differentiableAt.1 (hval.comp s hβ)).hasDerivAt
  rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv]
  -- The tangent space of `ℝ` is `ℝ` by definition, where `c • 1 = c * 1`.
  exact (one_smul ℝ _).trans (mul_one (deriv (fun σ ↦ (β σ : ℝ)) s)).symm

/-- The derivative of a map `g : [a, b] → [c, d]` between closed intervals sends the unit tangent
vector `1` of `[a, b]` to the derivative of `g` within `[a, b]`, read in `ℝ` and extended to `ℝ`
through the projection onto `[a, b]`, times the unit tangent vector `1` of `[c, d]`. This holds
also at the endpoints, where the derivative within `[a, b]` is one-sided. -/
theorem mfderiv_Icc_Icc_apply_one_eq_derivWithin_smul {c d : ℝ} [Fact (c < d)]
    {g : Icc a b → Icc c d} {x : Icc a b} (hg : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) g x) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) g x 1 =
      derivWithin (fun t ↦ (g (projIcc a b hab.out.le t) : ℝ)) (Icc a b) x •
        (1 : TangentSpace (𝓡∂ 1) (g x)) := by
  -- Compare both sides after the injective derivative of the inclusion `[c, d] → ℝ`.
  obtain ⟨e, he⟩ := isInvertible_mfderiv_subtypeVal_Icc (g x)
  refine e.injective ?_
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc c d → ℝ) (g x) :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  rw [← e.coe_coe, map_smul, he, ← mfderiv_comp_apply (hg := hval) (hf := hg),
    mfderiv_subtypeVal_Icc_one, ← mfderivWithin_comp_projIcc_one, mfderivWithin_eq_fderivWithin]
  -- `derivWithin` is `fderivWithin` applied to `1`, and the tangent space of `ℝ` is `ℝ` by
  -- definition, where `r • 1 = r * 1`.
  exact (mul_one (derivWithin (fun t ↦ (g (projIcc a b hab.out.le t) : ℝ)) (Icc a b) x)).symm

/-- The derivative within `[a, b]`, read in `ℝ`, of a monotone map `g : [a, b] → [c, d]` between
closed intervals is nonnegative. -/
theorem _root_.Monotone.derivWithin_projIcc_nonneg {c d : ℝ} {g : Icc a b → Icc c d}
    (hg : Monotone g) (x : ℝ) :
    0 ≤ derivWithin (fun t ↦ (g (projIcc a b hab.out.le t) : ℝ)) (Icc a b) x :=
  (((Subtype.val_monotone _).comp (hg.comp (monotone_projIcc _))).monotoneOn
    _).derivWithin_nonneg

/-- The derivative within `[0, 1]`, read in `ℝ`, of the reflection `t ↦ 1 - t` of the unit interval
is `-1`, also at the endpoints. -/
theorem _root_.unitInterval.derivWithin_symm_projIcc (t : unitInterval) :
    derivWithin (fun r ↦ (unitInterval.symm (projIcc 0 1 zero_le_one r) : ℝ)) (Icc 0 1) t = -1 := by
  have heq : EqOn (fun r ↦ (unitInterval.symm (projIcc 0 1 zero_le_one r) : ℝ))
      (fun r ↦ 1 - r) (Icc 0 1) := fun r hr ↦ by
    simp only [unitInterval.coe_symm_eq, projIcc_of_mem zero_le_one hr]
  rw [derivWithin_congr heq (heq t.property)]
  exact ((hasDerivAt_id (t : ℝ)).const_sub 1).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t t.property)

omit hab in
/-- The derivative, read in `ℝ`, of a curve `β` in `[a, b]` vanishes where `β` meets an endpoint:
such a parameter is an extremum of `β`. -/
theorem deriv_coe_eq_zero_of_coe_notMem_Ioo (β : ℝ → Icc a b) {s : ℝ}
    (hs : (β s : ℝ) ∉ Ioo a b) : deriv (fun σ ↦ (β σ : ℝ)) s = 0 := by
  have hb := (β s).property
  rcases eq_or_lt_of_le hb.1 with h | h
  · exact IsLocalMin.deriv_eq_zero
      (.of_forall fun σ ↦ (le_of_eq h.symm).trans (β σ).property.1)
  · have h' : (β s : ℝ) = b := le_antisymm hb.2 (not_lt.1 fun h' ↦ hs ⟨h, h'⟩)
    exact IsLocalMax.deriv_eq_zero
      (.of_forall fun σ ↦ (β σ).property.2.trans (le_of_eq h'.symm))

omit hab in
/-- A curve `β` in `[a, b]` that sits at `a` for `s ≤ s₀` and at `b` for `s ≥ s₁`, such as a cutoff
running from one end of the interval to the other, has derivative `0`, read in `ℝ`, outside
`(s₀, s₁)`. -/
theorem deriv_coe_eq_zero_of_notMem_Ioo {β : ℝ → Icc a b} {s₀ s₁ : ℝ}
    (hβ₀ : ∀ s ≤ s₀, (β s : ℝ) = a) (hβ₁ : ∀ s ≥ s₁, (β s : ℝ) = b) {s : ℝ}
    (hs : s ∉ Ioo s₀ s₁) : deriv (fun σ ↦ (β σ : ℝ)) s = 0 := by
  refine deriv_coe_eq_zero_of_coe_notMem_Ioo β ?_
  rcases le_or_gt s s₀ with hs₀ | hs₀
  · simp [hβ₀ s hs₀]
  · simp [hβ₁ s (not_lt.1 fun hs₁ ↦ hs ⟨hs₀, hs₁⟩)]

end TauCeti

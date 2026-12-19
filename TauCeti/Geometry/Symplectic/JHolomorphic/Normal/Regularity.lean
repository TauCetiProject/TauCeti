/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Regularity.Differentiable
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Model
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Differentiable pseudoholomorphic curves of the linear normal model are `C¹`

The almost complex structure `J_N = TauCeti.normalModelStructure ν μ` on `ℂ × ℂ` is the linear
model of the normal bundle of a pseudoholomorphic curve, determined by the real Cauchy–Riemann
operator `D s = \bar∂s + ν s + μ \bar s`. A map `u = (f, v)` from a planar domain is
`J_N`-holomorphic at a point exactly when `f` is complex differentiable and `v` is real
differentiable there with `\bar∂v + \overline{f'} (ν(f) v + μ(f) \bar v) = 0`
(`TauCeti.isJHolomorphicAt_prodMk_normalModelStructure_iff`).

Pseudoholomorphicity at every point of an open set `Ω` only asks for the derivative of `u` to
exist pointwise. This file shows that for Hölder continuous `ν` and `μ` this already makes `u` of
class `C¹` on `Ω` (`TauCeti.IsJHolomorphicOn.contDiffOn_one_of_normalModelStructure`). The base
component `f` is holomorphic, and the fibre component `v` solves the linear equation
`\bar∂v + a v + b \bar v = 0` at every point, with `a = \overline{f'} ν(f)` and
`b = \overline{f'} μ(f)` Hölder on the compact subsets of `Ω`
(`TauCeti.exists_holderOnWith_conj_deriv_mul_comp`); such pointwise solutions are `C¹`
(`TauCeti.contDiffOn_one_of_differentiableAt_of_linear_of_holderOnWith`). So statements about
`C¹` pseudoholomorphic discs of `J_N` apply to every disc that is pseudoholomorphic pointwise.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918 (the linear normal model of a pseudoholomorphic curve).
-/

public section

noncomputable section

open Complex Set TopologicalSpace
open scoped NNReal ComplexConjugate

namespace TauCeti

/-- **Differentiable `J_N`-holomorphic curves are `C¹`.** Let `ν` and `μ` be `α`-Hölder on the
compact subsets of a set `U ⊆ ℂ`, for some `α > 0`, and let `u : ℂ → ℂ × ℂ` be pseudoholomorphic
on an open set `Ω`, for the standard structure on the source and the normal model structure
`J_N = normalModelStructure ν μ` on the target, with base component in `U`. Then `u` is of
class `C¹` on `Ω`. Only the pointwise existence of the derivative of `u` is assumed. -/
theorem IsJHolomorphicOn.contDiffOn_one_of_normalModelStructure {ν μ : ℂ → ℂ} {U : Set ℂ}
    {α : ℝ≥0} (hα : 0 < α) (hν : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α ν K)
    (hμ : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α μ K) {u : ℂ → ℂ × ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω)
    (hu : IsJHolomorphicOn (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (normalModelStructure ν μ) u Ω)
    (hU : MapsTo (fun t ↦ (u t).1) Ω U) :
    ContDiffOn ℝ 1 u Ω := by
  set f : ℂ → ℂ := fun t ↦ (u t).1
  set v : ℂ → ℂ := fun t ↦ (u t).2
  have hat (t : ℂ) (ht : t ∈ Ω) := (isJHolomorphicAt_prodMk_normalModelStructure_iff
    (f := f) (v := v)).1 ((hΩ.isJHolomorphicOn_iff.1 hu) t ht)
  have hf : DifferentiableOn ℂ f Ω := fun t ht ↦ (hat t ht).1.differentiableWithinAt
  have hv := contDiffOn_one_of_differentiableAt_of_linear_of_holderOnWith (Ω := ⟨Ω, hΩ⟩)
    (a := fun t ↦ conj (deriv f t) * ν (f t)) (b := fun t ↦ conj (deriv f t) * μ (f t))
    (lt_min hα one_pos) (fun t ht ↦ (hat t ht).2.1)
    (fun t ht ↦ by linear_combination (hat t ht).2.2)
    (fun _ hKΩ hK ↦ exists_holderOnWith_conj_deriv_mul_comp hΩ hf hα hν hKΩ hK (hU.mono_left hKΩ))
    (fun _ hKΩ hK ↦ exists_holderOnWith_conj_deriv_mul_comp hΩ hf hα hμ hKΩ hK (hU.mono_left hKΩ))
  exact ((hf.contDiffOn hΩ).restrict_scalars ℝ).prodMk hv.1

end TauCeti

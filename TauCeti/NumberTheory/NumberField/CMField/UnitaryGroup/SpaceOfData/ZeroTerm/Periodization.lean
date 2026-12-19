/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Slice
import TauCeti.Topology.Algebra.InfiniteSum.Automorphize

/-!
# Theta expansion on the adelic quotient

Periodizing the core theta values of the slices gives the theta function of the translated
datum. Continuity on the quotient makes these periodized values measurable. This allows
integration over a fundamental domain in the formula for the exchanged zero term.

## References

`automorphize_apply_slice` restates the theta expansion step in the private theorem
`New.Space.Splitting.symm_zeroTerm_eq_integral` in `src/Lib/Weil/DualPair/MixedModel.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
(Apache 2.0, descended from https://github.com/lsernau/grh-lean). The expansion uses
`New.Space.Splitting.hasSum_theta_slice` via `hasSum_apply_slice_rationalVectors`.
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel WeilData

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- At the class of `a`, the periodized core theta values of the slices are given by
`∑_γ θ₀(f[γ + a])` over rational vectors `γ`. This sum equals the theta value of the
Heisenberg translate of `f` by `l a`. -/
theorem automorphize_apply_slice (f : W.spaceOfData s)
    (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    QuotientAddGroup.automorphize
      (Γ := (FramedHermitianSpace.standard E p).rationalVectors.range)
      (fun x ↦ θ₀ (D.slice W μ θ θ₀ x f)) (QuotientAddGroup.mk a) =
        θ (W.dataHeisenbergRep s (D.lVec a) f) := by
  have hT := D.isMixedLaw_slice W μ hθ hθ₀
  rw [QuotientAddGroup.automorphize_mk]
  apply HasSum.tsum_eq
  refine ((AddMonoidHom.ofInjective (FramedHermitianSpace.standard E p).rationalVectors_injective
    ).toEquiv.trans (AddSubgroup.equivOp _)).hasSum_iff.1 ?_
  convert D.hasSum_apply_slice_rationalVectors W μ hθ h₄ h₇ hθ₀
      (W.dataHeisenbergRep s (D.lVec a) f) using 2 with ξ
  simp only [Function.comp_apply, Equiv.trans_apply, AddSubgroup.vadd_def,
      AddSubgroup.equivOp_apply_coe, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      AddMonoidHom.ofInjective_apply, op_vadd_eq_add, ← hT.apply_add, add_comm a]

include hθ h₄ h₇ hθ₀ in
/-- The periodized core theta values of the slices define a continuous function on
the adelic quotient `𝔸^p / E^p`. -/
theorem continuous_automorphize_apply_slice (f : W.spaceOfData s) :
    Continuous (QuotientAddGroup.automorphize
      (Γ := (FramedHermitianSpace.standard E p).rationalVectors.range)
      (fun x ↦ θ₀ (D.slice W μ θ θ₀ x f))) := by
  rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff]
  simp only [Function.comp_def, D.automorphize_apply_slice W μ hθ h₄ h₇ hθ₀]
  exact θ.continuous.comp ((W.dataHeisenbergRep s).continuous_apply_apply
    (map_continuous D.lVec) continuous_const)

end IsotropicSplitting

end TauCeti

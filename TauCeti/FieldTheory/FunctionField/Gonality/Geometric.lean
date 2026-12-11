/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Gonality.ConstantField
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Degree
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.TensorProduct
public import TauCeti.FieldTheory.AlgebraicClosure

/-!
# Gonality under extension of constants

Let `F / k` be an algebraic function field and `F' = F · k'` the compositum of `F` with an
extension `k'` of the constants, a function field over `k'`. A map from the curve to `ℙ¹` defined
over `k` is still a map over `k'`, of no larger degree, so `gonality k' F' ≤ gonality k F`.

Over a perfect field `k` with exact constants in `F`, the *geometric gonality* of `F` is
`gonality k' F'` for an algebraically closed field `k'` algebraic over `k`; it does not depend on
the choice of `k'`. Two such choices are `k`-isomorphic, and the isomorphism extends to the
compositums because each of them is the tensor product `F ⊗[k] k'`. Hence the geometric gonality
is at most `gonality k F`. The inequality can be strict: the pointless real conic has gonality two
over `ℝ` and one over `ℂ`.

## Main results

* `TauCeti.gonality_le_gonality_of_constantCompositum_eq_top`: extending the constants does not
  increase the gonality.
* `TauCeti.gonality_eq_gonality_of_constantCompositum_eq_top_of_algEquiv`: constant field
  extensions by `k`-isomorphic algebraic extensions have the same gonality, when `F ⊗[k] k₁` is a
  domain.
* `TauCeti.gonality_eq_gonality_of_isAlgClosed_of_isAlgebraic`: over a perfect field with exact
  constants, the geometric gonality does not depend on the algebraic closure of the constants.

## References

* B. Poonen, *Gonality of modular curves in characteristic `p`*, Math. Res. Lett. 14 (2007),
  Appendix A, Proposition A.1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section III.6.
-/

public section

open scoped IntermediateField TensorProduct

namespace TauCeti

section Compositum

variable {k k' F F' : Type*}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- **Extending the constants does not increase the gonality**: if `F' = F · k'` is a function
field over `k'`, then `gonality k' F' ≤ gonality k F`. The extension `k' / k` may be
transcendental, and neither separability nor exactness of the constants is assumed. -/
theorem gonality_le_gonality_of_constantCompositum_eq_top (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (h : constantCompositum F k' F' = ⊤) :
    gonality k' F' ≤ gonality k F := by
  obtain ⟨x, hx, hrank⟩ := exists_finrank_adjoin_eq_gonality hF
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have : FiniteDimensional k'⟮algebraMap F F' x⟯ F' :=
    finiteDimensional_adjoin_simple_of_constantCompositum_eq_top (k := k) h x
  -- An element algebraic over `k'` would make `F'`, which is finite over it, algebraic over `k'`.
  have : Algebra.Transcendental k' F' := Algebra.transcendental_def.2 hF'.exists_transcendental
  have hx' : Transcendental k' (algebraMap F F' x) := transcendental_of_isAlgebraic_adjoin
  rw [← hrank]
  exact (gonality_le_finrank_adjoin hx').trans
    (finrank_over_adjoin_simple_le_of_constantCompositum_eq_top (k := k) h x)

end Compositum

section Uniqueness

variable {k F k₁ k₂ F₁ F₂ : Type*} [Field k] [Field F] [Field k₁] [Field k₂] [Field F₁] [Field F₂]
  [Algebra k F] [Algebra k k₁] [Algebra k k₂]
  [Algebra k F₁] [Algebra k₁ F₁] [Algebra F F₁] [IsScalarTower k k₁ F₁] [IsScalarTower k F F₁]
  [Algebra k F₂] [Algebra k₂ F₂] [Algebra F F₂] [IsScalarTower k k₂ F₂] [IsScalarTower k F F₂]

/-- **The gonality after extending the constants depends only on the extension of constants**:
if `F₁ = F · k₁` and `F₂ = F · k₂` for `k`-isomorphic algebraic extensions `k₁` and `k₂` of `k`,
and `F ⊗[k] k₁` is a domain, then `gonality k₁ F₁ = gonality k₂ F₂`. -/
theorem gonality_eq_gonality_of_constantCompositum_eq_top_of_algEquiv [Algebra.IsAlgebraic k k₁]
    [IsDomain (F ⊗[k] k₁)] (h₁ : constantCompositum F k₁ F₁ = ⊤)
    (h₂ : constantCompositum F k₂ F₂ = ⊤) (e : k₁ ≃ₐ[k] k₂) : gonality k₁ F₁ = gonality k₂ F₂ := by
  obtain ⟨τ, -, hτ⟩ := exists_ringEquiv_of_constantCompositum_eq_top h₁ h₂ e
  exact gonality_eq_of_ringEquiv e.toRingEquiv τ hτ

/-- **The geometric gonality is well defined**: over a perfect field `k` with exact constants in
`F`, the gonality of `F · K` over `K` is the same for every algebraically closed field `K`
algebraic over `k`. -/
theorem gonality_eq_gonality_of_isAlgClosed_of_isAlgebraic [PerfectField k] [IsAlgClosed k₁]
    [IsAlgClosed k₂] [Algebra.IsAlgebraic k k₁] [Algebra.IsAlgebraic k k₂]
    (hex : IsIntegrallyClosedIn k F) (h₁ : constantCompositum F k₁ F₁ = ⊤)
    (h₂ : constantCompositum F k₂ F₂ = ⊤) : gonality k₁ F₁ = gonality k₂ F₂ := by
  have : IsDomain (F ⊗[k] k₁) := isDomain_tensorProduct_of_isIntegrallyClosedIn hex k₁
  have : IsAlgClosure k k₁ := ⟨‹_›, ‹_›⟩
  have : IsAlgClosure k k₂ := ⟨‹_›, ‹_›⟩
  exact gonality_eq_gonality_of_constantCompositum_eq_top_of_algEquiv h₁ h₂
    (IsAlgClosure.equiv k k₁ k₂)

end Uniqueness

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# Change of coefficients on gauge classes of crossed cocycles

An equivariant isomorphism of coefficient groups identifies crossed cocycles compatibly with gauge
(`TauCeti.CrossedCocycle.mapEquiv`), so it identifies their gauge classes.

## Main definitions

* `TauCeti.CrossedCocycle.GaugeClass.mapEquiv`: change of coefficients on gauge classes along an
  equivariant isomorphism.
-/

public section

namespace TauCeti.CrossedCocycle.GaugeClass

variable {Γ H H' : Type*} [Monoid Γ] [Group H] [Group H'] {α : Γ →* MulAut H}
  {α' : Γ →* MulAut H'}

/-- An `α`-equivariant isomorphism `e : H ≃* H'` identifies the gauge classes of crossed cocycles
with values in `H` with those with values in `H'`. -/
def mapEquiv (e : H ≃* H') (he : ∀ γ x, e (α γ x) = α' γ (e x)) :
    GaugeClass α ≃ GaugeClass α' :=
  MulAction.orbitRelQuotientCongr e (CrossedCocycle.mapEquiv e he)
    (CrossedCocycle.mapEquiv_smul e he)

@[simp]
theorem mapEquiv_mk (e : H ≃* H') (he : ∀ γ x, e (α γ x) = α' γ (e x)) (c : CrossedCocycle α) :
    mapEquiv e he (Quotient.mk'' c) = Quotient.mk'' (CrossedCocycle.mapEquiv e he c) :=
  MulAction.orbitRelQuotientCongr_mk _ _ _ c

@[simp]
theorem mapEquiv_symm_mk (e : H ≃* H') (he : ∀ γ x, e (α γ x) = α' γ (e x))
    (c : CrossedCocycle α') :
    (mapEquiv e he).symm (Quotient.mk'' c) =
      Quotient.mk'' ((CrossedCocycle.mapEquiv e he).symm c) :=
  MulAction.orbitRelQuotientCongr_symm_mk _ _ _ c

end TauCeti.CrossedCocycle.GaugeClass

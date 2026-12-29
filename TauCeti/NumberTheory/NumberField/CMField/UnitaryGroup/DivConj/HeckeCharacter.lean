/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DivConj
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.OfType
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Hecke characters through the scalars `y / star y`

Let `η` be a character of the finite adelic unitary group `G_f` of a CM field `E`, in any rank,
such that `y ↦ η(y / star y)` is a Hecke character of the finite ideles of `E`. At a split place
`w`, the scalar `y / star y` of a local idele `y` at `w` is `ι_w(y)`, so the conductor exponent of
this Hecke character at `w` is `0` when `η` is trivial on the unit scalars `ι_w(ξ)`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.conductorExponent_toHeckeCharacter_eq_zero`: the Hecke
  character of `η ∘ scalarFiniteIdeleDivConj` is unramified at a split place `w` where `η` is
  trivial on the unit scalars.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The Hecke character of `η ∘ scalarFiniteIdeleDivConj` is unramified at a split place `w`
where `η` is trivial on the unit scalars. -/
theorem conductorExponent_toHeckeCharacter_eq_zero
    {η : finiteAdelicUnitaryGroup E ι →* ℂˣ} {n : InfinitePlace E → ℤ}
    (hT : (η.comp (scalarFiniteIdeleDivConj E ι)).IsHeckeOfType n)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (h1 : ∀ ξ : (w.adicCompletion E)ˣ, Valued.v (ξ : w.adicCompletion E) = 1 →
      η (ofSplitPlace E ι w hw (Matrix.GeneralLinearGroup.scalar ι ξ)) = 1) :
    hT.toHeckeCharacter.conductorExponent w = 0 := by
  refine (hT.toHeckeCharacter.conductorExponent_eq_zero_iff w).2 fun ξ hξ ↦ ?_
  rw [HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff] at hξ
  rw [hT.finiteComponent_toHeckeCharacter_apply, MonoidHom.comp_apply,
    scalarFiniteIdeleDivConj_unitsOfAdicCompletion hw]
  exact h1 ξ hξ

end TauCeti.finiteAdelicUnitaryGroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine.Embedding
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.InfiniteUnits

/-!
# The real line models on the infinite ideles

Let `A` split `S′` over `S` and `X` split `T′` over `T`, both along one line and base-adapted. The
values of the mixed model of the real (dual) line terms on the line `realLineEmbedding a`
(`realDualLineEmbedding a`), for a family `a` of units of `ℂ`, are the real (dual) line terms at
the infinite adele `Φ⁻¹(λ a)`, for the real scales `λ_w` of the Weil data.

## Main results

* `TauCeti.IsotropicSplitting.realLineModel_slice_realLineEmbedding`,
  `TauCeti.IsotropicSplitting.realDualLineModel_slice_realDualLineEmbedding`: the values of the
  two models on their lines.

## References

Adapted from `New.Exchange.coneKernel_eq` in `src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ}
  {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} {A : IsotropicSplitting S'.gram S.gram Unit}
  {X : IsotropicSplitting T'.gram T.gram Unit} {Φ : CMType E} {W : WeilData Φ}
  {ζ₄ ζ₇ : E} {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
  [DecidableEq (InfinitePlace E)] {hA : IsBaseAdapted S' S A} {hX : IsBaseAdapted T' T X}

/-- The value of the mixed model of the real line terms on the line `realLineEmbedding a` is the
real line term at `Φ⁻¹(λ a)`. -/
theorem realLineModel_slice_realLineEmbedding
    {T₁ : ((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
    {T₂ : ((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0) (a : InfinitePlace E → ℂˣ) :
    (A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0).slice
        (X.realLineEmbedding W fun w ↦ (a w : ℂ)) =
      A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 (scalar Unit
        (Φ.infiniteAdeleUnitsEquiv.symm
          ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
            InfiniteAdeleRing E)) := by
  rw [← realLineModel_slice_eq_realLineTerm, realLineEmbedding_def,
    W.realCoord_eq_infiniteAdeleUnitsEquiv_symm]

/-- The value of the mixed model of the real dual line terms on the line `realDualLineEmbedding a`
is the real dual line term at `Φ⁻¹(λ a)`. -/
theorem realDualLineModel_slice_realDualLineEmbedding
    {T₃ : ((Unit × n' → InfiniteAdeleRing E) × (Unit × n' → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
    {T₄ : ((m × Unit → InfiniteAdeleRing E) × (m × Unit → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
    (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0) (a : InfinitePlace E → ℂˣ) :
    (A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0).slice
        (A.realDualLineEmbedding W fun w ↦ (a w : ℂ)) =
      A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0 (scalar Unit
        (Φ.infiniteAdeleUnitsEquiv.symm
          ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
            InfiniteAdeleRing E)) := by
  rw [← realDualLineModel_slice_eq_realDualLineTerm, realDualLineEmbedding_def,
    W.realCoord_eq_infiniteAdeleUnitsEquiv_symm]

end TauCeti.IsotropicSplitting

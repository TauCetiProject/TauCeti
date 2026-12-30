/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine

/-!
# The real terms along a line as values of a mixed model

Let `A` split `S′` over `S` and `X` split `T′` over `T`, both base-adapted. The real terms along the
line `λ^ℝ₊(α)` and `λ^ℝ₋(α)` are defined as a value of one real mixed model followed by the value at
`0` of another. So each is a value of the composite of the two mixed models, a mixed model from the
Fock space of `Hom(S′, T′)` to that of `Hom(S, T)`. The results on the values of a mixed model, such
as their rapid decay, then apply to the real terms along the line.

## Main definitions

* `TauCeti.IsotropicSplitting.realLineModel`, `TauCeti.IsotropicSplitting.realDualLineModel`: the
  composite mixed models.

## Main results

* `TauCeti.IsotropicSplitting.realLineModel_slice_eq_realLineTerm`,
  `TauCeti.IsotropicSplitting.realDualLineModel_slice_eq_realDualLineTerm`: `λ^ℝ₊(α)` and `λ^ℝ₋(α)`
  are the values at the real coordinates of `x_{T′}⁻¹ k_X α` and of `α lCoord_A x_{S′}`.
* `TauCeti.IsotropicSplitting.realLineModel_congr`,
  `TauCeti.IsotropicSplitting.realDualLineModel_congr`: the two models do not depend on the
  families with the mixed laws.

## References

Adapted from `New.Exchange.lineTermReal` and `New.Exchange.lineTermSplitting` in
`src/Lib/Weil/MixedModel/Slices.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source treats one line in each space and
takes the mixed model of the composite splitting of `Hom(W′, V′)` over `Hom(W, V)`; here the mixed
models of the two splittings are composed.
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram p)
  (X : IsotropicSplitting T'.gram T.gram q)
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) [DecidableEq (InfinitePlace E)]
  (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X)

section Positive

variable
  {T₁ : ((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
  {T₂ : ((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
  (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
  (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)

/-- The **mixed model of the real terms along the line**: the composite of the real mixed model of
the splitting of `Hom(S′, T′)` induced by `A` and that of the splitting of `Hom(S, T′)` induced by
`X`. -/
def realLineModel : Fock.MixedModel ((InfinitePlace E × m' × p) ⊕ (InfinitePlace E × q × n))
    (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))
    (Fock.blockSign (InfinitePlace E) (pairSigns t s)) :=
  ((isAdapted_homSource A T' hA).mixedModel W h₄ h₇ hT₁ hT₁0).trans
    ((isAdapted_homTarget X S hX).mixedModel W h₄ h₇ hT₂ hT₂0)

/-- The mixed model of the real terms along the line is the composite of the real mixed models of
the splittings induced by `A` and `X`. -/
theorem realLineModel_def :
    A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 =
      ((isAdapted_homSource A T' hA).mixedModel W h₄ h₇ hT₁ hT₁0).trans
        ((isAdapted_homTarget X S hX).mixedModel W h₄ h₇ hT₂ hT₂0) := (rfl)

/-- **The real term along the line is a value of a mixed model**: `λ^ℝ₊(α)` is the value of
`TauCeti.IsotropicSplitting.realLineModel` at `(x, 0)`, for `x` the real coordinates of
`x_{T′}⁻¹ k_X α`. -/
theorem realLineModel_slice_eq_realLineTerm (α : Matrix q p (InfiniteAdeleRing E)) :
    (A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0).slice
        (Sum.elim (W.realCoord.symm (vec (X.infiniteSplitting.k * α)ᵀ)) 0) =
      A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 α := by
  rw [realLineModel_def, realLineTerm_def, IsAdapted.realSliceZeroTerm_eq_trans_slice]

end Positive

section Negative

variable
  {T₃ : ((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
  {T₄ : ((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
  (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
  (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)

/-- The **mixed model of the real dual terms along the line**: the composite of the real mixed model
of the splitting of `Hom(S′, T′)` induced by `X` and that of the splitting of `Hom(S′, T)` induced
by `A`. -/
def realDualLineModel : Fock.MixedModel ((InfinitePlace E × q × n') ⊕ (InfinitePlace E × m × p))
    (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))
    (Fock.blockSign (InfinitePlace E) (pairSigns t s)) :=
  ((isAdapted_homTarget X S' hX).mixedModel W h₄ h₇ hT₃ hT₃0).trans
    ((isAdapted_homSource A T hA).mixedModel W h₄ h₇ hT₄ hT₄0)

/-- The mixed model of the real dual terms along the line is the composite of the real mixed
models of the splittings induced by `X` and `A`. -/
theorem realDualLineModel_def :
    A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0 =
      ((isAdapted_homTarget X S' hX).mixedModel W h₄ h₇ hT₃ hT₃0).trans
        ((isAdapted_homSource A T hA).mixedModel W h₄ h₇ hT₄ hT₄0) := (rfl)

/-- **The real dual term along the line is a value of a mixed model**: `λ^ℝ₋(α)` is the value of
`TauCeti.IsotropicSplitting.realDualLineModel` at `(x, 0)`, for `x` the real coordinates of
`α lCoord_A x_{S′}`. -/
theorem realDualLineModel_slice_eq_realDualLineTerm (α : Matrix q p (InfiniteAdeleRing E)) :
    (A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0).slice
        (Sum.elim (W.realCoord.symm (vec (α * A.infiniteSplitting.lCoord)ᵀ)) 0) =
      A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0 α := by
  rw [realDualLineModel_def, realDualLineTerm_def, IsAdapted.realSliceZeroTerm_eq_trans_slice]

end Negative

section Congr

variable
  {T₁ T₁' : ((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
  {T₂ T₂' : ((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
  {T₃ T₃' : ((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
  {T₄ T₄' : ((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}

/-- The mixed model of the real terms along the line does not depend on the families with the
mixed laws. -/
theorem realLineModel_congr
    (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)
    (hT₁' : (A.homSource T').IsMixedLaw W T₁') (hT₁0' : T₁' 0 ≠ 0)
    (hT₂' : (X.homTarget S).IsMixedLaw W T₂') (hT₂0' : T₂' 0 ≠ 0) :
    A.realLineModel X W h₄ h₇ hA hX hT₁' hT₁0' hT₂' hT₂0' =
      A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 := by
  rw [realLineModel_def, realLineModel_def,
    IsAdapted.mixedModel_congr W h₄ h₇ hT₁ hT₁' _ hT₁0 hT₁0',
    IsAdapted.mixedModel_congr W h₄ h₇ hT₂ hT₂' _ hT₂0 hT₂0']

/-- The mixed model of the real dual terms along the line does not depend on the families with the
mixed laws. -/
theorem realDualLineModel_congr
    (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
    (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)
    (hT₃' : (X.homTarget S').IsMixedLaw W T₃') (hT₃0' : T₃' 0 ≠ 0)
    (hT₄' : (A.homSource T).IsMixedLaw W T₄') (hT₄0' : T₄' 0 ≠ 0) :
    A.realDualLineModel X W h₄ h₇ hA hX hT₃' hT₃0' hT₄' hT₄0' =
      A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0 := by
  rw [realDualLineModel_def, realDualLineModel_def,
    IsAdapted.mixedModel_congr W h₄ h₇ hT₃ hT₃' _ hT₃0 hT₃0',
    IsAdapted.mixedModel_congr W h₄ h₇ hT₄ hT₄' _ hT₄0 hT₄0']

end Congr

end IsotropicSplitting

end TauCeti

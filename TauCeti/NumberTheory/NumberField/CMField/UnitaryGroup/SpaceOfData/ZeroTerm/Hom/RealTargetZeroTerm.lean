/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Fourier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Target.Adapted
import TauCeti.Analysis.HeisenbergModel.Fock.PrescribedSlices

/-!
# Real zero terms of base-adapted splittings on spaces of maps into them

Let `D` be a base-adapted isotropic splitting of a framed hermitian space `V` over `V₀` along `p`
(`TauCeti.IsotropicSplitting.IsBaseAdapted`) and `T` a framed hermitian space. The **real target
zero term** of `D` on `Hom(T, V)` (`TauCeti.IsotropicSplitting.realTargetZeroTerm`) is the value at
`0` in the real mixed model (`TauCeti.IsotropicSplitting.IsAdapted.mixedModel`) of the splitting of
`Hom(T, V)` over `Hom(T, V₀)` induced by `D` (`TauCeti.IsotropicSplitting.homTarget`): a continuous
linear map from the Fock space of the real coordinates of `Hom(T, V)` to that of `Hom(T, V₀)`. It
is the analogue for maps into `V` of the real zero term `TauCeti.IsotropicSplitting.realZeroTerm`
for maps out of `V`. On real insertions `v ⊗ f` the zero term `ev` of the induced splitting is
`ev(v ⊗ f) = v[0] ⊗ ev(pr_∞ f)`, with `v[0]` the real target zero term of `v` and `pr_∞` the real
projection (`TauCeti.WeilData.projReal`).

## Main results

* `TauCeti.IsotropicSplitting.zeroTerm_homTarget_realIntegrated`: the zero term `ev` of the
  induced splitting on a real insertion is `ev(v ⊗ f) = v[0] ⊗ ev(pr_∞ f)`.
* `TauCeti.IsotropicSplitting.realTargetZeroTerm_vacuum`: the real target zero term fixes the
  vacuum.
* `TauCeti.IsotropicSplitting.hasFiniteMoments_realTargetZeroTerm`: it keeps finite moments.
* `TauCeti.IsotropicSplitting.exists_hasFiniteMoments_realTargetZeroTerm_eq`: every Fock vector of
  finite moments is the real target zero term of one.

## References

Ported from `realTargetZeroTerm` and `exists_realTargetZeroTerm_eq` in
`grh/src/Lib/Weil/MixedModel/TargetZeroTerm.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n₀ m p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
  {t : m → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {D : IsotropicSplitting V.gram V₀.gram p} (hD : IsBaseAdapted V V₀ D)
  (T : FramedHermitianSpace E t)
  (μ : Measure (((p × m → InfiniteAdeleRing E) × (p × m → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (p × m)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s t) →L[ℂ] ℂ} (hθ : IsLatticeInvariant (T.hom V).rationalVectors θ)
  (h_ne : θ ≠ 0)
  {θ₀ : W.spaceOfData (pairSigns s₀ t) →L[ℂ] ℂ}
  {ν₀ : Measure (((n₀ × m → InfiniteAdeleRing E) × (n₀ × m → 𝔸ᶠ[E])) ⧸
    (T.hom V₀).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (T.hom V₀).rationalVectors ν₀ θ₀)

/-- The **real target zero term** of a base-adapted splitting `D` of `V` over `V₀` on `Hom(T, V)`:
the value at `0` in the real mixed model of the splitting of `Hom(T, V)` over `Hom(T, V₀)` induced
by `D`, for a nonzero form `θ` on `Hom(T, V)` invariant under the rational vectors (so that the
zero term at `0` is nonzero), the theta functional `θ₀` of `Hom(T, V₀)` and the slices taken
against the right-invariant probability measure `μ`. -/
def realTargetZeroTerm :
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s t)) →L[ℂ]
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s₀ t)) :=
  ((isAdapted_homTarget D T hD).mixedModel W h₄ h₇
    ((D.homTarget T).isMixedLaw_slice W μ hθ hθ₀)
    ((D.homTarget T).slice_zero_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne)).slice 0

/-- The real target zero term is the value at `0` in the real mixed model of the induced
splitting. -/
theorem realTargetZeroTerm_def :
    realTargetZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ =
      ((isAdapted_homTarget D T hD).mixedModel W h₄ h₇
        ((D.homTarget T).isMixedLaw_slice W μ hθ hθ₀)
        ((D.homTarget T).slice_zero_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne)).slice 0 :=
  (rfl)

/-- **The real target zero term keeps finite moments**: the real target zero term of a Fock vector
with finite moments has finite moments. -/
theorem hasFiniteMoments_realTargetZeroTerm
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s t))}
    (hv : Fock.HasFiniteMoments v) :
    Fock.HasFiniteMoments (realTargetZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ v) := by
  rw [realTargetZeroTerm_def]
  exact Fock.MixedModel.hasFiniteMoments_slice _ 0 hv

/-- **The zero term on real insertions**: the zero term `ev` of the splitting of `Hom(T, V)`
induced by `D` satisfies `ev(v ⊗ f) = v[0] ⊗ ev(pr_∞ f)`, where `v[0]` is the real target zero
term of `v` and `pr_∞` is the real projection `W.projReal`. -/
theorem zeroTerm_homTarget_realIntegrated
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s t)))
    (f : W.spaceOfData (pairSigns s t)) :
    (D.homTarget T).zeroTerm W μ θ θ₀ (W.realIntegrated _ v f) =
      W.realIntegrated _ (realTargetZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ v)
        ((D.homTarget T).zeroTerm W μ θ θ₀ (W.projReal _ f)) := by
  have h := (isAdapted_homTarget D T hD).apply_zero_dataWeilRep_realIntegrated W h₄ h₇
    ((D.homTarget T).isMixedLaw_slice W μ hθ hθ₀)
    ((D.homTarget T).slice_zero_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne) v f
  rw [map_one, one_apply_eq_self, one_apply_eq_self] at h
  rw [← slice_zero, realTargetZeroTerm_def]
  exact h

/-- **The real target zero term fixes the vacuum.** -/
@[simp]
theorem realTargetZeroTerm_vacuum :
    realTargetZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ ReproducingModel.vacuum =
      ReproducingModel.vacuum := by
  rw [realTargetZeroTerm_def, Fock.MixedModel.slice_vacuum, dotProduct_zero, neg_zero,
    Complex.exp_zero, one_smul]

/-- **Real target zero terms are onto on vectors of finite moments**: every Fock vector of finite
moments of `Hom(T, V₀)` is the real target zero term along `D` of a Fock vector of finite moments
of `Hom(T, V)`. -/
theorem exists_hasFiniteMoments_realTargetZeroTerm_eq
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s₀ t))}
    (hv : Fock.HasFiniteMoments v) :
    ∃ w, Fock.HasFiniteMoments w ∧ realTargetZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ w = v := by
  rw [realTargetZeroTerm_def]
  exact Fock.MixedModel.exists_hasFiniteMoments_slice_eq_of_hasFiniteMoments _ 0 hv

end IsotropicSplitting

end TauCeti

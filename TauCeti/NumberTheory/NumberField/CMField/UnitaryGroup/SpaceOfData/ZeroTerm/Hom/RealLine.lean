/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Target.Adapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Line

/-!
# The real terms along a line

Let `A` split a framed hermitian space `S′` over `S` along `p` and `X` split `T′` over `T` along
`q`, both base-adapted. The terms along the line `λ₊(α)` and `λ₋(α)` of
`TauCeti.IsotropicSplitting.lineTerm` and `TauCeti.IsotropicSplitting.dualLineTerm` are composites
of a slice and a zero term of the splittings of spaces of maps induced by `A` and `X`. The point
`1` is adapted to these splittings (`TauCeti.IsotropicSplitting.isAdapted_homSource`,
`TauCeti.IsotropicSplitting.isAdapted_homTarget`), so each has a real mixed model
(`TauCeti.IsotropicSplitting.IsAdapted.mixedModel`), and the same composites of values in these
real mixed models are maps between the Fock spaces of the real coordinates of `Hom(S′, T′)` and of
`Hom(S, T)`: the **real terms along the line** `λ^ℝ₊(α)` and `λ^ℝ₋(α)`, for `q × p` matrices `α`
over the infinite adeles. On a real insertion `v ⊗ f` the term along the line is
`λ₊(α)(v ⊗ f) = λ^ℝ₊(α_∞) v ⊗ λ₊(0, α_f)(pr_∞ f)`, and likewise for `λ₋`.

## Main definitions

* `TauCeti.IsotropicSplitting.realLineTerm`, `TauCeti.IsotropicSplitting.realDualLineTerm`: the
  real terms along the line `λ^ℝ₊(α)` and `λ^ℝ₋(α)`.

## Main results

* `TauCeti.IsotropicSplitting.apply_realIntegrated_eq_realIntegrated_realLineTerm`,
  `TauCeti.IsotropicSplitting.apply_realIntegrated_eq_realIntegrated_realDualLineTerm`: for any
  families with the mixed laws of the induced splittings, nonzero at `0`, the composite of a value
  and the value at `0` on `v ⊗ f` is the real term at `v` tensored with the finite part.
* `TauCeti.IsotropicSplitting.lineTerm_realIntegrated`,
  `TauCeti.IsotropicSplitting.dualLineTerm_realIntegrated`:
  `λ₊(α)(v ⊗ f) = λ^ℝ₊(α_∞) v ⊗ λ₊(0, α_f)(pr_∞ f)` and
  `λ₋(α)(v ⊗ f) = λ^ℝ₋(α_∞) v ⊗ λ₋(0, α_f)(pr_∞ f)`.

## References

The real terms along the line are ported from `New.Exchange.lineTermReal` in
`src/Lib/Weil/MixedModel/Slices.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source treats one line in each space
(`p = q = Unit`), indexes the two terms by a boolean, and takes one slice of the real mixed model
of the composite splitting `New.Exchange.lineTermSplitting` of `Hom(W′, V′)` over `Hom(W, V)`.
Here the frames have any rank, and each real term is the composite of two real mixed models, of
the splittings induced by `A` and by `X`, following the definitions of `λ₊` and `λ₋` as a slice
followed by a zero term; the real mixed models are those of any families with the mixed law,
nonzero at `0`. The equations on real insertions are added here.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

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

/-! ### The real term along the line -/

section Positive

variable
  {T₁ : ((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
  {T₂ : ((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
  (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
  (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)

/-- The **real term along the line** `λ^ℝ₊(α)` at a `q × p` matrix `α` over the infinite adeles:
the value at the real coordinates of `x_{T′}⁻¹ k_X α` in the real mixed model of the splitting of
`Hom(S′, T′)` induced by `A`, followed by the value at `0` in the real mixed model of the splitting
of `Hom(S, T′)` induced by `X`. The mixed models are those of the families `T₁`, `T₂` at the
point `1`, which is adapted to these splittings since `A` and `X` are base-adapted. -/
def realLineTerm (α : Matrix q p (InfiniteAdeleRing E)) :
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s')) →L[ℂ]
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)) :=
  ((isAdapted_homTarget X S hX).mixedModel W h₄ h₇ hT₂ hT₂0).slice 0 ∘L
    ((isAdapted_homSource A T' hA).mixedModel W h₄ h₇ hT₁ hT₁0).slice
      (W.realCoord.symm (vec (X.infiniteSplitting.k * α)ᵀ))

/-- **The real term along the line is the real part of the term along the line**: the value at
`0` of `T₂` after the value of `T₁` at the point of `x_{T′}⁻¹ k_X α`, scaled by
`t = (x_{T′}*)⁻¹ ⊗ 1`, sends the real insertion `v ⊗ f` to `λ^ℝ₊(α_∞) v ⊗ f₀`, where `f₀` is the
same composite at the finite part `(0, α_f)` of `α` applied to the real projection of `f`. -/
theorem apply_realIntegrated_eq_realIntegrated_realLineTerm
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E])
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s')))
    (f : W.spaceOfData (pairSigns t' s')) :
    T₂ 0 (T₁ ((adelicInvStar (T'.homScaling p)).adelicMulVec (adelicUncurry E m' p
        (X.infiniteSplitting.k * α.1, X.finiteSplitting.k * α.2)))
        (W.realIntegrated _ v f)) =
      W.realIntegrated _ (A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 α.1 v)
        (T₂ 0 (T₁ ((adelicInvStar (T'.homScaling p)).adelicMulVec (adelicUncurry E m' p
          (0, X.finiteSplitting.k * α.2))) (W.projReal _ f))) := by
  have hA' := isAdapted_homSource A T' hA
  have hX' := isAdapted_homTarget X S hX
  set x := adelicUncurry E m' p (X.infiniteSplitting.k * α.1, X.finiteSplitting.k * α.2)
  have h_fin : adelicUncurry E m' p (0, X.finiteSplitting.k * α.2) = (0, x.2) := by
    simp only [x, adelicUncurry_apply, transpose_zero, vec_zero]
  have h₁ := hA'.apply_dataWeilRep_realIntegrated W h₄ h₇ hT₁ hT₁0 x v f
  have hp := hA'.projReal_apply_dataWeilRep_projReal W h₄ h₇ hT₁ hT₁0 x.2 f
  have h₂ := hX'.apply_zero_dataWeilRep_realIntegrated W h₄ h₇ hT₂ hT₂0
    ((hA'.mixedModel W h₄ h₇ hT₁ hT₁0).slice (W.realCoord.symm x.1) v)
    (T₁ ((adelicInvStar (T'.homScaling p)).adelicMulVec (0, x.2))
      (W.dataWeilRep _ h₄ h₇ 1 (W.projReal _ f)))
  simp only [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h₁ hp h₂
  rw [h₁, h₂, hp, h_fin, realLineTerm, ContinuousLinearMap.comp_apply]
  simp only [x, adelicUncurry_apply]

variable {μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range)}
  {μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range)}
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}

/-- **The term along the line on a real insertion**: if the slices of the splittings induced by
`A` and `X` have the mixed law and are nonzero at `0`, then
`λ₊(α)(v ⊗ f) = λ^ℝ₊(α_∞) v ⊗ λ₊(0, α_f)(pr_∞ f)`. -/
theorem lineTerm_realIntegrated
    (hT₁ : (A.homSource T').IsMixedLaw W ((A.homSource T').slice W μ θ θ₁))
    (hT₁0 : (A.homSource T').slice W μ θ θ₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W ((X.homTarget S).slice W μ' θ₁ θ₀))
    (hT₂0 : (X.homTarget S).slice W μ' θ₁ θ₀ 0 ≠ 0)
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E])
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s')))
    (f : W.spaceOfData (pairSigns t' s')) :
    A.lineTerm X W μ μ' θ θ₁ θ₀ α (W.realIntegrated _ v f) =
      W.realIntegrated _ (A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 α.1 v)
        (A.lineTerm X W μ μ' θ θ₁ θ₀ (0, α.2) (W.projReal _ f)) := by
  rw [A.lineTerm_eq_zeroTerm_comp_homSlice X W μ μ' θ θ₁ θ₀,
    A.lineTerm_eq_zeroTerm_comp_homSlice X W μ μ' θ θ₁ θ₀, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, homSlice_eq_slice_adelicMulVec, homSlice_eq_slice_adelicMulVec,
    ← slice_zero, Matrix.mul_zero]
  exact A.apply_realIntegrated_eq_realIntegrated_realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 α v
    f

end Positive

/-! ### The real dual term along the line -/

omit [DecidableEq (InfinitePlace E)] in
/-- Scaling by `(t⁻¹)*` for the target scaling `t = 1 ⊗ (x_U*)ᵀ` of `Hom(U, V)` multiplies a slice
index `Y` on the right by `x_U⁻¹`. -/
theorem adelicMulVec_adelicInvStar_homTargetScaling {r : Type*} [Fintype r]
    [DecidableEq r] (U : FramedHermitianSpace E s) (Y : Matrix r n (InfiniteAdeleRing E) ×
      Matrix r n 𝔸ᶠ[E]) :
    (adelicInvStar (U.homTargetScaling r)).adelicMulVec (adelicUncurry E r n Y) =
      adelicUncurry E r n (Y.1 * ((U.frame.1⁻¹ : GL n _) : Matrix n n _),
        Y.2 * ((U.frame.2⁻¹ : GL n _) : Matrix n n _)) := by
  rw [adelicInvStar, coe_inv_homTargetScaling_fst, coe_inv_homTargetScaling_snd,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
    adelicMulVec_kronecker_adelicUncurry, Matrix.one_mul, Matrix.one_mul]
  simp only [conjTranspose_transpose_eq_transpose_conjTranspose, transpose_transpose,
    conjTranspose_nonsing_inv, star_eq_conjTranspose, conjTranspose_conjTranspose, coe_units_inv]

section Negative

variable
  {T₃ : ((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
  {T₄ : ((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
  (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
  (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)

/-- The **real dual term along the line** `λ^ℝ₋(α)` at a `q × p` matrix `α` over the infinite
adeles: the value at the real coordinates of `α lCoord_A x_{S′}` in the real mixed model of the
splitting of `Hom(S′, T′)` induced by `X`, followed by the value at `0` in the real mixed model of
the splitting of `Hom(S′, T)` induced by `A`. The mixed models are those of the families `T₃`,
`T₄` at the point `1`, which is adapted to these splittings since `A` and `X` are
base-adapted. -/
def realDualLineTerm (α : Matrix q p (InfiniteAdeleRing E)) :
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s')) →L[ℂ]
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)) :=
  ((isAdapted_homSource A T hA).mixedModel W h₄ h₇ hT₄ hT₄0).slice 0 ∘L
    ((isAdapted_homTarget X S' hX).mixedModel W h₄ h₇ hT₃ hT₃0).slice
      (W.realCoord.symm (vec (α * A.infiniteSplitting.lCoord)ᵀ))

/-- **The real dual term along the line is the real part of the dual term along the line**: the
value at `0` of `T₄` after the value of `T₃` at the point of `α lCoord_A x_{S′}`, scaled by
`t = 1 ⊗ (x_{S′}*)ᵀ`, sends the real insertion `v ⊗ f` to `λ^ℝ₋(α_∞) v ⊗ f₀`, where `f₀` is the
same composite at the finite part `(0, α_f)` of `α` applied to the real projection of `f`. -/
theorem apply_realIntegrated_eq_realIntegrated_realDualLineTerm
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E])
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s')))
    (f : W.spaceOfData (pairSigns t' s')) :
    T₄ 0 (T₃ ((adelicInvStar (S'.homTargetScaling q)).adelicMulVec (adelicUncurry E q n'
        (α.1 * A.infiniteSplitting.lCoord, α.2 * A.finiteSplitting.lCoord)))
        (W.realIntegrated _ v f)) =
      W.realIntegrated _ (A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0 α.1 v)
        (T₄ 0 (T₃ ((adelicInvStar (S'.homTargetScaling q)).adelicMulVec (adelicUncurry E q n'
          (0, α.2 * A.finiteSplitting.lCoord))) (W.projReal _ f))) := by
  have hX' := isAdapted_homTarget X S' hX
  have hA' := isAdapted_homSource A T hA
  set x := adelicUncurry E q n' (α.1 * A.infiniteSplitting.lCoord, α.2 * A.finiteSplitting.lCoord)
  have h_fin : adelicUncurry E q n' (0, α.2 * A.finiteSplitting.lCoord) = (0, x.2) := by
    simp only [x, adelicUncurry_apply, transpose_zero, vec_zero]
  have h₁ := hX'.apply_dataWeilRep_realIntegrated W h₄ h₇ hT₃ hT₃0 x v f
  have hp := hX'.projReal_apply_dataWeilRep_projReal W h₄ h₇ hT₃ hT₃0 x.2 f
  have h₂ := hA'.apply_zero_dataWeilRep_realIntegrated W h₄ h₇ hT₄ hT₄0
    ((hX'.mixedModel W h₄ h₇ hT₃ hT₃0).slice (W.realCoord.symm x.1) v)
    (T₃ ((adelicInvStar (S'.homTargetScaling q)).adelicMulVec (0, x.2))
      (W.dataWeilRep _ h₄ h₇ 1 (W.projReal _ f)))
  simp only [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h₁ hp h₂
  rw [h₁, h₂, hp, h_fin, realDualLineTerm, ContinuousLinearMap.comp_apply]
  simp only [x, adelicUncurry_apply]

variable {μ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range)}
  {μ' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range)}
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}

/-- **The dual term along the line on a real insertion**: if the slices of the splittings induced
by `X` and `A` have the mixed law and are nonzero at `0`, then
`λ₋(α)(v ⊗ f) = λ^ℝ₋(α_∞) v ⊗ λ₋(0, α_f)(pr_∞ f)`. -/
theorem dualLineTerm_realIntegrated
    (hT₃ : (X.homTarget S').IsMixedLaw W ((X.homTarget S').slice W μ θ θ₂))
    (hT₃0 : (X.homTarget S').slice W μ θ θ₂ 0 ≠ 0)
    (hT₄ : (A.homSource T).IsMixedLaw W ((A.homSource T).slice W μ' θ₂ θ₀))
    (hT₄0 : (A.homSource T).slice W μ' θ₂ θ₀ 0 ≠ 0)
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E])
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s')))
    (f : W.spaceOfData (pairSigns t' s')) :
    A.dualLineTerm X W μ μ' θ θ₂ θ₀ α (W.realIntegrated _ v f) =
      W.realIntegrated _ (A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0 α.1 v)
        (A.dualLineTerm X W μ μ' θ θ₂ θ₀ (0, α.2) (W.projReal _ f)) := by
  -- the slice index `α lCoord_A` is `(t⁻¹)*` applied to `α lCoord_A x_{S′}`
  have h_pt (β : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
      adelicUncurry E q n' (β.1 * A.lCoord.map (algebraMap E _),
          β.2 * A.lCoord.map (algebraMap E _)) =
        (adelicInvStar (S'.homTargetScaling q)).adelicMulVec (adelicUncurry E q n'
          (β.1 * A.infiniteSplitting.lCoord, β.2 * A.finiteSplitting.lCoord)) := by
    rw [adelicMulVec_adelicInvStar_homTargetScaling, infiniteSplitting_lCoord,
      finiteSplitting_lCoord, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, mul_inv_cancel,
      Units.val_one, Units.val_one, Matrix.mul_one, Matrix.mul_one]
  rw [dualLineTerm_def, dualLineTerm_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h_pt, h_pt, ← slice_zero, Matrix.zero_mul]
  exact A.apply_realIntegrated_eq_realIntegrated_realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄
    hT₄0 α v f

end Negative

end IsotropicSplitting

end TauCeti

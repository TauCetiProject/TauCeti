/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Target.Adapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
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

When `f = Ψ·vac` is a vacuum named by a function `Ψ`, Schwartz–Bruhat above a set `P` of finite
places disjoint from its conjugate, the finite part is computed by the slices of named data
(`TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_schrodingerOp_dataVacuum`): `λ₊(α)` sends
`v ⊗ Ψ·vac` to a multiple of `λ^ℝ₊(α_∞) v ⊗ (Ψ_z)_0·vac`, where `Ψ_z` is the slice of `Ψ` at the
finite point `z` of `α` for the splitting induced by `A` and `(Ψ_z)_0` its slice at `0` for the
splitting induced by `X`, and likewise for `λ₋` with the roles of `A` and `X` exchanged. The
value of `(Ψ_z)_0` at `y` only involves `Ψ_z` at the points with no component along the frame `l`
of `X`.

## Main definitions

* `TauCeti.IsotropicSplitting.realLineTerm`, `TauCeti.IsotropicSplitting.realDualLineTerm`: the
  real terms along the line `λ^ℝ₊(α)` and `λ^ℝ₋(α)`.

## Main results

* `TauCeti.IsotropicSplitting.lineTerm_realIntegrated`,
  `TauCeti.IsotropicSplitting.dualLineTerm_realIntegrated`:
  `λ₊(α)(v ⊗ f) = λ^ℝ₊(α_∞) v ⊗ λ₊(0, α_f)(pr_∞ f)` and
  `λ₋(α)(v ⊗ f) = λ^ℝ₋(α_∞) v ⊗ λ₋(0, α_f)(pr_∞ f)`.
* `TauCeti.IsotropicSplitting.lineTerm_realIntegrated_schrodingerOp_dataVacuum`,
  `TauCeti.IsotropicSplitting.dualLineTerm_realIntegrated_schrodingerOp_dataVacuum`: the terms
  along the line on `v ⊗ Ψ·vac`, as the two successive slices of `Ψ`.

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

The terms along the line on named vacua are the first step of
`New.Exchange.exists_lineTerm_localDatum` in `src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of the
same repository, which computes the term along the line of the composite splitting by one slice
of a local datum (`New.Exchange.slice_localDatum`). Here each term is a slice followed by a zero
term of two splittings, so the computation is two slices of named data, the second at `0`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MeasureTheory NumberField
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
  (isAdapted_homSource A T' hA).realSliceZeroTerm W h₄ h₇ hT₁ hT₁0 hT₂ (isAdapted_homTarget X S hX)
    hT₂0 (W.realCoord.symm (vec (X.infiniteSplitting.k * α)ᵀ))

/-- `λ^ℝ₊(α)` is the real slice of the splitting induced by `A` at the real coordinates of
`x_{T′}⁻¹ k_X α`, followed by the real zero term of the splitting induced by `X`. -/
theorem realLineTerm_def (α : Matrix q p (InfiniteAdeleRing E)) :
    A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 α =
      (isAdapted_homSource A T' hA).realSliceZeroTerm W h₄ h₇ hT₁ hT₁0 hT₂
        (isAdapted_homTarget X S hX) hT₂0 (W.realCoord.symm (vec (X.infiniteSplitting.k * α)ᵀ)) :=
  (rfl)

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
  have h_fin : adelicUncurry E m' p (0, X.finiteSplitting.k * α.2) =
      (0, (adelicUncurry E m' p (X.infiniteSplitting.k * α.1, X.finiteSplitting.k * α.2)).2) := by
    simp only [adelicUncurry_apply, transpose_zero, vec_zero]
  rw [h_fin, (isAdapted_homSource A T' hA).apply_zero_apply_realIntegrated W h₄ h₇ hT₁ hT₁0 hT₂
    (isAdapted_homTarget X S hX) hT₂0, realLineTerm_def, adelicUncurry_apply]

open scoped Classical in
include hA hX in
/-- **The term along the line on a real insertion of a named vacuum.** Let the slices of the
splittings induced by `A` and `X` have the mixed law, be nonzero at `0`, and send the vacuum to
`c₁ vac` and `c₂ vac` at `0`. Let `P` be a set of finite places disjoint from its conjugate and `Ψ`
be Schwartz–Bruhat above `P`. Then `λ₊(α)(v ⊗ Ψ·vac)` is `c_z c₂` times
`λ^ℝ₊(α_∞) v ⊗ (Ψ_z)_0·vac`, where `z = κ⁻¹ x_{T′}⁻¹ k_X α_f` with `κ` the scaling idele of `W`,
`Ψ_z` is the slice of `Ψ` at `z` for the splitting induced by `A`, `(Ψ_z)_0` its slice at `0` for
the splitting induced by `X`, and `c_z = c₁` if `z` is integral at every place outside
`P ∪ conj P` and `0` otherwise. -/
theorem lineTerm_realIntegrated_schrodingerOp_dataVacuum
    (hT₁ : (A.homSource T').IsMixedLaw W ((A.homSource T').slice W μ θ θ₁))
    (hT₁0 : (A.homSource T').slice W μ θ θ₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W ((X.homTarget S).slice W μ' θ₁ θ₀))
    (hT₂0 : (X.homTarget S).slice W μ' θ₁ θ₀ 0 ≠ 0) {c₁ c₂ : ℂ}
    (hc₁ : (A.homSource T').slice W μ θ θ₁ 0 (W.dataVacuum _) = c₁ • W.dataVacuum _)
    (hc₂ : (X.homTarget S).slice W μ' θ₁ θ₀ 0 (W.dataVacuum _) = c₂ • W.dataVacuum _)
    {P : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (m' × n' → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ)
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E])
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    A.lineTerm X W μ μ' θ θ₁ θ₀ α (W.realIntegrated _ v
        (W.schrodingerOp _ hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ (W.dataVacuum _))) =
      (if W.α⁻¹ • vec (X.finiteSplitting.k * α.2)ᵀ ∈
          integralBox (K := E) (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P)ᶜ
        then c₁ * c₂ else 0) •
        W.realIntegrated _ (A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 α.1 v)
          (W.schrodingerOp _ hc ⟨(X.homTarget S).sliceDatum 1 (S.homTargetScaling q) W P
            ((A.homSource T').sliceDatum 1 (T'.homScaling p) W P Ψ
              (W.α⁻¹ • vec (X.finiteSplitting.k * α.2)ᵀ)) 0,
            W.mem_range_schrodingerCombination hc
              ((isAdapted_homTarget X S hX).isSchwartzBruhatAbove_sliceDatum W P hc
                ((isAdapted_homSource A T' hA).isSchwartzBruhatAbove_sliceDatum W P hc hΨ _) 0)⟩
            (W.dataVacuum _)) := by
  set z := W.α⁻¹ • vec (X.finiteSplitting.k * α.2)ᵀ
  -- The slice index of `λ₊(0, α_f)` is the finite vector of `z`.
  have h_idx : adelicUncurry E m' p (X.infiniteSplitting.k * (0 : Matrix q p (InfiniteAdeleRing E)),
      X.finiteSplitting.k * α.2) = W.finVec z := by
    rw [finVec_apply, smul_inv_smul, adelicUncurry_apply, Matrix.mul_zero, transpose_zero,
      vec_zero]
  have h_fin := W.projReal_eq_self_of_mem_finitePart (pairSigns t' s')
    (W.schrodingerOp_mem_finitePart hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
      (W.dataVacuum_mem_finitePart (pairSigns t' s')))
  rw [A.lineTerm_realIntegrated X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0, h_fin,
    A.lineTerm_eq_zeroTerm_comp_homSlice X W μ μ' θ θ₁ θ₀, ContinuousLinearMap.comp_apply,
    homSlice_eq_slice_adelicMulVec, h_idx, ← slice_zero,
    (isAdapted_homSource A T' hA).apply_zero_apply_schrodingerOp_dataVacuum W h₄ h₇ hT₁ hT₂
      (isAdapted_homTarget X S hX) hc hc₁ hc₂ hΨ z, map_smul]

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
  (isAdapted_homTarget X S' hX).realSliceZeroTerm W h₄ h₇ hT₃ hT₃0 hT₄
    (isAdapted_homSource A T hA) hT₄0 (W.realCoord.symm (vec (α * A.infiniteSplitting.lCoord)ᵀ))

/-- `λ^ℝ₋(α)` is the real slice of the splitting induced by `X` at the real coordinates of
`α lCoord_A x_{S′}`, followed by the real zero term of the splitting induced by `A`. -/
theorem realDualLineTerm_def (α : Matrix q p (InfiniteAdeleRing E)) :
    A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0 α =
      (isAdapted_homTarget X S' hX).realSliceZeroTerm W h₄ h₇ hT₃ hT₃0 hT₄
        (isAdapted_homSource A T hA) hT₄0
        (W.realCoord.symm (vec (α * A.infiniteSplitting.lCoord)ᵀ)) :=
  (rfl)

variable {μ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range)}
  {μ' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range)}
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}

omit [DecidableEq (InfinitePlace E)] in
/-- The slice index `α lCoord_A` of `λ₋(α)` is `(t⁻¹)*` applied to `α lCoord_A x_{S′}`, for the
target scaling `t = 1 ⊗ (x_{S′}*)ᵀ` of `Hom(S′, T′)`. -/
theorem adelicUncurry_mul_lCoord_eq_adelicMulVec
    (β : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    adelicUncurry E q n' (β.1 * A.lCoord.map (algebraMap E _),
        β.2 * A.lCoord.map (algebraMap E _)) =
      (adelicInvStar (S'.homTargetScaling q)).adelicMulVec (adelicUncurry E q n'
        (β.1 * A.infiniteSplitting.lCoord, β.2 * A.finiteSplitting.lCoord)) := by
  rw [adelicMulVec_adelicInvStar_homTargetScaling, infiniteSplitting_lCoord,
    finiteSplitting_lCoord, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, mul_inv_cancel,
    Units.val_one, Units.val_one, Matrix.mul_one, Matrix.mul_one]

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
  rw [dualLineTerm_def, dualLineTerm_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, adelicUncurry_mul_lCoord_eq_adelicMulVec,
    adelicUncurry_mul_lCoord_eq_adelicMulVec, ← slice_zero]
  have h_fin : adelicUncurry E q n'
      ((0 : Matrix q p (InfiniteAdeleRing E)) * A.infiniteSplitting.lCoord,
        α.2 * A.finiteSplitting.lCoord) =
      (0, (adelicUncurry E q n' (α.1 * A.infiniteSplitting.lCoord,
        α.2 * A.finiteSplitting.lCoord)).2) := by
    simp only [adelicUncurry_apply, Matrix.zero_mul, transpose_zero, vec_zero]
  rw [h_fin, (isAdapted_homTarget X S' hX).apply_zero_apply_realIntegrated W h₄ h₇ hT₃ hT₃0 hT₄
    (isAdapted_homSource A T hA) hT₄0, realDualLineTerm_def, adelicUncurry_apply]

open scoped Classical in
include hA hX in
/-- **The dual term along the line on a real insertion of a named vacuum.** Let the slices of the
splittings induced by `X` and `A` have the mixed law, be nonzero at `0`, and send the vacuum to
`c₁ vac` and `c₂ vac` at `0`. Let `P` be a set of finite places disjoint from its conjugate and `Ψ`
be Schwartz–Bruhat above `P`. Then `λ₋(α)(v ⊗ Ψ·vac)` is `c_z c₂` times
`λ^ℝ₋(α_∞) v ⊗ (Ψ_z)_0·vac`, where `z = κ⁻¹ α_f lCoord_A x_{S′}` with `κ` the scaling idele of
`W`, `Ψ_z` is the slice of `Ψ` at `z` for the splitting induced by `X`, `(Ψ_z)_0` its slice at `0`
for the splitting induced by `A`, and `c_z = c₁` if `z` is integral at every place outside
`P ∪ conj P` and `0` otherwise. -/
theorem dualLineTerm_realIntegrated_schrodingerOp_dataVacuum
    (hT₃ : (X.homTarget S').IsMixedLaw W ((X.homTarget S').slice W μ θ θ₂))
    (hT₃0 : (X.homTarget S').slice W μ θ θ₂ 0 ≠ 0)
    (hT₄ : (A.homSource T).IsMixedLaw W ((A.homSource T).slice W μ' θ₂ θ₀))
    (hT₄0 : (A.homSource T).slice W μ' θ₂ θ₀ 0 ≠ 0) {c₁ c₂ : ℂ}
    (hc₁ : (X.homTarget S').slice W μ θ θ₂ 0 (W.dataVacuum _) = c₁ • W.dataVacuum _)
    (hc₂ : (A.homSource T).slice W μ' θ₂ θ₀ 0 (W.dataVacuum _) = c₂ • W.dataVacuum _)
    {P : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (m' × n' → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ)
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E])
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    A.dualLineTerm X W μ μ' θ θ₂ θ₀ α (W.realIntegrated _ v
        (W.schrodingerOp _ hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ (W.dataVacuum _))) =
      (if W.α⁻¹ • vec (α.2 * A.finiteSplitting.lCoord)ᵀ ∈
          integralBox (K := E) (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P)ᶜ
        then c₁ * c₂ else 0) •
        W.realIntegrated _ (A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0 α.1 v)
          (W.schrodingerOp _ hc ⟨(A.homSource T).sliceDatum 1 (T.homScaling p) W P
            ((X.homTarget S').sliceDatum 1 (S'.homTargetScaling q) W P Ψ
              (W.α⁻¹ • vec (α.2 * A.finiteSplitting.lCoord)ᵀ)) 0,
            W.mem_range_schrodingerCombination hc
              ((isAdapted_homSource A T hA).isSchwartzBruhatAbove_sliceDatum W P hc
                ((isAdapted_homTarget X S' hX).isSchwartzBruhatAbove_sliceDatum W P hc hΨ _) 0)⟩
            (W.dataVacuum _)) := by
  set z := W.α⁻¹ • vec (α.2 * A.finiteSplitting.lCoord)ᵀ
  -- The slice index of `λ₋(0, α_f)` is the finite vector of `z`.
  have h_idx : adelicUncurry E q n'
      ((0 : Matrix q p (InfiniteAdeleRing E)) * A.infiniteSplitting.lCoord,
        α.2 * A.finiteSplitting.lCoord) = W.finVec z := by
    rw [finVec_apply, smul_inv_smul, adelicUncurry_apply, Matrix.zero_mul, transpose_zero,
      vec_zero]
  have h_fin := W.projReal_eq_self_of_mem_finitePart (pairSigns t' s')
    (W.schrodingerOp_mem_finitePart hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
      (W.dataVacuum_mem_finitePart (pairSigns t' s')))
  rw [A.dualLineTerm_realIntegrated X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0, h_fin, dualLineTerm_def,
    ContinuousLinearMap.comp_apply, adelicUncurry_mul_lCoord_eq_adelicMulVec, h_idx, ← slice_zero,
    (isAdapted_homTarget X S' hX).apply_zero_apply_schrodingerOp_dataVacuum W h₄ h₇ hT₃ hT₄
      (isAdapted_homSource A T hA) hc hc₁ hc₂ hΨ z, map_smul]

end Negative

end IsotropicSplitting

end TauCeti

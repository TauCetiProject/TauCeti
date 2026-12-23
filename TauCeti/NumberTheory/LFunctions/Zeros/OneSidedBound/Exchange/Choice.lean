/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Exchange.Index
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Carrier
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MatchedPoly
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Standard
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification

/-!
# The choices and the functions `F_i` of the third exchange

For admissible data `D` with `m = 2 ^ D.e`, `1 ≤ j ≤ m` and Weil data `W` of the host field:

* `D.untwistedModulus c`: the modulus `ϖ ^ c` of the auxiliary level factor, conjugation-free;
* `D.RowChoice`, `D.shortRows`: a class of `U(W♭)` at level `ϖ²` with `Δ′` selections of `2m` rows
  at each infinite place, and a matrix of short integral rows for the class;
* `D.paddedMinorProd W j`: the polynomial `∏_τ det(y⁻_τ) ^ e′(τ) ∏_{h < r₊} det(y_{τ,h}) ^ k⁺(τ,h)`
  on the padded `W_j`;
* `D.ChoiceIndex j`, `D.choiceFn W j`: the choices `i = (Λ, row choice)` and the functions
  `F_i(g) = ∫_{U(S)} φ°(x) θ^{S,W′}[ψ_Λ, P P♭_i](x, (g, 1, h♭_i)) dx` on `U(W_j)`.

The functions `F_i` do not depend on any twist.

## Provenance

Adapted from `New.Data.untwistedModulus`, `New.Data.RowChoice`, `New.Data.shortRows`,
`New.Data.paddedMinorProd`, `New.Data.ChoiceIndex` and `New.Data.choiceFn` in
`src/New/OneLift/ComparisonOperator/ExchangeData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

open Ideal adelicUnitaryGroup

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-- The modulus `ϖ ^ c`, with finite part the `c`-th power of the ideal of the auxiliary level
factor `ϖ` and no infinite part. Its ideal is `D.twistModulus 1 c`. -/
def untwistedModulus (c : ℕ) : Modulus E where
  finitePart := span {D.auxiliaryLevelFactor} ^ c
  finitePart_ne_bot := pow_ne_zero _ (span_singleton_eq_bot.not.mpr D.auxiliaryLevelFactor_ne_zero)
  infinitePart := ∅

/-- The finite part of `ϖ ^ c` is the `c`-th power of the ideal of `ϖ`. -/
theorem finitePart_untwistedModulus (c : ℕ) :
    (D.untwistedModulus c).finitePart = span {D.auxiliaryLevelFactor} ^ c :=
  (rfl)

/-- The ideal of `ϖ ^ c` is the twist modulus of the trivial twist. -/
theorem finitePart_untwistedModulus_eq_twistModulus (c : ℕ) :
    (D.untwistedModulus c).finitePart = D.twistModulus (m := 1) 1 c := by
  rw [finitePart_untwistedModulus, twistModulus_one]

/-- The integer `d q₁` lies in the different of the host field. -/
theorem natCast_d_mul_q₁_mem_differentIdeal :
    ((P.d * P.q₁ (22 * D.e) : ℕ) : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E) := by
  have h := IsCyclotomicExtension.natCast_mul_natAbs_discr_mem_differentIdeal P.baseField E
    (P.q₁ (22 * D.e))
  rwa [P.discr_baseField, Int.natAbs_neg, Int.natAbs_natCast, mul_comm (P.q₁ _)] at h

variable [IsCMField (P.hostField (22 * D.e))]

/-- The modulus `ϖ ^ c` is conjugation-free: no chosen auxiliary place is the conjugate of a
chosen auxiliary place. -/
theorem isConjFree_untwistedModulus (c : ℕ) : (D.untwistedModulus c).IsConjFree := by
  refine Modulus.isConjFree_iff.2 fun w hw hw' ↦ ?_
  have h₁ := (span_singleton_le_iff_mem _).1 (w.isPrime.le_of_pow_le hw)
  have h₂ := (span_singleton_le_iff_mem _).1 (w.conjPlace.isPrime.le_of_pow_le hw')
  exact D.conjPlace_notMem_auxiliaryPrimePlaces (D.mem_auxiliaryPrimePlaces_iff.2 h₁)
    (D.mem_auxiliaryPrimePlaces_iff.2 h₂)

/-- The part of a choice that lives on `W♭ = I_{6m+1}`: a class of `U(W♭)` at the principal level
`ϖ²` and, for each infinite place, `Δ′` lists of `2m` indices among `6m + 1`. -/
abbrev RowChoice : Type :=
  DoubleCoset.Quotient
      ((FramedHermitianSpace.standard E D.FlatIndex).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E D.FlatIndex))
      (principalUnitaryLevel E D.FlatIndex (span {D.auxiliaryLevelFactor} ^ 2)) ×
    (InfinitePlace E → Fin D.reducedHalfGap → Fin (2 * 2 ^ D.e) → D.FlatIndex)

/-- A chosen invertible matrix over `E` whose columns, moved by the representative of the class
`i.1`, are integral, with entries small at every complex embedding
(`TauCeti.finiteAdelicUnitaryGroup.exists_inv_mul_mem_integralAdeles_norm_le`); its rows are
`shortRows i`. -/
def shortRows (i : D.RowChoice) : Matrix D.FlatIndex D.FlatIndex E :=
  ((finiteAdelicUnitaryGroup.exists_inv_mul_mem_integralAdeles_norm_le
    (Nat.mul_ne_zero P.prime_d.ne_zero (P.q₁_pos _).ne') D.natCast_d_mul_q₁_mem_differentIdeal
    (Quotient.out i.1)).choose : Matrix D.FlatIndex D.FlatIndex E).transpose

/-! ### The polynomial, the choices and the functions `F_i` -/

section ChoiceFn

open MvPolynomial

variable (W : WeilData (P.hostCMType (22 * D.e)))

/-- The polynomial `∏_τ det(y⁻_τ) ^ e′(τ) ∏_{h < k+j-1} det(y_{τ,h}) ^ k⁺(τ,h)` on the padded
space `W_j ⊕ I_j⁻ ⊕ I_{3m-j}`, with `e′(τ) = #(DetIndex τ) + #(FirstFactorIndex) + m` and `k⁺` the
column counts of the `j`-th descent pair at the trivial twist. Here `y⁻_τ` is the `m × m` minor in
the rows `negIndex j` and the columns of sign `-1` of `S`, and `y_{τ,h}` the `2m × 2m` minor in the
rows `posRowIndex j h` and the columns of sign `1`. -/
def paddedMinorProd (j : ℕ) :
    MvPolynomial (InfinitePlace (P.hostField (22 * D.e)) ×
      (Fin (3 ^ D.e') ⊕ D.PadIndex j) × D.CarrierIndex) ℂ :=
  ∏ τ : InfinitePlace (P.hostField (22 * D.e)),
    variableMinor τ (D.negIndex j) Sum.inr ^
        (Fintype.card (D.DetIndex W j τ) + Fintype.card (D.FirstFactorIndex j) + 2 ^ D.e) *
      ∏ h : Fin ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1),
        variableMinor τ (D.posRowIndex j h) Sum.inl ^
          (D.descentPair (1 : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) 1)
            W j).colsPlus τ h

/-- The choices: pairs of a `3m × rk V′′` matrix `Λ` modulo `ϖ²` and an element of
`D.RowChoice`, a class at level `ϖ²` of `U(W♭)` with selections of rows. -/
abbrev ChoiceIndex (j : ℕ) : Type :=
  Matrix D.CarrierIndex (D.FirstFactorIndex j)
      (integralAdeles (𝓞 (P.hostField (22 * D.e))) (P.hostField (22 * D.e)) ⧸
        completedIdeal (P.hostField (22 * D.e)) (D.untwistedModulus 2).finitePart) ×
    D.RowChoice

/-- The character `carrierChar` at `υ` of the Weil data, as an automorphic character of `U(1)`:
both factors `χ₀` and `υ` are trivial on the principal ideles. -/
def carrierAutChar (j : ℕ) : normOneAutomorphicCharacters (P.hostField (22 * D.e)) :=
  circleNormOneAutomorphicCharacter (D.carrierChar W.υ.normOneRestriction j) fun y hy ↦ by
    simp [carrierChar, D.chiZero_apply_eq_one hy,
      W.υ.normOneRestriction_apply_of_mem_principalSubgroup y hy]

/-- The signs of `W′ = W_j ⊕ I_j⁻ ⊕ I_{3m-j} ⊕ W♭`. -/
def firstFactorSigns (j : ℕ) : D.FirstFactorIndex j → ℤˣ := Sum.elim (D.padSigns j) 1

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {t : (𝔸ᶠ[P.hostField (22 * D.e)])ˣ}
  (ht : toFractionalIdeal t = FractionalIdeal.mk0 (P.hostField (22 * D.e))
    ⟨(D.untwistedModulus 2).finitePart,
      mem_nonZeroDivisors_of_ne_zero (D.untwistedModulus 2).finitePart_ne_bot⟩)

/-- **The functions `F_i(g)`** on `U(W_j)`, for a choice `i = (Λ, (class, rows))`: the integral
over `U(S)`, for a measure `ν′`, of the carrier `carrierForm` (theta functional `θ`, measure `ν`)
times the kernel modulo `ϖ²` of `S` and `W′` (theta functional `θ′`) with characters `υ ^ m` and
`carrierAutChar j`, finite datum `matrixTraceChar Λ` and polynomial `P · P♭`, at `(x, (g, 1, h♭))`
with `h♭` the representative of the class. Here `P = paddedMinorProd j` on the padded `W_j`, and
`P♭ = ∏_τ ∏_k det(η_{τ,k} y♭_τ)` on `W♭` pairs the rows `i.2.2 τ k` of `shortRows i.2` at `τ`
with the `6m+1 × 2m` block `y♭_τ` of the variables in the columns of sign `1`. -/
def choiceFn (j : ℕ)
    (θ : W.spaceOfData (pairSigns (WeilData.carrierSigns (2 ^ D.e))
      fun _ : Fin (2 ^ D.e) ↦ -1) →L[ℂ] ℂ)
    [MeasurableSpace (adelicUnitaryGroup (P.hostField (22 * D.e)) fun _ : Fin (2 ^ D.e) ↦ -1)]
    (ν : Measure (adelicUnitaryGroup (P.hostField (22 * D.e)) fun _ : Fin (2 ^ D.e) ↦ -1))
    (θ' : W.spaceOfData (pairSigns (D.firstFactorSigns j) (WeilData.carrierSigns (2 ^ D.e))) →L[ℂ]
      ℂ)
    [MeasurableSpace
      (adelicUnitaryGroup (P.hostField (22 * D.e)) (WeilData.carrierSigns (2 ^ D.e)))]
    (ν' : Measure (adelicUnitaryGroup (P.hostField (22 * D.e)) (WeilData.carrierSigns (2 ^ D.e))))
    (i : D.ChoiceIndex j)
    (g : adelicUnitaryGroup (P.hostField (22 * D.e))
      fun c : Fin (3 ^ D.e') ↦ descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) c) : ℂ :=
  ∫ y, W.carrierForm h₄ h₇ (2 ^ D.e) θ ν y *
    W.modKernel (W.upsilonChar ^ 2 ^ D.e) (D.carrierAutChar W j) h₄ h₇ θ'
      (D.isConjFree_untwistedModulus 2) (W.matrixTraceChar ht i.1)
      (rename (Prod.map id (Prod.map Sum.inl id)) (D.paddedMinorProd W j) *
        ∏ τ : InfinitePlace (P.hostField (22 * D.e)), ∏ k : Fin D.reducedHalfGap,
          ((((D.shortRows i.2).map τ.embedding).submatrix (i.2.2 τ k) id).map C *
            Matrix.of fun r c ↦ X (τ, Sum.inr r, Sum.inl c)).det)
      (y, sumHom _ (D.padSigns j) 1
        (sumHom _ _ (Sum.elim (fun _ ↦ -1) fun _ ↦ 1) (g, 1), ofFinite _ 1 (Quotient.out i.2.1)))
    ∂ν'

end ChoiceFn

end TauCeti.OneSidedBound.AdmissibleData

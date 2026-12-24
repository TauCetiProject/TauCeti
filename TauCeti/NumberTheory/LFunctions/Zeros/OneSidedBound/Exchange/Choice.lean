/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Exchange.Index
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Exchange.Carrier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus.Coefficient
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MatchedPoly
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Standard
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.ClassCount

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

public section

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
def untwistedModulus (c : ℕ) : Modulus E :=
  Modulus.ofIdeal (span {D.auxiliaryLevelFactor} ^ c)
    (pow_ne_zero _ (span_singleton_eq_bot.not.mpr D.auxiliaryLevelFactor_ne_zero))

/-- The ideal of `ϖ ^ c` is the `c`-th power of the ideal of `ϖ`. -/
@[simp] theorem finitePart_untwistedModulus (c : ℕ) :
    (D.untwistedModulus c).finitePart = span {D.auxiliaryLevelFactor} ^ c :=
  Modulus.ofIdeal_finitePart _ _

/-- The modulus `ϖ ^ c` has no infinite part. -/
theorem infinitePart_untwistedModulus (c : ℕ) :
    (D.untwistedModulus c).infinitePart = ∅ :=
  Modulus.ofIdeal_infinitePart _ _

/-- The ideal of `ϖ ^ c` is the twist modulus of the trivial twist. -/
theorem finitePart_untwistedModulus_eq_twistModulus (c : ℕ) :
    (D.untwistedModulus c).finitePart = D.twistModulus (m := 1) 1 c := by
  rw [finitePart_untwistedModulus, twistModulus_one]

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

/-- The defining properties of `shortRows i`: it is invertible, its transpose moved by the inverse
of the representative of the class `i.1` is integral, and its entries are at most
`[E : ℚ] (6m + 1) d q₁ / 2` at every complex embedding. -/
theorem shortRows_spec (i : D.RowChoice) :
    IsUnit (D.shortRows i).det ∧
      (∀ a b, ((↑(((Quotient.out i.1 : finiteAdelicUnitaryGroup E D.FlatIndex) :
          GL D.FlatIndex 𝔸ᶠ[E])⁻¹) : Matrix D.FlatIndex D.FlatIndex 𝔸ᶠ[E]) *
        (D.shortRows i).transpose.map (algebraMap E 𝔸ᶠ[E])) a b ∈
          integralAdeles (𝓞 E) E) ∧
      ∀ (φ : E →+* ℂ) (a b : D.FlatIndex), ‖φ (D.shortRows i a b)‖ ≤
        Module.finrank ℚ E * Fintype.card D.FlatIndex * (P.d * P.q₁ (22 * D.e) : ℕ) / 2 := by
  have h := (finiteAdelicUnitaryGroup.exists_inv_mul_mem_integralAdeles_norm_le
    (Nat.mul_ne_zero P.prime_d.ne_zero (P.q₁_pos _).ne') D.natCast_d_mul_q₁_mem_differentIdeal
    (Quotient.out i.1)).choose_spec
  refine ⟨?_, h.1, fun φ a b ↦ h.2 φ b a⟩
  rw [shortRows, Matrix.det_transpose]
  exact Matrix.isUnits_det_units _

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

/-- The defining formula of `paddedMinorProd`. -/
theorem paddedMinorProd_def (j : ℕ) :
    D.paddedMinorProd W j = ∏ τ : InfinitePlace (P.hostField (22 * D.e)),
      variableMinor τ (D.negIndex j) Sum.inr ^
          (Fintype.card (D.DetIndex W j τ) + Fintype.card (D.FirstFactorIndex j) + 2 ^ D.e) *
        ∏ h : Fin ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1),
          variableMinor τ (D.posRowIndex j h) Sum.inl ^
            (D.descentPair (1 : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) 1)
              W j).colsPlus τ h := (rfl)

/-- The choices: pairs of a `3m × rk V′′` matrix `Λ` modulo `ϖ²` and an element of
`D.RowChoice`, a class at level `ϖ²` of `U(W♭)` with selections of rows. -/
abbrev ChoiceIndex (j : ℕ) : Type :=
  Matrix D.CarrierIndex (D.FirstFactorIndex j)
      (integralAdeles (𝓞 (P.hostField (22 * D.e))) (P.hostField (22 * D.e)) ⧸
        completedIdeal (P.hostField (22 * D.e)) (D.untwistedModulus 2).finitePart) ×
    D.RowChoice

/-- The character `carrierChar` at `υ` of the Weil data, as an automorphic character of `U(1)`:
both factors `χ₀` and `υ` are trivial on the principal ideles. -/
def carrierAutomorphicCharacter (j : ℕ) : normOneAutomorphicCharacters (P.hostField (22 * D.e)) :=
  circleNormOneAutomorphicCharacter (D.carrierChar W.υ.normOneRestriction j) fun y hy ↦ by
    simp [carrierChar_def, D.chiZero_apply_eq_one hy,
      W.υ.normOneRestriction_apply_of_mem_principalSubgroup y hy]

/-- The values of `carrierAutomorphicCharacter j` are those of `carrierChar` at `υ`. -/
@[simp]
theorem carrierAutomorphicCharacter_apply (j : ℕ)
    (y : normOneIdeles (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))) :
    (D.carrierAutomorphicCharacter W j).val y =
      Circle.toUnits (D.carrierChar W.υ.normOneRestriction j y) :=
  circleNormOneAutomorphicCharacter_apply _ _ _

/-- The signs of `W′ = W_j ⊕ I_j⁻ ⊕ I_{3m-j} ⊕ W♭`. Exposed, as `padSigns`, for the points
of `U(W′)` built with `TauCeti.adelicUnitaryGroup.sumHom`. -/
@[expose] def firstFactorSigns (j : ℕ) : D.FirstFactorIndex j → ℤˣ := Sum.elim (D.padSigns j) 1

omit [IsCMField (P.hostField (22 * D.e))] in
/-- On the padded `W_j` the signs of `W′` are `padSigns j`. -/
@[simp] theorem firstFactorSigns_inl (j : ℕ) (a : Fin (3 ^ D.e') ⊕ D.PadIndex j) :
    D.firstFactorSigns j (.inl a) = D.padSigns j a := (rfl)

omit [IsCMField (P.hostField (22 * D.e))] in
/-- On `W♭` the signs of `W′` are `1`. -/
@[simp] theorem firstFactorSigns_inr (j : ℕ) (a : D.FlatIndex) :
    D.firstFactorSigns j (.inr a) = 1 := (rfl)

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {t : (𝔸ᶠ[P.hostField (22 * D.e)])ˣ}
  (ht : toFractionalIdeal t = FractionalIdeal.mk0 (P.hostField (22 * D.e))
    ⟨(D.untwistedModulus 2).finitePart,
      mem_nonZeroDivisors_of_ne_zero (D.untwistedModulus 2).finitePart_ne_bot⟩)

/-- **The functions `F_i(g)`** on `U(W_j)`, for a choice `i = (Λ, (class, rows))`: the integral
over `U(S)`, for a measure `ν′`, of the carrier `carrierForm` (theta functional `θ`, measure `ν`)
times the kernel modulo `ϖ²` of `S` and `W′` (theta functional `θ′`) with characters `υ ^ m` and
`carrierAutomorphicCharacter j`, finite datum `matrixTraceChar Λ` and polynomial `P · P♭`, at
`(x, (g, 1, h♭))` with `h♭` the representative of the class. Here `P = paddedMinorProd j` on the
padded `W_j`, and `P♭ = ∏_τ ∏_k det(η_{τ,k} y♭_τ)` on `W♭` pairs the rows `i.2.2 τ k` of
`shortRows i.2` at `τ` with the `6m+1 × 2m` block `y♭_τ` of the variables in the columns of
sign `1`. -/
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
    W.modKernel (normOneAutomorphicRestriction W.υ ^ 2 ^ D.e) (D.carrierAutomorphicCharacter W j)
      h₄ h₇ θ' (D.isConjFree_untwistedModulus 2) (W.matrixTraceChar ht i.1)
      (rename (Prod.map id (Prod.map Sum.inl id)) (D.paddedMinorProd W j) *
        ∏ τ : InfinitePlace (P.hostField (22 * D.e)), ∏ k : Fin D.reducedHalfGap,
          ((((D.shortRows i.2).map τ.embedding).submatrix (i.2.2 τ k) id).map C *
            Matrix.of fun r c ↦ X (τ, Sum.inr r, Sum.inl c)).det)
      (y, sumHom _ (D.padSigns j) 1
        (sumHom _ _ (Sum.elim (fun _ ↦ -1) fun _ ↦ 1) (g, 1), ofFinite _ 1 (Quotient.out i.2.1)))
    ∂ν'

/-- The defining formula of `choiceFn`. -/
theorem choiceFn_def (j : ℕ)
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
      fun c : Fin (3 ^ D.e') ↦ descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) c) :
    D.choiceFn W h₄ h₇ ht j θ ν θ' ν' i g =
      ∫ y, W.carrierForm h₄ h₇ (2 ^ D.e) θ ν y *
        W.modKernel (normOneAutomorphicRestriction W.υ ^ 2 ^ D.e)
          (D.carrierAutomorphicCharacter W j) h₄ h₇ θ' (D.isConjFree_untwistedModulus 2)
          (W.matrixTraceChar ht i.1)
          (rename (Prod.map id (Prod.map Sum.inl id)) (D.paddedMinorProd W j) *
            ∏ τ : InfinitePlace (P.hostField (22 * D.e)), ∏ k : Fin D.reducedHalfGap,
              ((((D.shortRows i.2).map τ.embedding).submatrix (i.2.2 τ k) id).map C *
                Matrix.of fun r c ↦ X (τ, Sum.inr r, Sum.inl c)).det)
          (y, sumHom _ (D.padSigns j) 1
            (sumHom _ _ (Sum.elim (fun _ ↦ -1) fun _ ↦ 1) (g, 1),
              ofFinite _ 1 (Quotient.out i.2.1)))
        ∂ν' := (rfl)

end ChoiceFn

end TauCeti.OneSidedBound.AdmissibleData

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.MixedModel.ConeIntegral.Gamma
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine.DeterminantVector
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine.Embedding
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary.MaxCompact

/-!
# Cone integrals of determinant vectors

Let `A` split `S′` over `S` and `X` split `T′` over `T`, both base-adapted and with one line. The
cone integrals along the line integrate the real terms `λ^ℝ₊(a)` and `λ^ℝ₋(a)` over `a ∈ ∏_w ℂˣ`
and over a family `κ` in the maximal compact subgroup of `G_∞(t′)`, acting with the weights `γ`.
If the exponents satisfy `γ_w + e_{w,σ} = #{i : s′_i = -σ}`, the determinant vector of the lift of
`F` is fixed by the compact group, and both real terms send it to the same Gaussian multiple of the
determinant vector of `F`. For the character of weight `k₀_w = #n′ / 2 - γ_w` both cone integrals
of the lift are the same multiple `ν.real univ * complexUnitsGammaIntegral k₀ z` of the determinant
vector of `F`. If `ν` is finite and nonzero and `0 < k₀_w + z` for every `w`, this multiple is
positive, so every multiple of the determinant vector of `F` is a value of both cone integrals.

## Main results

* `TauCeti.IsotropicSplitting.realLineModel_coneIntegrand_detVector_liftFrame`,
  `TauCeti.IsotropicSplitting.realDualLineModel_coneIntegrand_detVector_liftFrame`: the cone
  integrands of the lift.
* `TauCeti.IsotropicSplitting.realLineModel_coneIntegral_detVector_liftFrame`,
  `TauCeti.IsotropicSplitting.realDualLineModel_coneIntegral_detVector_liftFrame`: the cone
  integrals of the lift.
* `TauCeti.IsotropicSplitting.exists_coneIntegral_smul_detVector_liftFrame_eq_smul`: for finite
  nonzero `ν` and `0 < k₀_w + z`, every multiple of the determinant vector of `F` is both cone
  integrals of one multiple of that of the lift.

## References

Ported from `New.Exchange.coneIntegrand_detVector` and
`New.Exchange.exists_integral_coneIntegrand_detVector` in
`src/Lib/SiegelWeil/Tower/TestVector.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source shows that the integral is a positive
multiple; here the multiple is computed.
-/

public section
noncomputable section

open Complex Matrix MeasureTheory NumberField
open scoped ComplexConjugate NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram p)
  (X : IsotropicSplitting T'.gram T.gram p) {Φ : CMType E} (W : WeilData Φ)

/-- The scalar matrix over `E_∞` with entry `r_w a_w` at `w`, for `r_w` the real scale, read
through `Φ_w`. -/
private def lineScalar (p : Type*) [Fintype p] [DecidableEq p] (a : InfinitePlace E → ℂ) :
    Matrix p p (InfiniteAdeleRing E) :=
  scalar p (W.realCoord (fun x : InfinitePlace E × Unit ↦ a x.1) ())

private theorem inv_realScale_smul_map_lineScalar (a : InfinitePlace E → ℂ) (w : InfinitePlace E) :
    (W.realScale w : ℂ)⁻¹ • (lineScalar W p a).map (Φ.infiniteAdeleToComplex w) =
      diagonal fun _ ↦ a w := by
  rw [lineScalar, scalar_apply, diagonal_map (map_zero _), ← diagonal_smul]
  congr 1
  ext i
  rw [Pi.smul_apply, CMType.infiniteAdeleToComplex_apply, completionEmbedding_realCoord_apply,
    smul_eq_mul, inv_mul_cancel_left₀ (W.ofReal_realScale_ne_zero w)]

/-- The scalar of the real terms along one line on a determinant vector, in coordinates. -/
private theorem exp_neg_sum_trace_mul_conj_prod_det_lineScalar [Unique p]
    {e : InfinitePlace E → ℤˣ → ℕ} {k : InfinitePlace E → ℕ}
    (hk : ∀ w, ∑ σ, e w σ = 2 * k w) (a : InfinitePlace E → ℂ) :
    cexp (-∑ w, (((W.realScale w : ℂ)⁻¹ •
          (lineScalar W p a).map (Φ.infiniteAdeleToComplex w))ᴴ *
        ((W.realScale w : ℂ)⁻¹ • (lineScalar W p a).map (Φ.infiniteAdeleToComplex w))).trace) *
        conj (∏ w, ∏ σ, ((W.realScale w : ℂ)⁻¹ •
          (lineScalar W p a).map (Φ.infiniteAdeleToComplex w)).det ^ e w σ) =
      cexp (-∑ w, (‖a w‖ : ℂ) ^ 2) * conj (∏ w, a w ^ (2 * k w)) := by
  simp only [inv_realScale_smul_map_lineScalar, diagonal_conjTranspose, diagonal_mul_diagonal,
    trace_diagonal, det_diagonal, Fintype.sum_unique, Fintype.prod_unique, Pi.star_apply,
    RCLike.star_def, conj_mul', Finset.prod_pow_eq_pow_sum, hk]

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X)
  {K : Type*} {κ : K → infiniteAdelicUnitaryGroup E t'}
  (hκ : ∀ k, κ k ∈ infiniteAdelicUnitaryGroup.maxCompact E t')
  {γ : InfinitePlace E → ℤ} (γ' : InfinitePlace E → ℤ) {e : InfinitePlace E → ℤˣ → ℕ}
  {k₀ : InfinitePlace E → ℕ} (F : InfinitePlace E → Matrix n m ℂ)
  (he : ∀ w σ, γ w + e w σ = Fintype.card {i // s' i = -σ})
  (hk₀ : ∀ w, 2 * (γ w + k₀ w) = Fintype.card n')

include hκ he in
/-- The compact group fixes the determinant vector of the lift. -/
private theorem piPairCharacter_smul_weilRep_detVector (k : K) :
    (Fock.piPairCharacter t' s' (InfinitePlace E) γ γ'
        (fun w ↦ fockUnitaryAt Φ w t' (κ k), 1) : ℂ) •
      Fock.weilRep _ (Fock.piPairHom t' s' (InfinitePlace E)
        (fun w ↦ fockUnitaryAt Φ w t' (κ k), 1)) (Fock.detVector t' s' e (A.liftFrame X Φ F)) =
      Fock.detVector t' s' e (A.liftFrame X Φ F) := by
  have h := Fock.piPairWeil_detVector_eq_self e (A.liftFrame X Φ F) γ γ'
    (fun w ↦ fockUnitaryAt Φ w t' (κ k))
    (fun w _ _ hij ↦ fockUnitaryAt_apply_eq_zero_of_mem_maxCompact Φ w (hκ k) hij)
    fun w r ↦ he w (t' r)
  rwa [Fock.piPairWeil_def, FunLike.coe_smul, Pi.smul_apply] at h

omit [NumberField E] [IsCMField E] [DecidableEq n'] [DecidableEq (InfinitePlace E)] in
include he hk₀ in
/-- The two exponents at a place add up to twice the weight. -/
private theorem sum_eq_two_mul_of_card (w : InfinitePlace E) : ∑ σ, e w σ = 2 * k₀ w := by
  have h_card : ∑ σ : ℤˣ, Fintype.card {i // s' i = -σ} = Fintype.card n' := by
    refine (Equiv.sum_comp (Equiv.neg ℤˣ) fun σ ↦ Fintype.card {i // s' i = σ}).trans ?_
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv s')
  have h_sum := Finset.sum_congr rfl fun σ (_ : σ ∈ Finset.univ) ↦ he w σ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_units_int,
    ← Nat.cast_sum, ← Nat.cast_sum, h_card, ← hk₀ w, nsmul_eq_mul] at h_sum
  push_cast at h_sum
  zify
  linarith

section Positive

variable [Unique p]
  {T₁ : ((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
  {T₂ : ((p × n → InfiniteAdeleRing E) × (p × n → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
  (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
  (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)

include he hk₀ in
private theorem realLineModel_slice_detVector (a : InfinitePlace E → ℂ) :
    (A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0).slice (X.realLineEmbedding W a)
        (Fock.detVector t' s' e (A.liftFrame X Φ F)) =
      (cexp (-∑ w, (‖a w‖ : ℂ) ^ 2) * conj (∏ w, a w ^ (2 * k₀ w))) •
        Fock.detVector t s e F := by
  rw [realLineEmbedding_def, realLineModel_slice_eq_realLineTerm, realLineTerm_detVector_liftFrame,
    ← exp_neg_sum_trace_mul_conj_prod_det_lineScalar W (p := p)
      (sum_eq_two_mul_of_card he hk₀) a, lineScalar]

include hκ he hk₀ in
/-- **The cone integrand of `λ^ℝ₊` on the determinant vector of a lift.** Let `κ` take values in the
maximal compact subgroup, `γ_w + e_{w,σ} = #{i : s′_i = -σ}` and `2 (γ_w + k₀_w) = #n′`. For the
character of weight `k₀`, the cone integrand at `(k, a)` is the gamma weight
`exp (-∑_w |a_w|²) ∏_w |a_w| ^ (2 k₀_w)` times `(∏_w |a_w|²) ^ z` and the determinant vector of
`F`. -/
theorem realLineModel_coneIntegrand_detVector_liftFrame (k : K) (a : InfinitePlace E → ℂˣ)
    (z : ℝ) :
    (A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0).coneIntegrand (X.realLineEmbedding W)
        (fun k ↦ (Fock.piPairCharacter t' s' (InfinitePlace E) γ γ'
          (fun w ↦ fockUnitaryAt Φ w t' (κ k), 1) : ℂ))
        (fun k ↦ Fock.piPairHom t' s' (InfinitePlace E) (fun w ↦ fockUnitaryAt Φ w t' (κ k), 1))
        (fun w ↦ k₀ w) z (Fock.detVector t' s' e (A.liftFrame X Φ F)) (k, a) =
      ((complexUnitsGammaWeight k₀ a * (∏ w, ‖(a w : ℂ)‖ ^ 2) ^ z : ℝ) : ℂ) •
        Fock.detVector t s e F :=
  Fock.MixedModel.coneIntegrand_eq_complexUnitsGammaWeight_smul _ _
    (piPairCharacter_smul_weilRep_detVector A X hκ γ' F he k)
    (realLineModel_slice_detVector A X W h₄ h₇ hA hX F he hk₀ hT₁ hT₁0 hT₂ hT₂0 _) z

include hκ he hk₀ in
/-- **The cone integral of `λ^ℝ₊` on the determinant vector of a lift** is the total mass of `ν`
times the gamma integral of `k₀` at `z` times the determinant vector of `F`. The hypotheses are
those of `TauCeti.IsotropicSplitting.realLineModel_coneIntegrand_detVector_liftFrame`. -/
theorem realLineModel_coneIntegral_detVector_liftFrame [MeasurableSpace K] (ν : Measure K)
    [SFinite ν] (z : ℝ) :
    (A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0).coneIntegral (X.realLineEmbedding W) ν
        (fun k ↦ (Fock.piPairCharacter t' s' (InfinitePlace E) γ γ'
          (fun w ↦ fockUnitaryAt Φ w t' (κ k), 1) : ℂ))
        (fun k ↦ Fock.piPairHom t' s' (InfinitePlace E) (fun w ↦ fockUnitaryAt Φ w t' (κ k), 1))
        (fun w ↦ k₀ w) z (Fock.detVector t' s' e (A.liftFrame X Φ F)) =
      ((ν.real Set.univ * complexUnitsGammaIntegral k₀ z : ℝ) : ℂ) • Fock.detVector t s e F :=
  Fock.MixedModel.coneIntegral_eq_complexUnitsGammaIntegral_smul _ _ ν
    (piPairCharacter_smul_weilRep_detVector A X hκ γ' F he)
    (fun _ ↦ realLineModel_slice_detVector A X W h₄ h₇ hA hX F he hk₀ hT₁ hT₁0 hT₂ hT₂0 _) z

end Positive

section Negative

variable [Unique p]
  {T₃ : ((p × n' → InfiniteAdeleRing E) × (p × n' → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
  {T₄ : ((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
  (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
  (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)

include he hk₀ in
private theorem realDualLineModel_slice_detVector (a : InfinitePlace E → ℂ) :
    (A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0).slice (A.realDualLineEmbedding W a)
        (Fock.detVector t' s' e (A.liftFrame X Φ F)) =
      (cexp (-∑ w, (‖a w‖ : ℂ) ^ 2) * conj (∏ w, a w ^ (2 * k₀ w))) •
        Fock.detVector t s e F := by
  rw [realDualLineEmbedding_def, realDualLineModel_slice_eq_realDualLineTerm,
    realDualLineTerm_detVector_liftFrame,
    ← exp_neg_sum_trace_mul_conj_prod_det_lineScalar W (p := p)
      (sum_eq_two_mul_of_card he hk₀) a, lineScalar]

include hκ he hk₀ in
/-- **The cone integrand of `λ^ℝ₋` on the determinant vector of a lift** at `(k, a)` has the same
value as that of `λ^ℝ₊` in
`TauCeti.IsotropicSplitting.realLineModel_coneIntegrand_detVector_liftFrame`, under the same
hypotheses. -/
theorem realDualLineModel_coneIntegrand_detVector_liftFrame (k : K) (a : InfinitePlace E → ℂˣ)
    (z : ℝ) :
    (A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0).coneIntegrand
        (A.realDualLineEmbedding W)
        (fun k ↦ (Fock.piPairCharacter t' s' (InfinitePlace E) γ γ'
          (fun w ↦ fockUnitaryAt Φ w t' (κ k), 1) : ℂ))
        (fun k ↦ Fock.piPairHom t' s' (InfinitePlace E) (fun w ↦ fockUnitaryAt Φ w t' (κ k), 1))
        (fun w ↦ k₀ w) z (Fock.detVector t' s' e (A.liftFrame X Φ F)) (k, a) =
      ((complexUnitsGammaWeight k₀ a * (∏ w, ‖(a w : ℂ)‖ ^ 2) ^ z : ℝ) : ℂ) •
        Fock.detVector t s e F :=
  Fock.MixedModel.coneIntegrand_eq_complexUnitsGammaWeight_smul _ _
    (piPairCharacter_smul_weilRep_detVector A X hκ γ' F he k)
    (realDualLineModel_slice_detVector A X W h₄ h₇ hA hX F he hk₀ hT₃ hT₃0 hT₄ hT₄0 _) z

include hκ he hk₀ in
/-- **The cone integral of `λ^ℝ₋` on the determinant vector of a lift** has the same value as that
of `λ^ℝ₊` in `TauCeti.IsotropicSplitting.realLineModel_coneIntegral_detVector_liftFrame`. -/
theorem realDualLineModel_coneIntegral_detVector_liftFrame [MeasurableSpace K] (ν : Measure K)
    [SFinite ν] (z : ℝ) :
    (A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0).coneIntegral
        (A.realDualLineEmbedding W) ν
        (fun k ↦ (Fock.piPairCharacter t' s' (InfinitePlace E) γ γ'
          (fun w ↦ fockUnitaryAt Φ w t' (κ k), 1) : ℂ))
        (fun k ↦ Fock.piPairHom t' s' (InfinitePlace E) (fun w ↦ fockUnitaryAt Φ w t' (κ k), 1))
        (fun w ↦ k₀ w) z (Fock.detVector t' s' e (A.liftFrame X Φ F)) =
      ((ν.real Set.univ * complexUnitsGammaIntegral k₀ z : ℝ) : ℂ) • Fock.detVector t s e F :=
  Fock.MixedModel.coneIntegral_eq_complexUnitsGammaIntegral_smul _ _ ν
    (piPairCharacter_smul_weilRep_detVector A X hκ γ' F he)
    (fun _ ↦ realDualLineModel_slice_detVector A X W h₄ h₇ hA hX F he hk₀ hT₃ hT₃0 hT₄ hT₄0 _) z

end Negative

include hκ he hk₀ in
/-- **Multiples of determinant vectors are cone integrals of multiples of determinant vectors.** Let
`ν` be finite and nonzero and let `0 < k₀_w + z` for every `w`. Under the hypotheses of
`TauCeti.IsotropicSplitting.realLineModel_coneIntegrand_detVector_liftFrame`, for every `c` there is
a `c'` such that the cone integrals of `λ^ℝ₊` and of `λ^ℝ₋` both send `c'` times the determinant
vector of the lift of `F` to `c` times the determinant vector of `F`. -/
theorem exists_coneIntegral_smul_detVector_liftFrame_eq_smul [Unique p]
    {T₁ : ((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
    {T₂ : ((p × n → InfiniteAdeleRing E) × (p × n → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
    {T₃ : ((p × n' → InfiniteAdeleRing E) × (p × n' → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
    {T₄ : ((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)
    (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
    (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)
    [MeasurableSpace K] (ν : Measure K) [IsFiniteMeasure ν] [NeZero ν] {z : ℝ}
    (hz : ∀ w, 0 < (k₀ w : ℝ) + z) (c : ℂ) :
    let χ : K → ℂ := fun k ↦ (Fock.piPairCharacter t' s' (InfinitePlace E) γ γ'
      (fun w ↦ fockUnitaryAt Φ w t' (κ k), 1) : ℂ)
    let u := fun k ↦ Fock.piPairHom t' s' (InfinitePlace E)
      (fun w ↦ fockUnitaryAt Φ w t' (κ k), 1)
    ∃ c' : ℂ,
      (A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0).coneIntegral (X.realLineEmbedding W)
          ν χ u (fun w ↦ k₀ w) z (c' • Fock.detVector t' s' e (A.liftFrame X Φ F)) =
        c • Fock.detVector t s e F ∧
      (A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0).coneIntegral
          (A.realDualLineEmbedding W) ν χ u (fun w ↦ k₀ w) z
          (c' • Fock.detVector t' s' e (A.liftFrame X Φ F)) =
        c • Fock.detVector t s e F := by
  intro χ u
  have h_ne : ((ν.real Set.univ * complexUnitsGammaIntegral k₀ z : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_pos measureReal_univ_pos (complexUnitsGammaIntegral_pos hz)).ne'
  refine ⟨c * ((ν.real Set.univ * complexUnitsGammaIntegral k₀ z : ℝ) : ℂ)⁻¹, ?_, ?_⟩
  · rw [Fock.MixedModel.coneIntegral_smul,
      realLineModel_coneIntegral_detVector_liftFrame A X W h₄ h₇ hA hX hκ γ' F he hk₀,
      smul_smul, inv_mul_cancel_right₀ h_ne]
  · rw [Fock.MixedModel.coneIntegral_smul,
      realDualLineModel_coneIntegral_detVector_liftFrame A X W h₄ h₇ hA hX hκ γ' F he hk₀,
      smul_smul, inv_mul_cancel_right₀ h_ne]

end IsotropicSplitting

end TauCeti

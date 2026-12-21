/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Moment
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.PartialLValue
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.StandardData
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SplitTame

/-!
# The exchange identity and the equal-rank ratio of theta integrals

Let `E` be a CM field with a CM type `Φ` and Weil data `W`. A split tame character `ν` of weight
`μ` has a tame part `ψ` on a finite set `S` of finite places (`TauCeti.CMType.IsSplitTame`), and
with it come the standard row and column data of an integral matrix `z` and the determinant datum
`χ⁻¹ ∘ det`, functions on matrices over `∏_{v ∈ S} E_v`
(`TauCeti.CMType.HasWeightTamePart.standardRowDatum` and its companions).

Let `X`, `V`, `U` be hermitian spaces with index sets `n`, `a`, `b`, and `σ : b ⊕ a ≃ n`. The
**exchange identity on standard data** (`TauCeti.WeilData.RowColExchangeIdentity`) for Fock vectors
`v`, `y` of the real coordinates of `Hom(X, V)` and `Hom(X, U)` and a real function `ℓ` of the split
tame characters of weight `μ` holds if `v` and `y` have finite moments and there is a real `C` such
that every split tame character `ν` of weight `μ` has a complex number `c` with

  `C |c|² = L_*(S, ν, #a - ⌊#n / 2⌋) ℓ(ν)` and
  `I_large(v, row datum of z) = c · I_small(y, column datum of z)` for every integral `z`,

where `L_*` is the product of partial L-values
(`TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValueProdInt`) and `I_large`, `I_small`
are the theta integrals `TauCeti.WeilData.thetaLarge` and `TauCeti.WeilData.thetaSmall`. The
constant `C` does not depend on `ν`, so the identity compares the sizes of the two theta integrals
uniformly in the character.

For a hermitian space `X` with index set `n` and a Fock vector `v` of the real coordinates of
`Hom(X, X)`, the **equal-rank ratio** (`TauCeti.WeilData.equalRankThetaRatio`) is

  `r_X(ν, v) = |I_large(X, X; v, determinant datum)(1)|² / L_*(S, ν, ⌊#n / 2⌋)`.

It is the function `ℓ` for which the exchange identity is used.

The theta integrals are taken for a bounded form `θ` invariant under the rational vectors and a
measure on the adelic unitary group, and `L_*` for a family `ϖ` of elements of the completions,
meant to be uniformizers; these are parameters of the definitions.

## Main definitions

* `TauCeti.WeilData.RowColExchangeIdentity`: the exchange identity on standard data.
* `TauCeti.WeilData.equalRankThetaRatio`: the equal-rank ratio.

## Main results

* `TauCeti.WeilData.RowColExchangeIdentity.exists_mul_norm_thetaLarge_sq_eq`: under the exchange
  identity, `C |I_large|² = L_* ℓ |I_small|²` at every point.
* `TauCeti.WeilData.RowColExchangeIdentity.thetaLarge_eq_zero_iff`: under the exchange identity,
  where `L_* ℓ ≠ 0` the two theta integrals vanish for the same standard data.
* `TauCeti.WeilData.RowColExchangeIdentity.smul_smul`: the exchange identity depends on `v` and `y`
  only up to nonzero scalars.
* `TauCeti.WeilData.equalRankThetaRatio_smul`: `r_X(ν, c v) = |c|² r_X(ν, v)`.

## References

Adapted from `New.Exchange.RowColExchangeIdentity` and `New.Exchange.equalRankThetaRatio` in
`src/New/Determinant/Exchange/LargeTriple.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the split tame characters are bundled;
here `ℓ` is a function of the character, its tame part and the proof that it is split tame, and the
theta form, the measures and the uniformizers are parameters.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)

open ReproducingModel

section Exchange

variable {a b n : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} {t : a → ℤˣ} {u : b → ℤˣ} {X : FramedHermitianSpace E s}
  {V : FramedHermitianSpace E t} {U : FramedHermitianSpace E u}
  {θV : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθV : IsLatticeInvariant (X.hom V).rationalVectors θV)
  [MeasurableSpace (adelicUnitaryGroup E t)] (μV : Measure (adelicUnitaryGroup E t))
  {θU : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
  (hθU : IsLatticeInvariant (X.hom U).rationalVectors θU)
  [MeasurableSpace (adelicUnitaryGroup E u)] (μU : Measure (adelicUnitaryGroup E u))
  (σ : b ⊕ a ≃ n) (μ : InfinitePlace E → ℤ)
  (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
  (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s)))
  (ℓ : ∀ ⦃S : Finset (HeightOneSpectrum (𝓞 E))⦄
    ⦃ψ : (w : S) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle⦄
    ⦃ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle⦄, Φ.IsSplitTame μ ψ ν → ℝ)

/-- The **exchange identity on standard data** for hermitian spaces `X`, `V`, `U` with index sets
`n`, `a`, `b`, a splitting `σ : b ⊕ a ≃ n`, Fock vectors `v` and `y` of the real coordinates of
`Hom(X, V)` and `Hom(X, U)`, and a real function `ℓ` of the split tame characters of weight `μ`:
`v` and `y` have finite moments, and there is a real `C` such that every split tame character `ν`
of weight `μ`, with tame part `ψ` on `S`, has a complex number `c` with
`C |c|² = L_*(S, ν, #a - ⌊#n / 2⌋) ℓ(ν)` and
`I_large(v, row datum of z) = c · I_small(y, column datum of z)` for every `b × n` matrix `z` over
`∏_{v ∈ S} 𝒪_v`. Here `L_*(S, ν, e)` is computed with the family `ϖ`, and the theta integrals with
the forms `θV`, `θU` and the measures `μV`, `μU`. -/
def RowColExchangeIdentity : Prop :=
  Fock.HasFiniteMoments v ∧ Fock.HasFiniteMoments y ∧
    ∃ C : ℝ, ∀ (S : Finset (HeightOneSpectrum (𝓞 E)))
      (ψ : (w : S) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
      (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (h : Φ.IsSplitTame μ ψ ν),
      ∃ c : ℂ,
        C * ‖c‖ ^ 2 =
          normOnePartialLValueProdInt (circleNormOneAutomorphicCharacter ν h.apply_principal) ϖ S
            (Fintype.card a - (Fintype.card n / 2 : ℕ)) * ℓ h ∧
        ∀ z : Matrix b n (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))),
          W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
              S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθV μV v
              (h.hasWeightTamePart.standardRowDatum h.conjPlace_notMem σ z) =
            c • W.thetaSmall h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
              S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθU μU y
              (h.hasWeightTamePart.standardColDatum h.conjPlace_notMem σ z)

/-- The exchange identity on standard data, unfolded. -/
theorem rowColExchangeIdentity_iff :
    W.RowColExchangeIdentity h₄ h₇ ϖ hθV μV hθU μU σ μ v y ℓ ↔
      Fock.HasFiniteMoments v ∧ Fock.HasFiniteMoments y ∧
        ∃ C : ℝ, ∀ (S : Finset (HeightOneSpectrum (𝓞 E)))
          (ψ : (w : S) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
          (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (h : Φ.IsSplitTame μ ψ ν),
          ∃ c : ℂ,
            C * ‖c‖ ^ 2 =
              normOnePartialLValueProdInt
                (circleNormOneAutomorphicCharacter ν h.apply_principal) ϖ S
                (Fintype.card a - (Fintype.card n / 2 : ℕ)) * ℓ h ∧
            ∀ z : Matrix b n (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))),
              W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
                  S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθV μV v
                  (h.hasWeightTamePart.standardRowDatum h.conjPlace_notMem σ z) =
                c • W.thetaSmall h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
                  S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθU μU y
                  (h.hasWeightTamePart.standardColDatum h.conjPlace_notMem σ z) :=
  Iff.rfl

namespace RowColExchangeIdentity

variable {W h₄ h₇ ϖ hθV μV hθU μU σ μ v y ℓ}

/-- Under the exchange identity on standard data, the squared absolute values of the two theta
integrals are proportional at every point: there is a real `C`, the same for all split tame
characters `ν` of weight `μ`, with `C |I_large(v, row datum of z)(g)|² =
L_*(S, ν, #a - ⌊#n / 2⌋) ℓ(ν) |I_small(y, column datum of z)(g)|²`. -/
theorem exists_mul_norm_thetaLarge_sq_eq
    (hex : W.RowColExchangeIdentity h₄ h₇ ϖ hθV μV hθU μU σ μ v y ℓ) :
    ∃ C : ℝ, ∀ (S : Finset (HeightOneSpectrum (𝓞 E)))
      (ψ : (w : S) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
      (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (h : Φ.IsSplitTame μ ψ ν)
      (z : Matrix b n (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))))
      (g : adelicUnitaryGroup E s),
      C * ‖W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
          S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθV μV v
          (h.hasWeightTamePart.standardRowDatum h.conjPlace_notMem σ z) g‖ ^ 2 =
        normOnePartialLValueProdInt (circleNormOneAutomorphicCharacter ν h.apply_principal) ϖ S
            (Fintype.card a - (Fintype.card n / 2 : ℕ)) * ℓ h *
          ‖W.thetaSmall h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
            S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθU μU y
            (h.hasWeightTamePart.standardColDatum h.conjPlace_notMem σ z) g‖ ^ 2 := by
  obtain ⟨-, -, C, hC⟩ := hex
  refine ⟨C, fun S ψ ν h z g ↦ ?_⟩
  obtain ⟨c, hc, hz⟩ := hC S ψ ν h
  rw [hz z, Pi.smul_apply, norm_smul, mul_pow, ← mul_assoc, hc]

/-- Under the exchange identity on standard data, for a split tame character `ν` with
`L_*(S, ν, #a - ⌊#n / 2⌋) ℓ(ν) ≠ 0`, the theta integral `I_large` vanishes on the row datum of `z`
exactly when `I_small` vanishes on the column datum of `z`. -/
theorem thetaLarge_eq_zero_iff
    (hex : W.RowColExchangeIdentity h₄ h₇ ϖ hθV μV hθU μU σ μ v y ℓ)
    {S : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (w : S) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (h : Φ.IsSplitTame μ ψ ν)
    (hℓ : normOnePartialLValueProdInt (circleNormOneAutomorphicCharacter ν h.apply_principal) ϖ S
      (Fintype.card a - (Fintype.card n / 2 : ℕ)) * ℓ h ≠ 0)
    (z : Matrix b n (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))))) :
    W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
        S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθV μV v
        (h.hasWeightTamePart.standardRowDatum h.conjPlace_notMem σ z) = 0 ↔
      W.thetaSmall h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
        S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθU μU y
        (h.hasWeightTamePart.standardColDatum h.conjPlace_notMem σ z) = 0 := by
  obtain ⟨-, -, C, hC⟩ := hex
  obtain ⟨c, hc, hz⟩ := hC S ψ ν h
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact hℓ (by simpa using hc.symm)
  rw [hz z, smul_eq_zero_iff_right hc₀]

/-- The exchange identity on standard data depends on the Fock vectors `v` and `y` only up to
nonzero scalars. -/
theorem smul_smul (hex : W.RowColExchangeIdentity h₄ h₇ ϖ hθV μV hθU μU σ μ v y ℓ) {p q : ℂ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    W.RowColExchangeIdentity h₄ h₇ ϖ hθV μV hθU μU σ μ (p • v) (q • y) ℓ := by
  obtain ⟨hv, hy, C, hC⟩ := hex
  refine ⟨hv.smul p, hy.smul q, C * ‖q‖ ^ 2 / ‖p‖ ^ 2, fun S ψ ν h ↦ ?_⟩
  obtain ⟨c, hc, hz⟩ := hC S ψ ν h
  -- the factor `c` is replaced by `p c / q`
  refine ⟨p * c / q, ?_, fun z ↦ ?_⟩
  · rw [← hc, norm_div, norm_mul]
    field_simp [norm_ne_zero_iff.2 hp, norm_ne_zero_iff.2 hq]
  · rw [thetaLarge_smul_left, thetaSmall_smul_left, hz z, _root_.smul_smul, _root_.smul_smul,
      div_mul_cancel₀ _ hq]

end RowColExchangeIdentity

end Exchange

section EqualRank

variable {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {X : FramedHermitianSpace E s}
  {θ : W.spaceOfData (pairSigns s s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (X.hom X).rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E s)] (μX : Measure (adelicUnitaryGroup E s))
  {μ : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}
  {ψ : (w : S) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (h : Φ.IsSplitTame μ ψ ν)
  (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s s)))

/-- The **equal-rank ratio** `r_X(ν, v)` of a hermitian space `X` with index set `n` at a Fock
vector `v` of the real coordinates of `Hom(X, X)`, for a split tame character `ν` with tame part
`ψ` on `S`: `|I_large(X, X; v, determinant datum)(1)|² / L_*(S, ν, ⌊#n / 2⌋)`. Here `L_*` is
computed with the family `ϖ`, and the theta integral with the form `θ` and the measure `μX`. -/
def equalRankThetaRatio : ℝ :=
  ‖W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal) S.finite_toSet
      (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθ μX v
      (h.hasWeightTamePart.determinantDatum h.conjPlace_notMem n) 1‖ ^ 2 /
    normOnePartialLValueProd (circleNormOneAutomorphicCharacter ν h.apply_principal) ϖ S
      (Fintype.card n / 2)

/-- The defining formula of the equal-rank ratio. -/
theorem equalRankThetaRatio_def :
    W.equalRankThetaRatio h₄ h₇ ϖ hθ μX h v =
      ‖W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal) S.finite_toSet
          (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθ μX v
          (h.hasWeightTamePart.determinantDatum h.conjPlace_notMem n) 1‖ ^ 2 /
        normOnePartialLValueProd (circleNormOneAutomorphicCharacter ν h.apply_principal) ϖ S
          (Fintype.card n / 2) :=
  (rfl)

/-- The equal-rank ratio is homogeneous of degree two in the Fock vector:
`r_X(ν, c v) = |c|² r_X(ν, v)`. -/
theorem equalRankThetaRatio_smul (c : ℂ) :
    W.equalRankThetaRatio h₄ h₇ ϖ hθ μX h (c • v) =
      ‖c‖ ^ 2 * W.equalRankThetaRatio h₄ h₇ ϖ hθ μX h v := by
  rw [equalRankThetaRatio_def, equalRankThetaRatio_def, thetaLarge_smul_left, Pi.smul_apply,
    norm_smul, mul_pow, mul_div_assoc]

end EqualRank

end TauCeti.WeilData

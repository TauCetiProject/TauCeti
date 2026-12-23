/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.TamePart
public import TauCeti.NumberTheory.ThetaLift.StandardData.Frame
public import TauCeti.NumberTheory.ThetaLift.StandardData.Tame
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ReadsAt

/-!
# Standard data of a character with a tame part

Let `E` be a CM field and `ν` a character of the norm-one ideles of `E` with a weight and a tame
part on a finite set `S` of finite places that contains no place together with its conjugate, for
instance a split tame character (`TauCeti.CMType.IsSplitTame`). Write `E_S = ∏_{v ∈ S} E_v`,
`𝒪_S = ∏_{v ∈ S} 𝒪_v` and `χ` for the integral character of `ν` at `S`
(`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalIntegerCharacter`), which is
`t ↦ ν(t / conj t)` on the units of `𝒪_S` and `0` on its other elements. As `𝒪_S` is open and
compact and `χ` is locally constant, the standard data of `χ` are locally constant functions with
compact support on matrices over `E_S`, the form in which theta integrals with finite data at `S`
accept them. For a `b × n` matrix `z` over `𝒪_S`:

* the standard row datum of `z`, for a splitting `σ : b ⊕ a ≃ n`, is `x ↦ χ(det (z; x))⁻¹` on
  integral `a × n` matrices `x`, with the columns ordered by `σ`;
* the standard column datum of `z` is `y ↦ χ(det (z y))⁻¹` on integral `n × b` matrices `y`;
* the determinant datum is `x ↦ χ(det x)⁻¹` on integral `n × n` matrices `x`;

and all three are `0` at matrices that are not integral.

## Main definitions

* `TauCeti.CMType.HasWeightTamePart.standardRowDatum`,
  `TauCeti.CMType.HasWeightTamePart.standardColDatum`,
  `TauCeti.CMType.HasWeightTamePart.determinantDatum`: the three data.

Their `_def` lemmas identify them with `Subring.standardRowSchwartzBruhat`,
`Subring.standardColSchwartzBruhat` and `Subring.detSchwartzBruhat` over `𝒪_S`, whose lemmas give
their values.

## Main results

* `TauCeti.CMType.HasWeightTamePart.standardRowDatum_emptySum`: the standard row datum of a matrix
  without rows is the determinant datum.

## References

Adapted from `New.stdRowDatum` and `New.stdColDatum` in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean`, at the character
`New.Exchange.SplitTameChar.semilocalChar`, as they are used in
`New.Exchange.RowColExchangeIdentity` and `New.Exchange.equalRankThetaRatio` in
`src/New/Determinant/Exchange/LargeTriple.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the data are functions on all matrices
over `E_S`; here they are bundled with their local constancy and compact support.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.CMType.HasWeightTamePart

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {e : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ ν)
  (hS : ∀ v ∈ S, v.conjPlace ∉ S)
  {a b n : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

section RowCol

variable (σ : b ⊕ a ≃ n) (z : Matrix b n (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))))

/-- The **standard row datum** of `ν` at a `b × n` matrix `z` over `𝒪_S = ∏_{v ∈ S} 𝒪_v`: the
function of the entries of the `a × n` matrices `x` over `E_S` that is `χ(det (z; x))⁻¹`, with the
columns ordered by `σ`, if `x` is integral, and `0` otherwise, for the integral character `χ` of
`ν` at `S`. -/
def standardRowDatum : LocallyConstant.compactlySupported ℂ
    (a × n → ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ :=
  (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).standardRowSchwartzBruhat
    (readsAt_restrictAt S.finite_toSet).isOpen (readsAt_restrictAt S.finite_toSet).isCompact
    (semilocalIntegerCharacter S.finite_toSet ν)
    (h.isLocallyConstant_semilocalIntegerCharacter hS) σ z

/-- The standard row datum of `ν` is the one of its integral character over `𝒪_S`. -/
theorem standardRowDatum_def :
    h.standardRowDatum hS σ z =
      (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).standardRowSchwartzBruhat
        (readsAt_restrictAt S.finite_toSet).isOpen (readsAt_restrictAt S.finite_toSet).isCompact
        (semilocalIntegerCharacter S.finite_toSet ν)
        (h.isLocallyConstant_semilocalIntegerCharacter hS) σ z :=
  (rfl)

variable [Fintype n]

/-- The **standard column datum** of `ν` at a `b × n` matrix `z` over `𝒪_S = ∏_{v ∈ S} 𝒪_v`: the
function of the entries of the `n × b` matrices `y` over `E_S` that is `χ(det (z y))⁻¹` if `y` is
integral, and `0` otherwise, for the integral character `χ` of `ν` at `S`. -/
def standardColDatum : LocallyConstant.compactlySupported ℂ
    (n × b → ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ :=
  (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).standardColSchwartzBruhat
    (readsAt_restrictAt S.finite_toSet).isOpen (readsAt_restrictAt S.finite_toSet).isCompact
    (semilocalIntegerCharacter S.finite_toSet ν)
    (h.isLocallyConstant_semilocalIntegerCharacter hS) z

/-- The standard column datum of `ν` is the one of its integral character over `𝒪_S`. -/
theorem standardColDatum_def :
    h.standardColDatum hS z =
      (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).standardColSchwartzBruhat
        (readsAt_restrictAt S.finite_toSet).isOpen (readsAt_restrictAt S.finite_toSet).isCompact
        (semilocalIntegerCharacter S.finite_toSet ν)
        (h.isLocallyConstant_semilocalIntegerCharacter hS) z :=
  (rfl)

end RowCol

variable (n) [Fintype n] [DecidableEq n]

/-- The **determinant datum** of `ν`: the function of the entries of the `n × n` matrices `x` over
`E_S` that is `χ(det x)⁻¹` if `x` is integral, and `0` otherwise, for the integral character `χ`
of `ν` at `S`. -/
def determinantDatum : LocallyConstant.compactlySupported ℂ
    (n × n → ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ :=
  (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).detSchwartzBruhat n
    (readsAt_restrictAt S.finite_toSet).isOpen (readsAt_restrictAt S.finite_toSet).isCompact
    (semilocalIntegerCharacter S.finite_toSet ν)
    (h.isLocallyConstant_semilocalIntegerCharacter hS)

/-- The determinant datum of `ν` is the one of its integral character over `𝒪_S`. -/
theorem determinantDatum_def :
    h.determinantDatum hS n =
      (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).detSchwartzBruhat n
        (readsAt_restrictAt S.finite_toSet).isOpen (readsAt_restrictAt S.finite_toSet).isCompact
        (semilocalIntegerCharacter S.finite_toSet ν)
        (h.isLocallyConstant_semilocalIntegerCharacter hS) :=
  (rfl)

variable {n}

/-- The standard row datum of `ν` at a matrix without rows is the determinant datum of `ν`. -/
@[simp]
theorem standardRowDatum_emptySum [IsEmpty b]
    (z : Matrix b n (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))))) :
    h.standardRowDatum hS (Equiv.emptySum b n) z = h.determinantDatum hS n := by
  rw [standardRowDatum_def, determinantDatum_def, Subring.standardRowSchwartzBruhat_emptySum]

end TauCeti.CMType.HasWeightTamePart

section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing NNReal

namespace TauCeti

section NormOneDet

open _root_.NumberField.IsCMField
open scoped AdeleGaloisAction

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The integral semilocal character at the restriction of an integral unit `ζ` is the semilocal
character at `ζ_S`. -/
theorem semilocalIntegerCharacter_eq_of_val_eq {S : Finset (HeightOneSpectrum (𝓞 E))}
    (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) {ζ : (𝔸ᶠ[E])ˣ}
    (hζ : ζ ∈ integralUnits (𝓞 E) E) {x : piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))}
    (hx : (x : ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) =
      restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (ζ : 𝔸ᶠ[E])) :
    semilocalIntegerCharacter S.finite_toSet ν x =
      semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (ζ : 𝔸ᶠ[E])) := by
  have hmem := ((readsAt_restrictAt S.finite_toSet).mem_iff _).2
    (Subalgebra.mul_mem _ (indicatorOne_mem_integralAdeles _)
      (mem_integralUnits_iff_val_mem_and_inv_mem.1 hζ).2)
  have hu : IsUnit x := IsUnit.of_mul_eq_one (b := ⟨_, hmem⟩) (Subtype.ext (by
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, hx]
    rw [← map_mul, Units.mul_inv, map_one]))
  rw [← hu.unit_spec, HeckeCharacter.semilocalIntegerCharacter_apply_units, hu.unit_spec, hx]

end NormOneDet

section Det

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The integral character of `𝒪_S` at `det x₀`, for `x₀ = Xᵀ` read in `𝒪_S` with `det X` an
integral unit `ζ`, is the semilocal character at `ζ`. -/
theorem semilocalIntegerCharacter_det_eq {S : Finset (HeightOneSpectrum (𝓞 E))}
    (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) {X : Matrix ι ι 𝔸ᶠ[E]}
    {x₀ : Matrix ι ι (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))))}
    (hx₀ : ∀ i j, (x₀ j i : ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) =
      restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (X i j)) {ζ : (𝔸ᶠ[E])ˣ}
    (hζ : ζ ∈ integralUnits (𝓞 E) E) (hζX : (ζ : 𝔸ᶠ[E]) = X.det) :
    semilocalIntegerCharacter S.finite_toSet ν x₀.det =
      semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (ζ : 𝔸ᶠ[E])) :=
  semilocalIntegerCharacter_eq_of_val_eq ν hζ (by
    rw [hζX, RingHom.map_det (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))),
      ← det_transpose ((restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))).mapMatrix X)]
    refine (RingHom.map_det (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).subtype x₀).trans
      (congrArg det (Matrix.ext fun i j ↦ ?_))
    exact hx₀ j i)

/-- The inverse extension of the integral character at `det(X*)`, for `X = a M` whose determinant
is an integral unit `ζ`, is the inverse of the semilocal character at `ζ*`. -/
theorem invExtend_det_star_eq {S : Finset (HeightOneSpectrum (𝓞 E))}
    (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) {a : 𝔸ᶠ[E]}
    {M : Matrix ι ι 𝔸ᶠ[E]} {ζ : (𝔸ᶠ[E])ˣ} (hζ : ζ ∈ integralUnits (𝓞 E) E)
    (hζX : (ζ : 𝔸ᶠ[E]) = (a • M).det) :
    (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).invExtend
        (semilocalIntegerCharacter S.finite_toSet ν)
        (of fun i j ↦ restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a * M i j))).det =
      (semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) ((star ζ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])))⁻¹ := by
  have hstar := star_mem_integralUnits_iff.2 hζ
  have hv : (of fun i j ↦ restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))
      (star (a * M i j))).det =
        restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) ((star ζ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) := by
    rw [Units.coe_star, hζX, ← starRingEnd_apply, RingHom.map_det (starRingEnd 𝔸ᶠ[E]),
      RingHom.map_det (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))))]
    rfl
  have hmem := hv ▸ ((readsAt_restrictAt S.finite_toSet).mem_iff _).2
    (Subalgebra.mul_mem _ (indicatorOne_mem_integralAdeles _)
      (mem_integralUnits_iff_val_mem_and_inv_mem.1 hstar).1)
  rw [Subring.invExtend_of_mem _ _ hmem,
    semilocalIntegerCharacter_eq_of_val_eq (x := ⟨_, hmem⟩) ν hstar hv]

end Det

end TauCeti

end

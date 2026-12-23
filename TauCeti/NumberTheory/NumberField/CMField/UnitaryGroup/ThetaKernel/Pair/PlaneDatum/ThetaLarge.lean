/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.StandardData

/-!
# The plane constant term of the large theta integral

Let `E` be a CM field with Weil data `W`, `ν` a character of the norm-one ideles with a weight and
a tame part on a finite set `S` of finite places that contains no place together with its
conjugate, and `ν₁` an automorphic character of `U(1)`. Let `D` be a base-adapted isotropic
splitting of a framed hermitian space `X′` over `X`, and `V` a framed hermitian space. The large
theta integral (`TauCeti.WeilData.thetaLarge`) of `(X′, V)` at the standard row datum of `ν` is a
theta integral of a local datum on `Hom(X′, V)`; at the standard row datum of `z I^∨`, with `I^∨`
the dual rows of `X` in the adapted frame of `D`, its constant term along `D` is the plane
constant term of `z` (`TauCeti.WeilData.planeConstantTerm`) for the character
`ν₁⁻¹ υ₁^⌊#n′/2⌋` and the measure of `[U(V)]`. With no rows, the standard row datum is the
determinant datum, so the same holds for the large theta integral of the determinant datum when
`X′` and `V` have equal rank.

## Main results

* `TauCeti.WeilData.constantTerm_thetaLarge_standardRowDatum`: the constant term of the large
  theta integral at the standard row datum of `z I^∨` is the plane constant term of `z`.
* `TauCeti.WeilData.constantTerm_thetaLarge_determinantDatum`: the constant term of the large
  theta integral at the determinant datum is the plane constant term of the matrix without rows.

## References

These are the identifications of the large theta integral with `New.Exchange.planeConstantTerm`
in `New.Exchange.thetaLarge_eq_apply_one_of_even_rank`, in
`src/New/Determinant/Exchange/LargeTriple.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), where the determinant datum
`stdColDatum 𝔠.semilocalChar 1` is the row datum of the matrix without rows by definition.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {e : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
  {n n' p b m : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]

namespace WeilData

open ReproducingModel

variable [DecidableEq (InfinitePlace E)] (W : WeilData Φ) {s : n → ℤˣ} {s' : n' → ℤˣ}
  {X : FramedHermitianSpace E s} {X' : FramedHermitianSpace E s'}
  {D : IsotropicSplitting X'.gram X.gram p} (hD : IsotropicSplitting.IsBaseAdapted X' X D)
  (h : Φ.HasWeightTamePart e ψ ν) (hS : ∀ v ∈ S, v.conjPlace ∉ S)
  (ν₁ : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {j : Eˣ} (hj : star (j : E) = -j)

section StandardRow

variable {t : m → ℤˣ} {V : FramedHermitianSpace E t}
  {θ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (X'.hom V).rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t))
  (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s')))

/-- **The plane constant term is a constant term of the large theta integral.** Let `D` be a
base-adapted splitting of `X'` over `X`, and `z` an integral `b × n` matrix over `𝒪_S`. The
constant term along `D` of the large theta integral of `(X', V)` at the standard row datum of
`z I^∨`, with `I^∨` the dual rows of `X` in the adapted frame, is the plane constant term of `z`
for the character `ν₁⁻¹ υ₁^{⌊#n'/2⌋}` and the measure of `[U(V)]`. -/
theorem constantTerm_thetaLarge_standardRowDatum (σ : b ⊕ m ≃ n')
    (z : Matrix b n (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))))) :
    D.constantTerm hj (W.thetaLarge h₄ h₇ ν₁ S.finite_toSet
        (indicatorOne_mul_star_eq_zero_iff.2 hS) hθ μ v
        (h.standardRowDatum hS σ ((IsotropicSplitting.planeRow hD
          (readsAt_restrictAt S.finite_toSet) σ z).submatrix id σ.symm))) =
      W.planeConstantTerm hD (indicatorOne_mul_star_eq_zero_iff.2 hS)
        (readsAt_restrictAt S.finite_toSet) σ z
        (semilocalIntegerCharacter S.finite_toSet ν)
        (h.isLocallyConstant_semilocalIntegerCharacter hS) v
        (ν₁⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n' / 2)) h₄ h₇ hθ
        (V.rationalPoints.cutoffMeasure μ) hj := by
  have h_datum : h.standardRowDatum hS σ ((IsotropicSplitting.planeRow hD
      (readsAt_restrictAt S.finite_toSet) σ z).submatrix id σ.symm) =
      IsotropicSplitting.planeRowDatum hD (readsAt_restrictAt S.finite_toSet) σ z
        (semilocalIntegerCharacter S.finite_toSet ν)
        (h.isLocallyConstant_semilocalIntegerCharacter hS) := by
    refine Subtype.ext (LocallyConstant.ext fun x ↦ ?_)
    rw [IsotropicSplitting.planeRowDatum_apply, h.standardRowDatum_def,
      Subring.standardRowSchwartzBruhat_apply, submatrix_submatrix, Equiv.symm_comp_self,
      Function.comp_id, submatrix_id_id]
  funext x
  rw [planeConstantTerm_def, localThetaIntegral_def, thetaLarge_def, h_datum]

end StandardRow

section Determinant

variable {t : n' → ℤˣ} {V : FramedHermitianSpace E t}
  {θ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (X'.hom V).rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t))
  (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s')))

/-- **The constant term of the large theta integral of the determinant datum.** Let `D` be a
base-adapted splitting of `X'` over `X`, and let `V` have the rank of `X'`. The constant term along
`D` of the large theta integral of `(X', V)` at the determinant datum of `ν` is the plane constant
term of the matrix `z` without rows, for the character `ν₁⁻¹ υ₁^{⌊#n'/2⌋}` and the measure of
`[U(V)]`. -/
theorem constantTerm_thetaLarge_determinantDatum [IsEmpty b]
    (z : Matrix b n (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))))) :
    D.constantTerm hj (W.thetaLarge h₄ h₇ ν₁ S.finite_toSet
        (indicatorOne_mul_star_eq_zero_iff.2 hS) hθ μ v
        (h.determinantDatum hS n')) =
      W.planeConstantTerm hD (indicatorOne_mul_star_eq_zero_iff.2 hS)
        (readsAt_restrictAt S.finite_toSet) (Equiv.emptySum b n') z
        (semilocalIntegerCharacter S.finite_toSet ν)
        (h.isLocallyConstant_semilocalIntegerCharacter hS) v
        (ν₁⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n' / 2)) h₄ h₇ hθ
        (V.rationalPoints.cutoffMeasure μ) hj := by
  rw [← W.constantTerm_thetaLarge_standardRowDatum hD h hS ν₁ h₄ h₇ hj hθ μ v
    (Equiv.emptySum b n') z, h.standardRowDatum_emptySum]

end Determinant

end WeilData

end TauCeti

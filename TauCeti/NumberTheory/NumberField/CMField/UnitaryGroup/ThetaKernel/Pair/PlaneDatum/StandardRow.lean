/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.StandardData

/-!
# The plane row datum of a character with a tame part

Let `ν` be a character of the norm-one ideles of a CM field with a tame part on a finite set `S` of
finite places containing no place together with its conjugate, and `D` a base-adapted splitting of
`X′` over `X`. The plane row datum of the integral character of `ν` at an integral matrix `z` is
the standard row datum of `ν` at `z I^∨`, with `I^∨` the dual rows of `X` in the adapted frame of
`D`. So the results on standard row data of `ν` apply to its plane data.

## Main results

* `TauCeti.CMType.HasWeightTamePart.standardRowDatum_planeRow_submatrix_eq_planeRowDatum`: the
  standard row datum of `ν` at `z I^∨` is the plane row datum of `z`.

## References

This identification is a step of `New.Exchange.thetaLarge_eq_apply_one_of_even_rank` in
`src/New/Determinant/Exchange/LargeTriple.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.CMType.HasWeightTamePart

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {e : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
  {n n' p b m : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {X : FramedHermitianSpace E s} {X' : FramedHermitianSpace E s'}
  {D : IsotropicSplitting X'.gram X.gram p}

/-- **The plane row datum of a character with a tame part is a standard row datum.** Let `D` be a
base-adapted splitting of `X'` over `X`, and `z` an integral `b × n` matrix over `𝒪_S`. The
standard row datum of `ν` at `z I^∨`, with `I^∨` the dual rows of `X` in the adapted frame of `D`,
is the plane row datum of `z` for the integral character of `ν` at `S`. -/
theorem standardRowDatum_planeRow_submatrix_eq_planeRowDatum (h : Φ.HasWeightTamePart e ψ ν)
    (hD : IsotropicSplitting.IsBaseAdapted X' X D) (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (σ : b ⊕ m ≃ n') (z : Matrix b n (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))))) :
    h.standardRowDatum hS σ ((IsotropicSplitting.planeRow hD
        (readsAt_restrictAt S.finite_toSet) σ z).submatrix id σ.symm) =
      IsotropicSplitting.planeRowDatum hD (readsAt_restrictAt S.finite_toSet) σ z
        (semilocalIntegerCharacter S.finite_toSet ν)
        (h.isLocallyConstant_semilocalIntegerCharacter hS) := by
  refine Subtype.ext (LocallyConstant.ext fun x ↦ ?_)
  rw [IsotropicSplitting.planeRowDatum_apply, h.standardRowDatum_def,
    Subring.standardRowSchwartzBruhat_apply, submatrix_submatrix, Equiv.symm_comp_self,
    Function.comp_id, submatrix_id_id]

end TauCeti.CMType.HasWeightTamePart

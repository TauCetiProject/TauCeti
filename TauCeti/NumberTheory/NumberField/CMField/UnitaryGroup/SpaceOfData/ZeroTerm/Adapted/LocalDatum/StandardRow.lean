/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum.WeilAction
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.StandardData
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TameModulus
import TauCeti.NumberTheory.ThetaLift.StandardData.Translation

/-!
# `K₀` fixes the local datum of a standard row datum

Let `E` be a CM field with Weil data and `K₀ = G_f ∩ GL_r(Ô)`. In the Weil representation `ω_{a,c}`
of a pair of unitary groups, a point `(1, k)` with `k ∈ K₀` multiplies the local datum of a standard
row datum for a character `χ` by `a(det k) χ(det k_A)`, where `k_A` is the matrix of the components
of `k` at the places at which the datum is read.

For the standard row datum of a character `ν` of the norm-one ideles with a tame part on `S`, the
second factor is `ν(det k)`. So if `a = ν⁻¹ υ_1^m`, for the restriction `υ_1` of the splitting
character of the Weil data to the norm-one ideles, then `K₀` fixes the datum.

## Main results

* `TauCeti.WeilData.pairWeilRep_ofFinite_localDatum_standardRowSchwartzBruhat`: `K₀` acts on the
  local datum of a standard row datum by a scalar.
* `TauCeti.WeilData.pairWeilRep_ofFinite_localDatum_standardRowDatum_eq_self`: `K₀` fixes the local
  datum of the standard row datum of `ν` for `a = ν⁻¹ υ_1^m`.

## References

Adapted from `New.Exchange.pairWeil_stdRowDatum_eq_self` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the
character is split tame and the power of `υ_1` is half the rank of the source; here `ν` has a weight
and a tame part, the power is any natural number, and the action by a scalar is stated for any
character `χ` and any set of places.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open adelicUnitaryGroup TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n r b : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype b]
  [DecidableEq b] {s : n → ℤˣ} {t : r → ℤˣ} [DecidableEq (InfinitePlace E)]
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

section Reading

variable (a c : normOneAutomorphicCharacters E)
  {F : Type*} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F] {O : Subring F}
  {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
  (hO : IsOpen (O : Set F)) (hOc : IsCompact (O : Set F)) (χ : MulChar O ℂ)
  (hχ : IsLocallyConstant χ) (σ : b ⊕ r ≃ n) (z : Matrix b n O)

/-- **`K₀` acts on the local datum of a standard row datum by a scalar.** Let `k ∈ K₀` and let
`g ∈ GL_r(O)` be the matrix `π(k)`. Then `ω_{a,c}(1, k)` multiplies the local datum of the standard
row datum of `z` for the character `χ` by `a(det k) χ(det g)`. -/
theorem pairWeilRep_ofFinite_localDatum_standardRowSchwartzBruhat
    {k : finiteAdelicUnitaryGroup E r} (hk : k ∈ integralAdelicUnitaryGroup E r) {g : GL r O}
    (hg : GeneralLinearGroup.map O.subtype g = GeneralLinearGroup.map π (k : GL r 𝔸ᶠ[E]))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.pairWeilRep s t a c h₄ h₇ (1, ofFinite E t k)
        (W.localDatum (pairSigns t s) hc h (O.standardRowSchwartzBruhat hO hOc χ hχ σ z) v) =
      ((a.val (det E t (ofFinite E t k)) : ℂ) * χ (g : Matrix r r O).det) •
        W.localDatum (pairSigns t s) hc h (O.standardRowSchwartzBruhat hO hOc χ hχ σ z) v := by
  have h1 := W.pairWeilRep_ofFinite_localDatum_of_mem_integralAdelicUnitaryGroup (s := s) (s' := t)
    a c h₄ h₇ hc h (one_mem (integralAdelicUnitaryGroup E n)) hk
    (O.standardRowSchwartzBruhat hO hOc χ hχ σ z) v
  simp only [map_one, Subgroup.coe_one, ← hg,
    O.compactlySupportedRep_kroneckerHom_standardRowSchwartzBruhat, localDatum_smul_left,
    smul_smul] at h1
  simpa using h1

end Reading

variable {e : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}

/-- **`K₀` fixes the local datum of a standard row datum.** Let `ν` be a character of the norm-one
ideles, trivial on the principal ones, with a weight and a tame part on a finite set `S` that
contains no place together with its conjugate. In the Weil representation `ω_{a,c}` with
`a = ν⁻¹ υ_1^m`, for any `m` and any `c`, the points `(1, k)` with `k ∈ K₀` fix the local datum of
the standard row datum of `ν` at a matrix `z` over `∏_{v ∈ S} 𝒪_v`: the value `ν(det k)⁻¹` of `a`
cancels the factor `ν(det k)` by which translation by `k⁻¹` changes the datum. -/
theorem pairWeilRep_ofFinite_localDatum_standardRowDatum_eq_self
    (h : Φ.HasWeightTamePart e ψ ν) (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (m : ℕ) (c : normOneAutomorphicCharacters E) (σ : b ⊕ r ≃ n)
    (z : Matrix b n (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))))
    {k : finiteAdelicUnitaryGroup E r} (hk : k ∈ integralAdelicUnitaryGroup E r)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.pairWeilRep s t
        ((circleNormOneAutomorphicCharacter ν hν)⁻¹ * normOneAutomorphicRestriction W.υ ^ m) c h₄ h₇
        (1, ofFinite E t k)
        (W.localDatum (pairSigns t s) (indicatorOne_mul_star_eq_zero_iff.2 hS)
          (readsAt_restrictAt S.finite_toSet) (h.standardRowDatum hS σ z) v) =
      W.localDatum (pairSigns t s) (indicatorOne_mul_star_eq_zero_iff.2 hS)
        (readsAt_restrictAt S.finite_toSet) (h.standardRowDatum hS σ z) v := by
  have hr := readsAt_restrictAt (R := 𝓞 E) (K := E) S.finite_toSet
  obtain ⟨k₀, hk₀⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hk
  -- the components of `k` at `S`, as a matrix over `∏_{v ∈ S} 𝒪_v`
  let g : GL r (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))) :=
    GeneralLinearGroup.map (((restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))).comp
      (integralAdeles (𝓞 E) E).val.toRingHom).codRestrict _ fun x ↦ hr.map_mem_of_mem x.property) k₀
  have hg : GeneralLinearGroup.map (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).subtype g =
      GeneralLinearGroup.map (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))))
        (k : GL r 𝔸ᶠ[E]) := by
    rw [← hk₀, integralGL_def]
    ext i j
    simp [g, RingHom.codRestrict_apply]
  have hdet : det E t (ofFinite E t k) = finiteAdelicUnitaryGroup.detNormOne E r k :=
    Subtype.ext (coe_det_ofFinite k)
  rw [h.standardRowDatum_def hS]
  refine (W.pairWeilRep_ofFinite_localDatum_standardRowSchwartzBruhat h₄ h₇ _ c _ hr _ _ _ _ σ z hk
    hg v).trans ?_
  have hχ : semilocalIntegerCharacter S.finite_toSet ν g.val.det =
      ν (finiteAdelicUnitaryGroup.detNormOne E r k) := by
    rw [h.apply_detNormOne_eq_semilocalCharacter hS hk, ← GeneralLinearGroup.val_det_apply,
      semilocalIntegerCharacter_apply_units, GeneralLinearGroup.val_det_apply]
    have h_det := (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).subtype.map_det g.val
    rw [RingHom.mapMatrix_apply, ← GeneralLinearGroup.val_map_apply, hg,
      GeneralLinearGroup.val_map_apply] at h_det
    exact congrArg _ h_det
  simp only [hχ, hdet, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, _root_.mul_apply,
    _root_.inv_apply, _root_.pow_apply, W.isSplitting.normOneAutomorphicRestriction_detNormOne hk,
    one_pow, mul_one, Units.val_inv_eq_inv_val, coe_circleNormOneAutomorphicCharacter_apply,
    inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul]

end TauCeti.WeilData

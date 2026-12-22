/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.TameModulus
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level

/-!
# Characters of the CM norm-one torus on determinants of `K₀`

Let `E` be a CM field with CM type `Φ`, `U` the ideles of `E` of norm one to the maximal real
subfield, and `K₀ = G_f ∩ GL_n(Ô)` the integral points of the finite adelic unitary group. The
determinant of `g ∈ G_f`, with infinite components `1`, is a point of `U`
(`TauCeti.finiteAdelicUnitaryGroup.detNormOne`).

If `ν : U → S¹` has weight `e` and tame part `ψ` on a finite set `Q` of places, then for `k ∈ K₀`,
`ν(det k) = ∏_{v ∈ Q} ψ_v(det(k mod v))`. If `ν` is tame for an ideal `𝔪` with character `χ`
(`TauCeti.CMType.IsTameFor`), then `ν(det k) = χ(det(k mod 𝔪))`.

## Main results

* `TauCeti.CMType.HasWeightTamePart.apply_detNormOne`: `ν(det k) = ∏_{v ∈ Q} ψ_v(det(k mod v))`.
* `TauCeti.CMType.IsTameFor.apply_detNormOne`: `ν(det k) = χ(det(k mod 𝔪))`, and
  `TauCeti.CMType.IsTameFor.apply_det_ofFinite`: the same for `k` as a point of the adelic group.
* `TauCeti.CMType.HasWeightTamePart.apply_detNormOne_eq_one_of_mem_principalUnitaryLevel`,
  `TauCeti.CMType.HasWeightTamePart.apply_det_ofFinite_eq_one_of_mem_principalUnitaryLevel`:
  `ν(det k) = 1` for `k` in the principal level `K(N)`, if `ψ` is trivial at the places not dividing
  `N`.

## References

* Ported from `New.AutChar.HasWeight.apply_det_eq_charOfTamePart` and
  `New.Exchange.IsTameFor.apply_det` in `src/Lib/ClassField/HeckeCharacter/TameModulus.lean`,
  with the determinant formula of `New.AutChar.HasWeight.apply_det_eq_prod` in
  `src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean`, of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open IsDedekindDomain.FiniteAdeleRing (integralUnits)
open TauCeti.GlobalNumberFields

namespace TauCeti.CMType

open integralAdelicUnitaryGroup finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {Φ : CMType E}

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- **Characters on determinants of `K₀`.** If `ν` has weight `e` and tame part `ψ` on `Q`, then
for `k ∈ K₀`, `ν(det k) = ∏_{v ∈ Q} ψ_v(det(k mod v))`. -/
theorem HasWeightTamePart.apply_detNormOne {Q : Finset (HeightOneSpectrum (𝓞 E))}
    {e : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ ν) (k : integralAdelicUnitaryGroup E ι) :
    ν (detNormOne E ι k) = ∏ v : Q, ψ v (GeneralLinearGroup.det (residueProj E ι v.val k)) := by
  have hk : IdeleGroup.toFiniteIdele (𝓞 E) E (detNormOne E ι k : IdeleGroup (𝓞 E) E) ∈
      integralUnits (𝓞 E) E := by
    rw [coe_detNormOne, IdeleGroup.toFiniteIdele_ofFiniteIdele]
    exact det_mem_integralUnits k
  -- The infinite components of `det k` are `1`, so the weight character is trivial there.
  have hw : Φ.normOneWeightCharacter e (detNormOne E ι k) = 1 := by
    rw [← Circle.coe_eq_one, coe_normOneWeightCharacter_apply, coe_detNormOne]
    simp
  rw [h.apply _ hk, hw, one_mul]
  refine Finset.prod_congr rfl fun v _ ↦ congrArg (ψ v) ?_
  rw [← integralUnitsReduction_det]
  congr 1
  exact Subtype.ext <| (congrArg (IdeleGroup.toFiniteIdele (𝓞 E) E) (coe_detNormOne _)).trans
    (IdeleGroup.toFiniteIdele_ofFiniteIdele (𝓞 E) E _)

/-- **Characters on determinants of a principal level.** If `ν` has weight `e` and a tame part `ψ`
that is trivial at the places not dividing `N`, then `ν(det k) = 1` for `k` in the principal level
`K(N)`: such a `k` reduces to `1` at every place dividing `N`. -/
theorem HasWeightTamePart.apply_detNormOne_eq_one_of_mem_principalUnitaryLevel
    {Q : Finset (HeightOneSpectrum (𝓞 E))} {e : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : U →ₜ* Circle}
    (h : Φ.HasWeightTamePart e ψ ν) {N : Ideal (𝓞 E)}
    (hQ : ∀ v : Q, ψ v ≠ 1 → N ≤ v.val.asIdeal) {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ principalUnitaryLevel E ι N) : ν (detNormOne E ι k) = 1 := by
  have hk₀ := principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι N hk
  refine (h.apply_detNormOne ⟨k, hk₀⟩).trans (Finset.prod_eq_one fun v _ ↦ ?_)
  by_cases hv : ψ v = 1
  · rw [hv, _root_.one_apply]
  rw [residueProj_eq_one_of_mem_principalUnitaryLevel (hQ v hv) hk, map_one, map_one]

/-- If `ν` has weight `e` and a tame part `ψ` that is trivial at the places not dividing `N`, then
`ν(det (1, k)) = 1` for the point `(1, k)` of the adelic unitary group of any signs with finite
part `k ∈ K(N)`. -/
theorem HasWeightTamePart.apply_det_ofFinite_eq_one_of_mem_principalUnitaryLevel
    {Q : Finset (HeightOneSpectrum (𝓞 E))} {e : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : U →ₜ* Circle}
    (h : Φ.HasWeightTamePart e ψ ν) (s : ι → ℤˣ) {N : Ideal (𝓞 E)}
    (hQ : ∀ v : Q, ψ v ≠ 1 → N ≤ v.val.asIdeal) {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ principalUnitaryLevel E ι N) :
    ν (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s k)) = 1 := by
  rw [← h.apply_detNormOne_eq_one_of_mem_principalUnitaryLevel hQ hk]
  exact congrArg ν (Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite _))

namespace IsTameFor

variable {𝔪 : Ideal (𝓞 E)}
  {ν : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) →ₜ*
    Circle} {d : InfinitePlace E → ℤ}
  {χ : (𝓞 E ⧸ 𝔪)ˣ →* Circle}

/-- **Tame characters on determinants of `K₀`.** If `ν` is tame for `𝔪` with character `χ`, then
`ν(det k) = χ(det(k mod 𝔪))` for `k ∈ K₀`, where `k mod 𝔪` is read in `GL_n(𝓞_E ⧸ 𝔪)` through
`𝓞_E ⧸ 𝔪 ≃ Ô ⧸ 𝔪Ô`. -/
theorem apply_detNormOne (h : Φ.IsTameFor 𝔪 ν d χ) (k : integralAdelicUnitaryGroup E ι) :
    ν (detNormOne E ι k) =
      χ (Units.map (FiniteAdeleRing.quotientEquivQuotientCompletedIdeal E h.ne_bot).symm.toMonoidHom
        (GeneralLinearGroup.det (integralAdelicUnitaryReduction E ι 𝔪 k))) := by
  obtain ⟨-, Q, hQ, ψ, hν, -, rfl⟩ := isTameFor_iff.1 h
  rw [hν.apply_detNormOne, tamePartCharacter_apply]
  refine Finset.prod_congr rfl fun v _ ↦ congrArg (ψ v) (Units.ext ?_)
  obtain ⟨a, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective k
  rw [residueProj_apply, integralProj_integralAdelicUnitaryGroupEquiv,
    integralAdelicUnitaryReduction_apply, MulEquiv.symm_apply_apply,
    GeneralLinearGroup.map_det, GeneralLinearGroup.map_det, GeneralLinearGroup.map_det]
  simp

/-- If `ν` is tame for `𝔪` with character `χ`, then `ν(det (1, k)) = χ(det(k mod 𝔪))` for the point
`(1, k)` of the adelic unitary group of any signs with finite part `k ∈ K₀`. -/
theorem apply_det_ofFinite (h : Φ.IsTameFor 𝔪 ν d χ) (s : ι → ℤˣ)
    (k : integralAdelicUnitaryGroup E ι) :
    ν (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s k)) =
      χ (Units.map (FiniteAdeleRing.quotientEquivQuotientCompletedIdeal E h.ne_bot).symm.toMonoidHom
        (GeneralLinearGroup.det (integralAdelicUnitaryReduction E ι 𝔪 k))) := by
  rw [← h.apply_detNormOne]
  exact congrArg ν (Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite _))

end IsTameFor

end TauCeti.CMType

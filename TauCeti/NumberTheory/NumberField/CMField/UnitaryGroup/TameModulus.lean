/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.TameModulus
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level

/-!
# Characters of the CM norm-one torus on determinants of `K₀`

Let `E` be a CM field with CM type `Φ`, `U` the ideles of `E` of norm one to the maximal real
subfield, and `K₀ = G_f ∩ GL_n(Ô)` the integral points of the finite adelic unitary group. The
determinant of `g ∈ G_f`, with infinite components `1`, is a point of `U`.

If `ν : U → S¹` has weight `e` and tame part `ψ` on a finite set `Q` of places, then for `k ∈ K₀`,
`ν(det k) = ∏_{v ∈ Q} ψ_v(det(k mod v))`. If `ν` is tame for an ideal `𝔪` with character `χ`
(`TauCeti.CMType.IsTameFor`), then `ν(det k) = χ(det(k mod 𝔪))`.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.detNormOne`: the determinant `G_f → U`.

## Main results

* `TauCeti.CMType.HasWeightTamePart.apply_detNormOne`: `ν(det k) = ∏_{v ∈ Q} ψ_v(det(k mod v))`.
* `TauCeti.CMType.IsTameFor.apply_detNormOne`: `ν(det k) = χ(det(k mod 𝔪))`.

## References

* Ported from `New.AutChar.HasWeight.apply_det_eq_charOfTamePart` and
  `New.Exchange.IsTameFor.apply_det` in `src/Lib/ClassField/HeckeCharacter/TameModulus.lean` of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open IsDedekindDomain.FiniteAdeleRing (integralUnits integralAdeles completedIdeal)
open TauCeti.GlobalNumberFields

namespace TauCeti

/-! ### The determinant as a norm-one idele -/

section Determinant

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- A finite idele `a` with `a · conj(a) = 1`, extended by `1` at the infinite places, has norm one
to the maximal real subfield. -/
theorem ofFiniteIdele_mem_ker_ideleNormMap {a : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (ha : a * star a = 1) : IdeleGroup.ofFiniteIdele (𝓞 E) E a ∈ U := by
  -- Complex conjugation acts on the finite ideles by `star`.
  have hconj : Units.map
      (finiteAdeleGaloisAction (maximalRealSubfield E) E (complexConj E) : _ →* _) a = star a :=
    Units.ext <| by
      rw [Units.coe_map, MonoidHom.coe_ofClass, finiteAdeleGaloisAction_apply,
        ← finiteAdeleConj_def, finiteAdeleConj_apply, Units.coe_star]
  refine MonoidHom.mem_ker.2
    ((ideleNormMap_eq_one_iff_mul_smul_eq_one (complexConj_ne_one E) _).2 ?_)
  rw [← ofFiniteIdele_map_finiteAdeleGaloisAction, hconj, ← map_mul, ha, map_one]

variable (E ι) in
/-- The determinant `G_f → U` of the finite adelic unitary group, `g ↦ (1, det g)`: the norm-one
idele with infinite components `1` and finite part `det g`. -/
def finiteAdelicUnitaryGroup.detNormOne : finiteAdelicUnitaryGroup E ι →* U :=
  ((IdeleGroup.ofFiniteIdele (𝓞 E) E).comp
      (GeneralLinearGroup.det.comp (finiteAdelicUnitaryGroup E ι).subtype)).codRestrict _
    fun g ↦ ofFiniteIdele_mem_ker_ideleNormMap <| Units.ext <| by
      simpa using Unitary.mul_star_self_of_mem
        (det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property))

/-- The underlying idele of `detNormOne g` has infinite components `1` and finite part `det g`. -/
theorem finiteAdelicUnitaryGroup.coe_detNormOne (g : finiteAdelicUnitaryGroup E ι) :
    (finiteAdelicUnitaryGroup.detNormOne E ι g : IdeleGroup (𝓞 E) E) =
      IdeleGroup.ofFiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (g : GL ι (FiniteAdeleRing (𝓞 E) E))) :=
  -- `detNormOne` is a `codRestrict` of this composite.
  (rfl)

open integralAdelicUnitaryGroup in
/-- The determinant of `k ∈ K₀` is an everywhere-integral finite idele. -/
theorem integralAdelicUnitaryGroup.det_mem_integralUnits (k : integralAdelicUnitaryGroup E ι) :
    GeneralLinearGroup.det ((k : finiteAdelicUnitaryGroup E ι) : GL ι (FiniteAdeleRing (𝓞 E) E)) ∈
      integralUnits (𝓞 E) E := by
  obtain ⟨a, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective k
  rw [coe_integralAdelicUnitaryGroupEquiv, FiniteAdeleRing.det_integralGL,
    ← FiniteAdeleRing.range_units_map_val_eq_integralUnits]
  exact MonoidHom.mem_range.2 ⟨_, rfl⟩

open integralAdelicUnitaryGroup in
/-- The reduction at `v` of the determinant of `k ∈ K₀` is the determinant of the reduction
`k mod v`. -/
theorem integralAdelicUnitaryGroup.integralUnitsReduction_det (v : HeightOneSpectrum (𝓞 E))
    (k : integralAdelicUnitaryGroup E ι) :
    v.integralUnitsReduction ⟨_, det_mem_integralUnits k⟩ =
      GeneralLinearGroup.det (residueProj E ι v k) := by
  obtain ⟨a, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective k
  have hz : Units.map ((integralAdeles (𝓞 E) E).val.toRingHom : _ →* FiniteAdeleRing (𝓞 E) E)
      (GeneralLinearGroup.det (a : GL ι (integralAdeles (𝓞 E) E))) = GeneralLinearGroup.det
        ((integralAdelicUnitaryGroupEquiv E ι a : finiteAdelicUnitaryGroup E ι) : GL ι _) := by
    rw [coe_integralAdelicUnitaryGroupEquiv, FiniteAdeleRing.det_integralGL]
  refine Units.ext ?_
  rw [← v.residue_integralProj_units _ ⟨_, det_mem_integralUnits _⟩ hz, residueProj_apply,
    integralProj_integralAdelicUnitaryGroupEquiv, GeneralLinearGroup.map_det,
    GeneralLinearGroup.map_det]
  simp

end Determinant

/-! ### Characters on determinants of `K₀` and characters tame for a modulus -/

namespace CMType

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
  simp [HeightOneSpectrum.quotientResidue_symm_quotientEquiv_mk]

end IsTameFor

end CMType

end TauCeti

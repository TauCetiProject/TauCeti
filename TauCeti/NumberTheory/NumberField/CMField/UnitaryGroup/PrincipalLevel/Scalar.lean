/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.ResidueReduction
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Units
import TauCeti.NumberTheory.NumberField.CMField.SplitIdele
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Scalar matrices at principal unitary levels

An integral norm-one scalar gives a central element of the integral finite adelic unitary
subgroup. In positive rank its principal level condition is exactly the scalar congruence.
At squarefree level a scalar supported on a split pair can therefore have period exactly
`Nm(w) - 1`, while being trivial modulo the auxiliary primes outside that pair.
In rank one, the finite part of an integral norm-one idele that reduces to one at the places of a
finite set `S` lies in the principal level `K(∏_{v ∈ S} v)`.

The power test follows `New.Data.scalarFin_scalingGenerator_pow_mem_levelX_iff` in
`grh/src/New/UpperBound/Size/ShortColumns.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

open FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In positive rank, a scalar matrix belongs to a principal level exactly when the scalar
is congruent to one modulo the completed ideal. -/
theorem finiteAdelicUnitaryGroup.integralScalar_mem_principalUnitaryLevel_iff [Nonempty ι]
    (z : unitary (integralAdeles (𝓞 E) E)) (N : Ideal (𝓞 E)) :
    integralScalar E ι z ∈ principalUnitaryLevel E ι N ↔
      (z : integralAdeles (𝓞 E) E) - 1 ∈ completedIdeal E N := by
  have hscalar : (integralScalar E ι z : GL ι 𝔸ᶠ[E]) =
      integralGL E ι (GeneralLinearGroup.scalar ι (Unitary.toUnits z)) := by
    rw [coe_integralScalar, integralGL_def, GeneralLinearGroup.map_scalar]
  simpa only [Unitary.val_toUnits_apply] using
    mem_principalUnitaryLevel_iff_of_eq_integralGL_scalar hscalar N

/-- In positive rank, a scalar matrix belongs to a squarefree principal level exactly when its
scalar reduces to one at each prime of the level. -/
theorem finiteAdelicUnitaryGroup.integralScalar_mem_principalUnitaryLevel_prod_iff [Nonempty ι]
    (z : unitary (integralAdeles (𝓞 E) E)) (S : Finset (HeightOneSpectrum (𝓞 E))) :
    integralScalar E ι z ∈ principalUnitaryLevel E ι (∏ v ∈ S, v.asIdeal) ↔
      ∀ v ∈ S, IsLocalRing.residue _ (integralProj E v (z : integralAdeles (𝓞 E) E)) = 1 := by
  rw [integralScalar_mem_principalUnitaryLevel_iff, mem_completedIdeal_prod_asIdeal_iff]
  simp only [map_sub, map_one, sub_eq_zero]

/-- In positive rank, if a scalar matrix belongs to an auxiliary squarefree principal level,
its power belongs to the level with one new prime `w` exactly when the scalar power reduces to
one at `w`. -/
theorem finiteAdelicUnitaryGroup.integralScalar_pow_mem_principalUnitaryLevel_cons_iff [Nonempty ι]
    (z : unitary (integralAdeles (𝓞 E) E)) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (w : HeightOneSpectrum (𝓞 E)) (hS : w ∉ S)
    (hz : integralScalar E ι z ∈ principalUnitaryLevel E ι (∏ v ∈ S, v.asIdeal)) (i : ℕ) :
    (integralScalar E ι z) ^ i ∈ principalUnitaryLevel E ι (∏ v ∈ S.cons w hS, v.asIdeal) ↔
      IsLocalRing.residue _ (integralProj E w (↑(z ^ i) : integralAdeles (𝓞 E) E)) = 1 := by
  have haux := pow_mem hz i
  rw [← map_pow, integralScalar_mem_principalUnitaryLevel_prod_iff] at haux
  rw [← map_pow, integralScalar_mem_principalUnitaryLevel_prod_iff, Finset.forall_mem_cons]
  exact and_iff_left haux

open GlobalNumberFields in
/-- An integral norm-one idele that reduces to `1` at every place of `S` has finite part in the
principal level `K(∏_{v ∈ S} v)`. -/
theorem finiteAdelicUnitaryGroup.ofNormOne_mem_principalUnitaryLevel
    {S : Finset (HeightOneSpectrum (𝓞 E))} (x : normOneIntegralIdeles (maximalRealSubfield E) E)
    (hx : normOneResidueReduction (maximalRealSubfield E) E S x = 1) :
    ofNormOne E x.val ∈ principalUnitaryLevel E Unit (∏ v ∈ S, v.asIdeal) := by
  let y : integralUnits (𝓞 E) E := ⟨_, mem_normOneIntegralIdeles.mp x.property⟩
  obtain ⟨z, hz⟩ := exists_unitary_integralAdeles_of_integralUnits y
    (mem_unitary_units_iff.2 (toFiniteIdele_mem_unitary_of_mem_normOneIdeles x.val.property))
  have he : ofNormOne E x.val = integralScalar E Unit z :=
    Subtype.ext (by rw [coe_ofNormOne, coe_integralScalar, hz])
  refine he ▸ (integralScalar_mem_principalUnitaryLevel_prod_iff z S).2 fun v hv ↦ ?_
  have hres := v.residue_integralProj_units (Unitary.toUnits z) y hz
  rw [Unitary.val_toUnits_apply] at hres
  rw [hres]
  simpa [y] using congrArg Units.val (congrFun hx ⟨v, hv⟩)

end TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

open FiniteAdeleRing TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In positive rank, a split place contributes a central scalar of period `Nm(w) - 1`
modulo a squarefree principal level containing `w` but not its conjugate. The scalar is one
away from the conjugate pair. The residue test at `w` is on the scalar power, and hence also
tests any diagonal entry of the matrix power, since each such entry is that scalar. -/
theorem exists_integralScalar_pow_mem_principalUnitaryLevel_iff_dvd [Nonempty ι]
    (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : w ∉ S) (hSc : w.conjPlace ∉ S) :
    ∃ z : unitary (integralAdeles (𝓞 E) E),
      finiteAdelicUnitaryGroup.integralScalar E ι z ∈
        principalUnitaryLevel E ι (∏ v ∈ S, v.asIdeal) ∧
      (∀ v, v ≠ w → v ≠ w.conjPlace → ((z : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v = 1) ∧
      ∀ i : ℕ,
        (IsLocalRing.residue _ (integralProj E w (↑(z ^ i) : integralAdeles (𝓞 E) E)) = 1 ↔
          Ideal.absNorm w.asIdeal - 1 ∣ i) ∧
        ((finiteAdelicUnitaryGroup.integralScalar E ι z) ^ i ∈
          principalUnitaryLevel E ι (∏ v ∈ S.cons w hS, v.asIdeal) ↔
          Ideal.absNorm w.asIdeal - 1 ∣ i) := by
  classical
  obtain ⟨x, hx, hsupp, horder⟩ := w.exists_unitary_integral_idele_residue_generator hw
  obtain ⟨z, hz⟩ := exists_unitary_integralAdeles_of_integralUnits x hx
  have hres (v : HeightOneSpectrum (𝓞 E)) :
      IsLocalRing.residue _ (integralProj E v (z : integralAdeles (𝓞 E) E)) =
        (v.integralUnitsReduction x : IsLocalRing.ResidueField (v.adicCompletionIntegers E)) := by
    simpa only [Unitary.val_toUnits_apply] using
      v.residue_integralProj_units (Unitary.toUnits z) x hz
  have haux : finiteAdelicUnitaryGroup.integralScalar E ι z ∈
      principalUnitaryLevel E ι (∏ v ∈ S, v.asIdeal) := by
    apply (finiteAdelicUnitaryGroup.integralScalar_mem_principalUnitaryLevel_prod_iff z S).2
    intro v hv
    rw [hres, v.integralUnitsReduction_eq_of_unitsProj_eq x 1
      (hsupp v (ne_of_mem_of_not_mem hv hS) (ne_of_mem_of_not_mem hv hSc)), map_one, Units.val_one]
  refine ⟨z, haux, ?_, fun i ↦ ?_⟩
  · intro v hv hvc
    have he : ((z : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) = (x : (𝔸ᶠ[E])ˣ) := by
      simpa [Units.coe_map, Unitary.val_toUnits_apply] using congrArg Units.val hz
    rw [he]
    simpa only [coe_unitsProj_apply, Units.val_one] using congrArg Units.val (hsupp v hv hvc)
  have hpow : IsLocalRing.residue _ (integralProj E w (↑(z ^ i) : integralAdeles (𝓞 E) E)) = 1 ↔
      w.integralUnitsReduction x ^ i = 1 := by
    simp only [SubmonoidClass.coe_pow, map_pow, hres]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      (Units.ext_iff : w.integralUnitsReduction x ^ i = 1 ↔ _).symm
  have hw' := hpow.trans (orderOf_dvd_iff_pow_eq_one (x := w.integralUnitsReduction x)).symm
  rw [horder] at hw'
  exact ⟨hw', (finiteAdelicUnitaryGroup.integralScalar_pow_mem_principalUnitaryLevel_cons_iff
    z S w hS haux i).trans hw'⟩

/-- A single central integral scalar matrix works for all squarefree principal levels avoiding
`w.conjPlace`: its powers lie in such a level precisely when the level avoids `w` as well or the
exponent is divisible by `Nm(w) - 1`. At a conjugation-fixed place the identity suffices. -/
theorem exists_scalar_pow_mem_principalUnitaryLevel_iff [Nonempty ι]
    (w : HeightOneSpectrum (𝓞 E)) :
    ∃ g : finiteAdelicUnitaryGroup E ι,
      (g : GL ι 𝔸ᶠ[E]) ∈ (GeneralLinearGroup.scalar ι).range ∧
      g ∈ Subgroup.center (finiteAdelicUnitaryGroup E ι) ∧
      g ∈ integralAdelicUnitaryGroup E ι ∧
      ∀ (S : Finset (HeightOneSpectrum (𝓞 E))), w.conjPlace ∉ S → ∀ n : ℕ,
        g ^ n ∈ principalUnitaryLevel E ι (∏ v ∈ S, v.asIdeal) ↔
          w ∉ S ∨ (Ideal.absNorm w.asIdeal - 1) ∣ n := by
  classical
  by_cases hw : w.conjPlace = w
  · refine ⟨1, ⟨1, by simp⟩, Subgroup.one_mem _, Subgroup.one_mem _, fun S hS n ↦ ?_⟩
    simp [show w ∉ S from hw ▸ hS]
  obtain ⟨x, hx, hs, ho⟩ := w.exists_unitary_integral_idele_residue_generator hw
  obtain ⟨z, hz⟩ := exists_unitary_integralAdeles_of_integralUnits x hx
  let g := finiteAdelicUnitaryGroup.integralScalar E ι z
  refine ⟨g, ⟨_, (finiteAdelicUnitaryGroup.coe_integralScalar z).symm⟩, ?_,
    finiteAdelicUnitaryGroup.integralScalar_mem_integralAdelicUnitaryGroup z, fun S hS n ↦ ?_⟩
  · exact Subgroup.mem_center_iff.mpr fun h ↦
      (finiteAdelicUnitaryGroup.commute_integralScalar z h).eq.symm
  have hr (v : HeightOneSpectrum (𝓞 E)) :
      (↑(z ^ n) : integralAdeles (𝓞 E) E) - 1 ∈ completedIdeal E v.asIdeal ↔
        v.integralUnitsReduction x ^ n = 1 := by
    have hzn : Units.map (integralAdeles (𝓞 E) E).val.toRingHom (Unitary.toUnits (z ^ n)) =
        (x ^ n).val := by
      simpa only [map_pow, Subgroup.coe_pow] using congrArg (· ^ n) hz
    rw [← Unitary.val_toUnits_apply (z ^ n),
      v.sub_one_mem_completedIdeal_iff_integralUnitsReduction_eq_one
        (Unitary.toUnits (z ^ n)) (x ^ n) hzn, map_pow]
  rw [show g = finiteAdelicUnitaryGroup.integralScalar E ι z from rfl, ← map_pow,
    finiteAdelicUnitaryGroup.integralScalar_mem_principalUnitaryLevel_iff,
    completedIdeal_prod_eq_iInf E (fun v _ v' _ hne ↦ v.isCoprime_of_ne v' hne)]
  simp only [Submodule.mem_iInf, hr]
  constructor
  · intro h
    by_cases hws : w ∈ S
    · exact Or.inr (ho ▸ orderOf_dvd_iff_pow_eq_one.mpr (h w hws))
    · exact Or.inl hws
  · intro h v hv
    rcases eq_or_ne v w with rfl | hvw
    · exact orderOf_dvd_iff_pow_eq_one.mp (ho.symm ▸ h.resolve_left (not_not_intro hv))
    · have hvone := v.integralUnitsReduction_eq_of_unitsProj_eq x 1
        (by simpa only [Subgroup.coe_one] using hs v hvw (ne_of_mem_of_not_mem hv hS))
      simp [hvone]

end IsDedekindDomain.HeightOneSpectrum

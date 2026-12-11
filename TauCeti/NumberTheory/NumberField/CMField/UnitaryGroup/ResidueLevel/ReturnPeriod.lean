/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EmbRowStabilizer
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Units
import TauCeti.NumberTheory.NumberField.CMField.SplitIdele
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar

/-!
# Scalar translations at split places

The scalar matrix of an integral norm-one idele lies in the standard compact subgroup of the
finite adelic unitary group. Its reduction is the scalar matrix of the reduced idele. A residue
generator at a split prime `w` therefore gives a central translation with return period
`Nm(w) - 1` at levels detecting scalars at `w`, such as a level that fixes a coordinate row.

The return-period argument follows `New.Data.scalarFin_scalingGenerator_pow_mem_levelX_iff`
in `New/UpperBound/Size/ShortColumns.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FiniteAdeleRing Matrix NumberField
open NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At each finite place, the component of a scalar matrix is the scalar of the local idele. -/
theorem finiteAdelicUnitaryGroup.proj_eq_scalar {g : finiteAdelicUnitaryGroup E ι}
    {z : (𝔸ᶠ[E])ˣ} (hg : (g : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι z)
    (v : HeightOneSpectrum (𝓞 E)) :
    proj E ι v g = GeneralLinearGroup.scalar ι (unitsProj E v z) := by
  rw [proj_eq_map, hg, GeneralLinearGroup.map_scalar]
  apply congrArg (GeneralLinearGroup.scalar ι) ∘ Units.ext
  simp [FiniteAdeleRing.proj_apply]

namespace finiteAdelicUnitaryGroup

/-- A scalar matrix is supported on any set outside which its idele is trivial. -/
theorem scalar_mem_supportedOn {g : finiteAdelicUnitaryGroup E ι} {z : (𝔸ᶠ[E])ˣ}
    (hg : (g : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι z) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hs : ∀ v ∉ S, unitsProj E v z = 1) : g ∈ supportedOn E ι S :=
  mem_supportedOn_iff.2 fun v hv ↦ by rw [proj_eq_scalar hg, hs v hv, map_one]

end finiteAdelicUnitaryGroup

namespace integralAdelicUnitaryGroup

/-- The residue of an integral scalar matrix is the scalar matrix of the reduced idele. -/
theorem residueProj_eq_scalar {g : integralAdelicUnitaryGroup E ι} {z : integralUnits (𝓞 E) E}
    (hg : ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ)) (v : HeightOneSpectrum (𝓞 E)) :
    residueProj E ι v g = GeneralLinearGroup.scalar ι (v.integralUnitsReduction z) := by
  let a : (v.adicCompletionIntegers E).unitGroup :=
    ⟨unitsProj E v z, (Valuation.mem_unitGroup_iff _ Valued.v _).2 (by
      rw [coe_unitsProj_apply]
      exact mem_integralUnits_iff.1 z.property v)⟩
  have hlocal : integralProj E ι v g =
      GeneralLinearGroup.scalar ι ((v.adicCompletionIntegers E).unitGroupMulEquiv a) := by
    rw [integralProj_eq_iff, finiteAdelicUnitaryGroup.proj_eq_scalar hg,
      GeneralLinearGroup.map_scalar]
    apply congrArg (GeneralLinearGroup.scalar ι) ∘ Units.ext
    simp [a]
  rw [residueProj_apply, hlocal, GeneralLinearGroup.map_scalar,
    integralUnitsReduction_eq_of_unitsProj_eq v z a rfl]
  exact congrArg (GeneralLinearGroup.scalar ι) (Units.ext
    (ValuationSubring.coe_unitGroupToResidueFieldUnits_apply _ _).symm)

open finiteAdelicUnitaryGroup

/-- If the orders at the tested places divide the order at the selected place, a power of an
integral scalar lies in a scalar-detecting residue level exactly when the selected residue order
divides the exponent. -/
theorem scalar_pow_mem_residueLevel_iff_orderOf_dvd {g : integralAdelicUnitaryGroup E ι}
    {z : integralUnits (𝓞 E) E}
    (hg : ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ)) {σ : Type*}
    (w : σ → HeightOneSpectrum (𝓞 E)) (i : σ)
    {H : Subgroup (∀ j, GL ι (IsLocalRing.ResidueField ((w j).adicCompletionIntegers E)))}
    (hH : ∀ u : (∀ j, (IsLocalRing.ResidueField ((w j).adicCompletionIntegers E))ˣ),
      (fun j ↦ GeneralLinearGroup.scalar ι (u j)) ∈ H → u i = 1)
    (hs : ∀ j, orderOf ((w j).integralUnitsReduction z) ∣ orderOf ((w i).integralUnitsReduction z))
    (n : ℕ) :
    (g : finiteAdelicUnitaryGroup E ι) ^ n ∈ residueLevel E ι w H ↔
      orderOf ((w i).integralUnitsReduction z) ∣ n := by
  rw [← Subgroup.coe_pow, coe_mem_residueLevel_iff, map_pow]
  have hred : residuePi E ι w g ^ n = fun j ↦
      GeneralLinearGroup.scalar ι (((w j).integralUnitsReduction z) ^ n) := by
    funext j
    rw [Pi.pow_apply, residuePi_apply, residueProj_eq_scalar hg, map_pow]
  rw [hred]
  refine ⟨fun hn ↦ orderOf_dvd_iff_pow_eq_one.mpr (hH _ hn), fun hn ↦ ?_⟩
  suffices (fun j ↦ GeneralLinearGroup.scalar ι (((w j).integralUnitsReduction z) ^ n)) = 1 by
    rw [this]
    exact H.one_mem
  funext j
  rw [orderOf_dvd_iff_pow_eq_one.mp ((hs j).trans hn), map_one, Pi.one_apply]

/-- If the scalar idele has trivial reductions at the auxiliary places, its matrix belongs to the
auxiliary level. In the intersection with the row-fixing level at `w`, its return period is the
order of its residue unit at `w i`, provided the orders at the places of `w` divide that order.
Here `e` is the index of the fixed row. -/
theorem scalar_mem_residueLevel_and_pow_mem_inf_iff_orderOf_dvd
    {g : integralAdelicUnitaryGroup E ι}
    {z : integralUnits (𝓞 E) E}
    (hg : ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ)) {σ τ : Type*}
    (w : σ → HeightOneSpectrum (𝓞 E)) (i : σ) (v : τ → HeightOneSpectrum (𝓞 E)) (e : ι)
    (hs : ∀ j, orderOf ((w j).integralUnitsReduction z) ∣ orderOf ((w i).integralUnitsReduction z))
    (hv : ∀ j, (v j).integralUnitsReduction z = 1) :
    let H := Subgroup.pi Set.univ fun j ↦ embRowStabilizer
      (RingHom.id (IsLocalRing.ResidueField ((w j).adicCompletionIntegers E)))
      (Matrix.of fun _ : Unit ↦ Pi.single e 1) (Function.Embedding.refl ι)
    (g : finiteAdelicUnitaryGroup E ι) ∈ residueLevel E ι v ⊥ ∧
      ∀ n : ℕ, (g : finiteAdelicUnitaryGroup E ι) ^ n ∈
        residueLevel E ι v ⊥ ⊓ residueLevel E ι w H ↔
        orderOf ((w i).integralUnitsReduction z) ∣ n := by
  intro H
  have haux : (g : finiteAdelicUnitaryGroup E ι) ∈ residueLevel E ι v ⊥ := by
    rw [coe_mem_residueLevel_iff, Subgroup.mem_bot]
    funext j
    rw [residuePi_apply, Pi.one_apply, residueProj_eq_scalar hg, hv j, map_one]
  refine ⟨haux, fun n ↦ ?_⟩
  rw [Subgroup.mem_inf, and_iff_right (pow_mem haux n)]
  exact scalar_pow_mem_residueLevel_iff_orderOf_dvd hg w i
    (fun _ hx ↦ eq_one_of_mem_pi_embRowStabilizer i e hx rfl) hs n

end integralAdelicUnitaryGroup

open integralAdelicUnitaryGroup finiteAdelicUnitaryGroup

private theorem exists_split_central_scalar (w : HeightOneSpectrum (𝓞 E))
    (hw : w.conjPlace ≠ w) :
    ∃ (g : integralAdelicUnitaryGroup E ι) (z : integralUnits (𝓞 E) E),
      (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ) ∧
      orderOf (w.integralUnitsReduction z) = Ideal.absNorm w.asIdeal - 1 ∧
      ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
        GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ) ∧
      (g : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι {w, w.conjPlace} ∧
      (g : finiteAdelicUnitaryGroup E ι) ∈ Subgroup.center (finiteAdelicUnitaryGroup E ι) ∧
      (∀ p : HeightOneSpectrum (𝓞 E), p ≠ w → p ≠ w.conjPlace → p.integralUnitsReduction z = 1) ∧
      ∀ p : HeightOneSpectrum (𝓞 E),
        orderOf (p.integralUnitsReduction z) ∣ orderOf (w.integralUnitsReduction z) := by
  obtain ⟨z, hz, hs, ho⟩ := w.exists_unitary_integral_idele_residue_generator hw
  obtain ⟨a, ha⟩ := exists_unitary_integralAdeles_of_integralUnits z hz
  let g : integralAdelicUnitaryGroup E ι :=
    ⟨integralScalar E ι a, integralScalar_mem_integralAdelicUnitaryGroup a⟩
  have hg : ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ) :=
    (coe_integralScalar a).trans (congrArg (GeneralLinearGroup.scalar ι) ha)
  have hred (p : HeightOneSpectrum (𝓞 E)) (hp : p ≠ w) (hc : p ≠ w.conjPlace) :=
    p.integralUnitsReduction_eq_one_of_unitsProj_eq_one z (hs p hp hc)
  refine ⟨g, z, hz, ho, hg, scalar_mem_supportedOn hg ?_,
    Subgroup.scalar_mem_center hg, hred, ?_⟩
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp
    exact hs p hp.1 hp.2
  · intro p
    rcases eq_or_ne p w with rfl | hp
    · exact dvd_rfl
    rcases eq_or_ne p w.conjPlace with rfl | hc
    · have h := orderOf_dvd_natCard (w.conjPlace.integralUnitsReduction z)
      rwa [Nat.card_units, natCard_residueField_adicCompletionIntegers_eq_absNorm,
        absNorm_asIdeal_conjPlace, ← ho] at h
    · rw [hred p hp hc, orderOf_one]
      exact one_dvd _

/-- A split place in a residue level supplies a central scalar translation with exact return
period `Nm(w i) - 1`, provided the subgroup used to cut out the level detects scalar matrices
at `i` among scalar tuples. The translation is trivial off the split pair; either member of
that pair may occur among the tested places. -/
theorem exists_central_scalar_pow_mem_residueLevel_iff {σ : Type*}
    (w : σ → HeightOneSpectrum (𝓞 E)) (i : σ) (hw : (w i).conjPlace ≠ w i)
    (H : Subgroup (∀ j, GL ι (IsLocalRing.ResidueField ((w j).adicCompletionIntegers E))))
    (hH : ∀ u : (∀ j, (IsLocalRing.ResidueField ((w j).adicCompletionIntegers E))ˣ),
      (fun j ↦ GeneralLinearGroup.scalar ι (u j)) ∈ H → u i = 1) :
    ∃ (g : integralAdelicUnitaryGroup E ι) (z : integralUnits (𝓞 E) E),
      (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ) ∧
      orderOf ((w i).integralUnitsReduction z) = Ideal.absNorm (w i).asIdeal - 1 ∧
      ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
        GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ) ∧
      (g : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι {w i, (w i).conjPlace} ∧
      (g : finiteAdelicUnitaryGroup E ι) ∈ Subgroup.center (finiteAdelicUnitaryGroup E ι) ∧
      ∀ n : ℕ, (g : finiteAdelicUnitaryGroup E ι) ^ n ∈ residueLevel E ι w H ↔
        Ideal.absNorm (w i).asIdeal - 1 ∣ n := by
  obtain ⟨g, z, hz, ho, hg, hs, hc, _, horder⟩ := exists_split_central_scalar (ι := ι) (w i) hw
  refine ⟨g, z, hz, ho, hg, hs, hc, fun n ↦ ?_⟩
  simpa only [ho] using scalar_pow_mem_residueLevel_iff_orderOf_dvd hg w i hH
    (fun j ↦ horder (w j)) n

/-- The level that is trivial at the auxiliary places and fixes a coordinate row at the level
places has a central scalar translation at `w i` whose return period is `Nm(w i) - 1`.
Here `e` is the index of the fixed row (the last row in the usual mirabolic level). The same
translation belongs to the auxiliary level alone, not just its standard compact overgroup. -/
theorem exists_central_scalar_pow_mem_row_residueLevel_iff {σ τ : Type*}
    (w : σ → HeightOneSpectrum (𝓞 E)) (i : σ) (hw : (w i).conjPlace ≠ w i)
    (v : τ → HeightOneSpectrum (𝓞 E)) (hv : ∀ j, v j ≠ w i ∧ v j ≠ (w i).conjPlace)
    (e : ι) :
    let H := Subgroup.pi Set.univ fun j ↦ embRowStabilizer
      (RingHom.id (IsLocalRing.ResidueField ((w j).adicCompletionIntegers E)))
      (Matrix.of fun _ : Unit ↦ Pi.single e 1) (Function.Embedding.refl ι)
    ∃ (g : integralAdelicUnitaryGroup E ι) (z : integralUnits (𝓞 E) E),
      (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ) ∧
      orderOf ((w i).integralUnitsReduction z) = Ideal.absNorm (w i).asIdeal - 1 ∧
      ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
        GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ) ∧
      (g : finiteAdelicUnitaryGroup E ι) ∈ Subgroup.center (finiteAdelicUnitaryGroup E ι) ∧
      (g : finiteAdelicUnitaryGroup E ι) ∈ residueLevel E ι v ⊥ ∧
      ∀ n : ℕ, (g : finiteAdelicUnitaryGroup E ι) ^ n ∈
        residueLevel E ι v ⊥ ⊓ residueLevel E ι w H ↔ Ideal.absNorm (w i).asIdeal - 1 ∣ n := by
  intro H
  obtain ⟨g, z, hz, ho, hg, _, hc, hred, horder⟩ := exists_split_central_scalar (ι := ι) (w i) hw
  obtain ⟨haux, hp⟩ := scalar_mem_residueLevel_and_pow_mem_inf_iff_orderOf_dvd hg w i v e
    (fun j ↦ horder (w j)) (fun j ↦ hred (v j) (hv j).1 (hv j).2)
  exact ⟨g, z, hz, ho, hg, hc, haux, by simpa only [ho] using hp⟩

end TauCeti

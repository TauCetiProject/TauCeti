/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EmbRowStabilizer
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
import TauCeti.NumberTheory.NumberField.CMField.SplitIdele
import TauCeti.Topology.Algebra.Star.Unitary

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

/-- The scalar matrix of an integral norm-one idele is in the integral unitary group. -/
theorem exists_integralAdelicUnitaryGroup_scalar (z : integralUnits (𝓞 E) E)
    (hz : (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ)) :
    ∃ g : integralAdelicUnitaryGroup E ι,
      ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
        GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ) := by
  have hz' := Unitary.star_mul_self_of_mem (mem_unitary_units_iff.mp hz)
  let A := GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ)
  have hA : A ∈ unitarySubgroup (GL ι 𝔸ᶠ[E]) := by
    rw [mem_unitarySubgroup_iff, mem_unitary_units_iff, Matrix.mem_unitaryGroup_iff']
    simp [A, Matrix.scalar_apply, Matrix.star_eq_conjTranspose, diagonal_mul_diagonal, hz']
  refine ⟨⟨⟨A, hA⟩, mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.2 ?_⟩, rfl⟩
  obtain ⟨u, hu⟩ := (range_units_map_val_eq_integralUnits (𝓞 E) E).ge z.property
  exact ⟨GeneralLinearGroup.scalar ι u, by
    rw [integralGL_def, GeneralLinearGroup.map_scalar, hu]⟩

/-- At each finite place, the component of a scalar matrix is the scalar of the local idele. -/
theorem finiteAdelicUnitaryGroup.proj_eq_scalar {g : finiteAdelicUnitaryGroup E ι}
    {z : (𝔸ᶠ[E])ˣ} (hg : (g : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι z)
    (v : HeightOneSpectrum (𝓞 E)) :
    proj E ι v g = GeneralLinearGroup.scalar ι (unitsProj E v z) := by
  rw [proj_eq_map, hg, GeneralLinearGroup.map_scalar]
  apply congrArg (GeneralLinearGroup.scalar ι) ∘ Units.ext
  simp [FiniteAdeleRing.proj_apply]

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

end integralAdelicUnitaryGroup

open integralAdelicUnitaryGroup finiteAdelicUnitaryGroup

/-- A split place in a residue level supplies a central scalar translation with exact return
period `Nm(w i) - 1`, provided the subgroup used to cut out the level detects scalar matrices
at `i`. The translation is trivial off the split pair, so it also lies in any auxiliary residue
level disjoint from that pair. Another occurrence of the place `w i` does not affect the period. -/
theorem exists_central_scalar_pow_mem_residueLevel_iff {σ : Type*}
    (w : σ → HeightOneSpectrum (𝓞 E)) (i : σ) (hconj : ∀ j, (w i).conjPlace ≠ w j)
    (H : Subgroup (∀ j, GL ι (IsLocalRing.ResidueField ((w j).adicCompletionIntegers E))))
    (hH : ∀ x ∈ H, ∀ u, x i = GeneralLinearGroup.scalar ι u → u = 1) :
    ∃ (g : integralAdelicUnitaryGroup E ι) (z : integralUnits (𝓞 E) E),
      (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ) ∧
      orderOf ((w i).integralUnitsReduction z) = Ideal.absNorm (w i).asIdeal - 1 ∧
      ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
        GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ) ∧
      (g : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι {w i, (w i).conjPlace} ∧
      (g : finiteAdelicUnitaryGroup E ι) ∈ Subgroup.center (finiteAdelicUnitaryGroup E ι) ∧
      ∀ n : ℕ, (g : finiteAdelicUnitaryGroup E ι) ^ n ∈ residueLevel E ι w H ↔
        Ideal.absNorm (w i).asIdeal - 1 ∣ n := by
  obtain ⟨z, hz, hs, ho⟩ := (w i).exists_unitary_integral_idele_residue_generator (hconj i)
  obtain ⟨g, hg⟩ := exists_integralAdelicUnitaryGroup_scalar (ι := ι) z hz
  refine ⟨g, z, hz, ho, hg, mem_supportedOn_iff.2 ?_, Subgroup.mem_center_iff.2 ?_, ?_⟩
  · intro v hv
    rw [proj_eq_scalar hg, hs v (fun h ↦ hv (by simp [h])) (fun h ↦ hv (by simp [h])), map_one]
  · intro k
    apply Subtype.ext
    simpa only [Subgroup.coe_mul, hg] using
      (GeneralLinearGroup.scalar_commute (z : (𝔸ᶠ[E])ˣ) (k : GL ι 𝔸ᶠ[E])).symm
  · intro n
    rw [← Subgroup.coe_pow, coe_mem_residueLevel_iff, map_pow, ← ho, orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro hn
      apply hH _ hn
      simp only [Pi.pow_apply, residuePi_apply, residueProj_eq_scalar hg, map_pow]
    · intro hn
      suffices h : residuePi E ι w g ^ n = 1 by rw [h]; exact H.one_mem
      ext j : 1
      simp only [Pi.pow_apply, Pi.one_apply, residuePi_apply, residueProj_eq_scalar hg]
      by_cases hj : w j = w i
      · have : ((w j).integralUnitsReduction z) ^ n = 1 := by
          -- Transport the equality in the residue unit group along the equality of places.
          rwa [hj]
        rw [← map_pow, this, map_one]
      · rw [integralUnitsReduction_eq_of_unitsProj_eq _ _ 1 (by
          simpa using hs (w j) hj (hconj j).symm), map_one, map_one, one_pow]

/-- The level that is trivial at the auxiliary places and fixes a coordinate row at the level
places has a central scalar translation at `w i` whose return period is `Nm(w i) - 1`.
Here `e` is the index of the fixed row (the last row in the usual mirabolic level). The same
translation belongs to the auxiliary level alone, not just its standard compact overgroup. -/
theorem exists_central_scalar_pow_mem_row_residueLevel_iff {σ τ : Type*}
    (w : σ → HeightOneSpectrum (𝓞 E)) (i : σ) (hconj : ∀ j, (w i).conjPlace ≠ w j)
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
  obtain ⟨g, z, hz, ho, hg, hs, hc, hp⟩ :=
    exists_central_scalar_pow_mem_residueLevel_iff w i hconj H (fun x hx u hu ↦ by
      have h := (Subgroup.mem_pi Set.univ).1 hx i (Set.mem_univ _)
      rw [hu, mem_embRowStabilizer_iff] at h
      apply Units.ext
      have he := congrFun (congrFun h.2 ()) e
      simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_diagonal] using he)
  have haux : (g : finiteAdelicUnitaryGroup E ι) ∈ residueLevel E ι v ⊥ := by
    apply inf_supportedOn_compl_le_residueLevel
    refine ⟨g.property, mem_supportedOn_iff.2 fun p hp ↦ ?_⟩
    have hp' : p ∈ Set.range v := by simpa using hp
    obtain ⟨j, rfl⟩ := hp'
    exact mem_supportedOn_iff.1 hs (v j) (by simpa using hv j)
  exact ⟨g, z, hz, ho, hg, hc, haux, fun n ↦ (and_iff_right (pow_mem haux n)).trans (hp n)⟩

end TauCeti

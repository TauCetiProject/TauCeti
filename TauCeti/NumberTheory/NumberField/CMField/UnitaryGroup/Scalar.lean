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

namespace finiteAdelicUnitaryGroup

/-- A scalar matrix is supported on any set outside which its idele is trivial. -/
theorem scalar_mem_supportedOn {g : finiteAdelicUnitaryGroup E ι} {z : (𝔸ᶠ[E])ˣ}
    (hg : (g : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι z) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hs : ∀ v ∉ S, unitsProj E v z = 1) : g ∈ supportedOn E ι S :=
  mem_supportedOn_iff.2 fun v hv ↦ by rw [proj_eq_scalar hg, hs v hv, map_one]

/-- A scalar matrix in the finite adelic unitary group is central. -/
theorem scalar_mem_center {g : finiteAdelicUnitaryGroup E ι} {z : (𝔸ᶠ[E])ˣ}
    (hg : (g : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι z) :
    g ∈ Subgroup.center (finiteAdelicUnitaryGroup E ι) := by
  have hc : g ∈ (Subgroup.center (GL ι 𝔸ᶠ[E])).comap (finiteAdelicUnitaryGroup E ι).subtype := by
    rw [Subgroup.mem_comap, Subgroup.subtype_apply, hg]
    exact TauCeti.scalar_mem_center z
  exact Subgroup.comap_center_le_center (finiteAdelicUnitaryGroup E ι).subtype_injective hc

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

/-- For a fixed integral scalar matrix with trivial reductions at the other tested places, a
power lies in a scalar-detecting residue level exactly when the order of its residue unit at
the selected place divides the exponent. -/
theorem scalar_pow_mem_residueLevel_iff_orderOf_dvd {g : integralAdelicUnitaryGroup E ι}
    {z : integralUnits (𝓞 E) E}
    (hg : ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ)) {σ : Type*}
    (w : σ → HeightOneSpectrum (𝓞 E)) (i : σ)
    {H : Subgroup (∀ j, GL ι (IsLocalRing.ResidueField ((w j).adicCompletionIntegers E)))}
    (hH : ∀ x ∈ H, ∀ u, x i = GeneralLinearGroup.scalar ι u → u = 1)
    (hs : ∀ j, w j ≠ w i → (w j).integralUnitsReduction z = 1) (n : ℕ) :
    (g : finiteAdelicUnitaryGroup E ι) ^ n ∈ residueLevel E ι w H ↔
      orderOf ((w i).integralUnitsReduction z) ∣ n := by
  rw [← Subgroup.coe_pow, coe_mem_residueLevel_iff, map_pow, orderOf_dvd_iff_pow_eq_one]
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
    · rw [hs j hj, map_one, one_pow]

/-- If the scalar idele has trivial reductions at the auxiliary places, its matrix belongs to the
auxiliary level. In the intersection with the row-fixing level at `w`, its return period is the
order of its residue unit at `w i`, provided its reductions at the other tested places of `w`
are trivial. Here `e` is the index of the fixed row. -/
theorem scalar_pow_mem_row_residueLevel_iff_orderOf_dvd {g : integralAdelicUnitaryGroup E ι}
    {z : integralUnits (𝓞 E) E}
    (hg : ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι (z : (𝔸ᶠ[E])ˣ)) {σ τ : Type*}
    (w : σ → HeightOneSpectrum (𝓞 E)) (i : σ) (v : τ → HeightOneSpectrum (𝓞 E)) (e : ι)
    (hs : ∀ j, w j ≠ w i → (w j).integralUnitsReduction z = 1)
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
  refine ⟨haux, fun n ↦ (and_iff_right (pow_mem haux n)).trans ?_⟩
  refine scalar_pow_mem_residueLevel_iff_orderOf_dvd hg w i (H := H) (fun x hx u hu ↦ ?_) hs n
  have h := (Subgroup.mem_pi Set.univ).1 hx i (Set.mem_univ _)
  rw [hu, mem_embRowStabilizer_iff] at h
  apply Units.ext
  have he := congrFun (congrFun h.2 ()) e
  simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_diagonal] using he

end integralAdelicUnitaryGroup

open integralAdelicUnitaryGroup finiteAdelicUnitaryGroup

/-- A split place in a residue level supplies a central scalar translation with exact return
period `Nm(w i) - 1`, provided the subgroup used to cut out the level detects scalar matrices
at `i`. The translation is trivial off the split pair, and another occurrence of the place
`w i` does not affect the period. -/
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
  refine ⟨g, z, hz, ho, hg, scalar_mem_supportedOn hg ?_,
    finiteAdelicUnitaryGroup.scalar_mem_center hg, fun n ↦ ?_⟩
  · intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    exact hs v hv.1 hv.2
  · rw [← ho]
    refine scalar_pow_mem_residueLevel_iff_orderOf_dvd hg w i hH (fun j hj ↦ ?_) n
    simpa using integralUnitsReduction_eq_of_unitsProj_eq (w j) z 1
      (by simpa using hs (w j) hj (hconj j).symm)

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
  obtain ⟨z, hz, hs, ho⟩ := (w i).exists_unitary_integral_idele_residue_generator (hconj i)
  obtain ⟨g, hg⟩ := exists_integralAdelicUnitaryGroup_scalar (ι := ι) z hz
  have hred (p : HeightOneSpectrum (𝓞 E)) (hp : p ≠ w i) (hp' : p ≠ (w i).conjPlace) :
      p.integralUnitsReduction z = 1 := by
    simpa using integralUnitsReduction_eq_of_unitsProj_eq p z 1 (by simpa using hs p hp hp')
  obtain ⟨haux, hp⟩ := scalar_pow_mem_row_residueLevel_iff_orderOf_dvd hg w i v e
    (fun j hj ↦ hred (w j) hj (hconj j).symm) (fun j ↦ hred (v j) (hv j).1 (hv j).2)
  refine ⟨g, z, hz, ho, hg, finiteAdelicUnitaryGroup.scalar_mem_center hg, haux, fun n ↦ ?_⟩
  rw [← ho]
  exact hp n

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.NumberTheory.NumberField.CMField.SplitIdele

/-!
# Scalar translations at split residue levels

A norm-one integral idele gives a central element of the integral adelic unitary group.
Its residue matrices are the scalars given by its residue units. Reduction to the identity
at a place is equivalent to reduction to the identity at its conjugate. Consequently a
scalar supported on a split pair has an exact period modulo a level which tests one place
of that pair for the identity. These periods are used in cyclic norm conditions on
algebraic modular forms.

The split-place scaling and period are those of `New.Data.scalingGenerator` and
`New.Data.scalarFin_scalingGenerator_pow_mem_levelX_iff` in
[grh-lean, `New/UpperBound/Size/ShortColumns.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FiniteAdeleRing
open Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.integralAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The scalar matrix of a norm-one integral finite idele. -/
def scalar (z : integralUnits (𝓞 E) E) (hz : (z : 𝔸ᶠ[E]ˣ) ∈ unitary (𝔸ᶠ[E]ˣ)) :
    integralAdelicUnitaryGroup E ι := by
  let g : GL ι 𝔸ᶠ[E] := GeneralLinearGroup.scalar ι z.val
  have hg : g ∈ finiteAdelicUnitaryGroup E ι := by
    have h : (z.val : 𝔸ᶠ[E]) ∈ unitary 𝔸ᶠ[E] := by
      simpa only [Units.unitary_eq, Submonoid.mem_comap, Units.coeHom_apply] using hz
    let a : unitary 𝔸ᶠ[E] := ⟨_, h⟩
    have he : (unitaryGroupOf.scalarHom (1 : Matrix ι ι 𝔸ᶠ[E]) a : GL ι 𝔸ᶠ[E]) = g := by
      apply Units.ext
      rw [unitaryGroupOf.val_scalarHom, GeneralLinearGroup.coe_scalar]
    exact unitaryGroupOf_one.le (he ▸ (unitaryGroupOf.scalarHom 1 a).property)
  refine ⟨⟨g, hg⟩, mem_integralAdelicUnitaryGroup_iff.mpr fun i j ↦ ?_⟩
  have hz₀ : (z.val : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E :=
    mem_integralAdeles.mpr fun w ↦ (mem_integralUnits_iff.mp z.property w).le
  by_cases hij : i = j <;> simp [g, GeneralLinearGroup.coe_scalar, Matrix.scalar, hij, hz₀]

/-- The underlying general linear matrix is the ordinary scalar matrix. -/
@[simp] theorem coe_scalar (z : integralUnits (𝓞 E) E)
    (hz : (z : 𝔸ᶠ[E]ˣ) ∈ unitary (𝔸ᶠ[E]ˣ)) :
    ((scalar ι z hz : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι z.val := (rfl)

/-- Scalar matrices commute with all finite adelic unitary matrices. -/
theorem scalar_mem_center (z : integralUnits (𝓞 E) E)
    (hz : (z : 𝔸ᶠ[E]ˣ) ∈ unitary (𝔸ᶠ[E]ˣ)) :
    (scalar ι z hz : finiteAdelicUnitaryGroup E ι) ∈
      Subgroup.center (finiteAdelicUnitaryGroup E ι) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  simpa only [Subgroup.coe_mul, coe_scalar] using
    (GeneralLinearGroup.scalar_commute z.val (g : GL ι 𝔸ᶠ[E])).symm

/-- The component of an adelic scalar matrix is the scalar matrix of the local unit. -/
@[simp] theorem proj_scalar (z : integralUnits (𝓞 E) E)
    (hz : (z : 𝔸ᶠ[E]ˣ) ∈ unitary (𝔸ᶠ[E]ˣ)) (w : HeightOneSpectrum (𝓞 E)) :
    finiteAdelicUnitaryGroup.proj E ι w (scalar ι z hz) =
      GeneralLinearGroup.scalar ι (unitsProj E w z) := by
  rw [finiteAdelicUnitaryGroup.proj_eq_map, coe_scalar, GeneralLinearGroup.map_scalar]
  congr 1
  apply Units.ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe,
    FiniteAdeleRing.proj_apply, coe_unitsProj_apply]

/-- The residue of an adelic scalar matrix is the scalar matrix of the residue unit. -/
@[simp] theorem residueProj_scalar (z : integralUnits (𝓞 E) E)
    (hz : (z : 𝔸ᶠ[E]ˣ) ∈ unitary (𝔸ᶠ[E]ˣ)) (w : HeightOneSpectrum (𝓞 E)) :
    residueProj E ι w (scalar ι z hz) =
      GeneralLinearGroup.scalar ι (w.integralUnitsReduction z) := by
  have hunit : unitsProj E w z ∈ (w.adicCompletionIntegers E).unitGroup := by
    apply (Valuation.mem_unitGroup_iff _ Valued.v _).2
    simpa only [coe_unitsProj_apply] using mem_integralUnits_iff.mp z.property w
  let u : (w.adicCompletionIntegers E).unitGroup := ⟨unitsProj E w z, hunit⟩
  let a := (w.adicCompletionIntegers E).unitGroupMulEquiv u
  have hproj : integralProj E ι w (scalar ι z hz) = GeneralLinearGroup.scalar ι a := by
    rw [integralProj_eq_iff, proj_scalar, GeneralLinearGroup.map_scalar]
    rfl
  rw [residueProj_apply, hproj, GeneralLinearGroup.map_scalar,
    w.integralUnitsReduction_eq_of_unitsProj_eq z u rfl]
  rfl

/-- An integral unitary matrix reduces to the identity at the conjugate place exactly when
it does at the original place. -/
theorem residueProj_conjPlace_eq_one_iff (g : integralAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E)) :
    residueProj E ι w.conjPlace g = 1 ↔ residueProj E ι w g = 1 := by
  have transfer (v : HeightOneSpectrum (𝓞 E)) (h : residueProj E ι v g = 1) :
      residueProj E ι v.conjPlace g = 1 := by
    have hi : residueProj E ι v g⁻¹ = 1 := by rw [map_inv, h, inv_one]
    apply residueProj_eq_one_iff.mpr
    intro i j
    let σ := adicCompletionCongr v v.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace v)
    have h₁ : σ ((1 : Matrix ι ι (v.adicCompletion E)) j i) =
        (1 : Matrix ι ι (v.conjPlace.adicCompletion E)) i j := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij, ne_comm]
    rw [finiteAdelicUnitaryGroup.proj_conjPlace_apply, ← h₁, ← map_sub,
      valued_adicCompletionCongr, ← map_inv]
    exact residueProj_eq_one_iff.mp hi j i
  exact ⟨fun h ↦ conjPlace_conjPlace w ▸ transfer w.conjPlace h, transfer w⟩

/-- When a residue level requires the identity at `w j` and the other reductions are trivial
away from the conjugate pair, returning to the level is equivalent to killing the reduction
at `w j`. The order criterion does not require the matrix to be scalar. -/
theorem pow_mem_residueLevel_iff_dvd_orderOf_residueProj (g : integralAdelicUnitaryGroup E ι)
    {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E)) (j : σ)
    {H : Subgroup (∀ i, GL ι (IsLocalRing.ResidueField ((w i).adicCompletionIntegers E)))}
    (hH : ∀ a ∈ H, a j = 1)
    (hs : ∀ i, w i ≠ w j → w i ≠ (w j).conjPlace → residueProj E ι (w i) g = 1) (k : ℕ) :
    (g : finiteAdelicUnitaryGroup E ι) ^ k ∈ residueLevel E ι w H ↔
      orderOf (residueProj E ι (w j) g) ∣ k := by
  rw [← Subgroup.coe_pow, coe_mem_residueLevel_iff, orderOf_dvd_iff_pow_eq_one, ← map_pow]
  constructor
  · intro hm
    simpa only [residuePi_apply] using hH _ hm
  · intro hj
    suffices residuePi E ι w (g ^ k) = 1 by rw [this]; exact H.one_mem
    funext i
    rw [residuePi_apply, Pi.one_apply]
    rcases eq_or_ne (w i) (w j) with he | he
    · rw [he, hj]
    rcases eq_or_ne (w i) (w j).conjPlace with hc | hc
    · rw [hc, residueProj_conjPlace_eq_one_iff]
      exact hj
    rw [map_pow, hs i he hc, one_pow]

/-- At a selected split place of a residue level, a central scaling supported on the conjugate
pair returns to the level exactly at multiples of the residue-field cardinality minus one. -/
theorem exists_scalar_pow_mem_residueLevel_iff [Nonempty ι]
    {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E)) (j : σ)
    {H : Subgroup (∀ i, GL ι (IsLocalRing.ResidueField ((w i).adicCompletionIntegers E)))}
    (hH : ∀ a ∈ H, a j = 1) (hsplit : (w j).conjPlace ≠ w j) :
    ∃ (z : integralUnits (𝓞 E) E) (hz : (z : 𝔸ᶠ[E]ˣ) ∈ unitary (𝔸ᶠ[E]ˣ)),
      (scalar ι z hz : finiteAdelicUnitaryGroup E ι) ∈
        finiteAdelicUnitaryGroup.supportedOn E ι {w j, (w j).conjPlace} ∧
      ∀ k : ℕ, (scalar ι z hz : finiteAdelicUnitaryGroup E ι) ^ k ∈ residueLevel E ι w H ↔
        (Ideal.absNorm (w j).asIdeal - 1) ∣ k := by
  obtain ⟨z, hz, hs, ho⟩ := (w j).exists_unitary_integral_idele_residue_generator hsplit
  have hsupport : (scalar ι z hz : finiteAdelicUnitaryGroup E ι) ∈
      finiteAdelicUnitaryGroup.supportedOn E ι {w j, (w j).conjPlace} := by
    apply finiteAdelicUnitaryGroup.mem_supportedOn_iff.mpr
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    rw [proj_scalar, hs v hv.1 hv.2, map_one]
  refine ⟨z, hz, hsupport, fun k ↦ ?_⟩
  rw [pow_mem_residueLevel_iff_dvd_orderOf_residueProj (scalar ι z hz) w j hH, residueProj_scalar,
    orderOf_injective _ GeneralLinearGroup.scalar_injective, ho]
  intro i hi hc
  have hproj := finiteAdelicUnitaryGroup.mem_supportedOn_iff.mp hsupport (w i) (by simp [hi, hc])
  have hInt : integralProj E ι (w i) (scalar ι z hz) = 1 := by
    apply integralProj_eq_iff.mpr
    rw [map_one, hproj]
  rw [residueProj_apply, hInt, map_one]

end TauCeti.integralAdelicUnitaryGroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.Countable
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal

/-!
# Fundamental domains for the rational adeles

Let `𝔸 = ℝ × 𝔸_f` be the adele ring of `ℚ`, with finite adeles formed over a ring of integers `R`
of `ℚ`, for instance `ℤ` or `𝓞 ℚ`, and let `m` be a positive integer. The half-open real interval
`[0, m)` times `m Ô`, where `Ô` is the ring of integral finite adeles, meets each additive coset of
the diagonal copy of `ℚ` exactly once. Thus every rational adele has a unique rational translate in
this fundamental domain, and the translates cover the full adele ring. The standard fundamental
domain `[0, 1) × Ô` is the case `m = 1`. The half-open endpoint convention makes the representative
unique.

The mean over `[0, m) × m Ô` of a function of the real component is its mean over `[0, m]`. In
particular, if a function on `𝔸 / ℚ` is invariant under `m Ô` in the finite variable, then on
`[0, m) × m Ô` it depends only on the real component, so its mean there is the mean over `[0, m]` of
its restriction to `ℝ`. This is how adelic Fourier coefficients become classical ones.

## Main definitions

* `TauCeti.GlobalNumberFields.ratFundamentalDomain m`: the set `[0, m) × m Ô`.

## Main results

* `TauCeti.GlobalNumberFields.existsUnique_sub_algebraMap_mem_ratFundamentalDomain`: it is a set of
  representatives for `𝔸 / ℚ`.
* `TauCeti.GlobalNumberFields.isAddFundamentalDomain_ratFundamentalDomain`: it is a fundamental
  domain for `ℚ` acting on `𝔸`, for every measure on `𝔸`.
* `TauCeti.GlobalNumberFields.iUnion_ratFundamentalDomain_add_algebraMap`: its rational translates
  cover `𝔸`.
* `TauCeti.GlobalNumberFields.setAverage_ratFundamentalDomain`: the mean over it of a function of
  the real component is a mean over `[0, m]`.

* `TauCeti.GlobalNumberFields.exists_rat_add_mem_Ico_and_mem_span`: a real number and a finite adele
  over `ℤ` have a common rational translate in `[0, M)` times `M ℤ̂`, for `M ≥ 1`.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §14.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory MeasureTheory.Measure
  NumberField

namespace TauCeti.GlobalNumberFields

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]

/-- The subset `[0, m) × m Ô` of the adele ring `ℝ × 𝔸_f` of `ℚ`, for a nonzero integer `m`. The
condition `a ∈ m Ô` on the finite part is stated as `m⁻¹ a ∈ Ô`. -/
def ratFundamentalDomain (m : ℤ) : Set (AdeleRing R ℚ) :=
  AdeleRing.ratEquiv ⁻¹' (Set.Ico 0 (m : ℝ) ×ˢ
    {b | algebraMap ℚ (FiniteAdeleRing R ℚ) (m : ℚ)⁻¹ * b ∈ integralAdeles R ℚ})

/-- Membership in `[0, m) × m Ô`. -/
@[simp]
theorem mem_ratFundamentalDomain_iff {m : ℤ} {a : AdeleRing R ℚ} :
    a ∈ ratFundamentalDomain m ↔ AdeleRing.ratRealComponent a ∈ Set.Ico 0 (m : ℝ) ∧
      algebraMap ℚ (FiniteAdeleRing R ℚ) (m : ℚ)⁻¹ * a.2 ∈ integralAdeles R ℚ := by
  simp only [ratFundamentalDomain, Set.mem_preimage, Set.mem_prod, AdeleRing.ratEquiv_fst,
    AdeleRing.ratEquiv_snd, Set.mem_ofPred_eq]

private theorem isOpen_levelSet (m : ℤ) :
    IsOpen {b | algebraMap ℚ (FiniteAdeleRing R ℚ) (m : ℚ)⁻¹ * b ∈ integralAdeles R ℚ} :=
  (isOpen_integralAdeles R ℚ).preimage (continuous_const_mul _)

/-- The set `[0, m) × m Ô` is Borel measurable. -/
theorem measurableSet_ratFundamentalDomain (m : ℤ) :
    MeasurableSet (ratFundamentalDomain m : Set (AdeleRing R ℚ)) :=
  AdeleRing.continuous_ratEquiv.measurable
    (measurableSet_Ico.prod (isOpen_levelSet m).measurableSet)

private theorem isCompact_levelSet [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] {m : ℤ}
    (hm : m ≠ 0) :
    IsCompact {b | algebraMap ℚ (FiniteAdeleRing R ℚ) (m : ℚ)⁻¹ * b ∈ integralAdeles R ℚ} := by
  -- The set is `m Ô`, the adelic extension of the fractional ideal of the finite idele `m`.
  let t : (FiniteAdeleRing R ℚ)ˣ :=
    Units.map (algebraMap ℚ (FiniteAdeleRing R ℚ) : ℚ →* FiniteAdeleRing R ℚ)
      (Units.mk0 (m : ℚ) (by exact_mod_cast hm))
  have htinv : ((t⁻¹ : (FiniteAdeleRing R ℚ)ˣ) : FiniteAdeleRing R ℚ) =
      algebraMap ℚ (FiniteAdeleRing R ℚ) (m : ℚ)⁻¹ := by
    rw [Units.coe_map_inv, Units.val_inv_eq_inv_val, Units.val_mk0, MonoidHom.coe_ofClass]
  have ht : {b | algebraMap ℚ (FiniteAdeleRing R ℚ) (m : ℚ)⁻¹ * b ∈ integralAdeles R ℚ} =
      finiteAdelicIdeal (toFractionalIdeal t) := by
    rw [t.coe_finiteAdelicIdeal_eq_preimage rfl, htinv]
    simp only [Set.preimage, SetLike.mem_coe]
  rw [ht]
  exact Units.isCompact_finiteAdelicIdeal _

private theorem sub_algebraMap_mem_ratFundamentalDomain_iff {m : ℤ} {a : AdeleRing R ℚ} {q : ℚ} :
    a - algebraMap ℚ (AdeleRing R ℚ) q ∈ ratFundamentalDomain m ↔
      AdeleRing.ratRealComponent a - q ∈ Set.Ico 0 (m : ℝ) ∧
        algebraMap ℚ (FiniteAdeleRing R ℚ) (m : ℚ)⁻¹ * a.2 -
          algebraMap ℚ (FiniteAdeleRing R ℚ) ((m : ℚ)⁻¹ * q) ∈ integralAdeles R ℚ := by
  have hsnd : (a - algebraMap ℚ (AdeleRing R ℚ) q).2 = a.2 - algebraMap ℚ _ q := by
    rw [AdeleRing.snd_sub, AdeleRing.algebraMap_snd_def]
  simp [hsnd, mul_sub]

/-- **Means over `[0, m) × m Ô`.** For every additive Haar measure of `𝔸`, the mean over
`[0, m) × m Ô` of a function of the real component is its mean over `[0, m]`. -/
theorem setAverage_ratFundamentalDomain [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℤ} (hm : 0 < m) (μ : Measure (AdeleRing R ℚ)) [μ.IsAddHaarMeasure] (F : ℝ → E) :
    ⨍ a in ratFundamentalDomain m, F (AdeleRing.ratRealComponent a) ∂μ =
      ⨍ t in (0 : ℝ)..m, F t := by
  have : Countable R := (IsFractionRing.injective R ℚ).countable
  let e : AdeleRing R ℚ ≃ₜ ℝ × FiniteAdeleRing R ℚ :=
    { AdeleRing.ratEquiv.toEquiv with
      continuous_toFun := AdeleRing.continuous_ratEquiv
      continuous_invFun := AdeleRing.continuous_ratEquiv_symm }
  let ν : Measure (FiniteAdeleRing R ℚ) := addHaar
  set T : Set (FiniteAdeleRing R ℚ) :=
    {b | algebraMap ℚ (FiniteAdeleRing R ℚ) (m : ℚ)⁻¹ * b ∈ integralAdeles R ℚ}
  -- The Haar measure of `𝔸` is a multiple of the product measure on `ℝ × 𝔸_f`.
  have : (μ.map e).IsAddHaarMeasure :=
    AdeleRing.ratEquiv.toAddEquiv.isAddHaarMeasure_map μ AdeleRing.continuous_ratEquiv
      AdeleRing.continuous_ratEquiv_symm
  have hmap := (isAddLeftInvariant_eq_smul (μ.map e) ((volume : Measure ℝ).prod ν)).trans
    (ENNReal.smul_def _ _)
  have hT : ν.real T ≠ 0 := ENNReal.toReal_ne_zero.2
    ⟨((isOpen_levelSet m).measure_pos ν ⟨0, by simp [zero_mem]⟩).ne',
      (isCompact_levelSet hm.ne').measure_lt_top.ne⟩
  calc ⨍ a in ratFundamentalDomain m, F (AdeleRing.ratRealComponent a) ∂μ
      = ⨍ a in e ⁻¹' (Set.Ico 0 (m : ℝ) ×ˢ T), F (e a).1 ∂μ := by
        simp only [ratFundamentalDomain, ← AdeleRing.ratEquiv_fst]
        -- `e` is the map `AdeleRing.ratEquiv`, packaged as a homeomorphism.
        rfl
    _ = ⨍ p in Set.Ico 0 (m : ℝ) ×ˢ T, F p.1 ∂(volume : Measure ℝ).prod ν :=
        setAverage_comp_preimage_of_map_eq_smul (e := e.toMeasurableEquiv) hmap
          (ENNReal.coe_ne_zero.2 (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne')
          ENNReal.coe_ne_top (fun p ↦ F p.1) _
    _ = ⨍ t in Set.Ico 0 (m : ℝ), F t := by
        rw [setAverage_eq, setAverage_eq, ← prod_restrict, integral_fun_fst, measureReal_prod_prod,
          measureReal_restrict_apply_univ, smul_smul]
        congr 1
        field_simp
    _ = ⨍ t in (0 : ℝ)..m, F t := by
        rw [Set.uIoc_of_le (by exact_mod_cast hm.le)]
        exact setAverage_congr Ico_ae_eq_Ioc

section IsIntegralClosure

variable [IsIntegralClosure R ℤ ℚ]

/-- **The set `[0, m) × m Ô` is a set of representatives for `𝔸 / ℚ`**: for `m > 0` every adele has
exactly one rational translate in it. -/
theorem existsUnique_sub_algebraMap_mem_ratFundamentalDomain {m : ℤ} (hm : 0 < m)
    (a : AdeleRing R ℚ) :
    ∃! q : ℚ, a - algebraMap ℚ (AdeleRing R ℚ) q ∈ ratFundamentalDomain m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [sub_algebraMap_mem_ratFundamentalDomain_iff]
  refine existsUnique_of_exists_of_unique ?_ fun q q' hq hq' ↦ ?_
  · -- Approximate `m⁻¹ a` at the finite places by `q₀ ∈ ℚ`, then correct by an integer.
    obtain ⟨q₀, hq₀⟩ := exists_sub_algebraMap_mem_integralAdeles
      (algebraMap ℚ (FiniteAdeleRing R ℚ) (m : ℚ)⁻¹ * a.2)
    obtain ⟨n, hn, -⟩ :=
      existsUnique_sub_zsmul_mem_Ico hm' (AdeleRing.ratRealComponent a - m * q₀) 0
    refine ⟨m * (q₀ + n), ?_, ?_⟩
    · rw [zero_add] at hn
      convert hn using 1
      push_cast [zsmul_eq_mul]
      ring
    · rw [inv_mul_cancel_left₀ hmQ]
      simpa using sub_algebraMap_add_algebraMap_mem_integralAdeles hq₀ (n : R)
  · -- Two such translates differ by an integral multiple `m n`, and reduction modulo `m` is unique.
    have hsub : algebraMap ℚ (FiniteAdeleRing R ℚ) ((m : ℚ)⁻¹ * (q - q')) ∈
        integralAdeles R ℚ := by
      simpa [mul_sub] using sub_mem hq'.2 hq.2
    have hint : IsIntegral ℤ ((m : ℚ)⁻¹ * (q - q')) :=
      (IsIntegralClosure.isIntegral_iff (A := R)).2 ((algebraMap_mem_integralAdeles_iff _).1 hsub)
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [eq_intCast] at hn
    have hqn : q - q' = m * n := by rw [hn, mul_inv_cancel_left₀ hmQ]
    have hqn' : (q : ℝ) - q' = m * n := by exact_mod_cast hqn
    have hn0 : n = 0 :=
      (existsUnique_sub_zsmul_mem_Ico hm' (AdeleRing.ratRealComponent a - q') 0).unique
        (by
          rw [zero_add, zsmul_eq_mul, mul_comm (n : ℝ), ← hqn', sub_sub_sub_cancel_right]
          exact hq.1)
        (by simpa using hq'.1)
    rwa [hn0, Int.cast_zero, mul_zero, sub_eq_zero] at hqn

/-- **For `m > 0` the set `[0, m) × m Ô` is a fundamental domain for `ℚ` acting on its adeles**, for
every measure on the adeles. -/
theorem isAddFundamentalDomain_ratFundamentalDomain {m : ℤ} (hm : 0 < m)
    (μ : Measure (AdeleRing R ℚ)) :
    IsAddFundamentalDomain (AdeleRing.principalSubgroup R ℚ) (ratFundamentalDomain m) μ :=
  -- The principal subgroup is by definition the range of `algebraMap ℚ (AdeleRing R ℚ)`.
  .of_existsUnique_sub (algebraMap ℚ (AdeleRing R ℚ)) (fun _ ↦ Iff.rfl)
    (measurableSet_ratFundamentalDomain m).nullMeasurableSet
    (existsUnique_sub_algebraMap_mem_ratFundamentalDomain hm)

/-- For `m > 0` the rational translates of `[0, m) × m Ô` cover the full rational adele ring. -/
theorem iUnion_ratFundamentalDomain_add_algebraMap {m : ℤ} (hm : 0 < m) :
    (⋃ q : ℚ, (fun a : AdeleRing R ℚ ↦ a + algebraMap ℚ (AdeleRing R ℚ) q) ''
      ratFundamentalDomain m) = Set.univ := by
  refine Set.eq_univ_of_forall fun a ↦ ?_
  obtain ⟨q, hq, -⟩ := existsUnique_sub_algebraMap_mem_ratFundamentalDomain hm a
  exact Set.mem_iUnion.mpr ⟨q, _, hq, sub_add_cancel _ _⟩

end IsIntegralClosure

/-- **Approximation modulo an integer**: for `M ≥ 1`, a real number `x` and a finite adele `η` can
be translated by the same rational number to a real number in `[0, M)` and an element of `M ℤ̂`. -/
theorem exists_rat_add_mem_Ico_and_mem_span {M : ℕ} (hM : M ≠ 0) (x : ℝ)
    (η : FiniteAdeleRing ℤ ℚ) :
    ∃ q : ℚ, x + q ∈ Set.Ico (0 : ℝ) M ∧
      ∃ z ∈ Ideal.span {(M : integralAdeles ℤ ℚ)},
        (z : FiniteAdeleRing ℤ ℚ) = η + algebraMap ℚ (FiniteAdeleRing ℤ ℚ) q := by
  obtain ⟨q, hq, -⟩ := existsUnique_sub_algebraMap_mem_ratFundamentalDomain
    (by exact_mod_cast Nat.pos_of_ne_zero hM : (0 : ℤ) < M) (AdeleRing.ratEquiv.symm (x, η))
  rw [sub_algebraMap_mem_ratFundamentalDomain_iff, ← AdeleRing.ratEquiv_fst,
    ← AdeleRing.ratEquiv_snd, RingEquiv.apply_symm_apply, Int.cast_natCast, Int.cast_natCast,
    map_mul, ← mul_sub] at hq
  refine ⟨-q, by simpa [sub_eq_add_neg] using hq.1, M * ⟨_, hq.2⟩,
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _), ?_⟩
  have hMM : (M : FiniteAdeleRing ℤ ℚ) * algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (M : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hM), map_one]
  simp only [Subalgebra.coe_mul, SubringClass.coe_natCast]
  rw [← mul_assoc, hMM, one_mul, map_neg, sub_eq_add_neg]

end TauCeti.GlobalNumberFields

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.Norm
import TauCeti.Analysis.Normed.Module.QuadraticMap
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.NumberTheory.LocalField.QuadraticForm.AnisotropicQuaternary
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# The Weil index of an anisotropic quaternary form

Let `K` be a nonarchimedean local field in which `2 ≠ 0`, with any residue characteristic, `ψ` a
nontrivial continuous additive character of `K`, and `Q` an anisotropic quadratic form in four
variables: up to isometry, the norm form of the quaternion division algebra. Then `γ_ψ(Q) = -1`
(`AddChar.weilIndex_eq_neg_one_of_anisotropic`).

The anisotropic quaternary form is unique up to isometry, so `t Q` is isometric to `Q` for every
`t ≠ 0`. Two consequences give the value.

* `γ_ψ(t Q) = γ_ψ(Q)`, so over a box `S = (P ^ m)⁴` with `m` small, uniformly in the units `t`
  (`AddChar.exists_forall_quadraticGaussIntegral_smul_eq`),
  `∫_S ψ (t Q x) dx = |det B_Q|^{-1/2} γ_ψ(Q)`.
* The sublevel sets `D_j = {x | Q x ∈ P ^ j}` are compact, and a similitude of factor a
  uniformizer shows that `vol D_{j-1} = q² vol D_j`, where `q` is the residue cardinality.

Integrate the first identity over the units `O \ P` and exchange the integrals. The integrals of
`t ↦ ψ (t Q x)` over `O` and `P` are the volumes of these ideals times the indicators of
`x ∈ D_{-ν}` and `x ∈ D_{-ν-1}`, for `ν` the conductor exponent of `ψ`. So a positive multiple of
`γ_ψ(Q)` equals `vol O vol D_{-ν} - vol P vol D_{-ν-1} = (1 - q) vol O vol D_{-ν} < 0`, and
`|γ_ψ(Q)| = 1` leaves only `-1`.

## Main results

* `AddChar.exists_forall_quadraticGaussIntegral_smul_eq`: the Gauss integrals of the unit multiples
  `t Q` stabilize at a common level.
* `AddChar.weilIndex_eq_neg_one_of_anisotropic`: an anisotropic quaternary form has Weil index
  `-1`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211,
  II.§§25–28, for the index of quadratic forms over local fields and of quaternion norm forms.
-/

public section

open MeasureTheory Measure Filter Topology ValuativeRel TauCeti Function Set
open scoped ENNReal NNReal

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι : Type*} [Fintype ι]

variable [MeasurableSpace K] [BorelSpace K] {ψ : AddChar K Circle} {Q : QuadraticForm K (ι → K)}

/-- **Uniform stabilization over unit multiples.** For a continuous nontrivial `ψ` and a quadratic
form with nondegenerate polar form `B_Q`, there is a level below which the Gauss integrals of all
the unit multiples `t Q`, `|t| = 1`, have their stable values `γ_ψ(t Q) |det B_Q|^{-1/2}`. -/
theorem exists_forall_quadraticGaussIntegral_smul_eq [DecidableEq ι] (hψ : Continuous ψ)
    (h1 : ψ ≠ 1) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∃ m₀ : ℤ, ∀ t : K, valuation K t = 1 → ∀ m ≤ m₀, ψ.quadraticGaussIntegral (t • Q) m =
      ψ.weilIndex (t • Q) * ((√(normalizedAbsoluteValue K
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ) : ℂ))⁻¹ := by
  -- `Q` maps a small box `M = (P ^ k)^ι` into the conductor ideal of `ψ`.
  obtain ⟨k, -, hk⟩ := (hasBasis_nhds_zero_valuationBox K ι).mem_iff.mp
    ((QuadraticMap.continuous Q).continuousAt.preimage_mem_nhds
      (by rw [QuadraticMap.map_zero]
          exact (hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).mem_of_mem
            (i := -ψ.conductorExponent) trivial))
  obtain ⟨n, hn⟩ := (isCompact_characterAnnihilator_polarBilin hψ h1 hQ
    (isOpen_valuationBox k)).exists_subset_valuationBox
  refine ⟨min n k, fun t ht m hm ↦ ?_⟩
  have ht0 : t ≠ 0 := (valuation K).ne_zero_iff.mp (ht ▸ one_ne_zero)
  have hdet := QuadraticMap.det_toMatrix'_polarBilin_smul t Q
  have habs : normalizedAbsoluteValue K t = 1 := (normalizedAbsoluteValue_eq_one_iff t).mpr ht
  have hQt : (QuadraticMap.polarBilin (t • Q)).Nondegenerate := by
    refine LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr ?_
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ ht0)
      (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ)
  have htriv : ∀ x ∈ valuationBox K ι k, ψ ((t • Q) x) = 1 := fun x hx ↦ by
    refine eq_one_of_valuation_le (setOf_eq_one_mem_nhds_zero hψ) h1 ?_
    simpa [ht] using hk hx
  -- `M` is stable under units, so its annihilator is the same for `t Q` as for `Q`.
  have hann : (valuationBox K ι k).characterAnnihilator ψ (QuadraticMap.polarBilin (t • Q)) ≤
      valuationBox K ι m := fun x hx ↦ by
    refine valuationBox_anti (hm.trans (min_le_left _ _)) (hn ?_)
    refine AddSubgroup.mem_characterAnnihilator.mpr fun u hu ↦ ?_
    have hu' : t⁻¹ • u ∈ valuationBox K ι k := by
      simpa [mem_valuationBox, ht] using hu
    simpa [QuadraticMap.polarBilin_smul, ht0] using
      AddSubgroup.mem_characterAnnihilator.mp hx _ hu'
  obtain ⟨m₁, hm₁⟩ := exists_quadraticGaussIntegral_eq_weilIndex_mul hψ h1 hQt
  have h := hm₁ (min m m₁) (min_le_right _ _)
  rw [hdet, map_mul, map_pow, habs, one_pow, one_mul] at h
  rw [← h, quadraticGaussIntegral_def, quadraticGaussIntegral_def, ← coe_valuationBox,
    ← coe_valuationBox]
  exact (QuadraticMap.setIntegral_char_eq_of_le ψ (t • Q) _ (isOpen_valuationBox k).measurableSet
    (isOpen_valuationBox m).measurableSet (isOpen_valuationBox _).measurableSet
    (valuationBox_anti (hm.trans (min_le_right _ _))) (valuationBox_anti (min_le_left _ _)) htriv
    hann ((isOpen_valuationBox k).measure_ne_zero _ ⟨0, zero_mem _⟩)
    (isCompact_valuationBox _).measure_ne_top
    (continuous_subtypeVal.comp (hψ.comp (QuadraticMap.continuous _))).measurable).symm

/-! ### Sublevel sets of an anisotropic form -/

omit [Fintype ι] [MeasurableSpace K] [BorelSpace K] in
/-- The sublevel sets `{x | Q x ∈ P ^ j}` of an anisotropic form are compact. -/
private theorem isCompact_setOf_valuation_apply_le [Finite ι] (hQ : Q.Anisotropic) (j : ℤ) :
    IsCompact {x | valuation K (Q x) ≤ uniformizer K ^ j} := by
  have := Fintype.ofFinite ι
  obtain ⟨a, ha⟩ := valuation_surjective (uniformizer K ^ j)
  have hset : {x | valuation K (Q x) ≤ uniformizer K ^ j} =
      {x | (normalizedAbsoluteValue K (Q x) : ℝ) ≤ normalizedAbsoluteValue K a} := by
    ext x
    simp [← ha]
  -- Use the norm of `K`, whose topology is the given one only propositionally.
  have hK : @WeaklyLocallyCompactSpace K (normalizedNormedFieldTopology K) := by
    rw [normalizedNormedField_topology_eq]
    infer_instance
  have hV : @IsModuleTopology K (normalizedNormedFieldTopology K) (ι → K) _ _ _ := by
    rw [normalizedNormedField_topology_eq]
    infer_instance
  rw [hset]
  exact @QuadraticMap.Anisotropic.isCompact_setOf_norm_apply_le K (ι → K)
    (normalizedNontriviallyNormedField K) hK _ _ _ _ hV Q hQ _

omit [Fintype ι] [MeasurableSpace K] [BorelSpace K] in
/-- The sublevel sets `{x | Q x ∈ P ^ j}` are open. -/
private theorem isOpen_setOf_valuation_apply_le [Finite ι] (j : ℤ) :
    IsOpen {x | valuation K (Q x) ≤ uniformizer K ^ j} := by
  have hset : {x | valuation K (Q x) ≤ uniformizer K ^ j} =
      Q ⁻¹' ((valuation K).leAddSubgroup (uniformizer K ^ j) : Set K) := by
    ext x
    simp
  rw [hset]
  exact (AddSubgroup.isOpen_of_mem_nhds _ (by
    simpa [Valuation.coe_leAddSubgroup] using
      (hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).mem_of_mem (i := j) trivial)).preimage
    (QuadraticMap.continuous Q)

omit [MeasurableSpace K] [BorelSpace K] in
/-- An anisotropic quaternary form is isometric to all its nonzero multiples. -/
private theorem equivalent_smul_of_anisotropic (h2 : (2 : K) ≠ 0) (hι : Fintype.card ι = 4)
    (hQ : Q.Anisotropic) {t : K} (ht : t ≠ 0) : Q.Equivalent (t • Q) := by
  have : Invertible (2 : K) := invertibleOfNonzero h2
  have hfin : Module.finrank K (ι → K) = 4 := by rw [Module.finrank_fintype_fun_eq_card, hι]
  exact QuadraticForm.equivalent_of_finrank_eq_four_of_anisotropic hfin hfin hQ
    fun x hx ↦ hQ x (by simpa [ht] using hx)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K]
  [BorelSpace K] in
/-- An isometry `e` from an anisotropic quaternary form `Q` to `t Q` satisfies `t⁴ (det e)² = 1`,
by comparison of Gram determinants. -/
private theorem pow_mul_det_sq_eq_one_of_isometryEquiv_smul [Invertible (2 : K)]
    (hι : Fintype.card ι = 4) (hQ : Q.Anisotropic) {t : K} (e : Q.IsometryEquiv (t • Q)) :
    t ^ 4 * LinearMap.det (e.toLinearEquiv : (ι → K) →ₗ[K] ι → K) ^ 2 = 1 := by
  classical
  set g : (ι → K) →ₗ[K] ι → K := e.toLinearEquiv.toLinearMap
  have hcomp : (t • Q).comp g = Q := QuadraticMap.ext e.map_app
  have h := congrArg (fun Q' ↦ (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q')).det)
    hcomp
  have hmat : LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin ((t • Q).comp g)) =
      (LinearMap.toMatrix' g).transpose *
        LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (t • Q)) *
        LinearMap.toMatrix' g := by
    rw [QuadraticMap.polarBilin_comp]
    exact LinearMap.BilinForm.toMatrix'_comp _ _ _
  have hB := LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp
    (QuadraticMap.nondegenerate_polar_iff.mpr hQ.nondegenerate)
  simp only [hmat, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix',
    QuadraticMap.det_toMatrix'_polarBilin_smul, hι] at h
  exact mul_right_cancel₀ hB (by linear_combination h)

/-- For an anisotropic quaternary form, passing from `{x | Q x ∈ P ^ j}` to
`{x | Q x ∈ P ^ (j - 1)}` multiplies the volume by `q²`: `Q` is isometric to `ϖ Q` for a
uniformizer `ϖ`, and the isometry has determinant of absolute value `q²`. -/
private theorem measureReal_setOf_valuation_apply_le_sub_one (h2 : (2 : K) ≠ 0)
    (hι : Fintype.card ι = 4) (hQ : Q.Anisotropic) (μ : Measure (ι → K)) [μ.IsAddHaarMeasure]
    (j : ℤ) :
    μ.real {x | valuation K (Q x) ≤ uniformizer K ^ (j - 1)} =
      (Nat.card 𝓀[K] : ℝ) ^ 2 * μ.real {x | valuation K (Q x) ≤ uniformizer K ^ j} := by
  classical
  have : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  obtain ⟨e⟩ := equivalent_smul_of_anisotropic h2 hι hQ π.ne_zero
  have he (x : ι → K) : (π : K) * Q (e x) = Q x := e.map_app x
  have hq : (Nat.card 𝓀[K] : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  -- The isometry `Q ≃ ϖ Q` pulls the larger sublevel set back to the smaller one.
  have hpre : e.toLinearEquiv ⁻¹' {x | valuation K (Q x) ≤ uniformizer K ^ (j - 1)} =
      {x | valuation K (Q x) ≤ uniformizer K ^ j} := by
    ext x
    have h := valuation_mul_le_uniformizer_zpow_iff π (Q (e x)) (j - 1)
    rw [he, (isUniformizer_def π).mp hπ, toAdd_ofAdd, sub_add_cancel] at h
    exact h.symm
  have hdet := pow_mul_det_sq_eq_one_of_isometryEquiv_smul hι hQ e
  have habs : (normalizedAbsoluteValue K
      (LinearMap.det (e.toLinearEquiv : (ι → K) →ₗ[K] ι → K)) : ℝ) =
      (Nat.card 𝓀[K] : ℝ) ^ 2 := by
    have h := congrArg (fun x ↦ (normalizedAbsoluteValue K x : ℝ)) hdet
    simp only [map_mul, map_pow, NNRat.cast_mul, NNRat.cast_pow, map_one, NNRat.cast_one,
      coe_normalizedAbsoluteValue_eq_zpow, (isUniformizer_def π).mp hπ, toAdd_ofAdd, zpow_neg_one]
      at h
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    field_simp at h
    linear_combination h
  have hvol := congrArg ENNReal.toReal
    (addHaar_preimage_linearEquiv_of_isNonarchimedeanLocalField μ e.toLinearEquiv
      {x | valuation K (Q x) ≤ uniformizer K ^ (j - 1)})
  rw [hpre, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal] at hvol
  have hcast : (((normalizedAbsoluteValue K
      (LinearMap.det (e.toLinearEquiv : (ι → K) →ₗ[K] ι → K)) : ℝ≥0)) : ℝ) =
      (Nat.card 𝓀[K] : ℝ) ^ 2 := by
    rw [← habs]
    norm_cast
  rw [hcast] at hvol
  rw [measureReal_def, measureReal_def, hvol]
  field_simp

omit [Fintype ι] [MeasurableSpace K] [BorelSpace K] in
/-- The fractional ideals `P ^ j` are compact. -/
private theorem isCompact_setOf_valuation_le_zpow (j : ℤ) :
    IsCompact {a : K | valuation K a ≤ uniformizer K ^ j} := by
  simpa [Valuation.coe_leAddSubgroup] using isCompact_leAddSubgroup K (uniformizer K ^ j)

omit [Fintype ι] in
/-- The integral of `t ↦ ψ (t Q x)` over the units `O \ P` is
`vol O 1_{Q x ∈ P ^ (-ν)} - vol P 1_{Q x ∈ P ^ (-ν-1)}`, for `ν` the conductor exponent. -/
private theorem setIntegral_char_smul_apply (hψ : Continuous ψ) (h1 : ψ ≠ 1) (x : ι → K) :
    ∫ t in {a : K | valuation K a ≤ uniformizer K ^ (0 : ℤ)} \
        {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)}, (ψ ((t • Q) x) : ℂ)
          ∂ψ.selfDualMeasure =
      {x | valuation K (Q x) ≤ uniformizer K ^ (-ψ.conductorExponent)}.indicator (fun _ ↦
        ((ψ.selfDualMeasure.real {a : K | valuation K a ≤ uniformizer K ^ (0 : ℤ)} : ℝ) : ℂ)) x -
      {x | valuation K (Q x) ≤ uniformizer K ^ (-ψ.conductorExponent - 1)}.indicator (fun _ ↦
        ((ψ.selfDualMeasure.real {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)} : ℝ) : ℂ))
          x := by
  have hcont : Continuous fun t : K ↦ (ψ (Q x * t) : ℂ) :=
    continuous_subtypeVal.comp (hψ.comp (continuous_const_mul _))
  have hO := setIntegral_apply_mul_eq_indicator hψ h1 0 (Q x)
  have hP := setIntegral_apply_mul_eq_indicator hψ h1 1 (Q x)
  rw [sub_zero] at hO
  have hsub : {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)} ⊆
      {a : K | valuation K a ≤ uniformizer K ^ (0 : ℤ)} := fun a ha ↦ by
    simp only [mem_ofPred_eq] at ha ⊢
    exact ha.trans (uniformizer_zpow_anti zero_le_one)
  simp only [smul_apply, smul_eq_mul, mul_comm _ (Q x)]
  rw [setIntegral_sdiff (isCompact_setOf_valuation_le_zpow 1).isClosed.measurableSet
    (hcont.continuousOn.integrableOn_compact (isCompact_setOf_valuation_le_zpow 0)) hsub]
  refine (congrArg₂ (· - ·) hO hP).trans ?_
  simp only [indicator_apply, mem_ofPred_eq, apply_ite Complex.ofReal, Complex.ofReal_zero]

/-- The Gauss integrals of the forms `t Q`, integrated over the units `O \ P`: for a small
enough box the value is `vol O vol D_{-ν} - vol P vol D_{-ν-1}`, where `D_j = {x | Q x ∈ P ^ j}`. -/
private theorem setIntegral_quadraticGaussIntegral_smul (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    {m : ℤ}
    (hm : {x | valuation K (Q x) ≤ uniformizer K ^ (-ψ.conductorExponent - 1)} ⊆
      (valuationBox K ι m : Set (ι → K))) :
    ∫ t in {a : K | valuation K a ≤ uniformizer K ^ (0 : ℤ)} \
        {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)},
        ψ.quadraticGaussIntegral (t • Q) m ∂ψ.selfDualMeasure =
      ((ψ.selfDualMeasure.real {a : K | valuation K a ≤ uniformizer K ^ (0 : ℤ)} *
          (Measure.pi fun _ : ι ↦ ψ.selfDualMeasure).real
            {x | valuation K (Q x) ≤ uniformizer K ^ (-ψ.conductorExponent)} -
        ψ.selfDualMeasure.real {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)} *
          (Measure.pi fun _ : ι ↦ ψ.selfDualMeasure).real
            {x | valuation K (Q x) ≤ uniformizer K ^ (-ψ.conductorExponent - 1)} : ℝ) : ℂ) := by
  set μ := Measure.pi fun _ : ι ↦ ψ.selfDualMeasure
  set ν := -ψ.conductorExponent
  set P : ℤ → Set K := fun j ↦ {a : K | valuation K a ≤ uniformizer K ^ j}
  set D : ℤ → Set (ι → K) := fun j ↦ {x | valuation K (Q x) ≤ uniformizer K ^ j}
  set S : Set (ι → K) := (valuationBox K ι m : Set (ι → K))
  have hDm (j : ℤ) : MeasurableSet (D j) := (isOpen_setOf_valuation_apply_le j).measurableSet
  have hDS : D ν ⊆ S := fun x hx ↦ by
    refine hm ?_
    simp only [D, mem_ofPred_eq] at hx ⊢
    exact hx.trans (uniformizer_zpow_anti (sub_le_self ν zero_le_one))
  have hSfin : μ S ≠ ∞ := (isCompact_valuationBox m).measure_ne_top
  have hinner (x : ι → K) : ∫ t in P 0 \ P 1, (ψ ((t • Q) x) : ℂ) ∂ψ.selfDualMeasure =
      (D ν).indicator (fun _ ↦ ((ψ.selfDualMeasure.real (P 0) : ℝ) : ℂ)) x -
        (D (ν - 1)).indicator (fun _ ↦ ((ψ.selfDualMeasure.real (P 1) : ℝ) : ℂ)) x :=
    setIntegral_char_smul_apply hψ h1 x
  have hind (j : ℤ) (hj : D j ⊆ S) (c : ℝ) :
      ∫ x in S, (D j).indicator (fun _ ↦ (c : ℂ)) x ∂μ = ((c * μ.real (D j) : ℝ) : ℂ) := by
    rw [setIntegral_indicator (hDm j), inter_eq_right.mpr hj, setIntegral_const, Complex.real_smul]
    push_cast
    ring
  have hint (j : ℤ) (c : ℝ) :
      IntegrableOn ((D j).indicator fun _ ↦ (c : ℂ)) S μ :=
    (integrableOn_const hSfin).indicator (hDm j)
  have hswap : Integrable (uncurry fun (t : K) (x : ι → K) ↦ (ψ ((t • Q) x) : ℂ))
      ((ψ.selfDualMeasure.restrict (P 0 \ P 1)).prod (μ.restrict S)) := by
    have : IsFiniteMeasure (ψ.selfDualMeasure.restrict (P 0 \ P 1)) :=
      isFiniteMeasure_restrict.mpr ((measure_mono sdiff_subset).trans_lt
        (isCompact_setOf_valuation_le_zpow 0).measure_lt_top).ne
    have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hSfin.lt_top⟩
    refine Integrable.of_bound (C := 1) (Continuous.aestronglyMeasurable ?_)
      (Eventually.of_forall fun p ↦ by simp [uncurry])
    exact continuous_subtypeVal.comp (hψ.comp
      (continuous_fst.mul ((QuadraticMap.continuous Q).comp continuous_snd)))
  simp only [quadraticGaussIntegral_def, ← coe_valuationBox]
  rw [integral_integral_swap hswap]
  simp only [hinner]
  rw [integral_sub (hint _ _) (hint _ _), hind _ hDS, hind _ hm]
  push_cast
  rfl

omit [Fintype ι] in
/-- For the self-dual measure, `vol P > 0` and `vol O = q vol P`. -/
private theorem measureReal_setOf_valuation_le_one_pos_and_eq (ψ : AddChar K Circle) :
    0 < ψ.selfDualMeasure.real {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)} ∧
      ψ.selfDualMeasure.real {a : K | valuation K a ≤ uniformizer K ^ (0 : ℤ)} =
        Nat.card 𝓀[K] *
          ψ.selfDualMeasure.real {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)} := by
  have hq : (Nat.card 𝓀[K] : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  refine ⟨ENNReal.toReal_pos ?_ (isCompact_setOf_valuation_le_zpow 1).measure_ne_top, ?_⟩
  · rw [selfDualMeasure_setOf_valuation_le_uniformizer_zpow]
    exact (ENNReal.rpow_pos (by exact_mod_cast Nat.card_pos) (ENNReal.natCast_ne_top _)).ne'
  · have h (j : ℤ) := congrArg ENNReal.toReal
      (addHaar_setOf_valuation_le_uniformizer_zpow ψ.selfDualMeasure j)
    simp only [measureReal_def]
    rw [h, h, ENNReal.toReal_mul, ENNReal.toReal_mul, neg_zero, zpow_zero, zpow_neg_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_one, one_mul,
      mul_inv_cancel_left₀ hq]

omit [MeasurableSpace K] [BorelSpace K] in
/-- The elements of `O \ P` are the units of `O`. -/
private theorem valuation_eq_one_of_mem_sdiff {t : K}
    (ht : t ∈ {a : K | valuation K a ≤ uniformizer K ^ (0 : ℤ)} \
      {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)}) : valuation K t = 1 := by
  obtain ⟨h₀, h₁⟩ := ht
  rw [mem_ofPred_eq, zpow_zero] at h₀
  rw [mem_ofPred_eq, zpow_one, le_uniformizer_iff, not_lt] at h₁
  exact le_antisymm h₀ h₁

/-- A complex number of absolute value one with a nonnegative multiple equal to a negative real
number is `-1`. -/
private theorem eq_neg_one_of_ofReal_mul_eq_neg {r N : ℝ} {z : ℂ} (hr : 0 ≤ r) (hN : 0 < N)
    (hz : ‖z‖ = 1) (h : (r : ℂ) * z = -(N : ℂ)) : z = -1 := by
  -- Taking absolute values identifies `r` with `N`.
  have hnorm := congrArg norm h
  rw [norm_mul, hz, mul_one, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg hN.le] at hnorm
  rw [hnorm] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hN.ne') (h.trans (by ring))

/-- **The Weil index of an anisotropic quaternary form is `-1`.** For a continuous nontrivial `ψ`
on a nonarchimedean local field with `2 ≠ 0`, dyadic fields included, every anisotropic quadratic
form `Q` in four variables has `γ_ψ(Q) = -1`. -/
theorem weilIndex_eq_neg_one_of_anisotropic [DecidableEq ι] (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (h2 : (2 : K) ≠ 0) (hι : Fintype.card ι = 4) (hQ : Q.Anisotropic) : ψ.weilIndex Q = -1 := by
  have hB : (QuadraticMap.polarBilin Q).Nondegenerate := by
    have : Invertible (2 : K) := invertibleOfNonzero h2
    exact QuadraticMap.nondegenerate_polar_iff.mpr hQ.nondegenerate
  set μ := Measure.pi fun _ : ι ↦ ψ.selfDualMeasure
  set ν := -ψ.conductorExponent
  set D : ℤ → Set (ι → K) := fun j ↦ {x | valuation K (Q x) ≤ uniformizer K ^ j}
  set V₀ := ψ.selfDualMeasure.real {a : K | valuation K a ≤ uniformizer K ^ (0 : ℤ)}
  set V₁ := ψ.selfDualMeasure.real {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)}
  set c : ℝ := (√(normalizedAbsoluteValue K
    (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ))⁻¹
  obtain ⟨m₀, hm₀⟩ := exists_forall_quadraticGaussIntegral_smul_eq hψ h1 hB
  obtain ⟨n, hn⟩ := (isCompact_setOf_valuation_apply_le hQ (ν - 1)).exists_subset_valuationBox
  have hint := setIntegral_quadraticGaussIntegral_smul hψ h1 (m := min m₀ n)
    (hn.trans (valuationBox_anti (min_le_right _ _)))
  -- On the units the integrand is constant.
  have hconst : ∀ t ∈ {a : K | valuation K a ≤ uniformizer K ^ (0 : ℤ)} \
      {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)},
      ψ.quadraticGaussIntegral (t • Q) (min m₀ n) = ψ.weilIndex Q * (c : ℂ) := fun t ht ↦ by
    have ht1 := valuation_eq_one_of_mem_sdiff ht
    have ht0 : t ≠ 0 := (valuation K).ne_zero_iff.mp (ht1 ▸ one_ne_zero)
    obtain ⟨e⟩ := equivalent_smul_of_anisotropic h2 hι hQ ht0
    rw [hm₀ t ht1 _ (min_le_left _ _), ← weilIndex_eq_of_isometryEquiv hψ h1 e]
    simp [c]
  have hPm (j : ℤ) : MeasurableSet {a : K | valuation K a ≤ uniformizer K ^ j} :=
    (isCompact_setOf_valuation_le_zpow j).isClosed.measurableSet
  rw [setIntegral_congr_fun ((hPm 0).diff (hPm 1)) hconst, setIntegral_const,
    measureReal_setOf_valuation_apply_le_sub_one h2 hι hQ] at hint
  -- The right-hand side is `-(q - 1) vol O vol D_{-ν} < 0`.
  have hq : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast one_lt_natCard_residueField (K := K)
  obtain ⟨hV₁, hV⟩ : 0 < V₁ ∧ V₀ = Nat.card 𝓀[K] * V₁ :=
    measureReal_setOf_valuation_le_one_pos_and_eq ψ
  have hW : 0 < μ.real (D ν) := ENNReal.toReal_pos
    ((isOpen_setOf_valuation_apply_le ν).measure_ne_zero _ ⟨0, by simp⟩)
    (isCompact_setOf_valuation_apply_le hQ ν).measure_ne_top
  set u := ψ.selfDualMeasure.real ({a : K | valuation K a ≤ uniformizer K ^ (0 : ℤ)} \
    {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)})
  set N : ℝ := (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] * V₁ * μ.real (D ν)
  have hN : 0 < N := mul_pos (mul_pos (mul_pos (sub_pos.mpr hq) (by positivity)) hV₁) hW
  have key : ((u * c : ℝ) : ℂ) * ψ.weilIndex Q = -(N : ℂ) := by
    rw [Complex.real_smul] at hint
    calc ((u * c : ℝ) : ℂ) * ψ.weilIndex Q = u * (ψ.weilIndex Q * c) := by push_cast; ring
      _ = _ := hint
      _ = -(N : ℂ) := by
        rw [← Complex.ofReal_neg]
        congr 1
        simp only [N]
        linear_combination μ.real (D ν) * hV
  exact eq_neg_one_of_ofReal_mul_eq_neg (by positivity) hN (norm_weilIndex hψ h1 hB) key

end AddChar

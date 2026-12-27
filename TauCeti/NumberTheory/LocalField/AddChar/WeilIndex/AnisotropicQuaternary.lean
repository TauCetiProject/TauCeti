/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.Norm
import Mathlib.Analysis.Normed.Module.Ray
import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.Scaling
import TauCeti.NumberTheory.LocalField.QuadraticForm.AnisotropicQuaternary
import TauCeti.NumberTheory.LocalField.QuadraticForm.Sublevel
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
  rw [setIntegral_sdiff (IsNonarchimedeanLocalField.isCompact_closedBall K _).isClosed.measurableSet
    (hcont.continuousOn.integrableOn_compact
      (IsNonarchimedeanLocalField.isCompact_closedBall K _)) hsub]
  refine (congrArg₂ (· - ·) hO hP).trans ?_
  simp only [indicator_apply, mem_ofPred_eq, apply_ite Complex.ofReal, Complex.ofReal_zero]

/-- The Gauss integrals of the forms `t Q`, integrated over the units `O \ P`: for a large
enough box, that is for a level `m` whose box contains `D_{-ν-1}`, the value is
`vol O vol D_{-ν} - vol P vol D_{-ν-1}`, where `D_j = {x | Q x ∈ P ^ j}`. -/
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
  have hDm (j : ℤ) : MeasurableSet (D j) :=
    (QuadraticMap.isOpen_setOf_valuation_apply_le Q j).measurableSet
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
        (IsNonarchimedeanLocalField.isCompact_closedBall K _).measure_lt_top).ne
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
  refine ⟨ENNReal.toReal_pos ?_
    (IsNonarchimedeanLocalField.isCompact_closedBall K _).measure_ne_top, ?_⟩
  · rw [selfDualMeasure_setOf_valuation_le_uniformizer_zpow]
    exact (ENNReal.rpow_pos (by exact_mod_cast Nat.card_pos) (ENNReal.natCast_ne_top _)).ne'
  · have h (j : ℤ) := congrArg ENNReal.toReal
      (addHaar_setOf_valuation_le_uniformizer_zpow ψ.selfDualMeasure j)
    simp only [measureReal_def]
    rw [h, h]
    simp [zpow_neg_one, mul_inv_cancel_left₀ hq]

/-- Averaging the Gauss integrals over the units shows that a nonnegative real multiple
of the Weil index is a strictly negative real number. -/
private theorem exists_mul_weilIndex_eq_neg_of_anisotropic [DecidableEq ι] [Invertible (2 : K)]
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hfin : Module.finrank K (ι → K) = 4) (hQ : Q.Anisotropic) :
    ∃ r N : ℝ, 0 ≤ r ∧ 0 < N ∧ (r : ℂ) * ψ.weilIndex Q = -(N : ℂ) := by
  have hB : (QuadraticMap.polarBilin Q).Nondegenerate :=
    QuadraticMap.nondegenerate_polar_iff.mpr hQ.nondegenerate
  set μ := Measure.pi fun _ : ι ↦ ψ.selfDualMeasure
  set ν := -ψ.conductorExponent
  set D : ℤ → Set (ι → K) := fun j ↦ {x | valuation K (Q x) ≤ uniformizer K ^ j}
  set V₀ := ψ.selfDualMeasure.real {a : K | valuation K a ≤ uniformizer K ^ (0 : ℤ)}
  set V₁ := ψ.selfDualMeasure.real {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)}
  set c : ℝ := (√(normalizedAbsoluteValue K
    (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ))⁻¹
  obtain ⟨m₀, hm₀⟩ := exists_forall_quadraticGaussIntegral_smul_eq hψ h1 hB
  obtain ⟨n, hn⟩ := (hQ.isCompact_setOf_valuation_apply_le (ν - 1)).exists_subset_valuationBox
  have hint := setIntegral_quadraticGaussIntegral_smul hψ h1 (m := min m₀ n)
    (hn.trans (valuationBox_anti (min_le_right _ _)))
  -- On the units the integrand is constant.
  have hconst : ∀ t ∈ {a : K | valuation K a ≤ uniformizer K ^ (0 : ℤ)} \
      {a : K | valuation K a ≤ uniformizer K ^ (1 : ℤ)},
      ψ.quadraticGaussIntegral (t • Q) (min m₀ n) = ψ.weilIndex Q * (c : ℂ) := fun t ht ↦ by
    have ht1 : valuation K t = 1 := by
      simpa only [zpow_zero] using (mem_setOf_valuation_le_uniformizer_zpow_sdiff_iff 0).mp ht
    have ht0 : t ≠ 0 := (valuation K).ne_zero_iff.mp (ht1 ▸ one_ne_zero)
    obtain ⟨e⟩ :=
      QuadraticForm.equivalent_smul_of_finrank_eq_four_of_anisotropic hfin hQ ht0
    rw [hm₀ t ht1 _ (min_le_left _ _), ← weilIndex_eq_of_isometryEquiv hψ h1 e]
    simp [c]
  have hPm (j : ℤ) : MeasurableSet {a : K | valuation K a ≤ uniformizer K ^ j} :=
    (IsNonarchimedeanLocalField.isCompact_closedBall K _).isClosed.measurableSet
  rw [setIntegral_congr_fun ((hPm 0).diff (hPm 1)) hconst, setIntegral_const,
    hQ.measureReal_setOf_valuation_apply_le_sub_one hfin] at hint
  -- The right-hand side is `-(q - 1) vol O vol D_{-ν} < 0`.
  have hq : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast one_lt_natCard_residueField (K := K)
  obtain ⟨hV₁, hV⟩ : 0 < V₁ ∧ V₀ = Nat.card 𝓀[K] * V₁ :=
    measureReal_setOf_valuation_le_one_pos_and_eq ψ
  have hW : 0 < μ.real (D ν) := ENNReal.toReal_pos
    ((QuadraticMap.isOpen_setOf_valuation_apply_le Q ν).measure_ne_zero _ ⟨0, by simp⟩)
    (hQ.isCompact_setOf_valuation_apply_le ν).measure_ne_top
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
  exact ⟨u * c, N, by positivity, hN, key⟩

/-- **The Weil index of an anisotropic quaternary form is `-1`.** For a continuous nontrivial `ψ`
on a nonarchimedean local field with `2 ≠ 0`, dyadic fields included, every anisotropic quadratic
form `Q` in four variables has `γ_ψ(Q) = -1`. -/
theorem weilIndex_eq_neg_one_of_anisotropic [DecidableEq ι] (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (h2 : (2 : K) ≠ 0) (hι : Fintype.card ι = 4) (hQ : Q.Anisotropic) : ψ.weilIndex Q = -1 := by
  have : Invertible (2 : K) := invertibleOfNonzero h2
  have hfin : Module.finrank K (ι → K) = 4 := by rw [Module.finrank_fintype_fun_eq_card, hι]
  obtain ⟨r, N, hr, hN, key⟩ := exists_mul_weilIndex_eq_neg_of_anisotropic hψ h1 hfin hQ
  have hray : SameRay ℝ (ψ.weilIndex Q) (-1) := by
    have hrpos : 0 < r := lt_of_le_of_ne hr fun h ↦ by
      rw [← h, Complex.ofReal_zero, zero_mul] at key
      exact hN.ne' (by simpa using key)
    refine Or.inr (Or.inr ⟨r, N, hrpos, hN, ?_⟩)
    rw [Complex.real_smul, key, Complex.real_smul, mul_neg_one]
  apply hray.eq_of_norm_eq
  rw [norm_weilIndex hψ h1 (QuadraticMap.nondegenerate_polar_iff.mpr hQ.nondegenerate),
    norm_neg, norm_one]

end AddChar

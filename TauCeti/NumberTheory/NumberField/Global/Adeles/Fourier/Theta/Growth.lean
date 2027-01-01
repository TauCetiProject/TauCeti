/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Adelic.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Theta.Mellin
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.LatticeSum

/-!
# Theta functions on `𝔸_K^ι` as functions of a matrix

Let `K` be a number field with adeles `𝔸` and degree `d`, `ι` a finite type and `f ∈ S(𝔸^ι)`. For
`g ∈ GL_ι(𝔸)` let `f_g` be the function `x ↦ f (x g)`. This file studies the dependence on `g` of
the theta function `θ_{f_g}` and of the integrals `∫_{‖c‖ ≥ 1} χ (c) θ_{f_g} (c) dν(c)`, for Hecke
characters `χ`. Both are continuous in `g`, and they are bounded by powers of the height `H(g)` of
`g` and `g⁻¹` (`Matrix.GeneralLinearGroup.dualAugmentedHeight`). More precisely, for every real
`α > #ι` there is `B` with

`∑_{ξ ∈ K^ι ∖ {0}} |f (a ξ g)| ≤ B H(g) ^ (2 d α) |a| ^ (-α)`

for all ideles `a`. To see this, scale `g⁻¹` by an idele `s` into a fixed compact set of matrices
(`exists_idele_mul_mem_closedAdeleBox`), which is possible with `|s|⁻¹` at most a multiple of
`H(g) ^ (2 d)`. Then `a ξ g = (a s) ξ (s⁻¹ g)`, and the bound
`exists_forall_tsum_norm_comp_smul_algebraMap_vecMul_le` is uniform in `s⁻¹ g`.

## Main results

* `TauCeti.GlobalNumberFields.exists_forall_tsum_norm_comp_vecMul_le_dualAugmentedHeight`: the
  bound above, and `TauCeti.GlobalNumberFields.exists_forall_norm_adelePiTheta_comp_vecMul_le`: the
  same bound for `θ_{f_g}`.
* `TauCeti.GlobalNumberFields.continuous_adelePiTheta_comp_vecMul`: `θ_{f_g} (c)` is continuous
  in `g`.
* `TauCeti.GlobalNumberFields.exists_forall_norm_adelePiThetaMellinTail_comp_vecMul_le`: the
  integral over `‖c‖ ≥ 1` is at most `C H(g) ^ N`, with the same `C` and `N` for all Hecke
  characters `χ` of shift at most `σ`.
* `TauCeti.GlobalNumberFields.continuous_adelePiThetaMellinTail_comp_vecMul`: it is continuous
  in `g`.

## References

* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), §4.
-/

public section

open Matrix Matrix.GeneralLinearGroup MeasureTheory Module NumberField
open scoped NumberField.AdeleRing NNReal MatrixGroups Topology

namespace TauCeti.GlobalNumberFields

open HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : (ι → 𝔸[K]) → ℂ}

/-! ### Theta series -/

/-- **Growth of theta series in the matrix variable.** For `f ∈ S(𝔸^ι)` and a real `α > #ι` there is
`B` such that for every `g ∈ GL_ι(𝔸)` and every idele `a` the series
`∑_{ξ ∈ K^ι ∖ {0}} |f (a ξ g)|` converges and is at most `B H(g) ^ (2 d α) |a| ^ (-α)`, where `H` is
the height of `g` and `g⁻¹` and `d = [K : ℚ]`. -/
theorem exists_forall_tsum_norm_comp_vecMul_le_dualAugmentedHeight
    (hf : f ∈ adelePiSchwartzBruhat K ι) {α : ℝ} (hα : Fintype.card ι < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : GL ι 𝔸[K]) (a : IdeleGroup (𝓞 K) K),
      Summable (fun ξ : {ξ : ι → K // ξ ≠ 0} ↦
        ‖f ((a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i)) ᵥ* (g : Matrix ι ι 𝔸[K]))‖) ∧
      ∑' ξ : {ξ : ι → K // ξ ≠ 0},
          ‖f ((a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i)) ᵥ* (g : Matrix ι ι 𝔸[K]))‖ ≤
        B * dualAugmentedHeight g ^ (2 * finrank ℚ K * α) * ((ideleNorm a : ℝ≥0) : ℝ) ^ (-α) := by
  have hα0 : 0 ≤ α := (Nat.cast_nonneg _).trans hα.le
  obtain ⟨B, hB⟩ := exists_forall_tsum_norm_comp_smul_algebraMap_vecMul_le hf hα
    (isCompact_closedAdeleBox K 1).matrix
  refine ⟨max B 0 * (2 ^ finrank ℚ K) ^ α, by positivity, fun g a ↦ ?_⟩
  obtain ⟨s, hs, hsn⟩ := exists_idele_mul_mem_closedAdeleBox g.entriesAndInv
  rw [← dualAugmentedHeight_def] at hsn
  have hinv : (↑(scalar ι s⁻¹ * g)⁻¹ : Matrix ι ι 𝔸[K]) ∈
      (closedAdeleBox K 1 : Set 𝔸[K]).matrix := fun i j ↦ by
    rw [_root_.mul_inv_rev, ← map_inv, inv_inv, ← GeneralLinearGroup.scalar_commute,
      coe_scalar_mul]
    simpa only [entriesAndInv_inr, Matrix.smul_apply, smul_eq_mul] using hs (.inr (i, j))
  have hvec (x : ι → 𝔸[K]) : ((a * s) • x) ᵥ* (scalar ι s⁻¹ * g : GL ι 𝔸[K]).val =
      (a • x) ᵥ* (g : Matrix ι ι 𝔸[K]) := by
    rw [coe_scalar_mul, vecMul_smul, ← smul_vecMul, mul_comm a s, ← Units.smul_def, mul_smul,
      inv_smul_smul]
  obtain ⟨h1, h2⟩ := hB _ hinv (a * s)
  simp only [hvec] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  have ha := coe_ideleNorm_pos a
  have hs0 := coe_ideleNorm_pos s
  have hH := dualAugmentedHeight_pos g
  calc B * ((ideleNorm (a * s) : ℝ≥0) : ℝ) ^ (-α)
      = B * ((((ideleNorm s : ℝ≥0) : ℝ)⁻¹) ^ α * ((ideleNorm a : ℝ≥0) : ℝ) ^ (-α)) := by
        rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.mul_rpow ha.le hs0.le,
          Real.rpow_neg hs0.le, Real.inv_rpow hs0.le, mul_comm (_ ^ (-α))]
    _ ≤ max B 0 * ((2 ^ finrank ℚ K * dualAugmentedHeight g ^ (2 * finrank ℚ K)) ^ α *
          ((ideleNorm a : ℝ≥0) : ℝ) ^ (-α)) := by
        gcongr
        exact le_max_left _ _
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (dualAugmentedHeight g), ← Real.rpow_mul hH.le, Nat.cast_mul,
          Nat.cast_ofNat]
        ring

/-- For `f ∈ S(𝔸^ι)` and a real `α > #ι` there is `B` such that the theta function of `x ↦ f (x g)`
is bounded by `B H(g) ^ (2 d α) ‖c‖ ^ (-α)` at every idele class `c`, where `H` is the height of
`g` and `g⁻¹` and `d = [K : ℚ]`. -/
theorem exists_forall_norm_adelePiTheta_comp_vecMul_le (hf : f ∈ adelePiSchwartzBruhat K ι) {α : ℝ}
    (hα : Fintype.card ι < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : GL ι 𝔸[K]) (c : IdeleClassGroup (𝓞 K) K),
      ‖adelePiTheta K (fun x ↦ f (x ᵥ* (g : Matrix ι ι 𝔸[K]))) c‖ ≤
        B * dualAugmentedHeight g ^ (2 * finrank ℚ K * α) *
          ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-α) := by
  obtain ⟨B, hB0, hB⟩ := exists_forall_tsum_norm_comp_vecMul_le_dualAugmentedHeight hf hα
  refine ⟨B, hB0, fun g c ↦ ?_⟩
  induction c using QuotientGroup.induction_on with
  | H a =>
    rw [adelePiTheta_mk, ideleClassNorm_mk]
    exact (norm_tsum_le_tsum_norm (hB g a).1).trans (hB g a).2

/-- For `f ∈ S(𝔸^ι)` and an idele class `c`, the value at `c` of the theta function of `x ↦ f (x g)`
is continuous in `g ∈ GL_ι(𝔸)`. -/
theorem continuous_adelePiTheta_comp_vecMul (hf : f ∈ adelePiSchwartzBruhat K ι)
    (c : IdeleClassGroup (𝓞 K) K) :
    Continuous fun g : GL ι 𝔸[K] ↦
      adelePiTheta K (fun x ↦ f (x ᵥ* (g : Matrix ι ι 𝔸[K]))) c := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    refine continuous_iff_continuousAt.2 fun g ↦ ?_
    obtain ⟨S, hS, hgS⟩ := exists_compact_mem_nhds g
    obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le
      (fun g : GL ι 𝔸[K] ↦ toLinearEquivRight'OfInv (Units.inv_mul g) (Units.mul_inv g))
      (fun y ↦ continuous_const.matrix_vecMul Units.continuous_coe_inv)
      (comp_smul_mem_adelePiSchwartzBruhat a hf) (hS.prod (isCompact_singleton (x := 0)))
    simp only [adelePiTheta_mk]
    refine ContinuousOn.continuousAt (continuousOn_tsum (fun ξ ↦ Continuous.continuousOn ?_)
      (hu.comp_injective Subtype.val_injective) fun ξ h hh ↦ ?_) hgS
    · exact (continuous_of_mem_adelePiSchwartzBruhat hf).comp
        (continuous_const.matrix_vecMul Units.continuous_val)
    · have hT (x : ι → 𝔸[K]) : toLinearEquivRight'OfInv (Units.inv_mul h) (Units.mul_inv h) x =
          x ᵥ* (h : Matrix ι ι 𝔸[K]) := by
        ext j
        rw [toLinearEquivRight'OfInv_apply, toLinearMapRight'_apply]
      simpa only [zero_add, hT, Units.smul_def, smul_vecMul, Function.comp_apply] using
        hfu ξ.val (h, 0) ⟨hh, rfl⟩

/-! ### The Mellin integral over `‖c‖ ≥ 1` -/

variable [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
  (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure]

/-- The integrands of `adelePiThetaMellinTail ν f_g χ`, for `χ` of shift at most `σ`, are dominated
on `‖c‖ ≥ 1` by a fixed integrable function times a power of the height of `g`. -/
private theorem exists_integrableOn_forall_norm_mul_adelePiTheta_comp_vecMul_le
    (hf : f ∈ adelePiSchwartzBruhat K ι) (σ : ℝ) :
    ∃ (b : IdeleClassGroup (𝓞 K) K → ℝ) (N : ℕ),
      IntegrableOn b {c | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)} ν ∧ (∀ c, 0 ≤ b c) ∧
      ∀ χ : HeckeCharacter K, χ.shift ≤ σ → ∀ g : GL ι 𝔸[K],
        ∀ c ∈ {c : IdeleClassGroup (𝓞 K) K | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)},
          ‖(χ c : ℂ) * adelePiTheta K (fun x ↦ f (x ᵥ* (g : Matrix ι ι 𝔸[K]))) c‖ ≤
            dualAugmentedHeight g ^ N * b c := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (Fintype.card ι : ℝ) σ)
  obtain ⟨B, hB0, hB⟩ := exists_forall_norm_adelePiTheta_comp_vecMul_le hf
    ((le_max_left _ _).trans_lt hm)
  have hσ : σ - m < 0 := sub_neg.2 ((le_max_right _ _).trans_lt hm)
  refine ⟨fun c ↦ B * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (σ - m), 2 * finrank ℚ K * m, ?_,
    fun c ↦ by positivity, fun χ hχ g c hc ↦ ?_⟩
  · refine (IntegrableOn.congr_fun (ν.integrable_min_ideleClassNorm_rpow hσ one_pos).integrableOn
      (fun c hc ↦ ?_) measurableSet_setOf_one_le_ideleClassNorm).const_mul B
    exact min_eq_left (Real.rpow_le_rpow_of_exponent_le hc (hσ.le.trans zero_le_one))
  · have hc0 := coe_ideleClassNorm_pos c
    have h := hB g c
    rw [show (2 * finrank ℚ K * m : ℝ) = (2 * finrank ℚ K * m : ℕ) by push_cast; rfl,
      Real.rpow_natCast] at h
    rw [norm_mul, norm_apply_eq_rpow_shift]
    calc _ ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) ^ σ *
          (B * dualAugmentedHeight g ^ (2 * finrank ℚ K * m) *
            ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(m : ℝ))) := by
          gcongr
      _ = _ := by beta_reduce; rw [sub_eq_add_neg, Real.rpow_add hc0]; ring

/-- **Growth of the Mellin integral over `‖c‖ ≥ 1` in the matrix variable.** Let `f ∈ S(𝔸^ι)` and
`σ ∈ ℝ`. There are `C` and `N` such that for every Hecke character `χ` of shift at most `σ` and
every `g ∈ GL_ι(𝔸)` the integral over `‖c‖ ≥ 1` of `χ` times the theta function of `x ↦ f (x g)` is
at most `C H(g) ^ N`, where `H` is the height of `g` and `g⁻¹`. -/
theorem exists_forall_norm_adelePiThetaMellinTail_comp_vecMul_le
    (hf : f ∈ adelePiSchwartzBruhat K ι) (σ : ℝ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ χ : HeckeCharacter K, χ.shift ≤ σ → ∀ g : GL ι 𝔸[K],
      ‖adelePiThetaMellinTail ν (fun x ↦ f (x ᵥ* (g : Matrix ι ι 𝔸[K]))) χ‖ ≤
        C * dualAugmentedHeight g ^ N := by
  obtain ⟨b, N, hb, hb0, h⟩ :=
    exists_integrableOn_forall_norm_mul_adelePiTheta_comp_vecMul_le ν hf σ
  refine ⟨∫ c in {c | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)}, b c ∂ν, N, integral_nonneg hb0,
    fun χ hχ g ↦ ?_⟩
  rw [adelePiThetaMellinTail_def, mul_comm, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hb.const_mul _)
    ((ae_restrict_iff' measurableSet_setOf_one_le_ideleClassNorm).2 (.of_forall (h χ hχ g)))

/-- For `f ∈ S(𝔸^ι)` and every Hecke character `χ`, the integral over `‖c‖ ≥ 1` of `χ` times the
theta function of `x ↦ f (x g)` is continuous in `g ∈ GL_ι(𝔸)`. -/
theorem continuous_adelePiThetaMellinTail_comp_vecMul (hf : f ∈ adelePiSchwartzBruhat K ι)
    (χ : HeckeCharacter K) :
    Continuous fun g : GL ι 𝔸[K] ↦
      adelePiThetaMellinTail ν (fun x ↦ f (x ᵥ* (g : Matrix ι ι 𝔸[K]))) χ := by
  obtain ⟨b, N, hb, hb0, h⟩ :=
    exists_integrableOn_forall_norm_mul_adelePiTheta_comp_vecMul_le ν hf χ.shift
  simp only [adelePiThetaMellinTail_def]
  refine continuous_iff_continuousAt.2 fun g₀ ↦ continuousAt_of_dominated
    (bound := fun c ↦ (dualAugmentedHeight g₀ + 1) ^ N * b c) (.of_forall fun g ↦ ?_) ?_
    (hb.const_mul _) (.of_forall fun c ↦
      (continuous_const.mul (continuous_adelePiTheta_comp_vecMul hf c)).continuousAt)
  · exact (integrableOn_mul_adelePiTheta ν (comp_vecMul_mem_adelePiSchwartzBruhat g hf)
      χ).aestronglyMeasurable
  · filter_upwards [continuous_dualAugmentedHeight.continuousAt.eventually_lt continuousAt_const
      (lt_add_one (dualAugmentedHeight g₀))] with g hg
    refine (ae_restrict_iff' measurableSet_setOf_one_le_ideleClassNorm).2 (.of_forall fun c hc ↦
      (h χ le_rfl g c hc).trans (mul_le_mul_of_nonneg_right ?_ (hb0 c)))
    exact pow_le_pow_left₀ (dualAugmentedHeight_pos g).le hg.le N

end TauCeti.GlobalNumberFields

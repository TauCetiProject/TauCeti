/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Linear isometric equivalence between `Lp` of a finite `PiLp` and `PiLp` of `Lp`

For finite `ι` and `1 ≤ p ≤ ∞`, a measurable function into `PiLp p E` belongs to `Lp (PiLp p E) p μ`
iff each coordinate belongs to `Lp (E i) p μ` (`MeasureTheory.memLp_piLp_iff`), with identical norm.
This file bundles that correspondence as `MeasureTheory.Lp.piLpEquiv`
(`Lp (PiLp p E) p μ ≃ₗᵢ[𝕜] PiLp p (fun i ↦ Lp (E i) p μ)` over any normed ring `𝕜` acting boundedly
on the fibres), together with `MeasureTheory.Lp.piLpSingleLI`,
`MeasureTheory.Lp.eq_sum_piLpSingleLI`, `MeasureTheory.Lp.piLpEquiv_apply_eq_compLpL`,
`MeasureTheory.Lp.piLpSingleLI_apply_eq_compLpL`, and `MeasureTheory.Lp.piLpEquiv_lpSMul`.
It also bounds the norm of an `L∞` class of `PiLp 2`-valued functions by `√(card ι)` times a bound
on its coordinates (`MeasureTheory.Lp.norm_le_sqrt_card_mul_of_ae_norm_apply_le`), and shows that a
`PiLp`-valued function whose coordinates are essentially bounded is in `L∞`
(`MeasureTheory.memLp_top_of_exists_ae_norm_apply_le`).

At the level of extended seminorms, `MeasureTheory.eLpNorm_count_eLpNorm_eval_piLp` interchanges
the finite `ℓᵖ` sum and the `Lᵖ` seminorm, including infinite values. Its weighted version
`MeasureTheory.eLpNorm_count_eLpNorm_mul_norm_eval_piLp` applies a scalar weight to the coordinate
norms before taking the seminorms.
-/

public noncomputable section

open ENNReal
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]

section NormedRing

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 : Type*) [NormedRing 𝕜] (E : ι → Type*)
  [∀ i, NormedAddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)] {μ : Measure α}

private theorem memLp_toLp_coord (g : ∀ i, Lp (E i) p μ) :
    MemLp (fun x ↦ WithLp.toLp p fun i ↦ g i x) p μ :=
  MemLp.of_eval_piLp (q := p) (f := fun x ↦ WithLp.toLp p fun i ↦ g i x) fun i ↦ Lp.memLp (g i)

private theorem norm_toLp_eval_eq (f : Lp (PiLp p E) p μ) :
    ‖WithLp.toLp p (fun i ↦ ((Lp.memLp f).eval_piLp i).toLp)‖ = ‖f‖ := by
  set g : ∀ i, Lp (E i) p μ := fun i ↦ ((Lp.memLp f).eval_piLp i).toLp
  have hg (i : ι) : ∀ᵐ x ∂μ, g i x = f x i := ((Lp.memLp f).eval_piLp i).coeFn_toLp
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hf0 : f = 0 := Lp.ext <| (Lp.coeFn_zero (PiLp p E) p μ).mono fun _ hx ↦
      hx ▸ Subsingleton.elim _ _
    simp [hf0, Subsingleton.elim (WithLp.toLp p g) 0]
  rcases eq_or_ne p ∞ with rfl | hp
  · refine le_antisymm ?_ (Lp.norm_le_of_ae_bound_top (norm_nonneg (WithLp.toLp ∞ g)) ?_)
    · rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ Lp.norm_le_of_ae_bound_top (norm_nonneg f) ?_
      filter_upwards [hg i, Lp.ae_norm_le_norm_top f] with x hgi hfx
      exact hgi ▸ (PiLp.norm_apply_le (f x) i).trans hfx
    · filter_upwards [ae_all_iff.mpr fun i ↦ (hg i).and (Lp.ae_norm_le_norm_top (g i))] with x hx
      rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      exact ciSup_le fun i ↦
        (hx i).1 ▸ (hx i).2.trans (le_ciSup (Set.finite_range fun j ↦ ‖g j‖).bddAbove i)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hpow : (∑ i, ‖g i‖ ^ p.toReal) = ‖f‖ ^ p.toReal := calc
      ∑ i, ‖g i‖ ^ p.toReal = ∑ i, ∫ x, ‖g i x‖ ^ p.toReal ∂μ := Finset.sum_congr rfl fun i _ ↦
          (Lp.integral_norm_rpow_eq_norm_rpow hp0 hp (g i)).symm
      _ = ∑ i, ∫ x, ‖f x i‖ ^ p.toReal ∂μ := Finset.sum_congr rfl fun i _ ↦
          integral_congr_ae <| (hg i).mono fun _ hgi ↦ by dsimp only; rw [hgi]
      _ = ∫ x, ∑ i, ‖f x i‖ ^ p.toReal ∂μ := (integral_finsetSum _ fun i _ ↦
          ((Lp.memLp f).eval_piLp i).integrable_norm_rpow hp0 hp).symm
      _ = ∫ x, ‖f x‖ ^ p.toReal ∂μ := integral_congr_ae <| .of_forall fun x ↦
          (PiLp.norm_rpow_eq_sum hr (f x)).symm
      _ = ‖f‖ ^ p.toReal := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp f
    rw [PiLp.norm_eq_sum hr, hpow, ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hr.ne',
      Real.rpow_one]

variable (μ) in
/-- Coordinatewise evaluation identifies `Lp (PiLp p E) p μ` linear-isometrically with
`PiLp p (fun i ↦ Lp (E i) p μ)` for `1 ≤ p ≤ ∞` on a finite index type `ι`. -/
def piLpEquiv : Lp (PiLp p E) p μ ≃ₗᵢ[𝕜] PiLp p (fun i ↦ Lp (E i) p μ) where
  toFun f := WithLp.toLp p fun i ↦ ((Lp.memLp f).eval_piLp i).toLp
  invFun g := (memLp_toLp_coord p E fun i ↦ g i).toLp
  map_add' f₁ f₂ := by
    ext i : 1; simp only [PiLp.add_apply, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ ((Lp.coeFn_add f₁ f₂).mono fun _ hx ↦ by dsimp only; rw [hx]; simp)
  map_smul' c f := by
    ext i : 1; simp only [RingHom.id_apply, PiLp.smul_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ ((Lp.coeFn_smul c f).mono fun _ hx ↦ by dsimp only; rw [hx]; simp)
  left_inv f := Lp.ext <| by
    filter_upwards [(memLp_toLp_coord p E fun i ↦ ((Lp.memLp f).eval_piLp i).toLp).coeFn_toLp,
      ae_all_iff.mpr fun i ↦ ((Lp.memLp f).eval_piLp i).coeFn_toLp] with x hx hcoord
    exact hx.trans (PiLp.ext hcoord)
  right_inv g := by
    ext i : 1; apply Lp.ext; have hmem := memLp_toLp_coord p E fun j ↦ g j
    filter_upwards [((Lp.memLp hmem.toLp).eval_piLp i).coeFn_toLp, hmem.coeFn_toLp] with x h₁ h₂
    rw [PiLp.toLp_apply, h₁, h₂, PiLp.toLp_apply]
  norm_map' := norm_toLp_eval_eq p E

variable (μ) in
/-- Isometric coordinate inclusion `Lp (E i) p μ →ₗᵢ[𝕜] Lp (PiLp p E) p μ` into slot `i`. -/
def piLpSingleLI [DecidableEq ι] (i : ι) : Lp (E i) p μ →ₗᵢ[𝕜] Lp (PiLp p E) p μ :=
  (piLpEquiv p 𝕜 E μ).symm.toLinearIsometry.comp
    (PiLp.singleLI (𝕜 := 𝕜) p (fun j ↦ Lp (E j) p μ) i)

variable {p 𝕜 E}

/-- Each coordinate of `piLpEquiv` agrees almost everywhere with pointwise coordinate evaluation. -/
theorem coeFn_piLpEquiv_apply (f : Lp (PiLp p E) p μ) (i : ι) :
    piLpEquiv p 𝕜 E μ f i =ᵐ[μ] fun x ↦ f x i := ((Lp.memLp f).eval_piLp i).coeFn_toLp

/-- The inverse of `piLpEquiv` assembles a family of `Lp` functions coordinatewise a.e. -/
theorem coeFn_piLpEquiv_symm (g : PiLp p (fun i ↦ Lp (E i) p μ)) :
    (piLpEquiv p 𝕜 E μ).symm g =ᵐ[μ] fun x ↦ WithLp.toLp p fun i ↦ g i x :=
  (memLp_toLp_coord p E fun i ↦ g i).coeFn_toLp

/-- On `PiLp.single p i h`, `(piLpEquiv p 𝕜 E μ).symm` acts pointwise by `PiLp.single` a.e. -/
theorem coeFn_piLpEquiv_symm_single [DecidableEq ι] (i : ι) (h : Lp (E i) p μ) :
    (piLpEquiv p 𝕜 E μ).symm (PiLp.single p i h) =ᵐ[μ] fun x ↦ PiLp.single p i (h x) := by
  have hall : ∀ᵐ x ∂μ, ∀ j, (PiLp.single p i h : PiLp p fun j ↦ Lp (E j) p μ) j x =
      (PiLp.single p i (h x) : PiLp p E) j := ae_all_iff.mpr fun j ↦ by
    rcases eq_or_ne j i with rfl | hj; · simp
    exact (Lp.coeFn_zero (E j) p μ).mono fun _ hx ↦ by simpa [Pi.single_eq_of_ne hj] using hx
  filter_upwards [coeFn_piLpEquiv_symm (𝕜 := 𝕜) (PiLp.single p i h), hall] with x hx hcoord
  exact hx.trans (PiLp.ext hcoord)

/-- `piLpSingleLI` unfolds to `(piLpEquiv p 𝕜 E μ).symm` applied to `PiLp.single`. -/
theorem piLpSingleLI_eq_symm_single [DecidableEq ι] (i : ι) (h : Lp (E i) p μ) :
    piLpSingleLI p 𝕜 E μ i h = (piLpEquiv p 𝕜 E μ).symm (PiLp.single p i h) := by
  simp [piLpSingleLI]

/-- `piLpEquiv` sends `piLpSingleLI p 𝕜 E μ i h` to `PiLp.single p i h`. -/
@[simp] theorem piLpEquiv_piLpSingleLI [DecidableEq ι] (i : ι) (h : Lp (E i) p μ) :
    piLpEquiv p 𝕜 E μ (piLpSingleLI p 𝕜 E μ i h) = PiLp.single p i h := by
  rw [piLpSingleLI_eq_symm_single, LinearIsometryEquiv.apply_symm_apply]

/-- `piLpSingleLI` acts pointwise almost everywhere by `PiLp.single`. -/
theorem coeFn_piLpSingleLI [DecidableEq ι] (i : ι) (h : Lp (E i) p μ) :
    piLpSingleLI p 𝕜 E μ i h =ᵐ[μ] fun x ↦ PiLp.single p i (h x) :=
  piLpSingleLI_eq_symm_single (𝕜 := 𝕜) i h ▸ coeFn_piLpEquiv_symm_single (𝕜 := 𝕜) i h

/-- Every `f : Lp (PiLp p E) p μ` is the finite sum of its coordinate inclusions `piLpSingleLI`. -/
theorem eq_sum_piLpSingleLI [DecidableEq ι] (f : Lp (PiLp p E) p μ) :
    f = ∑ i, piLpSingleLI p 𝕜 E μ i (piLpEquiv p 𝕜 E μ f i) :=
  (piLpEquiv p 𝕜 E μ).injective <| by simpa only [map_sum, piLpEquiv_piLpSingleLI] using
    (PiLp.univ_sum_single (piLpEquiv p 𝕜 E μ f)).symm

/-- Coordinate evaluation via `piLpEquiv` commutes with `L∞` scalar multiplication. -/
theorem piLpEquiv_lpSMul (a : Lp 𝕜 ∞ μ) (f : Lp (PiLp p E) p μ) (i : ι) :
    piLpEquiv p 𝕜 E μ (a • f : Lp (PiLp p E) p μ) i =
      (a • piLpEquiv p 𝕜 E μ f i : Lp (E i) p μ) := Lp.ext <| by
  filter_upwards [coeFn_piLpEquiv_apply (𝕜 := 𝕜) (a • f : Lp (PiLp p E) p μ) i,
    Lp.coeFn_lpSMul (r := p) a f, Lp.coeFn_lpSMul (r := p) a (piLpEquiv p 𝕜 E μ f i),
    coeFn_piLpEquiv_apply (𝕜 := 𝕜) f i] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, Pi.smul_apply', Pi.smul_apply', PiLp.smul_apply, h₄]

end NormedRing

section NontriviallyNormedField

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {μ : Measure α}

/-- Over a nontrivially normed field, coordinate evaluation is `(PiLp.proj p E i).compLpL p μ`. -/
theorem piLpEquiv_apply_eq_compLpL (f : Lp (PiLp p E) p μ) (i : ι) :
    piLpEquiv p 𝕜 E μ f i = (PiLp.proj (𝕜 := 𝕜) p E i).compLpL p μ f := Lp.ext <| by
  filter_upwards [coeFn_piLpEquiv_apply (𝕜 := 𝕜) f i, (PiLp.proj (𝕜 := 𝕜) p E i).coeFn_compLpL f]
    with x h₁ h₂; rw [h₁, h₂, PiLp.proj_apply]

/-- Over a nontrivially normed field, `piLpSingleLI` is
`(PiLp.singleLI p E i).toContinuousLinearMap.compLpL p μ`. -/
theorem piLpSingleLI_apply_eq_compLpL [DecidableEq ι] (i : ι) (h : Lp (E i) p μ) :
    piLpSingleLI p 𝕜 E μ i h =
      (PiLp.singleLI (𝕜 := 𝕜) p E i).toContinuousLinearMap.compLpL p μ h := Lp.ext <| by
  filter_upwards [coeFn_piLpSingleLI (𝕜 := 𝕜) i h,
    (PiLp.singleLI (𝕜 := 𝕜) p E i).toContinuousLinearMap.coeFn_compLpL h] with x h₁ h₂
  rw [h₁, h₂, LinearIsometry.coe_toContinuousLinearMap, PiLp.singleLI_apply]

end NontriviallyNormedField

/-- An `L∞` class of `PiLp 2`-valued functions whose coordinates are almost everywhere bounded
by `M ≥ 0` has norm at most `√(card ι) * M`. -/
theorem norm_le_sqrt_card_mul_of_ae_norm_apply_le {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {μ : Measure α} {f : Lp (PiLp 2 E) ∞ μ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ᵐ x ∂μ, ∀ i, ‖f x i‖ ≤ M) :
    ‖f‖ ≤ √(Fintype.card ι) * M := by
  refine Lp.norm_le_of_ae_bound_top (by positivity) (hf.mono fun x hx ↦ ?_)
  have h := PiLp.dist_le_sqrt_card_mul_dist_ofLp (f x) 0
  rw [dist_zero_right, WithLp.ofLp_zero, dist_zero_right] at h
  exact h.trans (by gcongr; exact (pi_norm_le_iff_of_nonneg hM).2 hx)

end MeasureTheory.Lp

namespace MeasureTheory

/-- The `ℓᵖ` norm of the coordinate `Lᵖ` seminorms of a function into a finite `ℓᵖ` sum
is its `Lᵖ` seminorm. This includes infinite seminorms and `p = ∞`. -/
theorem eLpNorm_count_eLpNorm_eval_piLp {α ι : Type*} {E : ι → Type*} [MeasurableSpace α]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [∀ i, NormedAddCommGroup (E i)]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : α → PiLp p E) :
    eLpNorm (fun i ↦ eLpNorm (fun x ↦ f x i) p μ) p Measure.count = eLpNorm f p μ := by
  by_cases hf : MemLp f p μ
  · let : ∀ i, IsBoundedSMul ℤ (E i) := fun _ ↦ .of_norm_smul_le norm_zsmul_le
    let F := Lp.piLpEquiv p ℤ E μ hf.toLp
    let g : lp (fun _ : ι ↦ ℝ) p := Equiv.lpPiLp.symm (WithLp.toLp p (fun i ↦ ‖F i‖))
    have hg (i : ι) : ‖g i‖ₑ = eLpNorm (fun x ↦ f x i) p μ := by
      have hgi : g i = ‖F i‖ :=
        congrFun (coe_equiv_lpPiLp_symm (WithLp.toLp p (fun i ↦ ‖F i‖))) i
      rw [hgi, eNorm_norm, Lp.eNorm_def]
      exact eLpNorm_congr_ae ((Lp.coeFn_piLpEquiv_apply (𝕜 := ℤ) hf.toLp i).trans
        (hf.coeFn_toLp.mono fun x hx ↦ congrFun (congrArg WithLp.ofLp hx) i))
    calc
      eLpNorm (fun i ↦ eLpNorm (fun x ↦ f x i) p μ) p Measure.count =
          eLpNorm (fun i ↦ ‖g i‖ₑ) p Measure.count := by simp only [hg]
      _ = eLpNorm (⇑g) p Measure.count := eLpNorm_eNorm _ .of_discrete
      _ = ‖g‖ₑ := lp.eLpNorm_count g
      _ = ‖hf.toLp f‖ₑ := by
        rw [← ofReal_norm, ← equiv_lpPiLp_norm g]
        simp only [g, Equiv.apply_symm_apply, PiLp.norm_norm, F,
          LinearIsometryEquiv.norm_map, ofReal_norm]
      _ = eLpNorm f p μ := Lp.eNorm_toLp hf
  · have hright : eLpNorm f p μ = ⊤ := not_lt_top_iff.mp (by
      rwa [memLp_iff, inhmgELpNorm_eq_eLpNorm Fact.out] at hf)
    have hleft : eLpNorm (fun i ↦ eLpNorm (fun x ↦ f x i) p μ) p Measure.count = ⊤ := by
      apply not_lt_top_iff.mp
      intro h
      have hcoord := (eLpNorm_count_lt_top (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').mp h
      apply hf
      exact memLp_piLp_iff.mpr fun i ↦ memLp_iff.mpr (by
        simpa only [eNorm_eq_self, inhmgELpNorm_eq_eLpNorm Fact.out] using hcoord i)
    rw [hleft, hright]

/-- Scalar weights on the coordinate norms commute with the finite-sum `Lᵖ` identity.
The weight may have either sign, and the seminorms may be infinite. -/
theorem eLpNorm_count_eLpNorm_mul_norm_eval_piLp {α ι : Type*} {E : ι → Type*} [MeasurableSpace α]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [∀ i, NormedAddCommGroup (E i)]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : α → PiLp p E}
    {a : α → ℝ} (hf : AEStronglyMeasurable f μ) (ha : AEStronglyMeasurable a μ) :
    eLpNorm (fun i ↦ eLpNorm (fun x ↦ a x * ‖f x i‖) p μ) p Measure.count =
      eLpNorm (fun x ↦ a x * ‖f x‖) p μ := by
  let w := fun x ↦ a x • WithLp.toLp p (fun i : ι ↦ ‖f x i‖)
  have hw : AEStronglyMeasurable w μ := ha.smul
    (((PiLp.continuous_toLp p _).comp
      (continuous_pi fun i ↦ (PiLp.continuous_apply p _ i).norm)).comp_aestronglyMeasurable hf)
  have heq : eLpNorm w p μ = eLpNorm (fun x ↦ a x * ‖f x‖) p μ := by
    apply eLpNorm_congr_norm_ae hw (ha.mul hf.norm)
    exact .of_forall fun x ↦ by simp [w, norm_smul, norm_mul, PiLp.norm_norm]
  have hwi (i : ι) : eLpNorm (fun x ↦ w x i) p μ =
      eLpNorm (fun x ↦ a x * ‖f x i‖) p μ := by
    apply eLpNorm_congr_norm_ae (hw.eval_piLp i) (ha.mul (hf.eval_piLp i).norm)
    exact .of_forall fun x ↦ by simp only [w, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
  simpa only [hwi, heq] using eLpNorm_count_eLpNorm_eval_piLp w (μ := μ) (ι := ι)

/-- A `PiLp`-valued function on a finite index type whose coordinates are essentially bounded is
in `L∞`. -/
theorem memLp_top_of_exists_ae_norm_apply_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {μ : Measure α}
    {f : α → PiLp p E} (hf : AEStronglyMeasurable f μ)
    (hbound : ∀ i, ∃ C, ∀ᵐ x ∂μ, ‖f x i‖ ≤ C) : MemLp f ∞ μ :=
  memLp_piLp_iff.2 fun i ↦ (hbound i).elim fun C hC ↦
    memLp_top_of_bound ((PiLp.continuous_apply p E i).comp_aestronglyMeasurable hf) C hC

end MeasureTheory

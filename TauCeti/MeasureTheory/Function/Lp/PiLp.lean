/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Measure.Prod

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

The scalar synthesis transfer
`MeasureTheory.eLpNorm_sum_smul_piLp_one_le_of_scalar_bound` extends a scalar `Lᵖ`
estimate to finite scalar `ℓ¹`, with a dimension-dependent factor.

Coordinatewise a.e. strong measurability suffices for a finite `PiLp`-valued function
(`MeasureTheory.AEStronglyMeasurable.of_eval_piLp`), without second countability.

At the level of extended seminorms, `MeasureTheory.eLpNorm_count_eLpNorm_eval_piLp` interchanges
the finite `ℓᵖ` sum and the `Lᵖ` seminorm, including infinite values. Its weighted version
`MeasureTheory.eLpNorm_count_eLpNorm_mul_norm_eval_piLp` applies a scalar weight to the coordinate
norms before taking the seminorms.
The counting-measure seminorm of a finite family is its `PiLp` norm
(`MeasureTheory.eLpNorm_count_eq_enorm_toLp`). For a finite measure `μ`, it is the `PiLp` norm
of the family rescaled by coefficients of norm `μ {i} ^ (1 / p)`, vanishing on null atoms
(`MeasureTheory.eLpNorm_eq_enorm_toLp_smul`); for a sigma-indexed family, the `ℓᵖ` norm of
its row norms is its `ℓᵖ` norm over all entries
(`MeasureTheory.eLpNorm_count_enorm_toLp_sigma`). The counting-measure seminorm does not
increase as the exponent increases, including `∞`
(`MeasureTheory.eLpNorm_count_le_of_exponent_le`). The canonical linear isometry
`PiLp.toLpCount` realizes a finite `PiLp` as counting-measure `Lp`, without completeness.
Weighting a finite family by independent identically distributed scalar coefficients multiplies
the `Lᵖ` seminorm of its `ℓᵖ` norm by the scalar `p`-th moment
(`MeasureTheory.eLpNorm_toLp_smul_pi`). For `q ≤ s`, the `Lᵠ` seminorm of the weighted maximum
`maxᵢ ‖zᵢ wᵢ‖` of such coefficients is at most the scalar `s`-th moment times the `ℓˢ` norm of the
weights (`MeasureTheory.eLpNorm_toLp_top_mul_pi_le`).

For a countable type `ι` with counting measure, every slice `x ↦ f (x, i)` of a function in
`Lᵖ(μ ⊗ count)` is in `Lᵖ(μ)` (`MeasureTheory.MemLp.comp_prodMk_right_count`); for finite `ι`
with measurable singletons and s-finite `μ`, a family `(gᵢ)` in `Lᵖ(μ)` assembles into
`(x, i) ↦ gᵢ x` in `Lᵖ(μ ⊗ count)` (`MeasureTheory.Lp.memLp_prod_count_uncurry`). Under the
same hypotheses the slices identify `Lᵖ(μ ⊗ count)` linear-isometrically with
`PiLp p (fun _ : ι ↦ Lᵖ(μ))` (`MeasureTheory.Lp.prodCountEquiv`); for `p = 2` this is the
unitary `L²(Ω × ι) ≅ L²(Ω)^ι`.

In the other direction, `TauCeti.norm_toLp_smul_setIntegral_le` bounds the `ℓᵖ` norm of the
rescaled set integrals `(c i ∫_{A i} f)ᵢ` over almost everywhere disjoint cells `A i` by `‖f‖_p`,
when `μ(A i) ^ (1 - 1 / p) ‖c i‖ ≤ 1`.
-/

public noncomputable section

open ENNReal
open scoped ENNReal

/-- A function into a finite `PiLp` is a.e. strongly measurable when each coordinate is.
No second countability of the coordinate spaces is required. -/
theorem MeasureTheory.AEStronglyMeasurable.of_eval_piLp
    {α ι : Type*} [MeasurableSpace α] [Finite ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → PiLp p E} (hf : ∀ i, AEStronglyMeasurable (fun x ↦ f x i) μ) :
    AEStronglyMeasurable f μ :=
  (PiLp.continuous_toLp p E).comp_aestronglyMeasurable (.of_eval hf)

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

/-- The counting-measure seminorm of a finite family is its finite-product norm.
The identity includes the essential-supremum endpoint and empty index types. -/
theorem eLpNorm_count_eq_enorm_toLp {ι E : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [SeminormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ι → E) : eLpNorm f p Measure.count = ‖WithLp.toLp p f‖ₑ := by
  let x := Equiv.lpPiLp.symm (WithLp.toLp p (fun i ↦ ‖f i‖))
  have hx : (x : ι → ℝ) = fun i ↦ ‖f i‖ := coe_equiv_lpPiLp_symm _
  calc
    _ = eLpNorm (⇑x) p Measure.count :=
      eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (.of_forall fun i ↦ by simp [hx])
    _ = ‖x‖ₑ := lp.eLpNorm_count x
    _ = _ := by
      rw [← ofReal_norm, ← equiv_lpPiLp_norm x]
      simp only [x, Equiv.apply_symm_apply, PiLp.norm_norm, ofReal_norm]

/-- The `ℓᵖ` norm of the row norms of a finite sigma-indexed family is its `ℓᵖ` norm over all
entries. The identity includes the essential-supremum endpoint and empty rows. -/
theorem eLpNorm_count_enorm_toLp_sigma {ι E : Type*} {κ : ι → Type*} [Fintype ι]
    [∀ i, Fintype (κ i)] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [SeminormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : Sigma κ → E) :
    eLpNorm (fun i ↦ ‖WithLp.toLp p (fun j ↦ x ⟨i, j⟩)‖ₑ) p Measure.count =
      ‖WithLp.toLp p x‖ₑ := by
  calc
    _ = ‖WithLp.toLp p (fun i ↦ ‖WithLp.toLp p (fun j ↦ x ⟨i, j⟩)‖)‖ₑ := by
      rw [← eLpNorm_count_eq_enorm_toLp]
      simpa only [eNorm_norm] using
        eLpNorm_eNorm (fun i ↦ ‖WithLp.toLp p (fun j ↦ x ⟨i, j⟩)‖) .of_discrete
    _ = ‖WithLp.toLp p (fun i ↦ WithLp.toLp p (fun j ↦ x ⟨i, j⟩))‖ₑ := by
      simpa only [← ofReal_norm, WithLp.ofLp_toLp] using congrArg ENNReal.ofReal
        (PiLp.norm_norm (WithLp.toLp p (fun i ↦ WithLp.toLp p (fun j ↦ x ⟨i, j⟩))))
    _ = _ := by
      simpa only [LinearIsometryEquiv.piLpCurry_apply, WithLp.ofLp_toLp, Sigma.curry.eq_unfold]
        using (LinearIsometryEquiv.piLpCurry ℤ p (fun _ _ ↦ E)).eNorm_map (WithLp.toLp p x)

/-- For a finite measure with measurable singletons on a finite type, the seminorm of a finite
family is the finite-product norm of the family rescaled by coefficients `c i` of norm
`μ {i} ^ (1 / p)`, and zero on null atoms. -/
theorem eLpNorm_eq_enorm_toLp_smul {ι 𝕜 E : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure ι} [IsFiniteMeasure μ] {c : ι → 𝕜}
    (hc : ∀ i, ‖c i‖ = if μ {i} = 0 then 0 else μ.real {i} ^ p.toReal⁻¹) (f : ι → E) :
    eLpNorm f p μ = ‖WithLp.toLp p fun i ↦ c i • f i‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hc' (i : ι) : ‖c i‖ₑ = if μ {i} = 0 then 0 else μ {i} ^ p.toReal⁻¹ := by
    rw [← ofReal_norm, hc i]
    split_ifs
    · simp
    · rw [← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg),
        ofReal_measureReal]
  rw [← eLpNorm_count_eq_enorm_toLp]
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [ENNReal.toReal_top, _root_.inv_zero, ENNReal.rpow_zero] at hc'
    rw [eLpNorm_exponent_top .of_discrete, eLpNorm_exponent_top .of_discrete,
      eLpNormEssSup_eq_iSup (fun i ↦ by simp) (fun i ↦ c i • f i)]
    refine le_antisymm (eLpNormEssSup_le_of_ae_eNorm_bound (ae_iff_of_countable.2 fun i hi ↦ ?_))
      (iSup_le fun i ↦ ?_)
    · refine le_iSup_of_le i ?_
      simp [eNorm_smul, hc', hi]
    · rw [eNorm_smul, hc']
      split_ifs with hi
      · simp
      · rw [one_mul]
        exact ae_iff_of_countable.1 (eNorm_ae_le_eLpNormEssSup f μ) i hi
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp .of_discrete,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp .of_discrete, lintegral_fintype,
      lintegral_fintype]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hr.le, hc', Measure.count_singleton, mul_one]
    split_ifs with hi
    · rw [hi, mul_zero, ENNReal.zero_rpow_of_pos hr, zero_mul]
    · rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one, mul_comm]

/-- On a finite index type, the counting-measure seminorm does not increase when the
exponent increases. The comparison includes the essential-supremum endpoint. -/
theorem eLpNorm_count_le_of_exponent_le {ι E : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [NormedAddCommGroup E] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p ≤ q) (f : ι → E) : eLpNorm f q Measure.count ≤ eLpNorm f p Measure.count := by
  have := Fintype.ofFinite ι
  have : Fact (1 ≤ q) := ⟨(Fact.out : 1 ≤ p).trans hpq⟩
  rw [eLpNorm_count_eq_enorm_toLp, eLpNorm_count_eq_enorm_toLp, ← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [WithLp.ofLp_toLp] using PiLp.norm_toLp_ofLp_le_of_le
    (WithLp.toLp p f) (zero_lt_one.trans_le Fact.out).ne' hpq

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

/-- Weighting a fixed finite family by independent identically distributed scalar coefficients
multiplies the `Lᵖ` seminorm of its `ℓᵖ` norm by the scalar `p`-th moment. This includes infinite
moments and `p = ∞`. The coordinates may lie in different spaces, and the only measurability
assumption on the scalar law is that the identity is almost everywhere strongly measurable. -/
theorem eLpNorm_toLp_smul_pi {𝕜 ι : Type*} {E : ι → Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
    [Fintype ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {ν : Measure 𝕜}
    [IsProbabilityMeasure ν] (hν : AEStronglyMeasurable id ν) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : ∀ i, E i) :
    eLpNorm (fun z : ι → 𝕜 ↦ WithLp.toLp p fun i ↦ z i • x i) p (Measure.pi fun _ ↦ ν) =
      eLpNorm id p ν * ‖WithLp.toLp p x‖ₑ := by
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hcoord (i : ι) : eLpNorm (fun z : ι → 𝕜 ↦ z i • x i) p (Measure.pi fun _ ↦ ν) =
      eLpNorm id p ν * ‖x i‖ₑ := by
    have he := measurePreserving_eval (fun _ : ι ↦ ν) i
    have hi : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ z i) (Measure.pi fun _ ↦ ν) :=
      hν.comp_measurePreserving he
    rw [hi.eLpNorm_smul_const, ← eLpNorm_comp_measurePreserving hν he]
    rfl
  have hx : eLpNorm (fun i ↦ ‖x i‖ₑ) p Measure.count = ‖WithLp.toLp p x‖ₑ := by
    rw [← ofReal_norm, ← PiLp.norm_norm, ofReal_norm, ← eLpNorm_count_eq_enorm_toLp]
    simpa only [eNorm_norm] using eLpNorm_eNorm (fun i ↦ ‖x i‖) .of_discrete
  rw [← eLpNorm_count_eLpNorm_eval_piLp, ← hx]
  simp only [hcoord]
  exact eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)

/-- For independent identically distributed scalar coefficients `zᵢ`, fixed weights `wᵢ` and
`q ≤ s` with `1 ≤ s`, the weighted maximum `maxᵢ ‖zᵢ wᵢ‖` has `Lᵠ` seminorm at most the scalar
`s`-th moment times the `ℓˢ` norm of the weights. The maximum is bounded by the `ℓˢ` norm, whose
`Lˢ` seminorm is computed by `MeasureTheory.eLpNorm_toLp_smul_pi`. -/
theorem eLpNorm_toLp_top_mul_pi_le {𝕜 ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [Fintype ι]
    {ν : Measure 𝕜} [IsProbabilityMeasure ν] (hν : AEStronglyMeasurable id ν) {q s : ℝ≥0∞}
    [Fact (1 ≤ s)] (hqs : q ≤ s) (w : ι → 𝕜) :
    eLpNorm (fun z : ι → 𝕜 ↦ WithLp.toLp ∞ (z * w)) q (Measure.pi fun _ ↦ ν) ≤
      eLpNorm id s ν * ‖WithLp.toLp s w‖ₑ := by
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hmeas : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ WithLp.toLp ∞ (z * w))
      (Measure.pi fun _ ↦ ν) := .of_eval_piLp fun i ↦
    (hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i)).mul_const (w i)
  have hpt (z : ι → 𝕜) : ‖WithLp.toLp ∞ (z * w)‖ ≤ ‖WithLp.toLp s fun i ↦ z i • w i‖ := by
    simpa only [WithLp.ofLp_toLp, smul_eq_mul, ← Pi.mul_def] using
      PiLp.norm_toLp_ofLp_le_of_le (WithLp.toLp s fun i ↦ z i • w i)
        (zero_lt_one.trans_le Fact.out).ne' le_top
  calc
    _ ≤ eLpNorm (fun z : ι → 𝕜 ↦ WithLp.toLp s fun i ↦ z i • w i) s (Measure.pi fun _ ↦ ν) :=
      (eLpNorm_mono hmeas hpt).trans (eLpNorm_le_eLpNorm_of_exponent_le hqs)
    _ = eLpNorm id s ν * ‖WithLp.toLp s w‖ₑ := eLpNorm_toLp_smul_pi hν w

end MeasureTheory

namespace TauCeti

open _root_.MeasureTheory

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α} {p : ℝ≥0∞}

/-- On null-measurable sets `A i` of finite measure that are pairwise disjoint up to null sets, the
set integrals `∫_{A i} f`, rescaled by scalars with `μ(A i) ^ (1 - 1 / p) ‖c i‖ ≤ 1`, form a family
whose `ℓᵖ` norm is at most `‖f‖_p`, for `1 ≤ p ≤ ∞`. For `c i = μ(A i) ^ (1 / p - 1)` the
coordinate on a cell of positive measure is the weighted average `μ(A i) ^ (1 / p) ⨍_{A i} f`; on a
null cell the set integral, and hence the coordinate, is zero. -/
theorem norm_toLp_smul_setIntegral_le [NormedSpace ℝ F] {𝕜 : Type*} [SeminormedRing 𝕜]
    [Module 𝕜 F] [IsBoundedSMul 𝕜 F] [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ i, NullMeasurableSet (A i) μ) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun (AEDisjoint μ) A)) {c : ι → 𝕜}
    (hc : ∀ i, μ.real (A i) ^ (1 - p.toReal⁻¹) * ‖c i‖ ≤ 1) (f : Lp F p μ) :
    ‖WithLp.toLp p fun i => c i • ∫ a in A i, f a ∂μ‖ ≤ ‖f‖ := by
  have hf := Lp.aestronglyMeasurable f
  have hle (i : ι) : ‖c i • ∫ a in A i, f a ∂μ‖ₑ ≤ eLpNorm f p (μ.restrict (A i)) :=
    eNorm_smul_setIntegral_le Fact.out (hμA i) (hc i) f
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun i => ?_) (norm_nonneg f)
    rw [← eNorm_le_iff_norm_le, Lp.eNorm_def]
    exact (hle i).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  -- the `p`-th powers of the cell bounds add up to at most `‖f‖_p ^ p`
  have hsum : ∑ i, ‖c i • ∫ a in A i, f a ∂μ‖ₑ ^ p.toReal ≤ eLpNorm f p μ ^ p.toReal :=
    calc ∑ i, ‖c i • ∫ a in A i, f a ∂μ‖ₑ ^ p.toReal
        ≤ ∑ i, eLpNorm f p (μ.restrict (A i)) ^ p.toReal :=
          Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hle i) hp'.le
      _ = ∫⁻ a in ⋃ i, A i, ‖f a‖ₑ ^ p.toReal ∂μ := by
          rw [lintegral_iUnion₀ hA hd, tsum_fintype]
          exact Finset.sum_congr rfl fun i _ =>
            (lintegral_rpow_enorm_eq_eLpNorm_rpow hp₀ hp hf.restrict).symm
      _ ≤ ∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂μ := setLIntegral_le_lintegral _ _
      _ = eLpNorm f p μ ^ p.toReal := lintegral_rpow_enorm_eq_eLpNorm_rpow hp₀ hp hf
  have hreal := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp'.le (Lp.eLpNorm_ne_top f))
    hsum
  rw [ENNReal.toReal_sum fun i _ => ENNReal.rpow_ne_top_of_nonneg hp'.le eNorm_ne_top] at hreal
  simp only [← ENNReal.toReal_rpow, toReal_eNorm, ← Lp.norm_def] at hreal
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp', PiLp.norm_rpow_eq_sum hp']
  simpa using hreal

end TauCeti

namespace MeasureTheory

/-- A scalar synthesis bound into `Lᵖ` extends to finite scalar `ℓ¹` with a factor
`(card κ) ^ (1 - 1 / p)`. The measure and coefficient functions are arbitrary. -/
theorem eLpNorm_sum_smul_piLp_one_le_of_scalar_bound
    {Ω ι κ 𝕜 : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [NormedField 𝕜] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (r : ι → Ω → 𝕜) (hr : ∀ i, AEStronglyMeasurable (r i) μ)
    (h : ∀ a : ι → 𝕜, eLpNorm (fun ω ↦ ∑ i, r i ω * a i) p μ ≤
      ‖WithLp.toLp p a‖ₑ) (x : ι → PiLp 1 (fun _ : κ ↦ 𝕜)) :
    eLpNorm (fun ω ↦ ∑ i, r i ω • x i) p μ ≤
      ENNReal.ofReal ((Fintype.card κ : ℝ) ^ (1 - 1 / p.toReal)) *
        ‖WithLp.toLp p x‖ₑ := by
  classical
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let : MeasurableSpace κ := ⊤
  let : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  let y (ω : Ω) : PiLp p (fun _ : κ ↦ 𝕜) :=
    WithLp.toLp p (fun j ↦ ∑ i, r i ω * x i j)
  have hnorm (ω : Ω) : ‖∑ i, r i ω • x i‖ ≤
      (Fintype.card κ : ℝ) ^ (1 - 1 / p.toReal) * ‖y ω‖ := by
    simpa [y, PiLp.norm_eq_of_L1, PiLp.smul_apply, smul_eq_mul] using
      (y ω).norm_toLp_ofLp_le_card_rpow_mul_norm one_ne_zero (Fact.out : 1 ≤ p)
        (fun j ↦ norm_nonneg _)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (Finset.aestronglyMeasurable_fun_sum _ (fun i _ ↦ (hr i).smul_const _))
    (.of_forall hnorm) _).trans ?_
  gcongr
  rw [← eLpNorm_count_eLpNorm_eval_piLp y]
  let z (j : κ) := Equiv.lpPiLp.symm (WithLp.toLp p (fun i ↦ x i j))
  calc
    _ ≤ eLpNorm (fun j ↦ eLpNorm (z j) p Measure.count) p Measure.count := by
      refine eLpNorm_mono_eNorm .of_discrete fun j ↦ ?_
      simp only [eNorm_eq_self, lp.eLpNorm_count, ← ofReal_norm, ← equiv_lpPiLp_norm]
      simpa only [z, Equiv.apply_symm_apply, y, ofReal_norm] using h (fun i ↦ x i j)
    _ = eLpNorm (fun i ↦ WithLp.toLp p (fun j ↦ x i j)) p Measure.count := by
      simp only [z, coe_equiv_lpPiLp_symm]
      exact eLpNorm_count_eLpNorm_eval_piLp
        (fun i ↦ WithLp.toLp p (fun j ↦ x i j))
    _ ≤ eLpNorm x p Measure.count := eLpNorm_mono_ae .of_discrete (.of_forall fun i ↦
      (PiLp.norm_toLp_ofLp_le_of_le (x i) one_ne_zero (Fact.out : 1 ≤ p)))
    _ = _ := by
      let a := Equiv.lpPiLp.symm (WithLp.toLp p x)
      have ha := lp.eLpNorm_count a
      rw [← ofReal_norm, ← equiv_lpPiLp_norm a, Equiv.apply_symm_apply, ofReal_norm] at ha
      simpa only [a, coe_equiv_lpPiLp_symm] using ha

end MeasureTheory

/-! ### Products with a countable counting measure -/

namespace MeasureTheory

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] {μ : Measure α}

/-- Every slice `x ↦ f (x, i)` of a function that is almost everywhere strongly measurable for
`μ ⊗ count` is almost everywhere strongly measurable for `μ`. -/
theorem AEStronglyMeasurable.comp_prodMk_right_count [Countable ι] {β : Type*}
    [TopologicalSpace β] {f : α × ι → β}
    (hf : AEStronglyMeasurable f (μ.prod (Measure.count : Measure ι))) (i : ι) :
    AEStronglyMeasurable (fun x ↦ f (x, i)) μ :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_prodMk_right_count μ i)

/-- Every slice `x ↦ f (x, i)` of a function in `Lᵖ(μ ⊗ count)` is in `Lᵖ(μ)`. -/
theorem MemLp.comp_prodMk_right_count [Countable ι] {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {f : α × ι → E} (hf : MemLp f p (μ.prod (Measure.count : Measure ι))) (i : ι) :
    MemLp (fun x ↦ f (x, i)) p μ :=
  (hf.mono_measure (Measure.map_prodMk_right_le_prod_count μ i)).comp_of_map
    measurable_prodMk_right.aemeasurable

end MeasureTheory

/-! ### `Lᵖ` of a product with a finite counting measure -/

namespace MeasureTheory.Lp

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {ι : Type*} [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fintype ι] [Fact (1 ≤ p)] in
/-- A finite family `(gᵢ)` in `Lᵖ(μ)` assembles into the function `(x, i) ↦ gᵢ x` in
`Lᵖ(μ ⊗ count)`; conversely, the slices of a function in `Lᵖ(μ ⊗ count)` are in `Lᵖ(μ)`
(`MeasureTheory.MemLp.comp_prodMk_right_count`). -/
theorem memLp_prod_count_uncurry [Finite ι] (g : ι → Lp E p μ) :
    MemLp (fun z : α × ι ↦ g z.2 z.1) p (μ.prod (Measure.count : Measure ι)) := by
  have hmeas : AEStronglyMeasurable (fun z : α × ι ↦ g z.2 z.1)
      (μ.prod (Measure.count : Measure ι)) := by
    rw [Measure.prod_count_eq_sum_map, aestronglyMeasurable_sum_measure_iff]
    exact fun i ↦ (measurableEmbedding_prod_mk_right i).aestronglyMeasurable_map_iff.2
      (Lp.aestronglyMeasurable (g i))
  rcases eq_or_ne p 0 with rfl | hp
  · refine memLp_zero_iff.2 ⟨hmeas, ?_⟩
    have := Fintype.ofFinite ι
    rw [Measure.prod_count_eq_sum_map, Measure.sum_apply_of_countable, tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun i _ ↦ ?_
    rw [(measurableEmbedding_prod_mk_right i).map_apply]
    exact (memLp_zero_iff.1 (Lp.memLp (g i))).2
  rw [memLp_iff_eLpNorm_of_ne_zero hp, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hmeas]
  exact (eLpNorm_count_lt_top hp).2 fun i ↦ by simpa using (Lp.memLp (g i)).eLpNorm_lt_top

variable (𝕜 E μ ι) in
/-- **`Lᵖ` of a product with a finite counting measure.** For s-finite `μ`, the slices
`f ↦ (x ↦ f (x, i))ᵢ` identify `Lᵖ(μ ⊗ count)` linear-isometrically with the `ℓᵖ` sum
`PiLp p (fun _ : ι ↦ Lᵖ(μ))` (`MeasureTheory.Lp.coeFn_prodCountEquiv_apply`,
`MeasureTheory.Lp.coeFn_prodCountEquiv_symm`). For `p = 2` it is the unitary
`L²(Ω × ι) ≅ L²(Ω)^ι`. -/
def prodCountEquiv :
    Lp E p (μ.prod (Measure.count : Measure ι)) ≃ₗᵢ[𝕜] PiLp p (fun _ : ι ↦ Lp E p μ) :=
  LinearIsometryEquiv.symm
  { toFun g := (memLp_prod_count_uncurry fun i ↦ g i).toLp _
    invFun f := WithLp.toLp p fun i ↦ ((Lp.memLp f).comp_prodMk_right_count i).toLp
    map_add' g₁ g₂ := by
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ (ae_prod_count_iff.2 fun i ↦ ?_)
      filter_upwards [Lp.coeFn_add (g₁ i) (g₂ i)] with x hx
      simpa using hx
    map_smul' c g := by
      rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
      refine MemLp.toLp_congr _ _ (ae_prod_count_iff.2 fun i ↦ ?_)
      filter_upwards [Lp.coeFn_smul c (g i)] with x hx
      simpa using hx
    left_inv g := by
      ext i : 1
      have hg := memLp_prod_count_uncurry fun i ↦ g i
      refine Lp.ext ?_
      filter_upwards [((Lp.memLp (hg.toLp _)).comp_prodMk_right_count i).coeFn_toLp,
        (quasiMeasurePreserving_prodMk_right_count μ i).ae_eq_comp hg.coeFn_toLp] with x h₁ h₂
      rw [PiLp.toLp_apply, h₁]
      exact h₂
    right_inv f := by
      refine Lp.ext ((memLp_prod_count_uncurry _).coeFn_toLp.trans
        (ae_prod_count_iff.2 fun i ↦ ?_))
      filter_upwards [((Lp.memLp f).comp_prodMk_right_count i).coeFn_toLp] with x hx
      simpa using hx
    norm_map' g := by
      rw [← ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
      refine (Lp.eNorm_toLp (memLp_prod_count_uncurry fun i ↦ g i)).trans ?_
      rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left
        (memLp_prod_count_uncurry fun i ↦ g i).aestronglyMeasurable]
      simp_rw [← Lp.eNorm_def]
      rw [eLpNorm_eNorm _ .of_discrete, eLpNorm_count_eq_enorm_toLp, WithLp.toLp_ofLp] }

/-- The `i`-th coordinate of `prodCountEquiv` is the slice `x ↦ f (x, i)`. -/
theorem coeFn_prodCountEquiv_apply (f : Lp E p (μ.prod (Measure.count : Measure ι)))
    (i : ι) : prodCountEquiv 𝕜 E μ ι f i =ᵐ[μ] fun x ↦ f (x, i) :=
  ((Lp.memLp f).comp_prodMk_right_count i).coeFn_toLp

/-- The inverse of `prodCountEquiv` assembles a family `(gᵢ)` into `(x, i) ↦ gᵢ x`. -/
theorem coeFn_prodCountEquiv_symm (g : PiLp p (fun _ : ι ↦ Lp E p μ)) :
    (prodCountEquiv 𝕜 E μ ι).symm g =ᵐ[μ.prod (Measure.count : Measure ι)]
      fun z ↦ g z.2 z.1 :=
  (memLp_prod_count_uncurry fun i ↦ g i).coeFn_toLp

end MeasureTheory.Lp

namespace PiLp

open MeasureTheory

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 : Type*) [NormedRing 𝕜] (E : Type*)
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- The canonical linear isometry from finite `ℓᵖ` to counting-measure `Lᵖ`, for `1 ≤ p ≤ ∞`.
The fibre need not be complete. -/
def toLpCount : PiLp p (fun _ : ι ↦ E) →ₗᵢ[𝕜] Lp E p (Measure.count : Measure ι) where
  toFun x := MemLp.of_discrete.toLp x.ofLp
  map_add' x y := by
    simpa only [WithLp.ofLp_add] using
      (MemLp.toLp_add (MemLp.of_discrete (f := x.ofLp)) (MemLp.of_discrete (f := y.ofLp)))
  map_smul' c x := by
    simpa only [WithLp.ofLp_smul, RingHom.id_apply] using
      (MemLp.toLp_const_smul c (MemLp.of_discrete (f := x.ofLp)))
  norm_map' x := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, eLpNorm_count_eq_enorm_toLp, WithLp.toLp_ofLp, toReal_eNorm]

/-- The counting-measure realization of a finite `ℓᵖ` tuple evaluates to its coordinates. -/
@[simp]
theorem toLpCount_apply (x : PiLp p (fun _ : ι ↦ E)) (i : ι) :
    toLpCount p 𝕜 E x i = x i := by
  simp only [toLpCount, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    MemLp.toLp_count_apply]

end PiLp

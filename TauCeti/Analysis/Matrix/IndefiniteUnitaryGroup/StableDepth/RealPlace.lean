/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.StableDepth
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The depth of a frame vector at a complex place

In the setting of `TauCeti.stableDepth`, take the Euclidean length `‖g⁻¹ y‖` at `g : GL ι 𝕜` and
the close pairs `(u, v)` with `‖u‖² + ‖v‖² < 1`. Here `Y^(l)` denotes the quotient of `ι → 𝕜` by
the span of `e_b`, `b < l`. Over a normed field with involution, if `e_b` is orthogonal to `e_c`
for all `b ≤ a`, `c < a`, and `e_a` has a dual `ζ` (orthogonal to `e_b`, `b < a`, with
`⟨e_a, ζ⟩ = 1`), then `𝔡_a(x, y)` is the disc `{c | ‖c‖² * realDepth J e a x (x * y) < 1}`
(`TauCeti.stableProducts_euclideanClosePairs`), and over `ℂ` its inverse Lebesgue area is
`realDepth / π` (`TauCeti.stableDepth_euclideanClosePairs`). The set of close pairs is open
(`TauCeti.isOpen_euclideanClosePairs`) and has compact closure
(`TauCeti.isCompact_closure_euclideanClosePairs`); the entries of the vectors of a close pair have
norm at most `1` (`TauCeti.norm_apply_le_one_of_mem_euclideanClosePairs`).

## Provenance

Follows grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/New/Spanning/Frames/RealPlaceGauge.lean` (`New.Floors.lengthAt`, `New.Floors.inducedLength`,
`New.Floors.realDepth`, `New.Floors.inducedLength_sq_lt_iff`, `New.Floors.realDepth_lt_iff`,
`New.Floors.RealPlaceSizes.mem_stableProducts_iff`, `New.Floors.RealPlaceSizes.stableProducts_eq`,
`New.Floors.RealPlaceSizes.depth_eq`). Here `J` and `e` are arbitrary, the metric statements hold
over a seminormed commutative ring or normed field, and existence of a dual is a hypothesis.

The topological properties of the close pairs are adapted from the proofs in
`New.Floors.RealPlaceSizes.complexData` in the same file of leanprover-community/riemann-hypothesis
at commit bc0e48a9c6 (Apache 2.0, descended from grh-lean).
-/

public section

open Matrix MeasureTheory Metric Set WithLp
open scoped ENNReal

namespace TauCeti

/-- The close pairs `(u, v)` with `‖u‖² + ‖v‖² < 1` in the Euclidean norm. -/
def euclideanClosePairs (ι 𝕜 : Type*) [Fintype ι] [SeminormedAddCommGroup 𝕜] :
    Set ((ι → 𝕜) × (ι → 𝕜)) :=
  {p | ‖toLp 2 p.1‖ ^ 2 + ‖toLp 2 p.2‖ ^ 2 < 1}

@[simp] theorem mem_euclideanClosePairs_iff {ι 𝕜 : Type*} [Fintype ι] [SeminormedAddCommGroup 𝕜]
    {p : (ι → 𝕜) × (ι → 𝕜)} :
    p ∈ euclideanClosePairs ι 𝕜 ↔ ‖toLp 2 p.1‖ ^ 2 + ‖toLp 2 p.2‖ ^ 2 < 1 := Iff.rfl

/-- The entries of the vectors of a close pair have norm at most `1`. -/
theorem norm_apply_le_one_of_mem_euclideanClosePairs {ι 𝕜 : Type*} [Fintype ι]
    [SeminormedAddCommGroup 𝕜] {p : (ι → 𝕜) × (ι → 𝕜)} (hp : p ∈ euclideanClosePairs ι 𝕜)
    (i : ι) : ‖p.1 i‖ ≤ 1 ∧ ‖p.2 i‖ ≤ 1 := by
  rw [mem_euclideanClosePairs_iff] at hp
  have h₁ : ‖toLp 2 p.1‖ ≤ 1 := by nlinarith [sq_nonneg ‖toLp 2 p.2‖]
  have h₂ : ‖toLp 2 p.2‖ ≤ 1 := by nlinarith [sq_nonneg ‖toLp 2 p.1‖]
  exact ⟨(PiLp.norm_apply_le (toLp 2 p.1) i).trans h₁, (PiLp.norm_apply_le (toLp 2 p.2) i).trans h₂⟩

/-- The set of close pairs is open. -/
theorem isOpen_euclideanClosePairs (ι 𝕜 : Type*) [Fintype ι] [SeminormedAddCommGroup 𝕜] :
    IsOpen (euclideanClosePairs ι 𝕜) :=
  isOpen_lt (by fun_prop) continuous_const

/-- The set of close pairs has compact closure, since both vectors have entries of norm at most
`1`. -/
theorem isCompact_closure_euclideanClosePairs (ι 𝕜 : Type*) [Fintype ι] [SeminormedAddCommGroup 𝕜]
    [ProperSpace 𝕜] : IsCompact (closure (euclideanClosePairs ι 𝕜)) := by
  refine ((isBounded_closedBall (x := 0) (r := 1)).subset fun p hp ↦ ?_).isCompact_closure
  simp only [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff,
    pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨fun i ↦ (norm_apply_le_one_of_mem_euclideanClosePairs hp i).1,
    fun i ↦ (norm_apply_le_one_of_mem_euclideanClosePairs hp i).2⟩

section

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [SeminormedCommRing 𝕜]

/-- The Euclidean length `‖g⁻¹ y‖` of the vector `y` at the point `g`. -/
noncomputable def lengthAt (g : GL ι 𝕜) (y : ι → 𝕜) : ℝ :=
  ‖toLp 2 (((g⁻¹ : GL ι 𝕜) : Matrix ι ι 𝕜) *ᵥ y)‖

/-- The induced length at `g` of the class of `y` in `Y^(l)`: the infimum of the lengths at `g` of
its lifts, the vectors congruent to `y` modulo the span of the `e_b`, `b < l`. -/
noncomputable def inducedLength (e : ℕ → ι → 𝕜) (l : ℕ) (g : GL ι 𝕜) (y : ι → 𝕜) : ℝ :=
  ⨅ y' : {y' : ι → 𝕜 // y - y' ∈ Submodule.span 𝕜 (e '' Iio l)}, lengthAt g y'

/-- The **real depth** of `e_a` at `g` and `g'`: the infimum, over the duals `ζ` of `e_a`, of
`|ζ|_g² + |ζ|_{g'}²` for the induced lengths on `Y^(a)`. If `e_a` has no dual, the infimum is over
an empty type and `realDepth` is `0` by convention. -/
noncomputable def realDepth [Star 𝕜] (J : Matrix ι ι 𝕜) (e : ℕ → ι → 𝕜) (a : ℕ)
    (g g' : GL ι 𝕜) : ℝ :=
  ⨅ ζ : {ζ : ι → 𝕜 // (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1},
    inducedLength e a g ζ ^ 2 + inducedLength e a g' ζ ^ 2

variable {J : Matrix ι ι 𝕜} {e : ℕ → ι → 𝕜} {a l : ℕ} {g g' : GL ι 𝕜} {y : ι → 𝕜} {t : ℝ}

theorem lengthAt_def : lengthAt g y = ‖toLp 2 (((g⁻¹ : GL ι 𝕜) : Matrix ι ι 𝕜) *ᵥ y)‖ := (rfl)

theorem inducedLength_def :
    inducedLength e l g y =
      ⨅ y' : {y' : ι → 𝕜 // y - y' ∈ Submodule.span 𝕜 (e '' Iio l)}, lengthAt g y' := (rfl)

theorem realDepth_def [Star 𝕜] :
    realDepth J e a g g' =
      ⨅ ζ : {ζ : ι → 𝕜 // (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1},
        inducedLength e a g ζ ^ 2 + inducedLength e a g' ζ ^ 2 := (rfl)

theorem lengthAt_nonneg : 0 ≤ lengthAt g y := norm_nonneg _

@[simp] theorem lengthAt_zero : lengthAt g (0 : ι → 𝕜) = 0 := by simp [lengthAt]

@[simp] theorem lengthAt_smul [NormMulClass 𝕜] (c : 𝕜) :
    lengthAt g (c • y) = ‖c‖ * lengthAt g y := by
  simp [lengthAt, mulVec_smul, norm_smul]

theorem inducedLength_nonneg : 0 ≤ inducedLength e l g y :=
  Real.iInf_nonneg fun _ ↦ lengthAt_nonneg

theorem inducedLength_le {y' : ι → 𝕜} (hy' : y - y' ∈ Submodule.span 𝕜 (e '' Iio l)) :
    inducedLength e l g y ≤ lengthAt g y' :=
  ciInf_le (f := fun y' : {y' : ι → 𝕜 // y - y' ∈ Submodule.span 𝕜 (e '' Iio l)} ↦ lengthAt g y')
    ⟨0, forall_mem_range.2 fun _ ↦ lengthAt_nonneg⟩ ⟨y', hy'⟩

theorem realDepth_nonneg [Star 𝕜] : 0 ≤ realDepth J e a g g' :=
  Real.iInf_nonneg fun _ ↦ by positivity

theorem realDepth_le [Star 𝕜] {ζ : ι → 𝕜} (h_orth : ∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0)
    (h_one : star (e a) ⬝ᵥ J *ᵥ ζ = 1) :
    realDepth J e a g g' ≤ inducedLength e a g ζ ^ 2 + inducedLength e a g' ζ ^ 2 :=
  ciInf_le (f := fun ζ : {ζ : ι → 𝕜 // (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧
      star (e a) ⬝ᵥ J *ᵥ ζ = 1} ↦ inducedLength e a g ζ ^ 2 + inducedLength e a g' ζ ^ 2)
    ⟨0, forall_mem_range.2 fun _ ↦ by positivity⟩ ⟨ζ, h_orth, h_one⟩

/-- The squared induced length of `y` at `g` is below `t` iff some lift `y'` of its class has
squared length below `t` at `g`. -/
theorem inducedLength_sq_lt_iff :
    inducedLength e l g y ^ 2 < t ↔
      ∃ y', y - y' ∈ Submodule.span 𝕜 (e '' Iio l) ∧ lengthAt g y' ^ 2 < t := by
  have : Nonempty {y' : ι → 𝕜 // y - y' ∈ Submodule.span 𝕜 (e '' Iio l)} := ⟨y, by simp⟩
  rw [← Real.lt_sqrt inducedLength_nonneg, inducedLength,
    ciInf_lt_iff ⟨0, forall_mem_range.2 fun _ ↦ lengthAt_nonneg⟩]
  simp [Real.lt_sqrt lengthAt_nonneg]

/-- If `e_b` is orthogonal to `e_c` for all `b ≤ a`, `c < a`, and `e_a` has a dual, then the real
depth of `e_a` at `g` and `g'` is below `t` iff there are a dual `ζ` of `e_a` and a lift `ζ'` of
its class in `Y^(a)` with `|ζ|_g² + |ζ'|_{g'}² < t`. -/
theorem realDepth_lt_iff [Star 𝕜]
    (hiso : ∀ b ≤ a, ∀ c < a, star (e b) ⬝ᵥ J *ᵥ e c = 0)
    (hdual : ∃ ζ, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1) :
    realDepth J e a g g' < t ↔
      ∃ ζ ζ', (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1 ∧
        ζ - ζ' ∈ Submodule.span 𝕜 (e '' Iio a) ∧ lengthAt g ζ ^ 2 + lengthAt g' ζ' ^ 2 < t := by
  have : Nonempty {ζ : ι → 𝕜 // (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧
      star (e a) ⬝ᵥ J *ᵥ ζ = 1} := hdual.elim fun ζ h ↦ ⟨⟨ζ, h⟩⟩
  rw [realDepth, ciInf_lt_iff ⟨0, forall_mem_range.2 fun _ ↦ by positivity⟩]
  constructor
  · rintro ⟨⟨ζ, h_orth, h_one⟩, h_lt⟩
    obtain ⟨ζ₁, h₁, h_lt₁⟩ := inducedLength_sq_lt_iff.1 (lt_sub_iff_add_lt.2 h_lt)
    obtain ⟨ζ₂, h₂, h_lt₂⟩ := inducedLength_sq_lt_iff.1 (lt_sub_comm.1 h_lt₁)
    have h_eq {b : ℕ} (hb : b ≤ a) : star (e b) ⬝ᵥ J *ᵥ ζ = star (e b) ⬝ᵥ J *ᵥ ζ₁ := by
      have h0 := Matrix.dotProduct_mulVec_eq_zero_of_mem_span (s := e '' Iio a)
        (fun _ ⟨c, hc, hv⟩ ↦ hv ▸ hiso b hb c hc) h₁
      rwa [mulVec_sub, dotProduct_sub, sub_eq_zero] at h0
    refine ⟨ζ₁, ζ₂, fun b hb ↦ ?_, ?_, ?_, lt_sub_iff_add_lt'.1 h_lt₂⟩
    · rw [← h_eq hb.le, h_orth b hb]
    · rw [← h_eq le_rfl, h_one]
    · simpa only [sub_sub_sub_cancel_left] using Submodule.sub_mem _ h₂ h₁
  · rintro ⟨ζ, ζ', h_orth, h_one, h_congr, h_lt⟩
    have h_lt₂ : inducedLength e a g' ζ ^ 2 < t - lengthAt g ζ ^ 2 :=
      inducedLength_sq_lt_iff.2 ⟨ζ', h_congr, lt_sub_iff_add_lt'.2 h_lt⟩
    have h_lt₁ : inducedLength e a g ζ ^ 2 < t - inducedLength e a g' ζ ^ 2 :=
      inducedLength_sq_lt_iff.2 ⟨ζ, by simp, lt_sub_comm.1 h_lt₂⟩
    exact ⟨⟨ζ, h_orth, h_one⟩, lt_sub_iff_add_lt.1 h_lt₁⟩

/-- A number `c` lies in `stableProducts J e (euclideanClosePairs ι 𝕜) a x y` iff `c = ⟨e_a, ω⟩`
for a vector `ω` orthogonal below `a` with a lift `ω'` such that `|ω|_x² + |ω'|_{x y}² < 1`. -/
theorem mem_stableProducts_euclideanClosePairs_iff [StarRing 𝕜] {x y : GL ι 𝕜} {c : 𝕜} :
    c ∈ stableProducts J e (euclideanClosePairs ι 𝕜) a x y ↔
      ∃ ω ω' : ι → 𝕜, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ω = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ω = c ∧
        ω - ω' ∈ Submodule.span 𝕜 (e '' Iio a) ∧
        lengthAt x ω ^ 2 + lengthAt (x * y) ω' ^ 2 < 1 := by
  simp only [mem_stableProducts_iff, isStableBelow_iff, mem_euclideanClosePairs_iff, lengthAt]
  tauto

end

/-- Over a normed field with involution, if `e_b` is orthogonal to `e_c` for all `b ≤ a`, `c < a`,
and `e_a` has a dual, then `𝔡_a(x, y)` is `{c | ‖c‖² * realDepth J e a x (x * y) < 1}`. -/
theorem stableProducts_euclideanClosePairs {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [NormedField 𝕜] [StarRing 𝕜] {J : Matrix ι ι 𝕜} {e : ℕ → ι → 𝕜} {a : ℕ}
    (hiso : ∀ b ≤ a, ∀ c < a, star (e b) ⬝ᵥ J *ᵥ e c = 0)
    (hdual : ∃ ζ, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1)
    (x y : GL ι 𝕜) :
    stableProducts J e (euclideanClosePairs ι 𝕜) a x y =
      {c : 𝕜 | ‖c‖ ^ 2 * realDepth J e a x (x * y) < 1} := by
  ext c
  rw [mem_stableProducts_euclideanClosePairs_iff, mem_ofPred_eq]
  obtain rfl | hc := eq_or_ne c 0
  · exact iff_of_true ⟨0, 0, fun _ _ ↦ by simp, by simp, by simp, by simp⟩ (by simp)
  have hc_pos : 0 < ‖c‖ ^ 2 := by positivity
  rw [← lt_div_iff₀' hc_pos, realDepth_lt_iff hiso hdual]
  constructor
  · rintro ⟨ω, ω', h_orth, h_val, h_congr, h_lt⟩
    refine ⟨c⁻¹ • ω, c⁻¹ • ω', fun b hb ↦ by simp [mulVec_smul, dotProduct_smul, h_orth b hb],
      by simp [mulVec_smul, dotProduct_smul, h_val, hc],
      by simpa only [smul_sub] using Submodule.smul_mem _ c⁻¹ h_congr, ?_⟩
    rw [lengthAt_smul, lengthAt_smul, lt_div_iff₀' hc_pos, norm_inv]
    field_simp
    exact h_lt
  · rintro ⟨ζ, ζ', h_orth, h_val, h_congr, h_lt⟩
    refine ⟨c • ζ, c • ζ', fun b hb ↦ by simp [mulVec_smul, dotProduct_smul, h_orth b hb],
      by simp [mulVec_smul, dotProduct_smul, h_val],
      by simpa only [smul_sub] using Submodule.smul_mem _ c h_congr, ?_⟩
    rwa [lengthAt_smul, lengthAt_smul, mul_pow, mul_pow, ← mul_add, ← lt_div_iff₀' hc_pos]

/-- If `e_b` is orthogonal to `e_c` for all `b ≤ a`, `c < a`, and `e_a` has a dual, then at `ℂ`,
`stableDepth` for the Euclidean close pairs and Lebesgue measure is the real depth of `e_a` at `x`
and `x * y`, divided by `π`. -/
theorem stableDepth_euclideanClosePairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix ι ι ℂ} {e : ℕ → ι → ℂ} {a : ℕ}
    (hiso : ∀ b ≤ a, ∀ c < a, star (e b) ⬝ᵥ J *ᵥ e c = 0)
    (hdual : ∃ ζ, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1)
    (x y : GL ι ℂ) :
    stableDepth J e (euclideanClosePairs ι ℂ) volume a x y =
      ENNReal.ofReal (realDepth J e a x (x * y) / Real.pi) := by
  rw [stableDepth_def, stableProducts_euclideanClosePairs hiso hdual]
  set d : ℝ := realDepth J e a x (x * y)
  obtain h_zero | h_pos : 0 = d ∨ 0 < d := realDepth_nonneg.eq_or_lt
  · simp [← h_zero]
  have h_ball : {c : ℂ | ‖c‖ ^ 2 * d < 1} = ball 0 √(1 / d) := by
    ext c
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg c), lt_div_iff₀ h_pos, mem_ofPred_eq]
  have h_area : volume (ball (0 : ℂ) √(1 / d)) = ENNReal.ofReal (Real.pi / d) := by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    simp [div_eq_inv_mul, mul_comm]
  rw [h_ball, h_area, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]

end TauCeti

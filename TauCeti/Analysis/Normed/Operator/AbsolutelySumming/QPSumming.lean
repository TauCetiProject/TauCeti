/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison
import TauCeti.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `(q, p)`-summing operators

Let `1 ≤ p, q ≤ ∞`. A bounded operator `T : E →L[𝕜] F` is *`(q, p)`-summing* if there is a
constant `C` such that the `L^q` norm of `(T xᵢ)ᵢ` is at most `C * weakLpNorm p x` for every
finite family `x` in `E`. The least such constant is `π_{q,p}(T)`, recorded here as the extended
gauge `ContinuousLinearMap.qpSummingENorm q p T ∈ [0, ∞]`, the supremum over finite families of
the ratio of the two sides. At equal exponents it is the absolutely `p`-summing gauge
`ContinuousLinearMap.summingENorm p`.

The gauge satisfies the two-sided ideal inequality `π_{q,p}(A ∘ T ∘ B) ≤ ‖A‖ π_{q,p}(T) ‖B‖`
and vanishes on operators of zero norm. Over real or complex scalars it dominates the operator
norm. For `p ≤ q` the rank-one operator `x ↦ f x • y` has gauge exactly `‖f‖ ‖y‖`, so a scalar
functional has gauge equal to its norm. For `q < p` every operator of nonzero norm has infinite
gauge, because `n` copies of one vector have weak `Lᵖ` norm `n ^ (1 / p)` times its norm while
their images have `L^q` norm `n ^ (1 / q)` times the norm of the image.

The `(q, 1)`-summing gauges are the input of Pisier's domination theorem on `C(K)`
(`ContinuousLinearMap.exists_isProbabilityMeasure_mixed_bound_of_summing`), and every bounded
operator into a space of finite cotype `q` is `(q, 1)`-summing
(`ContinuousLinearMap.qpSummingENorm_one_le_cot_mul`).

## Main declarations

* `ContinuousLinearMap.qpSummingENorm`: the extended `(q, p)`-summing gauge `π_{q,p}(T)`.
* `ContinuousLinearMap.qpSummingENorm_le_iff`, `ContinuousLinearMap.qpSummingENorm_le_ofReal_iff`:
  the finite-family test for upper bounds.
* `ContinuousLinearMap.qpSummingENorm_self`: the diagonal `π_{p,p}(T) = πₚ(T)`.
* `ContinuousLinearMap.qpSummingENorm_comp_comp_le`: the ideal inequality.
* `ContinuousLinearMap.enorm_le_qpSummingENorm`: `‖T‖ ≤ π_{q,p}(T)`.
* `ContinuousLinearMap.qpSummingENorm_smulRight`: the rank-one value for `p ≤ q`.
* `ContinuousLinearMap.qpSummingENorm_eq_top_of_lt`: infinite gauge for `q < p`.

## References

* J. Diestel, H. Jarchow and A. Tonge, *Absolutely Summing Operators*, Chapter 10.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Definition 7.2.1, p. 74.
-/

public section

noncomputable section

open TauCeti Filter
open scoped ENNReal NNReal Topology

namespace ContinuousLinearMap

section NormedField

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
  (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)]

/-- The extended `(q, p)`-summing gauge `π_{q,p}(T) ∈ [0, ∞]`: the supremum over finite families
`x` of the `L^q` norm of `(T xᵢ)ᵢ` divided by the weak `Lᵖ` norm of `x`. A family of zero weak
norm whose image is not null contributes `∞`. It is the least constant in the defining inequality
of `(q, p)`-summing operators (`qpSummingENorm_le_ofReal_iff`). -/
def qpSummingENorm (T : E →L[𝕜] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → E),
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ / ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x)

/-- The `(q, p)`-summing gauge as a supremum of ratios over families indexed by `Fin n`. -/
theorem qpSummingENorm_def (T : E →L[𝕜] F) :
    T.qpSummingENorm q p = ⨆ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ / ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := (rfl)

/-- At equal exponents the `(p, p)`-summing gauge is the absolutely `p`-summing gauge. -/
@[simp]
theorem qpSummingENorm_self (T : E →L[𝕜] F) : T.qpSummingENorm p p = T.summingENorm p := by
  rw [qpSummingENorm_def, summingENorm_def]

variable {q p}

/-- Each finite family bounds the gauge from below by the ratio of its two norms. -/
theorem enorm_toLp_div_le_qpSummingENorm (T : E →L[𝕜] F) {n : ℕ} (x : Fin n → E) :
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ / ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) ≤
      T.qpSummingENorm q p :=
  le_iSup₂ (f := fun (n : ℕ) (x : Fin n → E) ↦
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ / ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x)) n x

/-- A finite upper bound on the gauge is a bound in the defining inequality, in extended form. -/
theorem qpSummingENorm_le_iff {T : E →L[𝕜] F} {C : ℝ≥0∞} (hC : C ≠ ∞) :
    T.qpSummingENorm q p ≤ C ↔ ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ ≤ C * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by
  simp only [qpSummingENorm_def, iSup_le_iff]
  exact forall₂_congr fun n x ↦
    ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl ENNReal.ofReal_ne_top)

/-- The gauge is at most `C` exactly when the `L^q` norm of `(T xᵢ)ᵢ` is at most
`C * weakLpNorm p x` for every finite family `x`. -/
theorem qpSummingENorm_le_ofReal_iff {T : E →L[𝕜] F} {C : ℝ} (hC : 0 ≤ C) :
    T.qpSummingENorm q p ≤ ENNReal.ofReal C ↔ ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp q (fun i ↦ T (x i))‖ ≤ C * weakLpNorm (𝕜 := 𝕜) p x := by
  rw [qpSummingENorm_le_iff ENNReal.ofReal_ne_top]
  refine forall₂_congr fun n x ↦ ?_
  rw [← ENNReal.ofReal_mul hC, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (apply_nonneg _ _))]

/-- A finite gauge bounds the image of every finite family, whatever its index type. -/
theorem enorm_toLp_le_qpSummingENorm_mul_of_ne_top {T : E →L[𝕜] F}
    (hT : T.qpSummingENorm q p ≠ ∞) {ι : Type*} [Fintype ι] (x : ι → E) :
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ ≤
      T.qpSummingENorm q p * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by
  let e := Fintype.equivFin ι
  have h := (qpSummingENorm_le_iff hT).1 le_rfl _ (x ∘ e.symm)
  have hn : ‖WithLp.toLp q (fun i ↦ T ((x ∘ e.symm) i))‖ₑ =
      ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg _ (PiLp.norm_toLp_comp_equiv e.symm fun i ↦ T (x i))
  rwa [weakLpNorm_comp_equiv, hn] at h

/-- An operator of zero operator norm has zero gauge. -/
theorem qpSummingENorm_eq_zero_of_norm_eq_zero {T : E →L[𝕜] F} (hT : ‖T‖ = 0) :
    T.qpSummingENorm q p = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← ENNReal.ofReal_zero, qpSummingENorm_le_ofReal_iff le_rfl]
  intro n x
  simpa [hT] using PiLp.norm_toLp_comp_le (p := q) T.le_opNorm x

/-- The zero operator has zero gauge. -/
@[simp]
theorem qpSummingENorm_zero : (0 : E →L[𝕜] F).qpSummingENorm q p = 0 :=
  qpSummingENorm_eq_zero_of_norm_eq_zero norm_zero

/-- Composing on the left with a bounded operator multiplies the gauge by at most its norm. -/
theorem qpSummingENorm_comp_left_le (A : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (A ∘L T).qpSummingENorm q p ≤ ‖A‖ₑ * T.qpSummingENorm q p := by
  refine iSup₂_le fun n x ↦ ?_
  have hle : ‖WithLp.toLp q (fun i ↦ (A ∘L T) (x i))‖ₑ ≤
      ‖A‖ₑ * ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (PiLp.norm_toLp_comp_le A.le_opNorm fun i ↦ T (x i))
  calc
    _ ≤ ‖A‖ₑ * ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ /
        ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by gcongr
    _ ≤ ‖A‖ₑ * T.qpSummingENorm q p := by
      rw [mul_div_assoc]
      gcongr
      exact T.enorm_toLp_div_le_qpSummingENorm x

/-- Composing on the right with a bounded operator multiplies the gauge by at most its norm. -/
theorem qpSummingENorm_comp_right_le (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (T ∘L B).qpSummingENorm q p ≤ T.qpSummingENorm q p * ‖B‖ₑ := by
  rcases eq_or_ne (T.qpSummingENorm q p) ∞ with hT | hT
  · rcases eq_or_ne ‖B‖ₑ 0 with hB | hB
    · -- A null right factor makes the composite null, whatever the gauge of `T`.
      have hB' : ‖B‖ = 0 := by simpa using congrArg ENNReal.toReal hB
      have hTB : ‖T ∘L B‖ = 0 :=
        le_antisymm ((opNorm_comp_le T B).trans (by simp [hB'])) (norm_nonneg _)
      simp [qpSummingENorm_eq_zero_of_norm_eq_zero hTB]
    · simp [hT, ENNReal.top_mul hB]
  · rw [qpSummingENorm_le_iff (ENNReal.mul_ne_top hT eNorm_ne_top)]
    intro n x
    calc
      _ ≤ T.qpSummingENorm q p * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p (B ∘ x)) :=
        enorm_toLp_le_qpSummingENorm_mul_of_ne_top hT (B ∘ x)
      _ ≤ T.qpSummingENorm q p * (‖B‖ₑ * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x)) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        gcongr
        exact weakLpNorm_comp_le p B x
      _ = _ := (mul_assoc _ _ _).symm

/-- The two-sided ideal inequality `π_{q,p}(A ∘ T ∘ B) ≤ ‖A‖ π_{q,p}(T) ‖B‖`. -/
theorem qpSummingENorm_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (A ∘L T ∘L B).qpSummingENorm q p ≤ ‖A‖ₑ * T.qpSummingENorm q p * ‖B‖ₑ :=
  calc
    _ ≤ ‖A‖ₑ * (T ∘L B).qpSummingENorm q p := qpSummingENorm_comp_left_le A (T ∘L B)
    _ ≤ ‖A‖ₑ * (T.qpSummingENorm q p * ‖B‖ₑ) := by
      gcongr
      exact qpSummingENorm_comp_right_le T B
    _ = _ := (mul_assoc _ _ _).symm

/-- For `p ≤ q`, the rank-one operator `x ↦ f x • y` has gauge at most `‖f‖ ‖y‖`. -/
theorem qpSummingENorm_smulRight_le (hpq : p ≤ q) (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).qpSummingENorm q p ≤ ‖f‖ₑ * ‖y‖ₑ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    qpSummingENorm_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro n x
  simp only [smulRight_apply]
  rw [PiLp.norm_toLp_smul_const hq₀]
  calc
    _ ≤ ‖WithLp.toLp p (fun i ↦ f (x i))‖ * ‖y‖ := by
      gcongr
      exact PiLp.norm_toLp_ofLp_le_of_le (WithLp.toLp p fun i ↦ f (x i)) hp₀ hpq
    _ ≤ weakLpNorm (𝕜 := 𝕜) p x * ‖f‖ * ‖y‖ := by
      gcongr
      exact norm_eval_le_weakLpNorm p x f
    _ = _ := by ring

end NormedField

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]

/-- The defining inequality with the constant `π_{q,p}(T)`, for families indexed by any finite
type. Over real or complex scalars no finiteness assumption is needed. -/
theorem enorm_toLp_le_qpSummingENorm_mul (T : E →L[𝕜] F) {ι : Type*}
    [Fintype ι] (x : ι → E) :
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ ≤
      T.qpSummingENorm q p * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by
  rcases eq_or_ne (T.qpSummingENorm q p) ∞ with hT | hT
  · rcases eq_or_ne (weakLpNorm (𝕜 := 𝕜) p x) 0 with hx | hx
    · simp [← ofReal_norm, norm_toLp_eq_zero_of_weakLpNorm_eq_zero T hx]
    · rw [hT, ENNReal.top_mul (ENNReal.ofReal_pos.2 ((apply_nonneg _ _).lt_of_ne' hx)).ne']
      exact le_top
  · exact enorm_toLp_le_qpSummingENorm_mul_of_ne_top hT x

/-- The `(q, p)`-summing gauge dominates the operator norm. -/
theorem enorm_le_qpSummingENorm (T : E →L[𝕜] F) : ‖T‖ₑ ≤ T.qpSummingENorm q p := by
  refine T.opENorm_le_bound fun v ↦ ?_
  rcases eq_or_ne ‖v‖ₑ 0 with hv | hv
  · simpa [hv] using T.le_opENorm v
  have hT : (fun i ↦ T ((Pi.single 0 v : Fin 1 → E) i)) = Pi.single 0 (T v) :=
    funext fun i ↦ Pi.apply_single (fun _ ↦ ⇑T) (fun _ ↦ map_zero T) 0 v i
  have hw : ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p (Pi.single (0 : Fin 1) v)) = ‖v‖ₑ := by
    rw [weakLpNorm_single, ofReal_norm]
  have h := T.enorm_toLp_div_le_qpSummingENorm (q := q) (p := p) (Pi.single (0 : Fin 1) v)
  rw [hT, PiLp.toLp_single, ← ofReal_norm, PiLp.norm_single, ofReal_norm, hw] at h
  rwa [← ENNReal.div_le_iff_le_mul (Or.inl hv) (Or.inl eNorm_ne_top)]

/-- The gauge vanishes exactly at zero for maps into a separated normed space. -/
@[simp]
theorem qpSummingENorm_eq_zero_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {T : E →L[𝕜] F} : T.qpSummingENorm q p = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ qpSummingENorm_zero⟩
  exact T.opENorm_eq_zero_iff.mp (le_antisymm (h ▸ enorm_le_qpSummingENorm T) bot_le)

/-- For `p ≤ q`, the rank-one operator `x ↦ f x • y` has gauge `‖f‖ ‖y‖`. -/
theorem qpSummingENorm_smulRight (hpq : p ≤ q) (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).qpSummingENorm q p = ‖f‖ₑ * ‖y‖ₑ := by
  refine le_antisymm (qpSummingENorm_smulRight_le hpq f y) ?_
  calc
    ‖f‖ₑ * ‖y‖ₑ = ‖f.smulRight y‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_smulRight_apply,
        ENNReal.ofReal_mul (norm_nonneg _)]
    _ ≤ _ := enorm_le_qpSummingENorm _

/-- For `p ≤ q`, a scalar functional has `(q, p)`-summing gauge equal to its norm. -/
theorem qpSummingENorm_strongDual (hpq : p ≤ q) (f : StrongDual 𝕜 E) :
    f.qpSummingENorm q p = ‖f‖ₑ := by
  have hf : f.smulRight (1 : 𝕜) = f := by
    ext x
    simp
  simpa [hf] using qpSummingENorm_smulRight hpq f (1 : 𝕜)

/-- For `q < p`, every operator of nonzero norm has infinite `(q, p)`-summing gauge: the family
of `n` copies of one vector has weak `Lᵖ` norm `n ^ (1 / p)` times its norm, while the copies of
its image have `L^q` norm `n ^ (1 / q)` times the norm of the image. -/
theorem qpSummingENorm_eq_top_of_lt (hqp : q < p) {T : E →L[𝕜] F}
    (hT : ‖T‖ ≠ 0) : T.qpSummingENorm q p = ∞ := by
  obtain ⟨v, hv⟩ : ∃ v, ‖T v‖ ≠ 0 := by
    by_contra! h
    exact hT (le_antisymm (T.opNorm_le_bound le_rfl fun v ↦ by simp [h v]) (norm_nonneg _))
  have hv' : 0 < ‖T v‖ := (norm_nonneg _).lt_of_ne' hv
  -- The exponent gap `t = 1 / q - 1 / p` is positive.
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have ht : (p⁻¹).toReal < (q⁻¹).toReal :=
    ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.2 hq₀) (ENNReal.inv_lt_inv.2 hqp)
  set t := (q⁻¹).toReal - (p⁻¹).toReal with ht_def
  by_contra hfin
  set C := (T.qpSummingENorm q p).toReal
  -- Testing `n + 1` copies of `v` gives `(n + 1) ^ t ‖T v‖ ≤ C ‖v‖` for every `n`.
  have hbound (n : ℕ) : ((n : ℝ) + 1) ^ t * ‖T v‖ ≤ C * ‖v‖ := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top)
      (enorm_toLp_le_qpSummingENorm_mul_of_ne_top hfin (fun _ : Fin (n + 1) ↦ v))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (apply_nonneg _ _), toReal_eNorm] at h
    have hw : weakLpNorm (𝕜 := 𝕜) p (fun _ : Fin (n + 1) ↦ v) =
        ((n : ℝ) + 1) ^ (p⁻¹).toReal * ‖v‖ := by
      have hc : ‖WithLp.toLp p (fun _ : Fin (n + 1) ↦ (1 : 𝕜))‖ =
          ((n : ℝ) + 1) ^ (p⁻¹).toReal := by
        simpa [Function.const_def] using
          PiLp.norm_toLp_const' (ι := Fin (n + 1)) (p := p) (1 : 𝕜)
      simpa [hc] using weakLpNorm_smul_const (𝕜 := 𝕜) p (fun _ : Fin (n + 1) ↦ (1 : 𝕜)) v
    have hl : ‖WithLp.toLp q (fun _ : Fin (n + 1) ↦ T v)‖ =
        ((n : ℝ) + 1) ^ (q⁻¹).toReal * ‖T v‖ := by
      simpa [Function.const_def] using PiLp.norm_toLp_const' (ι := Fin (n + 1)) (p := q) (T v)
    rw [hw, hl] at h
    have hpos : 0 < ((n : ℝ) + 1) ^ (p⁻¹).toReal := by positivity
    have hsplit : ((n : ℝ) + 1) ^ (q⁻¹).toReal =
        ((n : ℝ) + 1) ^ (p⁻¹).toReal * ((n : ℝ) + 1) ^ t := by
      rw [← Real.rpow_add (by positivity), ht_def, add_sub_cancel]
    rw [hsplit, mul_assoc, mul_left_comm C] at h
    exact le_of_mul_le_mul_left h hpos
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ t * ‖T v‖) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.2 ht)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).atTop_mul_const hv'
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (C * ‖v‖)).exists
  exact (hbound n).not_gt hn

end RCLike

end ContinuousLinearMap

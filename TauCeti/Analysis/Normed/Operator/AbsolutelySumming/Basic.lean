/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Weak.Basic
public import TauCeti.Analysis.OperatorIdeal.Carrier
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison

/-!
# Absolutely summing operators

Let `1 ≤ p ≤ ∞`. A bounded operator `T : E →L[𝕜] F` is *absolutely `p`-summing* if there is a
constant `C` such that the `Lᵖ` norm of `(T xᵢ)ᵢ`, which is `(∑ ‖T xᵢ‖ᵖ)^(1/p)` for finite `p`,
is at most `C * weakLpNorm p x` for every finite family `x` in `E`; the least such constant is
the `p`-summing norm `πₚ(T)`. We record `πₚ(T)` as the extended gauge
`ContinuousLinearMap.summingENorm p T ∈ [0, ∞]`, the supremum over finite families of the ratio
of the two sides. It is finite exactly on the absolutely `p`-summing operators, which form the
submodule `TauCeti.absolutelySummingOperators 𝕜 p E F` of `E →L[𝕜] F`.

The two-exponent gauge `ContinuousLinearMap.qpSummingENorm q p T` uses the strong output
`ℓ^q` norm and the weak input `ℓᵖ` norm. Its finite-tuple bounds, ideal inequalities and
rank-one value for `p ≤ q` are proved first; the diagonal API below specializes them.

The gauge is absolutely homogeneous and subadditive, satisfies the two-sided ideal inequality
`πₚ(A ∘ T ∘ B) ≤ ‖A‖ πₚ(T) ‖B‖`, dominates the operator norm, takes the value `‖f‖ ‖y‖` on the
rank-one operator `x ↦ f x • y`, and is lower semicontinuous for the operator-norm topology, which
is the input for completeness of the summing-norm ideal; all of this holds over any nontrivially
normed field. Over real or complex scalars, at exponent `∞` it is the operator norm, and it
decreases as the exponent grows: `π_q(T) ≤ π_p(T)` for `p ≤ q`, so absolutely `p`-summing
operators are absolutely `q`-summing.

Over real or complex scalars, at exponent `1`, an operator is absolutely summing exactly when it
sends unconditionally convergent series to absolutely convergent series, with no completeness
assumption. One direction bounds the weak `L¹` norms of the partial families of a summable family;
the other concatenates finite families of small weak norm whose images have `L¹` norm one.

Packaged as an operator gauge, `πₚ` gives the normed operator ideal
`TauCeti.AbsolutelySumming 𝕜 p E F`, written `Πₚ(E, F)`. Its norm is `πₚ`, it is a Banach space
whenever `F` is complete, and it contains the rank-one operators with norm `‖f‖ ‖y‖`.
Composition with bounded operators on either side and, over real or complex scalars, the
inclusion `Πₚ(E, F) → Π_q(E, F)` for `p ≤ q` are bounded linear maps between these ideals, of
norm at most `‖A‖`, `‖B‖` and `1`.

## Main declarations

* `ContinuousLinearMap.qpSummingENorm`: the extended `(q,p)`-summing gauge.
* `ContinuousLinearMap.qpSummingENorm_le_ofReal_iff`: the finite-tuple characterization
  of a two-exponent summing bound.
* `ContinuousLinearMap.qpSummingENorm_comp_comp_le`: the two-exponent ideal inequality.
* `ContinuousLinearMap.qpSummingENorm_smulRight`: the rank-one value for `p ≤ q`.
* `ContinuousLinearMap.enorm_toLp_le_qpSummingENorm_mul`: the defining inequality for
  finite-index families over real or complex scalars, including an infinite gauge.
* `ContinuousLinearMap.qpSummingENorm_self`: equal exponents recover the diagonal gauge.
* `ContinuousLinearMap.summingENorm`: the extended `p`-summing gauge `πₚ(T)`.
* `ContinuousLinearMap.summingENorm_le_ofReal_iff`: `πₚ(T) ≤ C` iff the defining inequality
  holds with constant `C`.
* `ContinuousLinearMap.enorm_toLp_le_summingENorm_mul`: the defining inequality with the
  constant `πₚ(T)`, for families indexed by any finite type.
* `ContinuousLinearMap.summingENorm_comp_comp_le`: the ideal inequality.
* `ContinuousLinearMap.summingENorm_comp_separationQuotient`: invariance under postcomposing with
  `SeparationQuotient.mkCLM`.
* `ContinuousLinearMap.enorm_le_summingENorm`: `‖T‖ ≤ πₚ(T)`.
* `ContinuousLinearMap.summingENorm_smulRight`: the rank-one value.
* `ContinuousLinearMap.lowerSemicontinuous_summingENorm`: lower semicontinuity.
* `ContinuousLinearMap.summingENorm_top`: `π_∞(T) = ‖T‖`.
* `ContinuousLinearMap.summingENorm_le_summingENorm_of_exponent_le`: `π_q(T) ≤ π_p(T)` for
  `p ≤ q`.
* `TauCeti.absolutelySummingOperators`: the submodule of absolutely `p`-summing operators.
* `TauCeti.absolutelySummingOperators_le_of_exponent_le`: the inclusion of these submodules.
* `TauCeti.mem_absolutelySummingOperators_one_iff`: absolutely `1`-summing operators are those
  sending unconditionally summable series to absolutely summable series.
* `TauCeti.summingGauge`: the `p`-summing gauge as an operator gauge.
* `TauCeti.AbsolutelySumming`: the normed operator ideal `Πₚ(E, F)`, complete when `F` is.
* `TauCeti.AbsolutelySumming.norm_smulRight`: the rank-one norm in `Πₚ(E, F)`.
* `TauCeti.AbsolutelySumming.postcomp`, `TauCeti.AbsolutelySumming.precomp`: composition with
  bounded operators, with the ideal inequalities `norm_postcomp_le` and `norm_precomp_le`.
* `TauCeti.AbsolutelySumming.inclusion`: the contraction `Πₚ(E, F) → Π_q(E, F)` for `p ≤ q`.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, §8.2.
* J. Diestel, H. Jarchow and A. Tonge, *Absolutely Summing Operators*, Chapter 2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II:
  Probabilistic Methods and Operator Theory*, §7.2, pp. 74–75.
-/

public section

noncomputable section

open TauCeti
open scoped ENNReal

namespace ContinuousLinearMap

section NormedField

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
  (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)]

/-- The extended `(q,p)`-summing gauge is the supremum of strong image `ℓ^q` norms divided
by weak domain `ℓᵖ` norms. A finite value is the least admissible multiplier on finite tuples.
The output exponent is the first argument. -/
def qpSummingENorm (T : E →L[𝕜] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → E),
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ / ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x)

/-- The finite-ratio formula for the two-exponent summing gauge. -/
theorem qpSummingENorm_def (T : E →L[𝕜] F) :
    T.qpSummingENorm q p = ⨆ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ /
        ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := (rfl)

variable {q p}

/-- Every finite ratio bounds the gauge from below. -/
theorem enorm_toLp_div_le_qpSummingENorm (T : E →L[𝕜] F) {n : ℕ} (x : Fin n → E) :
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ / ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) ≤
      T.qpSummingENorm q p :=
  le_iSup₂ (f := fun (n : ℕ) (x : Fin n → E) ↦
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ /
      ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x)) n x

/-- A finite constant bounds the gauge exactly when it bounds all finite-tuple tests. -/
theorem qpSummingENorm_le_iff {T : E →L[𝕜] F} {C : ℝ≥0∞} (hC : C ≠ ∞) :
    T.qpSummingENorm q p ≤ C ↔ ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ ≤
        C * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by
  simp only [qpSummingENorm_def, iSup_le_iff]
  exact forall₂_congr fun n x ↦
    ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl ENNReal.ofReal_ne_top)

/-- The real-valued finite-tuple characterization of a summing bound. -/
theorem qpSummingENorm_le_ofReal_iff {T : E →L[𝕜] F} {C : ℝ} (hC : 0 ≤ C) :
    T.qpSummingENorm q p ≤ ENNReal.ofReal C ↔ ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp q (fun i ↦ T (x i))‖ ≤ C * weakLpNorm (𝕜 := 𝕜) p x := by
  rw [qpSummingENorm_le_iff ENNReal.ofReal_ne_top]
  refine forall₂_congr fun n x ↦ ?_
  rw [← ENNReal.ofReal_mul hC, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (apply_nonneg _ _))]

/-- A finite gauge is an admissible multiplier for tuples on any finite index type. -/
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

/-- An operator of zero seminorm has zero summing gauge. -/
theorem qpSummingENorm_eq_zero_of_norm_eq_zero {T : E →L[𝕜] F} (hT : ‖T‖ = 0) :
    T.qpSummingENorm q p = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← ENNReal.ofReal_zero, qpSummingENorm_le_ofReal_iff le_rfl]
  intro n x
  simpa [hT] using PiLp.norm_toLp_comp_le (p := q) T.le_opNorm x

/-- The zero operator has zero summing gauge. -/
@[simp]
theorem qpSummingENorm_zero : (0 : E →L[𝕜] F).qpSummingENorm q p = 0 :=
  qpSummingENorm_eq_zero_of_norm_eq_zero norm_zero

/-- Scalar multiplication scales the gauge by the modulus of the scalar. -/
@[simp]
theorem qpSummingENorm_smul (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).qpSummingENorm q p = ‖c‖ₑ * T.qpSummingENorm q p := by
  have h (n : ℕ) (x : Fin n → E) :
      ‖WithLp.toLp q (fun i ↦ (c • T) (x i))‖ₑ =
        ‖c‖ₑ * ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ := by
    simp only [smul_apply, ← Pi.smul_def, WithLp.toLp_smul, eNorm_smul]
  simp only [qpSummingENorm_def, h, mul_div_assoc, ENNReal.mul_iSup]

/-- Negation preserves the two-exponent summing gauge. -/
@[simp]
theorem qpSummingENorm_neg (T : E →L[𝕜] F) :
    (-T).qpSummingENorm q p = T.qpSummingENorm q p := by
  simpa using qpSummingENorm_smul (-1 : 𝕜) T

/-- The two-exponent summing gauge is subadditive. -/
theorem qpSummingENorm_add_le (S T : E →L[𝕜] F) :
    (S + T).qpSummingENorm q p ≤ S.qpSummingENorm q p + T.qpSummingENorm q p := by
  refine iSup₂_le fun n x ↦ ?_
  have hle : ‖WithLp.toLp q (fun i ↦ (S + T) (x i))‖ₑ ≤
      ‖WithLp.toLp q (fun i ↦ S (x i))‖ₑ + ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ := by
    have hadd : WithLp.toLp q (fun i ↦ (S + T) (x i)) =
        WithLp.toLp q (fun i ↦ S (x i)) + WithLp.toLp q (fun i ↦ T (x i)) := by
      ext i
      simp
    rw [hadd]
    exact eNorm_add_le _ _
  calc
    _ ≤ (‖WithLp.toLp q (fun i ↦ S (x i))‖ₑ + ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ) /
        ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by gcongr
    _ = _ := ENNReal.add_div
    _ ≤ S.qpSummingENorm q p + T.qpSummingENorm q p :=
      add_le_add (S.enorm_toLp_div_le_qpSummingENorm x) (T.enorm_toLp_div_le_qpSummingENorm x)

/-- Postcomposition costs at most the norm of the postcomposing operator. -/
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

/-- Precomposition costs at most the norm of the precomposing operator. -/
theorem qpSummingENorm_comp_right_le (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (T ∘L B).qpSummingENorm q p ≤ T.qpSummingENorm q p * ‖B‖ₑ := by
  rcases eq_or_ne (T.qpSummingENorm q p) ∞ with hT | hT
  -- A null right factor makes the composite null, whatever the gauge of T.
  · rcases eq_or_ne ‖B‖ₑ 0 with hB | hB
    · have hB' : ‖B‖ = 0 := by simpa using congrArg ENNReal.toReal hB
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

/-- The two-sided ideal inequality for the `(q,p)`-summing gauge. -/
theorem qpSummingENorm_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (A ∘L T ∘L B).qpSummingENorm q p ≤ ‖A‖ₑ * T.qpSummingENorm q p * ‖B‖ₑ :=
  calc
    _ ≤ ‖A‖ₑ * (T ∘L B).qpSummingENorm q p := qpSummingENorm_comp_left_le A (T ∘L B)
    _ ≤ ‖A‖ₑ * (T.qpSummingENorm q p * ‖B‖ₑ) := by
      gcongr
      exact qpSummingENorm_comp_right_le T B
    _ = _ := (mul_assoc _ _ _).symm

/-- The two-exponent summing gauge dominates the operator norm. -/
theorem enorm_le_qpSummingENorm (T : E →L[𝕜] F) : ‖T‖ₑ ≤ T.qpSummingENorm q p := by
  refine T.opENorm_le_bound fun v ↦ ?_
  rcases eq_or_ne ‖v‖ₑ 0 with hv | hv
  · simpa [hv] using T.le_opENorm v
  have hT : (fun i ↦ T ((Pi.single 0 v : Fin 1 → E) i)) = Pi.single 0 (T v) :=
    funext fun i ↦ Pi.apply_single (fun _ ↦ ⇑T) (fun _ ↦ map_zero T) 0 v i
  -- The one-vector family (v) has weak norm at most ‖v‖; no Hahn–Banach argument is needed.
  have hw : ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p (Pi.single (0 : Fin 1) v)) ≤ ‖v‖ₑ := by
    simpa [PiLp.toLp_single, PiLp.norm_single] using
      ENNReal.ofReal_le_ofReal (weakLpNorm_le_norm (𝕜 := 𝕜) p (Pi.single (0 : Fin 1) v))
  have h := T.enorm_toLp_div_le_qpSummingENorm (q := q) (p := p) (Pi.single (0 : Fin 1) v)
  rw [hT, PiLp.toLp_single, ← ofReal_norm, PiLp.norm_single, ofReal_norm] at h
  rw [← ENNReal.div_le_iff_le_mul (Or.inl hv) (Or.inl eNorm_ne_top)]
  exact (ENNReal.div_le_div_left hw _).trans h

/-- The two-exponent gauge vanishes exactly at zero for maps into a normed space. -/
@[simp]
theorem qpSummingENorm_eq_zero_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} : T.qpSummingENorm q p = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ qpSummingENorm_zero⟩
  exact T.opENorm_eq_zero_iff.mp (le_antisymm (h ▸ enorm_le_qpSummingENorm T) bot_le)

/-- When the output exponent is at least the input exponent, rank-one operators attain
the smallest possible summing gauge, their operator norm. -/
@[simp]
theorem qpSummingENorm_smulRight (hpq : p ≤ q) (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).qpSummingENorm q p = ‖f‖ₑ * ‖y‖ₑ := by
  refine le_antisymm ?_ ?_
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      qpSummingENorm_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro n x
    simp only [smulRight_apply]
    rw [PiLp.norm_toLp_smul_const (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne']
    calc
      _ ≤ ‖WithLp.toLp p (fun i ↦ f (x i))‖ * ‖y‖ := by
        gcongr
        simpa only [WithLp.ofLp_toLp] using
          PiLp.norm_toLp_ofLp_le_of_le (WithLp.toLp p (fun i ↦ f (x i)))
            (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hpq
      _ ≤ (weakLpNorm (𝕜 := 𝕜) p x * ‖f‖) * ‖y‖ := by
        gcongr
        exact norm_eval_le_weakLpNorm p x f
      _ = _ := by ring
  · calc
      ‖f‖ₑ * ‖y‖ₑ = ‖f.smulRight y‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_smulRight_apply,
          ENNReal.ofReal_mul (norm_nonneg _)]
      _ ≤ _ := enorm_le_qpSummingENorm _

/-- The finite best constant bounds the strong image norm in real-valued form. -/
theorem norm_toLp_le_toReal_qpSummingENorm_mul {T : E →L[𝕜] F}
    (hT : T.qpSummingENorm q p ≠ ∞) {ι : Type*} [Fintype ι] (x : ι → E) :
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ ≤
      (T.qpSummingENorm q p).toReal * weakLpNorm (𝕜 := 𝕜) p x := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hT ENNReal.ofReal_ne_top)
    (enorm_toLp_le_qpSummingENorm_mul_of_ne_top hT x)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (apply_nonneg _ _), toReal_eNorm] at h

end NormedField

section NormedField

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The extended absolutely `p`-summing gauge `πₚ(T) ∈ [0, ∞]`: the supremum over finite families
`x` of the `Lᵖ` norm of `(T xᵢ)ᵢ` divided by the weak `Lᵖ` norm of `x`. A family of zero weak norm
whose image is not null contributes `∞`. It is the least constant in the defining inequality of
absolutely `p`-summing operators (`summingENorm_le_ofReal_iff`). -/
def summingENorm (T : E →L[𝕜] F) : ℝ≥0∞ :=
  T.qpSummingENorm p p

/-- The `p`-summing gauge as a supremum of ratios over families indexed by `Fin n`. -/
theorem summingENorm_def (T : E →L[𝕜] F) :
    T.summingENorm p = ⨆ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp p (fun i ↦ T (x i))‖ₑ / ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by
  rw [summingENorm, qpSummingENorm_def]

/-- Equal exponents recover the absolutely summing gauge. -/
@[simp]
theorem qpSummingENorm_self (T : E →L[𝕜] F) :
    T.qpSummingENorm p p = T.summingENorm p := (rfl)

variable {p}

/-- Each finite family bounds the gauge from below by the ratio of its two norms. -/
theorem enorm_toLp_div_le_summingENorm (T : E →L[𝕜] F) {n : ℕ} (x : Fin n → E) :
    ‖WithLp.toLp p (fun i ↦ T (x i))‖ₑ / ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) ≤
      T.summingENorm p := by
  simpa only [qpSummingENorm_self] using T.enorm_toLp_div_le_qpSummingENorm (q := p) (p := p) x

/-- A finite upper bound on the gauge is a bound in the defining inequality, in extended form. -/
theorem summingENorm_le_iff {T : E →L[𝕜] F} {C : ℝ≥0∞} (hC : C ≠ ∞) :
    T.summingENorm p ≤ C ↔ ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp p (fun i ↦ T (x i))‖ₑ ≤ C * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by
  simpa only [qpSummingENorm_self] using qpSummingENorm_le_iff (q := p) (p := p) (T := T) hC

/-- The gauge is at most `C` exactly when the `Lᵖ` norm of `(T xᵢ)ᵢ` is at most
`C * weakLpNorm p x` for every finite family `x`. -/
theorem summingENorm_le_ofReal_iff {T : E →L[𝕜] F} {C : ℝ} (hC : 0 ≤ C) :
    T.summingENorm p ≤ ENNReal.ofReal C ↔ ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp p (fun i ↦ T (x i))‖ ≤ C * weakLpNorm (𝕜 := 𝕜) p x := by
  simpa only [qpSummingENorm_self] using qpSummingENorm_le_ofReal_iff (q := p) (p := p) (T := T) hC

/-- A finite gauge bounds the image of every finite family, whatever its index type. -/
theorem enorm_toLp_le_summingENorm_mul_of_ne_top {T : E →L[𝕜] F}
    (hT : T.summingENorm p ≠ ∞) {ι : Type*} [Fintype ι] (x : ι → E) :
    ‖WithLp.toLp p (fun i ↦ T (x i))‖ₑ ≤
      T.summingENorm p * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by
  simpa only [qpSummingENorm_self] using
    enorm_toLp_le_qpSummingENorm_mul_of_ne_top (q := p) (p := p)
    (by simpa only [qpSummingENorm_self] using hT) x

/-- The real form of the defining inequality with constant `πₚ(T)`, for an operator of finite
gauge. -/
theorem norm_toLp_le_toReal_summingENorm_mul {T : E →L[𝕜] F}
    (hT : T.summingENorm p ≠ ∞) {ι : Type*} [Fintype ι] (x : ι → E) :
    ‖WithLp.toLp p (fun i ↦ T (x i))‖ ≤
      (T.summingENorm p).toReal * weakLpNorm (𝕜 := 𝕜) p x := by
  simpa only [qpSummingENorm_self] using norm_toLp_le_toReal_qpSummingENorm_mul (q := p) (p := p)
    (by simpa only [qpSummingENorm_self] using hT) x

/-- An operator of zero operator norm has zero gauge. -/
theorem summingENorm_eq_zero_of_norm_eq_zero {T : E →L[𝕜] F} (hT : ‖T‖ = 0) :
    T.summingENorm p = 0 := by
  simpa only [qpSummingENorm_self] using qpSummingENorm_eq_zero_of_norm_eq_zero (q := p) (p := p) hT

/-- The zero operator has zero gauge. -/
@[simp]
theorem summingENorm_zero : (0 : E →L[𝕜] F).summingENorm p = 0 := by
  simpa only [qpSummingENorm_self] using
    qpSummingENorm_zero (𝕜 := 𝕜) (E := E) (F := F) (q := p) (p := p)

/-- Absolute homogeneity of the gauge, including its infinite values. -/
@[simp]
theorem summingENorm_smul (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).summingENorm p = ‖c‖ₑ * T.summingENorm p := by
  simpa only [qpSummingENorm_self] using qpSummingENorm_smul (q := p) (p := p) c T

/-- Negation preserves the gauge. -/
@[simp]
theorem summingENorm_neg (T : E →L[𝕜] F) : (-T).summingENorm p = T.summingENorm p := by
  simpa only [qpSummingENorm_self] using qpSummingENorm_neg (q := p) (p := p) T

/-- The gauge is subadditive. -/
theorem summingENorm_add_le (S T : E →L[𝕜] F) :
    (S + T).summingENorm p ≤ S.summingENorm p + T.summingENorm p := by
  simpa only [qpSummingENorm_self] using qpSummingENorm_add_le (q := p) (p := p) S T

/-- Composing on the left with a bounded operator multiplies the gauge by at most its norm. -/
theorem summingENorm_comp_left_le (A : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (A ∘L T).summingENorm p ≤ ‖A‖ₑ * T.summingENorm p := by
  simpa only [qpSummingENorm_self] using qpSummingENorm_comp_left_le (q := p) (p := p) A T

/-- Composing on the right with a bounded operator multiplies the gauge by at most its norm. -/
theorem summingENorm_comp_right_le (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (T ∘L B).summingENorm p ≤ T.summingENorm p * ‖B‖ₑ := by
  simpa only [qpSummingENorm_self] using qpSummingENorm_comp_right_le (q := p) (p := p) T B

/-- The two-sided ideal inequality `πₚ(A ∘ T ∘ B) ≤ ‖A‖ πₚ(T) ‖B‖`. -/
theorem summingENorm_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (A ∘L T ∘L B).summingENorm p ≤ ‖A‖ₑ * T.summingENorm p * ‖B‖ₑ := by
  simpa only [qpSummingENorm_self] using qpSummingENorm_comp_comp_le (q := p) (p := p) A T B

/-- Composing an operator with `SeparationQuotient.mkCLM` preserves its `p`-summing gauge. -/
@[simp]
theorem summingENorm_comp_separationQuotient (T : E →L[𝕜] F) :
    ((SeparationQuotient.mkCLM 𝕜 F).comp T).summingENorm p = T.summingENorm p := by
  simp only [summingENorm_def, ContinuousLinearMap.comp_apply, SeparationQuotient.mkCLM_apply,
    ← ofReal_norm, PiLp.norm_toLp_comp_separationQuotient]

/-- The rank-one operator `x ↦ f x • y` has gauge at most `‖f‖ ‖y‖`. -/
theorem summingENorm_smulRight_le (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).summingENorm p ≤ ‖f‖ₑ * ‖y‖ₑ := by
  simpa only [qpSummingENorm_self] using (qpSummingENorm_smulRight (q := p) (p := p) le_rfl f y).le

/-- The `p`-summing gauge dominates the operator norm. -/
theorem enorm_le_summingENorm (T : E →L[𝕜] F) : ‖T‖ₑ ≤ T.summingENorm p := by
  simpa only [qpSummingENorm_self] using enorm_le_qpSummingENorm (q := p) (p := p) T

/-- The gauge vanishes exactly at zero for maps into a separated normed space. -/
@[simp]
theorem summingENorm_eq_zero_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} : T.summingENorm p = 0 ↔ T = 0 := by
  simpa only [qpSummingENorm_self] using qpSummingENorm_eq_zero_iff (q := p) (p := p) (T := T)

/-- The rank-one operator `x ↦ f x • y` has gauge `‖f‖ ‖y‖`. -/
@[simp]
theorem summingENorm_smulRight (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).summingENorm p = ‖f‖ₑ * ‖y‖ₑ := by
  simpa only [qpSummingENorm_self] using qpSummingENorm_smulRight (q := p) (p := p) le_rfl f y

/-- The `p`-summing gauge is lower semicontinuous for the operator-norm topology. -/
theorem lowerSemicontinuous_summingENorm :
    LowerSemicontinuous (summingENorm p : (E →L[𝕜] F) → ℝ≥0∞) := by
  refine lowerSemicontinuous_iSup fun n ↦ lowerSemicontinuous_iSup fun x ↦ ?_
  have hc : Continuous fun T : E →L[𝕜] F ↦ ‖WithLp.toLp p (fun i ↦ T (x i))‖ₑ :=
    continuous_eNorm.comp ((PiLp.continuous_toLp p _).comp
      (continuous_pi fun i ↦ continuous_eval_const (x i)))
  rcases eq_or_ne (ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x)) 0 with hx | hx
  · -- Dividing by zero multiplies by `∞ = ⨆ k, k`, so the ratio is a supremum of continuous maps.
    have h : (fun T : E →L[𝕜] F ↦ ‖WithLp.toLp p (fun i ↦ T (x i))‖ₑ /
        ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x)) =
        fun T ↦ ⨆ k : ℕ, ‖WithLp.toLp p (fun i ↦ T (x i))‖ₑ * k := by
      funext T
      rw [hx, div_eq_mul_inv, ENNReal.inv_zero, ← ENNReal.iSup_natCast, ENNReal.mul_iSup]
    rw [h]
    exact lowerSemicontinuous_iSup fun k ↦
      ((ENNReal.continuous_mul_const (ENNReal.natCast_ne_top k)).comp hc).lowerSemicontinuous
  · exact ((ENNReal.continuous_div_const _ hx).comp hc).lowerSemicontinuous

end NormedField

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A bounded operator maps a family of zero weak `Lᵖ` norm to a family of zero `ℓ^q` norm. -/
theorem norm_toLp_eq_zero_of_weakLpNorm_eq_zero {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (T : E →L[𝕜] F) {ι : Type*} [Fintype ι]
    {x : ι → E} (hx : weakLpNorm (𝕜 := 𝕜) p x = 0) :
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ = 0 := by
  refine le_antisymm ((PiLp.norm_mono (y := (0 : PiLp q fun _ : ι ↦ ℝ)) fun i ↦ ?_).trans
    (by simp)) (norm_nonneg _)
  have hxi : ‖x i‖ = 0 := le_antisymm (hx ▸ norm_le_weakLpNorm p x i) (norm_nonneg _)
  simpa [hxi] using T.le_opNorm (x i)

/-- Over real or complex scalars, the best multiplier bounds every finite-tuple test
even when it is infinite. A tuple of weak norm zero has zero image norm. -/
theorem enorm_toLp_le_qpSummingENorm_mul {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : E →L[𝕜] F)
    {ι : Type*} [Fintype ι] (x : ι → E) :
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ ≤
      T.qpSummingENorm q p * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by
  rcases eq_or_ne (T.qpSummingENorm q p) ∞ with hT | hT
  · rcases eq_or_ne (weakLpNorm (𝕜 := 𝕜) p x) 0 with hx | hx
    · simp [← ofReal_norm, norm_toLp_eq_zero_of_weakLpNorm_eq_zero (q := q) T hx]
    · rw [hT, ENNReal.top_mul (ENNReal.ofReal_pos.2 ((apply_nonneg _ _).lt_of_ne' hx)).ne']
      exact le_top
  · exact enorm_toLp_le_qpSummingENorm_mul_of_ne_top hT x

/-- The defining inequality with the constant `πₚ(T)`, for families indexed by any finite type.
Over real or complex scalars no finiteness assumption is needed. -/
theorem enorm_toLp_le_summingENorm_mul (T : E →L[𝕜] F) {ι : Type*} [Fintype ι] (x : ι → E) :
    ‖WithLp.toLp p (fun i ↦ T (x i))‖ₑ ≤
      T.summingENorm p * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by
  simpa only [qpSummingENorm_self] using enorm_toLp_le_qpSummingENorm_mul (q := p) (p := p) T x

/-- At exponent `∞` the summing gauge is the operator norm. -/
@[simp]
theorem summingENorm_top (T : E →L[𝕜] F) : T.summingENorm ∞ = ‖T‖ₑ := by
  refine le_antisymm ?_ (enorm_le_summingENorm T)
  rw [← ofReal_norm, summingENorm_le_ofReal_iff (norm_nonneg T)]
  intro n x
  rw [weakLpNorm_top]
  exact PiLp.norm_toLp_comp_le T.le_opNorm x

/-- **Inclusion of summing operators.** The summing gauge decreases as the exponent grows:
`π_q(T) ≤ π_p(T)` for `p ≤ q`. -/
theorem summingENorm_le_summingENorm_of_exponent_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (T : E →L[𝕜] F) : T.summingENorm q ≤ T.summingENorm p := by
  rcases eq_or_ne q ∞ with rfl | hq
  · simpa using enorm_le_summingENorm (p := p) T
  rcases hpq.eq_or_lt with rfl | hpq
  · exact le_rfl
  rcases eq_or_ne (T.summingENorm p) ∞ with hT | hT
  · simp [hT]
  -- Write `P < Q` for the real exponents and `s = P Q / (Q - P)`, so `1 / P = 1 / s + 1 / Q`.
  set P := p.toReal with hPdef
  set Q := q.toReal with hQdef
  have hP : 0 < P := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hpq.ne_top
  have hPQ : P < Q := ENNReal.toReal_strict_mono hq hpq
  have hQ : 0 < Q := hP.trans hPQ
  have hQP : 0 < Q - P := sub_pos.2 hPQ
  have hs : (P * Q / (Q - P)).HolderTriple Q P :=
    ⟨by field_simp; ring, div_pos (mul_pos hP hQ) hQP, hQ⟩
  rw [← ENNReal.ofReal_toReal hT, summingENorm_le_ofReal_iff ENNReal.toReal_nonneg]
  intro n x
  rw [PiLp.norm_eq_sum hQ, ← hQdef]
  set S := ∑ i, ‖T (x i)‖ ^ Q
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ by positivity
  rcases hS0.eq_or_lt with hS | hS
  · rw [← hS, Real.zero_rpow (one_div_pos.2 hQ).ne']
    positivity
  -- Apply the `p`-summing inequality to `cᵢ • xᵢ` with weights `cᵢ = ‖T xᵢ‖ ^ ((Q - P) / P)`.
  let c : Fin n → 𝕜 := fun i ↦ ((‖T (x i)‖ ^ ((Q - P) / P) : ℝ) : 𝕜)
  have hc (i : Fin n) : ‖c i‖ = ‖T (x i)‖ ^ ((Q - P) / P) := by
    simp [c, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hcs : ∑ i, ‖c i‖ ^ (P * Q / (Q - P)) = S := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    field_simp
  have hTc : ‖WithLp.toLp p (fun i ↦ T (c i • x i))‖ = S ^ (1 / P) := by
    rw [PiLp.norm_eq_sum hP, ← hPdef]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.toLp_apply, map_smul, norm_smul, hc,
      ← Real.rpow_add_one' (norm_nonneg _) (by positivity),
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    field_simp
    ring
  have key := (norm_toLp_le_toReal_summingENorm_mul hT fun i ↦ c i • x i).trans
    (mul_le_mul_of_nonneg_left (weakLpNorm_smul_le p hs c x) ENNReal.toReal_nonneg)
  rw [hTc, hcs, hs.one_div_eq, Real.rpow_add hS, mul_left_comm] at key
  exact le_of_mul_le_mul_left key (Real.rpow_pos_of_pos hS _)

end RCLike

end ContinuousLinearMap

namespace TauCeti

section NormedField

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  {E F G : Type*}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

variable (E F) in
/-- The absolutely `p`-summing operators from `E` to `F`: the bounded operators of finite
`p`-summing gauge. -/
def absolutelySummingOperators : Submodule 𝕜 (E →L[𝕜] F) where
  carrier := {T | T.summingENorm p < ∞}
  add_mem' {S T} hS hT :=
    (S.summingENorm_add_le T).trans_lt (ENNReal.add_lt_top.2 ⟨hS, hT⟩)
  zero_mem' := by simp
  smul_mem' c T hT := by
    simpa [ContinuousLinearMap.summingENorm_smul] using ENNReal.mul_lt_top eNorm_lt_top hT

variable {𝕜 p}

/-- Membership in the submodule means finite gauge. -/
@[simp]
theorem mem_absolutelySummingOperators {T : E →L[𝕜] F} :
    T ∈ absolutelySummingOperators 𝕜 p E F ↔ T.summingENorm p < ∞ := Iff.rfl

/-- An operator is absolutely `p`-summing iff for some constant `C` the `Lᵖ` norm of `(T xᵢ)ᵢ` is
at most `C * weakLpNorm p x` for every finite family `x`. -/
theorem mem_absolutelySummingOperators_iff {T : E →L[𝕜] F} :
    T ∈ absolutelySummingOperators 𝕜 p E F ↔ ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp p (fun i ↦ T (x i))‖ ≤ C * weakLpNorm (𝕜 := 𝕜) p x := by
  rw [mem_absolutelySummingOperators]
  constructor
  · intro hT
    refine ⟨(T.summingENorm p).toReal, ENNReal.toReal_nonneg, ?_⟩
    rw [← ContinuousLinearMap.summingENorm_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hT.ne]
  · rintro ⟨C, hC, h⟩
    exact ((ContinuousLinearMap.summingENorm_le_ofReal_iff hC).2 h).trans_lt
      ENNReal.ofReal_lt_top

/-- Absolutely summing operators are stable under composition on the left. -/
theorem comp_left_mem_absolutelySummingOperators (A : F →L[𝕜] G) {T : E →L[𝕜] F}
    (hT : T ∈ absolutelySummingOperators 𝕜 p E F) :
    A ∘L T ∈ absolutelySummingOperators 𝕜 p E G :=
  (A.summingENorm_comp_left_le T).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hT)

/-- Absolutely summing operators are stable under composition on the right. -/
theorem comp_right_mem_absolutelySummingOperators {T : F →L[𝕜] G}
    (hT : T ∈ absolutelySummingOperators 𝕜 p F G) (B : E →L[𝕜] F) :
    T ∘L B ∈ absolutelySummingOperators 𝕜 p E G :=
  (T.summingENorm_comp_right_le B).trans_lt (ENNReal.mul_lt_top hT eNorm_lt_top)

/-- Rank-one operators are absolutely summing. -/
theorem smulRight_mem_absolutelySummingOperators (f : StrongDual 𝕜 E) (y : F) :
    f.smulRight y ∈ absolutelySummingOperators 𝕜 p E F :=
  (ContinuousLinearMap.summingENorm_smulRight_le f y).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top)

end NormedField

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Absolutely `p`-summing operators are absolutely `q`-summing for `p ≤ q`. -/
theorem absolutelySummingOperators_le_of_exponent_le {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) :
    absolutelySummingOperators 𝕜 p E F ≤ absolutelySummingOperators 𝕜 q E F :=
  fun T hT ↦ (T.summingENorm_le_summingENorm_of_exponent_le hpq).trans_lt hT

/-! ### Absolutely `1`-summing operators and unconditional summability -/

/-- An absolutely `1`-summing operator sends unconditionally summable families to absolutely
summable families. -/
theorem summable_norm_apply_of_mem_absolutelySummingOperators_one {T : E →L[𝕜] F}
    (hT : T ∈ absolutelySummingOperators 𝕜 1 E F) {ι : Type*} {x : ι → E} (hx : Summable x) :
    Summable fun i ↦ ‖T (x i)‖ := by
  obtain ⟨C, hC⟩ := hx.exists_forall_weakLpNorm_one_le (𝕜 := 𝕜)
  refine summable_of_sum_le (c := (T.summingENorm 1).toReal * C) (fun _ ↦ norm_nonneg _)
    fun s ↦ ?_
  calc
    ∑ i ∈ s, ‖T (x i)‖ = ‖WithLp.toLp 1 (fun i : s ↦ T (x i))‖ := by
      rw [PiLp.norm_eq_of_L1]
      exact (Finset.sum_coe_sort s fun i ↦ ‖T (x i)‖).symm
    _ ≤ (T.summingENorm 1).toReal * weakLpNorm (𝕜 := 𝕜) 1 (fun i : s ↦ x i) :=
      T.norm_toLp_le_toReal_summingENorm_mul hT.ne _
    _ ≤ (T.summingENorm 1).toReal * C := by gcongr; exact hC s

/-- An operator that is not absolutely `1`-summing admits, for every `k`, a finite family whose
image has `L¹` norm one while its weak `L¹` norm is at most `2⁻ᵏ`. -/
private theorem exists_norm_toLp_eq_one_weakLpNorm_le {T : E →L[𝕜] F}
    (hT : T ∉ absolutelySummingOperators 𝕜 1 E F) (k : ℕ) :
    ∃ (n : ℕ) (y : Fin n → E), ‖WithLp.toLp 1 (fun i ↦ T (y i))‖ = 1 ∧
      weakLpNorm (𝕜 := 𝕜) 1 y ≤ (1 / 2) ^ k := by
  have h : ¬ ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp 1 (fun i ↦ T (x i))‖ ≤ 2 ^ k * weakLpNorm (𝕜 := 𝕜) 1 x :=
    fun h ↦ hT (mem_absolutelySummingOperators_iff.2 ⟨2 ^ k, by positivity, h⟩)
  simp only [not_forall, not_le] at h
  obtain ⟨n, x, hx⟩ := h
  set a := ‖WithLp.toLp 1 (fun i ↦ T (x i))‖
  have ha : 0 < a := (by positivity : (0 : ℝ) ≤ 2 ^ k * weakLpNorm (𝕜 := 𝕜) 1 x).trans_lt hx
  -- Rescale `x` so that its image has `L¹` norm one.
  refine ⟨n, ((a⁻¹ : ℝ) : 𝕜) • x, ?_, ?_⟩
  · have hTx : (fun i ↦ T ((((a⁻¹ : ℝ) : 𝕜) • x) i)) = ((a⁻¹ : ℝ) : 𝕜) • fun i ↦ T (x i) := by
      ext i
      simp
    rw [hTx, WithLp.toLp_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ha),
      inv_mul_cancel₀ ha.ne']
  · rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ha), inv_mul_le_iff₀ ha]
    calc
      weakLpNorm (𝕜 := 𝕜) 1 x = 2 ^ k * weakLpNorm (𝕜 := 𝕜) 1 x * (1 / 2) ^ k := by
        rw [mul_comm, ← mul_assoc, ← mul_pow]
        norm_num
      _ ≤ a * (1 / 2) ^ k := by gcongr

/-- **Absolutely `1`-summing operators and series.** An operator is absolutely `1`-summing exactly
when it sends unconditionally convergent series to absolutely convergent series. This is usually
stated on Banach spaces, but it holds without completeness. -/
theorem mem_absolutelySummingOperators_one_iff {T : E →L[𝕜] F} :
    T ∈ absolutelySummingOperators 𝕜 1 E F ↔
      ∀ x : ℕ → E, Summable x → Summable fun n ↦ ‖T (x n)‖ := by
  refine ⟨fun hT x hx ↦ summable_norm_apply_of_mem_absolutelySummingOperators_one hT hx,
    fun h ↦ by_contra fun hT ↦ ?_⟩
  -- Concatenate blocks with image of `L¹` norm one and weak `L¹` norm at most `2⁻ᵏ`, each
  -- followed by its negative so that the concatenation is summable without completeness.
  choose n y hTy hy using exists_norm_toLp_eq_one_weakLpNorm_le (𝕜 := 𝕜) hT
  let w := Sum.elim (fun j : Σ k, Fin (n k) ↦ y j.1 j.2) fun j : Σ k, Fin (n k) ↦ -y j.1 j.2
  have hw : HasSum w 0 := hasSum_elim_neg_zero_of_summable_weakLpNorm (𝕜 := 𝕜)
    (Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) hy summable_geometric_two)
  have hsum (k : ℕ) : ∑' i, ‖T (y k i)‖ = 1 := by
    rw [tsum_fintype, ← hTy k, PiLp.norm_eq_of_L1]
  have hne (k : ℕ) : Nonempty (Fin (n k)) := by
    by_contra hk
    rw [not_nonempty_iff] at hk
    simpa [PiLp.norm_eq_of_L1] using hTy k
  -- The concatenation is a sequence, since it is indexed by a countably infinite type.
  have : Infinite (Σ k, Fin (n k)) :=
    Infinite.of_injective (fun k ↦ ⟨k, Classical.arbitrary _⟩) fun _ _ h ↦ congrArg Sigma.fst h
  have : Denumerable ((Σ k, Fin (n k)) ⊕ (Σ k, Fin (n k))) := (nonempty_denumerable _).some
  let e := (Denumerable.eqv ((Σ k, Fin (n k)) ⊕ (Σ k, Fin (n k)))).symm
  have hTw : Summable fun j ↦ ‖T (w j)‖ := e.summable_iff.1 (h _ (e.summable_iff.2 hw.summable))
  have hTz : Summable fun j : (Σ k, Fin (n k)) ↦ ‖T (y j.1 j.2)‖ :=
    hTw.comp_injective Sum.inl_injective
  rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _] at hTz
  simp only [hsum, summable_const_iff] at hTz
  exact one_ne_zero hTz.2

end RCLike

/-! ### The Banach ideal of absolutely summing operators -/

section Ideal

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (E F : Type*)
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The `p`-summing gauge `πₚ` as an operator gauge. -/
def summingGauge : OperatorGauge 𝕜 E F where
  toFun T := T.summingENorm p
  map_add_le' := ContinuousLinearMap.summingENorm_add_le
  map_smul' := ContinuousLinearMap.summingENorm_smul
  enorm_le' := ContinuousLinearMap.enorm_le_summingENorm

variable {𝕜 p E F}

/-- The `p`-summing gauge evaluated at an operator is its `p`-summing norm `πₚ`. -/
@[simp]
theorem summingGauge_apply (T : E →L[𝕜] F) : summingGauge 𝕜 p E F T = T.summingENorm p := (rfl)

/-- The operators of finite `p`-summing gauge are the absolutely `p`-summing operators. -/
@[simp]
theorem finiteSubmodule_summingGauge :
    (summingGauge 𝕜 p E F).finiteSubmodule = absolutelySummingOperators 𝕜 p E F := by
  ext T
  rw [OperatorGauge.mem_finiteSubmodule, mem_absolutelySummingOperators, summingGauge_apply]

/-- The `p`-summing gauge is lower semicontinuous for the operator-norm topology. -/
theorem lowerSemicontinuous_summingGauge : LowerSemicontinuous (summingGauge 𝕜 p E F) :=
  ContinuousLinearMap.lowerSemicontinuous_summingENorm

variable (𝕜 p E F) in
/-- The operator ideal `Πₚ(E, F)` of absolutely `p`-summing operators. When `F` is a normed
space it is normed by the `p`-summing norm `πₚ`; it is then a Banach space when `F` is complete,
and its inclusion `OperatorGauge.Carrier.toContinuousLinearMapL` into the bounded operators is a
contraction. -/
abbrev AbsolutelySumming := (summingGauge 𝕜 p E F).Carrier

namespace AbsolutelySumming

/-- The underlying operators of `Πₚ(E, F)` are the absolutely `p`-summing operators. -/
theorem toContinuousLinearMap_mem (T : AbsolutelySumming 𝕜 p E F) :
    T.toContinuousLinearMap ∈ absolutelySummingOperators 𝕜 p E F :=
  mem_absolutelySummingOperators.2 (by simpa using T.gauge_lt_top)

/-- An absolutely `p`-summing operator as an element of `Πₚ(E, F)`. -/
def mk' {T : E →L[𝕜] F} (hT : T ∈ absolutelySummingOperators 𝕜 p E F) :
    AbsolutelySumming 𝕜 p E F :=
  ⟨T, by simpa using hT⟩

/-- The operator underlying `mk' hT` is the operator `T` it was built from. -/
@[simp]
theorem toContinuousLinearMap_mk' {T : E →L[𝕜] F}
    (hT : T ∈ absolutelySummingOperators 𝕜 p E F) : (mk' hT).toContinuousLinearMap = T := (rfl)

variable (p) in
/-- The rank-one operator `x ↦ f x • y` in `Πₚ(E, F)`. -/
def smulRight (f : StrongDual 𝕜 E) (y : F) : AbsolutelySumming 𝕜 p E F :=
  mk' (smulRight_mem_absolutelySummingOperators f y)

/-- The operator underlying `smulRight f y` is the rank-one operator `f.smulRight y`. -/
@[simp]
theorem toContinuousLinearMap_smulRight (f : StrongDual 𝕜 E) (y : F) :
    (smulRight p f y).toContinuousLinearMap = f.smulRight y := (rfl)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `Πₚ(E, F)` is a Banach space when `F` is complete. -/
instance [CompleteSpace F] : CompleteSpace (AbsolutelySumming 𝕜 p E F) :=
  OperatorGauge.completeSpace_carrier_of_lowerSemicontinuous lowerSemicontinuous_summingGauge

/-- The norm of `Πₚ(E, F)` is the `p`-summing norm. -/
theorem norm_def (T : AbsolutelySumming 𝕜 p E F) :
    ‖T‖ = (T.toContinuousLinearMap.summingENorm p).toReal := by
  rw [OperatorGauge.Carrier.norm_def, summingGauge_apply]

/-- The extended norm of `Πₚ(E, F)` is the `p`-summing gauge. -/
theorem enorm_eq_summingENorm (T : AbsolutelySumming 𝕜 p E F) :
    ‖T‖ₑ = T.toContinuousLinearMap.summingENorm p :=
  OperatorGauge.Carrier.enorm_eq_gauge T

/-- The defining inequality of absolutely `p`-summing operators holds with constant the norm
of `Πₚ(E, F)`. -/
theorem norm_toLp_le (T : AbsolutelySumming 𝕜 p E F) {ι : Type*} [Fintype ι] (x : ι → E) :
    ‖WithLp.toLp p (fun i ↦ T.toContinuousLinearMap (x i))‖ ≤ ‖T‖ * weakLpNorm (𝕜 := 𝕜) p x := by
  rw [norm_def]
  exact ContinuousLinearMap.norm_toLp_le_toReal_summingENorm_mul
    (T.toContinuousLinearMap_mem).ne x

/-- The norm of `Πₚ(E, F)` is the least constant in the defining inequality. -/
theorem norm_le_iff {T : AbsolutelySumming 𝕜 p E F} {C : ℝ} (hC : 0 ≤ C) :
    ‖T‖ ≤ C ↔ ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp p (fun i ↦ T.toContinuousLinearMap (x i))‖ ≤ C * weakLpNorm (𝕜 := 𝕜) p x := by
  rw [← ContinuousLinearMap.summingENorm_le_ofReal_iff hC, ← enorm_eq_summingENorm,
    ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hC]

/-- The rank-one operator `x ↦ f x • y` has `p`-summing norm `‖f‖ ‖y‖`. -/
@[simp]
theorem norm_smulRight (f : StrongDual 𝕜 E) (y : F) :
    ‖smulRight p f y‖ = ‖f‖ * ‖y‖ := by
  rw [norm_def, toContinuousLinearMap_smulRight, ContinuousLinearMap.summingENorm_smulRight,
    ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

variable (E p) in
/-- Composition on the left with a bounded operator, as a bounded linear map
`Πₚ(E, F) → Πₚ(E, G)` of norm at most `‖A‖`. -/
def postcomp (A : F →L[𝕜] G) : AbsolutelySumming 𝕜 p E F →L[𝕜] AbsolutelySumming 𝕜 p E G :=
  LinearMap.mkContinuous
    { toFun T := mk' (comp_left_mem_absolutelySummingOperators A T.toContinuousLinearMap_mem)
      map_add' _ _ := OperatorGauge.Carrier.ext (by simp [ContinuousLinearMap.comp_add])
      map_smul' _ _ := OperatorGauge.Carrier.ext (by simp) } ‖A‖ fun T ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm, ofReal_norm, ofReal_norm, enorm_eq_summingENorm, enorm_eq_summingENorm]
    exact A.summingENorm_comp_left_le _

/-- The operator underlying `postcomp p E A T` is the composite `A ∘L T`. -/
@[simp]
theorem toContinuousLinearMap_postcomp (A : F →L[𝕜] G) (T : AbsolutelySumming 𝕜 p E F) :
    (postcomp p E A T).toContinuousLinearMap = A ∘L T.toContinuousLinearMap := (rfl)

/-- Composition on the left multiplies the `p`-summing norm by at most `‖A‖`. -/
theorem norm_postcomp_le (A : F →L[𝕜] G) : ‖postcomp p E A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

variable {D : Type*} [SeminormedAddCommGroup D] [NormedSpace 𝕜 D]

variable (F p) in
/-- Composition on the right with a bounded operator, as a bounded linear map
`Πₚ(E, F) → Πₚ(D, F)` of norm at most `‖B‖`. -/
def precomp (B : D →L[𝕜] E) : AbsolutelySumming 𝕜 p E F →L[𝕜] AbsolutelySumming 𝕜 p D F :=
  LinearMap.mkContinuous
    { toFun T := mk' (comp_right_mem_absolutelySummingOperators T.toContinuousLinearMap_mem B)
      map_add' _ _ := OperatorGauge.Carrier.ext (by simp [ContinuousLinearMap.add_comp])
      map_smul' _ _ := OperatorGauge.Carrier.ext (by simp) }
    ‖B‖ fun T ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm, ofReal_norm, ofReal_norm, enorm_eq_summingENorm, enorm_eq_summingENorm,
      mul_comm]
    exact ContinuousLinearMap.summingENorm_comp_right_le _ B

/-- The operator underlying `precomp p F B T` is the composite `T ∘L B`. -/
@[simp]
theorem toContinuousLinearMap_precomp (B : D →L[𝕜] E) (T : AbsolutelySumming 𝕜 p E F) :
    (precomp p F B T).toContinuousLinearMap = T.toContinuousLinearMap ∘L B := (rfl)

/-- Composition on the right multiplies the `p`-summing norm by at most `‖B‖`. -/
theorem norm_precomp_le (B : D →L[𝕜] E) : ‖precomp p F B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _

end AbsolutelySumming

end Ideal

section IdealRCLike

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {E F : Type*}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace AbsolutelySumming

variable (𝕜 E F) in
/-- The inclusion `Πₚ(E, F) → Π_q(E, F)` for `p ≤ q`, as a contraction. -/
def inclusion {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q) :
    AbsolutelySumming 𝕜 p E F →L[𝕜] AbsolutelySumming 𝕜 q E F :=
  LinearMap.mkContinuous
    { toFun T := mk' (absolutelySummingOperators_le_of_exponent_le hpq T.toContinuousLinearMap_mem)
      map_add' _ _ := OperatorGauge.Carrier.ext (by simp)
      map_smul' _ _ := OperatorGauge.Carrier.ext (by simp) } 1 fun T ↦ by
    -- Rewriting the underlying operator explicitly keeps the kernel from comparing the gauges
    -- of the two exponents, which are not definitionally equal.
    rw [one_mul, norm_def, norm_def, LinearMap.coe_mk, AddHom.coe_mk, toContinuousLinearMap_mk']
    exact ENNReal.toReal_mono T.toContinuousLinearMap_mem.ne
      (ContinuousLinearMap.summingENorm_le_summingENorm_of_exponent_le hpq _)

/-- The operator underlying `inclusion 𝕜 E F hpq T` is the operator underlying `T`. -/
@[simp]
theorem toContinuousLinearMap_inclusion {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (T : AbsolutelySumming 𝕜 p E F) :
    (inclusion 𝕜 E F hpq T).toContinuousLinearMap = T.toContinuousLinearMap :=
  toContinuousLinearMap_mk' (absolutelySummingOperators_le_of_exponent_le hpq
    T.toContinuousLinearMap_mem)

/-- The inclusion `Πₚ(E, F) → Π_q(E, F)` is a contraction. -/
theorem norm_inclusion_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ‖inclusion 𝕜 E F hpq‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end AbsolutelySumming

end IdealRCLike

end TauCeti

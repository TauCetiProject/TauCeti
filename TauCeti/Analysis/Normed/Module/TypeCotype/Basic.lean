/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison
public import TauCeti.Probability.RandomSums.MomentBound.Basic

/-!
# Optimal type and cotype constants at a prescribed moment

For a coefficient law `ν`, `TypeCotype.typeAt E ν p s n` and
`TypeCotype.cotypeAt E ν q s n` are the best constants in the type and cotype
inequalities for `n` vectors. Their suprema over lengths are `TypeCotype.tau` and
`TypeCotype.cot`. The sequence exponent and the probability moment are independent;
in particular the moment may be infinity.

The type constants satisfy their defining inequalities even when infinite.
For cotype, finiteness of the scalar moment is essential: a zero constant cannot
serve as an admissible multiplier for an infinite random norm. Under `MemLp id s ν`
every finite optimal cotype constant is admissible too. Neither completeness of `E` nor
symmetry of the coefficient law is needed. At length one, on a nonzero space and for a positive
sequence exponent, the constants are the scalar moment `eLpNorm id s ν` and its reciprocal, for
every coefficient law; this gives the trivial lower bounds in the same generality.

At matching sequence and random exponents, decreasing the type exponent or increasing the
cotype exponent cannot increase the optimal constant. A uniform comparison of random moments
transports optimal type and cotype constants with the same multiplier, in opposite directions.
Type transport allows zero multipliers; cotype transport requires a finite nonzero multiplier.
The coefficient laws may live on different scalar fields acting on the same space.
For real or complex coefficients, an admissible `TauCeti.MomentBound` supplies this
comparison directly, at arbitrary extended random moments; cotype transport requires `K ≠ 0`.

The supremum-of-ratios construction parallels `ContinuousLinearMap.summingENorm` for absolutely
summing operators. The definitions and their finite-test API adapt an earlier formalization by
Emiel Lorist in Tau Ceti pull request 61691.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 54–56.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The best type constant for `n` vectors, with sequence exponent `p` and moment `s`. -/
def typeAt (ν : Measure 𝕜) (p s : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ⨆ x : Fin n → E, lawNorm ν s x / ENNReal.ofReal ‖WithLp.toLp p x‖

/-- The best cotype constant for `n` vectors, with sequence exponent `q` and moment `s`. -/
def cotypeAt (ν : Measure 𝕜) (q s : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ⨆ x : Fin n → E, ENNReal.ofReal ‖WithLp.toLp q x‖ / lawNorm ν s x

/-- The optimal type constant, uniform over the length of the finite tuple. -/
def tau (ν : Measure 𝕜) (p s : ℝ≥0∞) : ℝ≥0∞ := ⨆ n, typeAt E ν p s n

/-- The optimal cotype constant, uniform over the length of the finite tuple. -/
def cot (ν : Measure 𝕜) (q s : ℝ≥0∞) : ℝ≥0∞ := ⨆ n, cotypeAt E ν q s n

variable {E} {ν : Measure 𝕜} {p q r s t C : ℝ≥0∞} {n : ℕ}

/-- The ratio formula for the fixed-length type constant. -/
theorem typeAt_def : typeAt E ν p s n =
    ⨆ x : Fin n → E, lawNorm ν s x / ENNReal.ofReal ‖WithLp.toLp p x‖ := (rfl)

/-- The ratio formula for the fixed-length cotype constant. -/
theorem cotypeAt_def : cotypeAt E ν q s n =
    ⨆ x : Fin n → E, ENNReal.ofReal ‖WithLp.toLp q x‖ / lawNorm ν s x := (rfl)

/-- The uniform type constant is the supremum of its fixed-length constants. -/
theorem tau_def : tau E ν p s = ⨆ n, typeAt E ν p s n := (rfl)

/-- The uniform cotype constant is the supremum of its fixed-length constants. -/
theorem cot_def : cot E ν q s = ⨆ n, cotypeAt E ν q s n := (rfl)

/-- Each finite tuple's ratio bounds the fixed-length type constant from below. -/
theorem div_le_typeAt (x : Fin n → E) :
    lawNorm ν s x / ENNReal.ofReal ‖WithLp.toLp p x‖ ≤ typeAt E ν p s n := by
  rw [typeAt_def]
  exact le_iSup (fun y : Fin n → E ↦ lawNorm ν s y / ENNReal.ofReal ‖WithLp.toLp p y‖) x

/-- Each finite tuple's ratio bounds the fixed-length cotype constant from below. -/
theorem div_le_cotypeAt (x : Fin n → E) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ / lawNorm ν s x ≤ cotypeAt E ν q s n := by
  rw [cotypeAt_def]
  exact le_iSup (fun y : Fin n → E ↦ ENNReal.ofReal ‖WithLp.toLp q y‖ / lawNorm ν s y) x

/-- Every length contributes a lower bound to the uniform type constant. -/
theorem typeAt_le_tau (n : ℕ) : typeAt E ν p s n ≤ tau E ν p s := le_iSup _ n

/-- Every length contributes a lower bound to the uniform cotype constant. -/
theorem cotypeAt_le_cot (n : ℕ) : cotypeAt E ν q s n ≤ cot E ν q s := le_iSup _ n

/-- There is no type contribution at length zero. -/
@[simp]
theorem typeAt_zero : typeAt E ν p s 0 = 0 := by simp [typeAt_def]

/-- There is no cotype contribution at length zero. -/
@[simp]
theorem cotypeAt_zero : cotypeAt E ν q s 0 = 0 := by
  have h (x : Fin 0 → E) : ‖WithLp.toLp q x‖ = 0 :=
    PiLp.norm_eq_zero_iff.mpr (by simp [Subsingleton.elim x 0])
  simp [cotypeAt_def, h]

/-- The fixed-length type constant bounds exactly the finite-tuple tests.
This includes infinite multipliers. -/
theorem typeAt_le_iff : typeAt E ν p s n ≤ C ↔
    ∀ x : Fin n → E, lawNorm ν s x ≤ C * ENNReal.ofReal ‖WithLp.toLp p x‖ := by
  rw [typeAt_def, iSup_le_iff]
  apply forall_congr'
  intro x
  by_cases hx : ENNReal.ofReal ‖WithLp.toLp p x‖ = 0
  · have hx0 : x = 0 := by
      simpa using PiLp.norm_eq_zero_iff.mp
        ((ENNReal.ofReal_eq_zero.mp hx).antisymm (PiLp.norm_nonneg' _))
    simp [hx0]
  · exact ENNReal.div_le_iff_le_mul (Or.inl hx) (Or.inl ENNReal.ofReal_ne_top)

/-- The uniform type constant is bounded exactly when every finite tuple passes the test. -/
theorem tau_le_iff : tau E ν p s ≤ C ↔
    ∀ (n : ℕ) (x : Fin n → E), lawNorm ν s x ≤ C * ENNReal.ofReal ‖WithLp.toLp p x‖ := by
  simp only [tau_def, iSup_le_iff, typeAt_le_iff]

/-- The optimal fixed-length type constant is an admissible multiplier. -/
theorem lawNorm_le_typeAt_mul (x : Fin n → E) :
    lawNorm ν s x ≤ typeAt E ν p s n * ENNReal.ofReal ‖WithLp.toLp p x‖ :=
  typeAt_le_iff.mp le_rfl x

/-- The optimal uniform type constant is an admissible multiplier. -/
theorem lawNorm_le_tau_mul (x : Fin n → E) :
    lawNorm ν s x ≤ tau E ν p s * ENNReal.ofReal ‖WithLp.toLp p x‖ :=
  tau_le_iff.mp le_rfl n x

/-- With a finite scalar moment, fixed-length cotype is bounded by a finite proposed multiplier
exactly when every finite tuple passes its test. -/
theorem _root_.MeasureTheory.MemLp.cotypeAt_le_iff [IsProbabilityMeasure ν]
    (hν : MemLp id s ν) (hC : C ≠ ∞) : cotypeAt E ν q s n ≤ C ↔
    ∀ x : Fin n → E, ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ C * lawNorm ν s x := by
  rw [cotypeAt_def, iSup_le_iff]
  exact forall_congr' fun x ↦ ENNReal.div_le_iff_le_mul
    (Or.inr hC) (Or.inl (hν.lawNorm_ne_top x))

/-- With a finite scalar moment, uniform cotype is bounded by a finite proposed multiplier
exactly when every finite tuple passes its test. -/
theorem _root_.MeasureTheory.MemLp.cot_le_iff [IsProbabilityMeasure ν]
    (hν : MemLp id s ν) (hC : C ≠ ∞) : cot E ν q s ≤ C ↔
    ∀ (n : ℕ) (x : Fin n → E), ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ C * lawNorm ν s x := by
  simp only [cot_def, iSup_le_iff, hν.cotypeAt_le_iff hC]

/-- A finite scalar moment makes every finite optimal fixed-length cotype multiplier admissible. -/
theorem _root_.MeasureTheory.MemLp.ofReal_norm_toLp_le_cotypeAt_mul [IsProbabilityMeasure ν]
    (hν : MemLp id s ν) (hC : cotypeAt E ν q s n ≠ ∞) (x : Fin n → E) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ cotypeAt E ν q s n * lawNorm ν s x :=
  (hν.cotypeAt_le_iff hC).mp le_rfl x

/-- A finite scalar moment makes every finite optimal uniform cotype multiplier admissible. -/
theorem _root_.MeasureTheory.MemLp.ofReal_norm_toLp_le_cot_mul [IsProbabilityMeasure ν]
    (hν : MemLp id s ν) (hC : cot E ν q s ≠ ∞) (x : Fin n → E) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ cot E ν q s * lawNorm ν s x :=
  (hν.cot_le_iff hC).mp le_rfl n x

/-- To bound `T` by a multiple of the uniform cotype constant, it suffices to prove the bound for
every finite number above that constant, if the other factors are nonzero. The cotype constant may
be infinite. -/
theorem le_mul_cot_mul_of_forall {k T U : ℝ≥0∞} (hk : k ≠ 0) (hU : U ≠ 0)
    (h : ∀ C : ℝ≥0, cot E ν q s ≤ C → T ≤ k * C * U) : T ≤ k * cot E ν q s * U := by
  rcases eq_or_ne (cot E ν q s) ∞ with hC | hC
  · rw [hC, ENNReal.mul_top hk, ENNReal.top_mul hU]
    exact le_top
  · simpa only [ENNReal.coe_toNNReal hC] using h _ (ENNReal.coe_toNNReal hC).ge

/-- All fixed-length type constants vanish on the zero space. -/
@[simp]
theorem typeAt_of_subsingleton [Subsingleton E] : typeAt E ν p s n = 0 := by
  have hx (x : Fin n → E) : x = 0 := Subsingleton.elim _ _
  simp [typeAt_def, hx]

/-- All fixed-length cotype constants vanish on the zero space. -/
@[simp]
theorem cotypeAt_of_subsingleton [Subsingleton E] : cotypeAt E ν q s n = 0 := by
  have hx (x : Fin n → E) : x = 0 := Subsingleton.elim _ _
  have hnorm (x : Fin n → E) : ‖WithLp.toLp q x‖ = 0 :=
    PiLp.norm_eq_zero_iff.mpr (by simp [hx x])
  simp [cotypeAt_def, hnorm, hx]

/-- The uniform type constant of the zero space is zero. -/
@[simp]
theorem tau_of_subsingleton [Subsingleton E] : tau E ν p s = 0 := by simp [tau_def]

/-- The uniform cotype constant of the zero space is zero. -/
@[simp]
theorem cot_of_subsingleton [Subsingleton E] : cot E ν q s = 0 := by simp [cot_def]

/-- Decreasing the sequence exponent to a positive value cannot increase a fixed-moment
type constant. -/
theorem typeAt_mono_sequence_exponent (hr : r ≠ 0) (hrp : r ≤ p) :
    typeAt E ν r s n ≤ typeAt E ν p s n := by
  apply iSup_le
  intro x
  apply le_trans (ENNReal.div_le_div_left ?_ _)
    (div_le_typeAt x)
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_toLp_ofLp_le_of_le (WithLp.toLp r x) hr hrp)

/-- Increasing a positive sequence exponent cannot increase a fixed-moment cotype constant. -/
theorem cotypeAt_anti_sequence_exponent (hq : q ≠ 0) (hqr : q ≤ r) :
    cotypeAt E ν r s n ≤ cotypeAt E ν q s n := by
  apply iSup_le
  intro x
  apply le_trans (ENNReal.div_le_div_right ?_ _)
    (div_le_cotypeAt x)
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_toLp_ofLp_le_of_le (WithLp.toLp q x) hq hqr)

/-- The uniform type constant is monotone in positive sequence exponents at a fixed moment. -/
theorem tau_mono_sequence_exponent (hr : r ≠ 0) (hrp : r ≤ p) :
    tau E ν r s ≤ tau E ν p s :=
  iSup_mono fun _ ↦ typeAt_mono_sequence_exponent hr hrp

/-- The uniform cotype constant is antitone in positive sequence exponents at a fixed moment. -/
theorem cot_anti_sequence_exponent (hq : q ≠ 0) (hqr : q ≤ r) :
    cot E ν r s ≤ cot E ν q s :=
  iSup_mono fun _ ↦ cotypeAt_anti_sequence_exponent hq hqr

/-- Increasing the probability moment increases the fixed-length type constant. -/
theorem typeAt_mono_moment [IsProbabilityMeasure ν] (hst : s ≤ t) :
    typeAt E ν p s n ≤ typeAt E ν p t n :=
  iSup_mono fun x ↦ ENNReal.div_le_div_right (lawNorm_mono_exponent hst x) _

/-- Increasing the probability moment decreases the fixed-length cotype constant. -/
theorem cotypeAt_anti_moment [IsProbabilityMeasure ν] (hst : s ≤ t) :
    cotypeAt E ν q t n ≤ cotypeAt E ν q s n :=
  iSup_mono fun x ↦ ENNReal.div_le_div_left (lawNorm_mono_exponent hst x) _

/-- Increasing the probability moment increases the uniform type constant. -/
theorem tau_mono_moment [IsProbabilityMeasure ν] (hst : s ≤ t) :
    tau E ν p s ≤ tau E ν p t := iSup_mono fun _ ↦ typeAt_mono_moment hst

/-- Increasing the probability moment decreases the uniform cotype constant. -/
theorem cot_anti_moment [IsProbabilityMeasure ν] (hst : s ≤ t) :
    cot E ν q t ≤ cot E ν q s := iSup_mono fun _ ↦ cotypeAt_anti_moment hst

/-- Decreasing a positive matched exponent cannot increase a fixed-length type constant. -/
theorem typeAt_mono_matched_exponent [IsProbabilityMeasure ν] (hr : r ≠ 0) (hrp : r ≤ p) :
    typeAt E ν r r n ≤ typeAt E ν p p n :=
  (typeAt_mono_moment hrp).trans (typeAt_mono_sequence_exponent hr hrp)

/-- Increasing a positive matched exponent cannot increase a fixed-length cotype constant. -/
theorem cotypeAt_anti_matched_exponent [IsProbabilityMeasure ν] (hq : q ≠ 0) (hqr : q ≤ r) :
    cotypeAt E ν r r n ≤ cotypeAt E ν q q n :=
  (cotypeAt_anti_moment hqr).trans (cotypeAt_anti_sequence_exponent hq hqr)

/-- Decreasing a positive matched exponent cannot increase the uniform type constant. -/
theorem tau_mono_matched_exponent [IsProbabilityMeasure ν] (hr : r ≠ 0) (hrp : r ≤ p) :
    tau E ν r r ≤ tau E ν p p :=
  (tau_mono_moment hrp).trans (tau_mono_sequence_exponent hr hrp)

/-- Increasing a positive matched exponent cannot increase the uniform cotype constant. -/
theorem cot_anti_matched_exponent [IsProbabilityMeasure ν] (hq : q ≠ 0) (hqr : q ≤ r) :
    cot E ν r r ≤ cot E ν q q :=
  (cot_anti_moment hqr).trans (cot_anti_sequence_exponent hq hqr)

section Comparison

variable {𝕜' : Type*} [NormedField 𝕜'] [MeasurableSpace 𝕜'] [NormedSpace 𝕜' E] {μ : Measure 𝕜'}

/-- A comparison of random moments transports a fixed-length optimal type constant
with the same multiplier. No finiteness of the moments or the multiplier is required. -/
theorem typeAt_le_mul_of_lawNorm_le
    (h : ∀ x : Fin n → E, lawNorm μ t x ≤ C * lawNorm ν s x) :
    typeAt E μ p t n ≤ C * typeAt E ν p s n := by
  rw [typeAt_def]
  refine iSup_le fun x ↦ ?_
  calc
    _ ≤ (C * lawNorm ν s x) / ENNReal.ofReal ‖WithLp.toLp p x‖ :=
      ENNReal.div_le_div_right (h x) _
    _ = C * (lawNorm ν s x / ENNReal.ofReal ‖WithLp.toLp p x‖) := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul' le_rfl (div_le_typeAt x)

/-- A comparison of random moments transports a fixed-length optimal cotype constant
in the reverse direction, with the same finite positive multiplier. The random norms
themselves may be infinite. -/
theorem cotypeAt_le_mul_of_lawNorm_le (hC₀ : C ≠ 0) (hC : C ≠ ∞)
    (h : ∀ x : Fin n → E, lawNorm μ t x ≤ C * lawNorm ν s x) :
    cotypeAt E ν q s n ≤ C * cotypeAt E μ q t n := by
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ?_
  calc
    _ = (C * ENNReal.ofReal ‖WithLp.toLp q x‖) / (C * lawNorm ν s x) :=
      (ENNReal.mul_div_mul_left _ _ hC₀ hC).symm
    _ ≤ (C * ENNReal.ofReal ‖WithLp.toLp q x‖) / lawNorm μ t x :=
      ENNReal.div_le_div_left (h x) _
    _ = C * (ENNReal.ofReal ‖WithLp.toLp q x‖ / lawNorm μ t x) := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul' le_rfl (div_le_cotypeAt x)

/-- A moment comparison uniform over finite families transports the uniform type constant. -/
theorem tau_le_mul_of_lawNorm_le
    (h : ∀ (n : ℕ) (x : Fin n → E), lawNorm μ t x ≤ C * lawNorm ν s x) :
    tau E μ p t ≤ C * tau E ν p s := by
  rw [tau_def]
  exact iSup_le fun n ↦ (typeAt_le_mul_of_lawNorm_le (h n)).trans
    (mul_le_mul' le_rfl (typeAt_le_tau n))

/-- A moment comparison uniform over finite families transports the uniform cotype constant
in the reverse direction, with the same finite positive multiplier. -/
theorem cot_le_mul_of_lawNorm_le (hC₀ : C ≠ 0) (hC : C ≠ ∞)
    (h : ∀ (n : ℕ) (x : Fin n → E), lawNorm μ t x ≤ C * lawNorm ν s x) :
    cot E ν q s ≤ C * cot E μ q t := by
  rw [cot_def]
  exact iSup_le fun n ↦ (cotypeAt_le_mul_of_lawNorm_le hC₀ hC (h n)).trans
    (mul_le_mul' le_rfl (cotypeAt_le_cot n))

end Comparison

section MomentBound

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ν : Measure 𝕜} {K : ℝ≥0}

/-- An admissible moment multiplier transports a fixed-length type constant with the
same multiplier, without changing the sequence exponent. -/
theorem typeAt_le_mul_of_momentBound (hK : MomentBound ν E t s K) :
    typeAt E ν p t n ≤ K * typeAt E ν p s n := by
  apply typeAt_le_mul_of_lawNorm_le
  intro x
  exact momentBound_iff_forall_lawNorm_le.1 hK n x

/-- A positive admissible moment multiplier transports a fixed-length cotype constant
in the reverse direction, without changing the sequence exponent. -/
theorem cotypeAt_le_mul_of_momentBound (hK₀ : K ≠ 0) (hK : MomentBound ν E t s K) :
    cotypeAt E ν q s n ≤ K * cotypeAt E ν q t n := by
  apply cotypeAt_le_mul_of_lawNorm_le (by exact_mod_cast hK₀) ENNReal.coe_ne_top
  intro x
  exact momentBound_iff_forall_lawNorm_le.1 hK n x

/-- An admissible moment multiplier transports the uniform type constant with the
same multiplier, at arbitrary extended random moments. -/
theorem tau_le_mul_of_momentBound (hK : MomentBound ν E t s K) :
    tau E ν p t ≤ K * tau E ν p s := by
  apply tau_le_mul_of_lawNorm_le
  intro n x
  exact momentBound_iff_forall_lawNorm_le.1 hK n x

/-- A positive admissible moment multiplier transports the uniform cotype constant
in the reverse direction, at arbitrary extended random moments. -/
theorem cot_le_mul_of_momentBound (hK₀ : K ≠ 0) (hK : MomentBound ν E t s K) :
    cot E ν q s ≤ K * cot E ν q t := by
  apply cot_le_mul_of_lawNorm_le (by exact_mod_cast hK₀) ENNReal.coe_ne_top
  intro n x
  exact momentBound_iff_forall_lawNorm_le.1 hK n x

end MomentBound

section Single

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]

private theorem iSup_length_one (hp : p ≠ 0) (f : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) :
    (⨆ x : Fin 1 → E, f (lawNorm ν s x) (ENNReal.ofReal ‖WithLp.toLp p x‖)) =
      ⨆ y : E, f (eLpNorm id s ν * ‖y‖ₑ) ‖y‖ₑ := by
  rw [← (Equiv.funUnique (Fin 1) E).symm.iSup_comp]
  simp_rw [Equiv.funUnique_symm_apply, aestronglyMeasurable_id.lawNorm_of_subsingleton (0 : Fin 1),
    ← PiLp.norm_apply_eq_norm (p := p) hp
      _ (0 : Fin 1), ofReal_norm]
  simp only [uniqueElim_const]

/-- At length one and a positive sequence exponent, the type constant is the scalar moment
on a nonzero space. -/
@[simp]
theorem typeAt_one [Nontrivial E] (hp : p ≠ 0) : typeAt E ν p s 1 = eLpNorm id s ν := by
  rw [typeAt_def, iSup_length_one hp]
  apply le_antisymm
  · exact iSup_le fun _ ↦ ENNReal.div_le_of_le_mul le_rfl
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hb : ‖x‖ₑ ≠ 0 := by simpa using hx
    simpa [ENNReal.mul_div_cancel_right hb eNorm_ne_top] using
      le_iSup (fun y : E ↦ eLpNorm id s ν * ‖y‖ₑ / ‖y‖ₑ) x

/-- At length one and a positive sequence exponent on a nonzero space, the cotype constant
is the reciprocal scalar moment.
This includes zero and infinite scalar moments. -/
@[simp]
theorem cotypeAt_one [Nontrivial E] (hq : q ≠ 0) :
    cotypeAt E ν q s 1 = (eLpNorm id s ν)⁻¹ := by
  rw [cotypeAt_def, iSup_length_one hq (f := fun a b ↦ b / a)]
  have key (y : E) (hy : ‖y‖ₑ ≠ 0) :
      ‖y‖ₑ / (eLpNorm id s ν * ‖y‖ₑ) = (eLpNorm id s ν)⁻¹ := by
    calc
      _ = (1 * ‖y‖ₑ) / (eLpNorm id s ν * ‖y‖ₑ) := by rw [one_mul]
      _ = 1 / eLpNorm id s ν := ENNReal.mul_div_mul_right 1 _ hy eNorm_ne_top
      _ = _ := one_div _
  apply le_antisymm
  · apply iSup_le
    intro x
    by_cases hb : ‖x‖ₑ = 0
    · simp [hb]
    · exact le_of_eq (key x hb)
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hb : ‖x‖ₑ ≠ 0 := by simpa using hx
    exact (key x hb).symm.le.trans
      (le_iSup (fun y : E ↦ ‖y‖ₑ / (eLpNorm id s ν * ‖y‖ₑ)) x)

/-- On a nonzero space with positive sequence exponent, the scalar moment `eLpNorm id s ν` is a
lower bound for the uniform type constant. -/
theorem eLpNorm_le_tau [Nontrivial E] (hp : p ≠ 0) : eLpNorm id s ν ≤ tau E ν p s := by
  simpa [typeAt_one hp] using typeAt_le_tau (E := E) (ν := ν) (p := p) (s := s) 1

/-- On a nonzero space with positive sequence exponent, the reciprocal scalar moment
`(eLpNorm id s ν)⁻¹` is a lower bound for the uniform cotype constant. -/
theorem inv_eLpNorm_le_cot [Nontrivial E] (hq : q ≠ 0) : (eLpNorm id s ν)⁻¹ ≤ cot E ν q s := by
  simpa [cotypeAt_one hq] using cotypeAt_le_cot (E := E) (ν := ν) (q := q) (s := s) 1

end Single

end TauCeti.TypeCotype

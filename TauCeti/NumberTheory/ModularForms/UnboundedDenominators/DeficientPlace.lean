/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.RationalCuspidal
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-!
# Deficient places of rational cuspidal expansions

`FinitePlaceCoefficientUnbounded` and `InfinitePlaceCoefficientUnbounded` are the two
coefficient-growth conditions of Calegari–Dimitrov–Tang, §7.4.8 (pp. 694–695): unboundedness at
a normalized finite absolute value, and violation of the weight-`k` archimedean threshold
`m ^ ((k - 1) / 2 + epsilon)` at the usual infinite place, which is applied exactly once and
never squared.  Both take a coefficient power series, so a positive period change is
`PowerSeries.expand` and a scalar multiple is `PowerSeries.C c * a`.

`FiniteDeficiencyWitness` and `InfiniteDeficiencyWitness` bundle an actual form, its rational
cuspidal expansion, a coordinate and the growth condition, with transports for period change
and nonzero scalars, and, for the finite place, for a field embedding with a power
normalization, and, for the infinite place, along a field embedding to a place above the given
one; `IsFiniteDeficient` and `IsInfiniteDeficient` are their existential forms.  No
congruence-kernel classification or coefficient bound is assumed.

## Main declarations

* `TauCeti.FinitePlaceCoefficientUnbounded` and `TauCeti.InfinitePlaceCoefficientUnbounded`:
  the two coefficient-growth conditions, with their defining `iff` lemmas and their `expand`
  and `const_mul` transports, the finite-place field-embedding transport `map_of_pow_eq` with
  its power normalization, and the infinite-place transport `map` to a place above the given
  one.
* `TauCeti.FiniteDeficiencyWitness` and `TauCeti.InfiniteDeficiencyWitness`: the bundled
  witnesses, with `natMulPeriod`, `smul` and their `@[simp]` field equations, `mapOfPowEq` for
  the finite witness and `map` for the infinite one.
* `TauCeti.IsFiniteDeficient` and `TauCeti.IsInfiniteDeficient`: the existential forms.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), 627–702, doi:10.1090/jams/1053, arXiv:2109.09040.
-/

public noncomputable section

open Complex Filter Function Matrix ModularGroup NumberField Set Topology UpperHalfPlane
open scoped MatrixGroups ModularForm Manifold

namespace TauCeti

/-! ## Deficient-place witnesses -/

/-- A coefficient sequence is unbounded at a finite place, as in Calegari–Dimitrov–Tang,
§7.4.8 (pp. 694–695). -/
def FinitePlaceCoefficientUnbounded {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (a : PowerSeries K) : Prop :=
  ∀ C : ℝ, ∃ m : ℕ, 0 < m ∧ C < v (a.coeff m)

/-- A finite-place coefficient sequence is unbounded exactly when its positive-index norms are
unbounded. -/
theorem finitePlaceCoefficientUnbounded_iff {K : Type*} [Field K] [NumberField K]
    {v : FinitePlace K} {a : PowerSeries K} :
    FinitePlaceCoefficientUnbounded v a ↔ ∀ C : ℝ, ∃ m : ℕ, 0 < m ∧ C < v (a.coeff m) :=
  Iff.rfl

/-- A positive period change preserves finite-place unboundedness: the original coefficients
remain on the subsequence `r * m`. -/
theorem FinitePlaceCoefficientUnbounded.expand {K : Type*} [Field K] [NumberField K]
    {v : FinitePlace K} {a : PowerSeries K} (ha : FinitePlaceCoefficientUnbounded v a)
    {r : ℕ} (hr : 0 < r) :
    FinitePlaceCoefficientUnbounded v (PowerSeries.expand r hr.ne' a) := by
  intro C
  obtain ⟨m, hm, hCm⟩ := ha C
  refine ⟨r * m, Nat.mul_pos hr hm, ?_⟩
  rw [PowerSeries.coeff_expand_mul]
  exact hCm

/-- A positive period change preserves and reflects finite-place coefficient unboundedness. -/
theorem FinitePlaceCoefficientUnbounded.expand_iff {K : Type*} [Field K] [NumberField K]
    {v : FinitePlace K} {a : PowerSeries K} {r : ℕ} (hr : 0 < r) :
    FinitePlaceCoefficientUnbounded v (PowerSeries.expand r hr.ne' a) ↔
      FinitePlaceCoefficientUnbounded v a := by
  refine ⟨?_, fun ha ↦ ha.expand hr⟩
  intro ha C
  obtain ⟨n, hn, hCn⟩ := ha (max C 0)
  have hdiv : r ∣ n := by
    by_contra hnd
    rw [PowerSeries.coeff_expand_of_not_dvd r hr.ne' a hnd] at hCn
    simpa using (lt_of_le_of_lt (le_max_right C 0) hCn)
  obtain ⟨m, rfl⟩ := hdiv
  refine ⟨m, Nat.pos_of_mul_pos_left hn, ?_⟩
  rw [PowerSeries.coeff_expand_mul] at hCn
  exact (le_max_left C 0).trans_lt hCn

/-- Multiplication by a nonzero field element preserves finite-place coefficient
unboundedness. -/
theorem FinitePlaceCoefficientUnbounded.const_mul {K : Type*} [Field K] [NumberField K]
    {v : FinitePlace K} {a : PowerSeries K} (ha : FinitePlaceCoefficientUnbounded v a)
    {c : K} (hc : c ≠ 0) :
    FinitePlaceCoefficientUnbounded v (PowerSeries.C c * a) := by
  intro C
  have hvc : 0 < v c := FinitePlace.pos_iff.mpr hc
  obtain ⟨m, hm, hCm⟩ := ha (C / v c)
  refine ⟨m, hm, ?_⟩
  rw [PowerSeries.coeff_C_mul, map_mul]
  simpa [mul_comm] using (div_lt_iff₀ hvc).mp hCm

/-- Multiplication by a nonzero field element preserves and reflects finite-place coefficient
unboundedness. -/
theorem FinitePlaceCoefficientUnbounded.const_mul_iff
    {K : Type*} [Field K] [NumberField K] {v : FinitePlace K} {a : PowerSeries K}
    {c : K} (hc : c ≠ 0) :
    FinitePlaceCoefficientUnbounded v (PowerSeries.C c * a) ↔
      FinitePlaceCoefficientUnbounded v a := by
  refine ⟨?_, fun ha ↦ ha.const_mul hc⟩
  intro ha C
  have hvc : 0 < v c := FinitePlace.pos_iff.mpr hc
  obtain ⟨m, hm, hCm⟩ := ha (v c * C)
  refine ⟨m, hm, ?_⟩
  rw [PowerSeries.coeff_C_mul, map_mul] at hCm
  exact lt_of_mul_lt_mul_left (by simpa [mul_assoc] using hCm) hvc.le

/-- A finite-place unbounded sequence transports along a field embedding when a supplied power
normalization identifies the new norm of `phi x` with the `e`-th power of the old norm of `x`.
The normalization at zero forces the exponent to be positive. -/
theorem FinitePlaceCoefficientUnbounded.map_of_pow_eq
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    {v : FinitePlace K} {w : FinitePlace L} (phi : K →+* L) {a : PowerSeries K}
    (ha : FinitePlaceCoefficientUnbounded v a) {e : ℕ}
    (hnorm : ∀ x, w (phi x) = (v x) ^ e) :
    FinitePlaceCoefficientUnbounded w (a.map phi) := by
  have he : 0 < e := by
    by_contra he
    have he0 : e = 0 := Nat.eq_zero_of_not_pos he
    simpa [he0] using hnorm 0
  intro C
  obtain ⟨m, hm, hCm⟩ := ha (max C 1)
  refine ⟨m, hm, ?_⟩
  rw [PowerSeries.coeff_map, hnorm]
  exact (lt_of_le_of_lt (le_max_left C 1) hCm).trans_le
    (le_self_pow₀ (le_of_lt ((le_max_right C 1).trans_lt hCm)) he.ne')

/-- A coefficient sequence violates the weight-`k` archimedean threshold at the usual absolute
value `v`, as in Calegari–Dimitrov–Tang, §7.4.8 (pp. 694–695). The place is applied exactly once;
this is not the square of its modulus. -/
def InfinitePlaceCoefficientUnbounded {K : Type*} [Field K]
    (v : InfinitePlace K) (k : ℤ) (epsilon : ℝ) (a : PowerSeries K) : Prop :=
  0 < epsilon ∧ ∀ C : ℝ, ∃ m : ℕ, 0 < m ∧
    C * (m : ℝ) ^ (((k : ℝ) - 1) / 2 + epsilon) < v (a.coeff m)

/-- An infinite-place coefficient sequence has excess growth exactly when its normalized
positive-index norms are unbounded and the exponent increment is positive. -/
theorem infinitePlaceCoefficientUnbounded_iff {K : Type*} [Field K]
    {v : InfinitePlace K} {k : ℤ} {epsilon : ℝ} {a : PowerSeries K} :
    InfinitePlaceCoefficientUnbounded v k epsilon a ↔
      0 < epsilon ∧ ∀ C : ℝ, ∃ m : ℕ, 0 < m ∧
        C * (m : ℝ) ^ (((k : ℝ) - 1) / 2 + epsilon) < v (a.coeff m) :=
  Iff.rfl

/-- A positive period change preserves archimedean unboundedness with the same weight and
epsilon. -/
theorem InfinitePlaceCoefficientUnbounded.expand {K : Type*} [Field K]
    {v : InfinitePlace K} {k : ℤ} {epsilon : ℝ} {a : PowerSeries K}
    (ha : InfinitePlaceCoefficientUnbounded v k epsilon a) {r : ℕ} (hr : 0 < r) :
    InfinitePlaceCoefficientUnbounded v k epsilon (PowerSeries.expand r hr.ne' a) := by
  refine ⟨ha.1, fun C ↦ ?_⟩
  let alpha : ℝ := ((k : ℝ) - 1) / 2 + epsilon
  obtain ⟨m, hm, hCm⟩ := ha.2 (C * (r : ℝ) ^ alpha)
  refine ⟨r * m, Nat.mul_pos hr hm, ?_⟩
  rw [PowerSeries.coeff_expand_mul]
  calc
    C * ((r * m : ℕ) : ℝ) ^ alpha =
        (C * (r : ℝ) ^ alpha) * (m : ℝ) ^ alpha := by
          rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
          ring
    _ < v ((a.coeff m)) := hCm

/-- A positive period change preserves and reflects archimedean coefficient unboundedness with
the same weight and positive margin. -/
theorem InfinitePlaceCoefficientUnbounded.expand_iff {K : Type*} [Field K]
    {v : InfinitePlace K} {k : ℤ} {epsilon : ℝ} {a : PowerSeries K}
    {r : ℕ} (hr : 0 < r) :
    InfinitePlaceCoefficientUnbounded v k epsilon (PowerSeries.expand r hr.ne' a) ↔
      InfinitePlaceCoefficientUnbounded v k epsilon a := by
  refine ⟨?_, fun ha ↦ ha.expand hr⟩
  rintro ⟨hepsilon, ha⟩
  refine ⟨hepsilon, fun C ↦ ?_⟩
  let alpha : ℝ := ((k : ℝ) - 1) / 2 + epsilon
  have hrpow : 0 < (r : ℝ) ^ alpha := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨n, hn, hCn⟩ := ha (max C 0 / (r : ℝ) ^ alpha)
  have hdiv : r ∣ n := by
    by_contra hnd
    rw [PowerSeries.coeff_expand_of_not_dvd r hr.ne' a hnd] at hCn
    have hnonneg : 0 ≤ (max C 0 / (r : ℝ) ^ alpha) * (n : ℝ) ^ alpha :=
      mul_nonneg (div_nonneg (le_max_right C 0) hrpow.le) (Real.rpow_nonneg (by positivity) _)
    exact (not_lt_of_ge hnonneg) (by simpa using hCn)
  obtain ⟨m, rfl⟩ := hdiv
  refine ⟨m, Nat.pos_of_mul_pos_left hn, ?_⟩
  rw [PowerSeries.coeff_expand_mul] at hCn
  calc
    C * (m : ℝ) ^ alpha ≤ max C 0 * (m : ℝ) ^ alpha :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (by positivity) _)
    _ = (max C 0 / (r : ℝ) ^ alpha) * ((r * m : ℕ) : ℝ) ^ alpha := by
      rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      field_simp
    _ < v (a.coeff m) := hCn

/-- Multiplication by a nonzero field element preserves archimedean coefficient
unboundedness. -/
theorem InfinitePlaceCoefficientUnbounded.const_mul {K : Type*} [Field K]
    {v : InfinitePlace K} {k : ℤ} {epsilon : ℝ} {a : PowerSeries K}
    (ha : InfinitePlaceCoefficientUnbounded v k epsilon a) {c : K} (hc : c ≠ 0) :
    InfinitePlaceCoefficientUnbounded v k epsilon (PowerSeries.C c * a) := by
  refine ⟨ha.1, fun C ↦ ?_⟩
  have hvc : 0 < v c := InfinitePlace.pos_iff.mpr hc
  obtain ⟨m, hm, hCm⟩ := ha.2 (C / v c)
  refine ⟨m, hm, ?_⟩
  rw [PowerSeries.coeff_C_mul, map_mul]
  calc
    C * (m : ℝ) ^ (((k : ℝ) - 1) / 2 + epsilon) =
        v c * ((C / v c) * (m : ℝ) ^ (((k : ℝ) - 1) / 2 + epsilon)) := by
          field_simp
    _ < v c * v (a.coeff m) := mul_lt_mul_of_pos_left hCm hvc

/-- Multiplication by a nonzero field element preserves and reflects archimedean coefficient
unboundedness with the same weight and positive margin. -/
theorem InfinitePlaceCoefficientUnbounded.const_mul_iff {K : Type*} [Field K]
    {v : InfinitePlace K} {k : ℤ} {epsilon : ℝ} {a : PowerSeries K}
    {c : K} (hc : c ≠ 0) :
    InfinitePlaceCoefficientUnbounded v k epsilon (PowerSeries.C c * a) ↔
      InfinitePlaceCoefficientUnbounded v k epsilon a := by
  refine ⟨?_, fun ha ↦ ha.const_mul hc⟩
  rintro ⟨hepsilon, ha⟩
  refine ⟨hepsilon, fun C ↦ ?_⟩
  have hvc : 0 < v c := InfinitePlace.pos_iff.mpr hc
  obtain ⟨m, hm, hCm⟩ := ha (v c * C)
  refine ⟨m, hm, ?_⟩
  rw [PowerSeries.coeff_C_mul, map_mul] at hCm
  exact lt_of_mul_lt_mul_left (by simpa only [mul_assoc] using hCm) hvc.le

/-- An archimedean unbounded series transports along a field embedding to a place above the
given one: the comparison is an equality of places rather than a power normalization, so the
weight and the margin are unchanged. -/
theorem InfinitePlaceCoefficientUnbounded.map {K L : Type*} [Field K] [Field L]
    {v : InfinitePlace K} {w : InfinitePlace L} (phi : K →+* L) {k : ℤ} {epsilon : ℝ}
    {a : PowerSeries K} (ha : InfinitePlaceCoefficientUnbounded v k epsilon a)
    (hcomap : InfinitePlace.comap w phi = v) :
    InfinitePlaceCoefficientUnbounded w k epsilon (a.map phi) := by
  refine ⟨ha.1, fun C ↦ ?_⟩
  obtain ⟨m, hm, hCm⟩ := ha.2 C
  refine ⟨m, hm, ?_⟩
  rw [PowerSeries.coeff_map, ← InfinitePlace.comap_apply w phi, hcomap]
  exact hCm

/-- A finite-place deficiency witness records an actual form, its native rational cuspidal
expansion, a component, and the unbounded coefficient sequence. -/
structure FiniteDeficiencyWitness {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : SL(2, ℤ) →* Matrix ι ι ℂ) (iota : K →+* ℂ)
    (v : FinitePlace K) where
  /-- The integral weight of the witness. -/
  weight : ℤ
  /-- The vector-valued modular form exhibiting the deficiency. -/
  form : ℍ → ι → ℂ
  isForm : IsVectorValuedForm rho weight form
  /-- The period used by the cuspidal expansion. -/
  period : ℕ
  /-- The coefficients of the cuspidal expansion. -/
  coeff : ι → PowerSeries K
  expansion : HasCuspidalExpansionOver iota form period coeff
  /-- The component whose coefficients are unbounded. -/
  component : ι
  unbounded : FinitePlaceCoefficientUnbounded v (coeff component)

/-- An infinite-place deficiency witness uses the usual infinite-place modulus and the exact
weight threshold `(k - 1) / 2 + epsilon`. -/
structure InfiniteDeficiencyWitness {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : SL(2, ℤ) →* Matrix ι ι ℂ) (iota : K →+* ℂ)
    (v : InfinitePlace K) where
  /-- The integral weight of the witness. -/
  weight : ℤ
  /-- The vector-valued modular form exhibiting the deficiency. -/
  form : ℍ → ι → ℂ
  isForm : IsVectorValuedForm rho weight form
  /-- The period used by the cuspidal expansion. -/
  period : ℕ
  /-- The coefficients of the cuspidal expansion. -/
  coeff : ι → PowerSeries K
  expansion : HasCuspidalExpansionOver iota form period coeff
  /-- The component whose coefficients are unbounded. -/
  component : ι
  /-- The positive margin above the critical growth exponent. -/
  epsilon : ℝ
  unbounded : InfinitePlaceCoefficientUnbounded v weight epsilon (coeff component)

/-- Changing to a positive multiple of the period preserves a finite deficiency witness. -/
def FiniteDeficiencyWitness.natMulPeriod {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho : SL(2, ℤ) →* Matrix ι ι ℂ} {iota : K →+* ℂ}
    {v : FinitePlace K} (w : FiniteDeficiencyWitness rho iota v)
    (r : ℕ) (hr : 0 < r) : FiniteDeficiencyWitness rho iota v where
  weight := w.weight
  form := w.form
  isForm := w.isForm
  period := r * w.period
  coeff := fun j ↦ PowerSeries.expand r hr.ne' (w.coeff j)
  expansion := w.expansion.nat_mul hr
  component := w.component
  unbounded := w.unbounded.expand hr

section FiniteNatMulPeriod

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {rho : SL(2, ℤ) →* Matrix ι ι ℂ} {iota : K →+* ℂ} {v : FinitePlace K}
  (w : FiniteDeficiencyWitness rho iota v) {r : ℕ} (hr : 0 < r)

@[simp]
theorem FiniteDeficiencyWitness.natMulPeriod_weight :
    (w.natMulPeriod r hr).weight = w.weight := (rfl)

@[simp]
theorem FiniteDeficiencyWitness.natMulPeriod_form :
    (w.natMulPeriod r hr).form = w.form := (rfl)

@[simp]
theorem FiniteDeficiencyWitness.natMulPeriod_period :
    (w.natMulPeriod r hr).period = r * w.period := (rfl)

@[simp]
theorem FiniteDeficiencyWitness.natMulPeriod_coeff :
    (w.natMulPeriod r hr).coeff = fun j ↦ PowerSeries.expand r hr.ne' (w.coeff j) := (rfl)

@[simp]
theorem FiniteDeficiencyWitness.natMulPeriod_component :
    (w.natMulPeriod r hr).component = w.component := (rfl)

end FiniteNatMulPeriod

/-- Changing to a positive multiple of the period preserves an infinite deficiency witness,
with the same usual infinite-place modulus and the same epsilon. -/
def InfiniteDeficiencyWitness.natMulPeriod {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho : SL(2, ℤ) →* Matrix ι ι ℂ} {iota : K →+* ℂ}
    {v : InfinitePlace K} (w : InfiniteDeficiencyWitness rho iota v)
    (r : ℕ) (hr : 0 < r) : InfiniteDeficiencyWitness rho iota v where
  weight := w.weight
  form := w.form
  isForm := w.isForm
  period := r * w.period
  coeff := fun j ↦ PowerSeries.expand r hr.ne' (w.coeff j)
  expansion := w.expansion.nat_mul hr
  component := w.component
  epsilon := w.epsilon
  unbounded := w.unbounded.expand hr

section InfiniteNatMulPeriod

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {rho : SL(2, ℤ) →* Matrix ι ι ℂ} {iota : K →+* ℂ} {v : InfinitePlace K}
  (w : InfiniteDeficiencyWitness rho iota v) {r : ℕ} (hr : 0 < r)

@[simp]
theorem InfiniteDeficiencyWitness.natMulPeriod_weight :
    (w.natMulPeriod r hr).weight = w.weight := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.natMulPeriod_form :
    (w.natMulPeriod r hr).form = w.form := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.natMulPeriod_period :
    (w.natMulPeriod r hr).period = r * w.period := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.natMulPeriod_coeff :
    (w.natMulPeriod r hr).coeff = fun j ↦ PowerSeries.expand r hr.ne' (w.coeff j) := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.natMulPeriod_component :
    (w.natMulPeriod r hr).component = w.component := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.natMulPeriod_epsilon :
    (w.natMulPeriod r hr).epsilon = w.epsilon := (rfl)

end InfiniteNatMulPeriod

/-- A nonzero `K`-scalar multiple of a finite deficiency witness is again a witness. -/
def FiniteDeficiencyWitness.smul {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho : SL(2, ℤ) →* Matrix ι ι ℂ} {iota : K →+* ℂ}
    {v : FinitePlace K} (w : FiniteDeficiencyWitness rho iota v)
    (c : K) (hc : c ≠ 0) : FiniteDeficiencyWitness rho iota v where
  weight := w.weight
  form := fun tau j ↦ iota c • w.form tau j
  isForm := w.isForm.smul (iota c)
  period := w.period
  coeff := fun j ↦ PowerSeries.C c * w.coeff j
  expansion := w.expansion.smul c
  component := w.component
  unbounded := w.unbounded.const_mul hc

section FiniteSmul

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {rho : SL(2, ℤ) →* Matrix ι ι ℂ} {iota : K →+* ℂ} {v : FinitePlace K}
  (w : FiniteDeficiencyWitness rho iota v) {c : K} (hc : c ≠ 0)

@[simp]
theorem FiniteDeficiencyWitness.smul_weight : (w.smul c hc).weight = w.weight := (rfl)

@[simp]
theorem FiniteDeficiencyWitness.smul_form :
    (w.smul c hc).form = fun tau j ↦ iota c • w.form tau j := (rfl)

@[simp]
theorem FiniteDeficiencyWitness.smul_period : (w.smul c hc).period = w.period := (rfl)

@[simp]
theorem FiniteDeficiencyWitness.smul_coeff :
    (w.smul c hc).coeff = fun j ↦ PowerSeries.C c * w.coeff j := (rfl)

@[simp]
theorem FiniteDeficiencyWitness.smul_component : (w.smul c hc).component = w.component := (rfl)

end FiniteSmul

/-- A nonzero `K`-scalar multiple of an infinite deficiency witness is again a witness, with
the same epsilon and the usual (unsquared) infinite-place modulus. -/
def InfiniteDeficiencyWitness.smul {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho : SL(2, ℤ) →* Matrix ι ι ℂ} {iota : K →+* ℂ}
    {v : InfinitePlace K} (w : InfiniteDeficiencyWitness rho iota v)
    (c : K) (hc : c ≠ 0) : InfiniteDeficiencyWitness rho iota v where
  weight := w.weight
  form := fun tau j ↦ iota c • w.form tau j
  isForm := w.isForm.smul (iota c)
  period := w.period
  coeff := fun j ↦ PowerSeries.C c * w.coeff j
  expansion := w.expansion.smul c
  component := w.component
  epsilon := w.epsilon
  unbounded := w.unbounded.const_mul hc

section InfiniteSmul

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {rho : SL(2, ℤ) →* Matrix ι ι ℂ} {iota : K →+* ℂ} {v : InfinitePlace K}
  (w : InfiniteDeficiencyWitness rho iota v) {c : K} (hc : c ≠ 0)

@[simp]
theorem InfiniteDeficiencyWitness.smul_weight : (w.smul c hc).weight = w.weight := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.smul_form :
    (w.smul c hc).form = fun tau j ↦ iota c • w.form tau j := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.smul_period : (w.smul c hc).period = w.period := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.smul_coeff :
    (w.smul c hc).coeff = fun j ↦ PowerSeries.C c * w.coeff j := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.smul_component : (w.smul c hc).component = w.component := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.smul_epsilon : (w.smul c hc).epsilon = w.epsilon := (rfl)

end InfiniteSmul

/-- Transport an infinite deficiency witness along a field embedding to a place above the given
one.  The weight, the period, the margin and the form are unchanged. -/
def InfiniteDeficiencyWitness.map
    {K L : Type*} [Field K] [Field L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho : SL(2, ℤ) →* Matrix ι ι ℂ}
    {iotaK : K →+* ℂ} {iotaL : L →+* ℂ} {v : InfinitePlace K} {w : InfinitePlace L}
    (u : InfiniteDeficiencyWitness rho iotaK v) (phi : K →+* L)
    (hcompat : iotaL.comp phi = iotaK) (hcomap : InfinitePlace.comap w phi = v) :
    InfiniteDeficiencyWitness rho iotaL w where
  weight := u.weight
  form := u.form
  isForm := u.isForm
  period := u.period
  coeff := fun j ↦ (u.coeff j).map phi
  expansion := u.expansion.map phi hcompat
  component := u.component
  epsilon := u.epsilon
  unbounded := InfinitePlaceCoefficientUnbounded.map phi u.unbounded hcomap

section InfiniteMap

variable {K L : Type*} [Field K] [Field L] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {rho : SL(2, ℤ) →* Matrix ι ι ℂ}
  {iotaK : K →+* ℂ} {iotaL : L →+* ℂ} {v : InfinitePlace K} {w : InfinitePlace L}
  (u : InfiniteDeficiencyWitness rho iotaK v) (phi : K →+* L)
  (hcompat : iotaL.comp phi = iotaK) (hcomap : InfinitePlace.comap w phi = v)

@[simp]
theorem InfiniteDeficiencyWitness.map_weight :
    (u.map (iotaL := iotaL) (w := w) phi hcompat hcomap).weight = u.weight := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.map_form :
    (u.map (iotaL := iotaL) (w := w) phi hcompat hcomap).form = u.form := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.map_period :
    (u.map (iotaL := iotaL) (w := w) phi hcompat hcomap).period = u.period := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.map_coeff :
    (u.map (iotaL := iotaL) (w := w) phi hcompat hcomap).coeff =
      fun j ↦ (u.coeff j).map phi := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.map_component :
    (u.map (iotaL := iotaL) (w := w) phi hcompat hcomap).component = u.component := (rfl)

@[simp]
theorem InfiniteDeficiencyWitness.map_epsilon :
    (u.map (iotaL := iotaL) (w := w) phi hcompat hcomap).epsilon = u.epsilon := (rfl)

end InfiniteMap

/-- Transport a finite deficiency witness to an extension field using an explicitly supplied
power normalization comparison between the two finite places.  Its exponent is automatically
positive by evaluating the comparison at zero. -/
def FiniteDeficiencyWitness.mapOfPowEq
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho : SL(2, ℤ) →* Matrix ι ι ℂ}
    {iotaK : K →+* ℂ} {iotaL : L →+* ℂ} {v : FinitePlace K} {w : FinitePlace L}
    (u : FiniteDeficiencyWitness rho iotaK v) (phi : K →+* L)
    (hcompat : iotaL.comp phi = iotaK) (e : ℕ)
    (hnorm : ∀ x, w (phi x) = (v x) ^ e) :
    FiniteDeficiencyWitness rho iotaL w where
  weight := u.weight
  form := u.form
  isForm := u.isForm
  period := u.period
  coeff := fun j ↦ (u.coeff j).map phi
  expansion := u.expansion.map phi hcompat
  component := u.component
  unbounded := u.unbounded.map_of_pow_eq phi hnorm

section MapOfPowEq

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
  {rho : SL(2, ℤ) →* Matrix ι ι ℂ}
  {iotaK : K →+* ℂ} {iotaL : L →+* ℂ} {v : FinitePlace K} {w : FinitePlace L}
  (u : FiniteDeficiencyWitness rho iotaK v) (phi : K →+* L)
  (hcompat : iotaL.comp phi = iotaK) (e : ℕ) (hnorm : ∀ x, w (phi x) = (v x) ^ e)

@[simp]
theorem FiniteDeficiencyWitness.mapOfPowEq_weight :
    (u.mapOfPowEq (iotaL := iotaL) (w := w) phi hcompat e hnorm).weight = u.weight := (rfl)

@[simp]
theorem FiniteDeficiencyWitness.mapOfPowEq_form :
    (u.mapOfPowEq (iotaL := iotaL) (w := w) phi hcompat e hnorm).form = u.form := (rfl)

@[simp]
theorem FiniteDeficiencyWitness.mapOfPowEq_period :
    (u.mapOfPowEq (iotaL := iotaL) (w := w) phi hcompat e hnorm).period = u.period := (rfl)

@[simp]
theorem FiniteDeficiencyWitness.mapOfPowEq_coeff :
    (u.mapOfPowEq (iotaL := iotaL) (w := w) phi hcompat e hnorm).coeff =
      fun j ↦ (u.coeff j).map phi := (rfl)

@[simp]
theorem FiniteDeficiencyWitness.mapOfPowEq_component :
    (u.mapOfPowEq (iotaL := iotaL) (w := w) phi hcompat e hnorm).component = u.component := (rfl)

end MapOfPowEq

/-- Finite deficiency is exactly the existence of an actual finite witness. -/
def IsFiniteDeficient {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : SL(2, ℤ) →* Matrix ι ι ℂ) (iota : K →+* ℂ)
    (v : FinitePlace K) : Prop := Nonempty (FiniteDeficiencyWitness rho iota v)

/-- Infinite deficiency is exactly the existence of an actual infinite witness. -/
def IsInfiniteDeficient {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : SL(2, ℤ) →* Matrix ι ι ℂ) (iota : K →+* ℂ)
    (v : InfinitePlace K) : Prop := Nonempty (InfiniteDeficiencyWitness rho iota v)

/-- A finite place is deficient exactly when some rational cuspidal component has unbounded
finite-place coefficient norms. -/
theorem isFiniteDeficient_iff {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho : SL(2, ℤ) →* Matrix ι ι ℂ} {iota : K →+* ℂ} {v : FinitePlace K} :
    IsFiniteDeficient rho iota v ↔ ∃ k F h a j,
      IsVectorValuedForm rho k F ∧ HasCuspidalExpansionOver iota F h a ∧
        FinitePlaceCoefficientUnbounded v (a j) := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.weight, w.form, w.period, w.coeff, w.component,
      w.isForm, w.expansion, w.unbounded⟩
  · rintro ⟨k, F, h, a, j, hF, ha, hj⟩
    exact ⟨⟨k, F, hF, h, a, ha, j, hj⟩⟩

/-- An infinite place is deficient exactly when some rational cuspidal component has coefficients
unbounded after normalization by `m ^ ((k - 1) / 2 + epsilon)` for some `epsilon > 0`. -/
theorem isInfiniteDeficient_iff {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho : SL(2, ℤ) →* Matrix ι ι ℂ} {iota : K →+* ℂ} {v : InfinitePlace K} :
    IsInfiniteDeficient rho iota v ↔ ∃ k F h a j epsilon,
      IsVectorValuedForm rho k F ∧ HasCuspidalExpansionOver iota F h a ∧
        InfinitePlaceCoefficientUnbounded v k epsilon (a j) := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.weight, w.form, w.period, w.coeff, w.component, w.epsilon,
      w.isForm, w.expansion, w.unbounded⟩
  · rintro ⟨k, F, h, a, j, epsilon, hF, ha, hj⟩
    exact ⟨⟨k, F, hF, h, a, ha, j, epsilon, hj⟩⟩

/-- If every rational cuspidal form is zero, no finite place is deficient. -/
theorem not_isFiniteDeficient_of_eq_zero {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho : SL(2, ℤ) →* Matrix ι ι ℂ} {iota : K →+* ℂ}
    (hzero : ∀ k F, IsRationalCuspidalVectorForm rho iota k F → F = 0)
    (v : FinitePlace K) : ¬ IsFiniteDeficient rho iota v := by
  rw [isFiniteDeficient_iff]
  rintro ⟨k, F, h, a, j, hF, ha, hj⟩
  have hFzero := hzero k F (IsRationalCuspidalVectorForm.mk hF ha)
  obtain ⟨m, -, hm⟩ := hj 0
  simp [ha.coeff_eq_zero_of_eq_zero hFzero j m] at hm

/-- If every rational cuspidal form is zero, no infinite place is deficient. -/
theorem not_isInfiniteDeficient_of_eq_zero {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho : SL(2, ℤ) →* Matrix ι ι ℂ} {iota : K →+* ℂ}
    (hzero : ∀ k F, IsRationalCuspidalVectorForm rho iota k F → F = 0)
    (v : InfinitePlace K) : ¬ IsInfiniteDeficient rho iota v := by
  rw [isInfiniteDeficient_iff]
  rintro ⟨k, F, h, a, j, epsilon, hF, ha, hj⟩
  have hFzero := hzero k F (IsRationalCuspidalVectorForm.mk hF ha)
  obtain ⟨m, -, hm⟩ := hj.2 0
  simp [ha.coeff_eq_zero_of_eq_zero hFzero j m] at hm

end TauCeti

end

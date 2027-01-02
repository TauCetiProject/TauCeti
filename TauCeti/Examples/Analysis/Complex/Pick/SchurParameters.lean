/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.Blaschke
public import TauCeti.Analysis.Complex.Pick.Existence
import TauCeti.Analysis.Complex.RealDeriv

/-!
# Examples: Schur functions and their Schur parameters

The Schur algorithm is run on the following Schur functions, where `a` is a point of the open unit
disc. The last column says whether the function is a finite Blaschke product, which is the case
exactly when some parameter has modulus one.

| function                        | Schur parameters                      | Blaschke product |
|---------------------------------|---------------------------------------|------------------|
| `z`                             | `0, 1, 0, 0, …`                       | of degree `1`    |
| `z ^ 2`                         | `0, 0, 1, 0, …`                       | of degree `2`    |
| `(z + a) / (1 + conj a * z)`    | `a, 1, 0, 0, …`                       | of degree `1`    |
| `z / 2`                         | `0, 1 / 2, 0, 0, …`                   | no               |
| `(1 + z) / 2`                   | `1 / 2, 2 / 3, 2 / 5, 2 / 7, …`       | no               |
| `(z + z ^ 2) / 2`               | `0, 1 / 2, 2 / 3, 2 / 5, …`           | no               |

For `(1 + z) / 2` the `n`-th iterate of the Schur step is `2 / ((2 n + 1) - (2 n - 1) z)` for
`n ≥ 1`, and the value `2 / (2 n + 1)` at `0` is the `n`-th parameter.

The file also shows that the hypotheses of the Schur algorithm are needed: holomorphy in the
definition of a Schur function, `‖γ‖ < 1` in the inverse Schur step, and the restriction to Schur
functions in the characterization of finite Blaschke products by Schur parameters.
-/

public section

open Metric Set ComplexConjugate

namespace TauCeti

/-! ### Schur functions -/

/-- The function `(1 + z) / 2` is a Schur function. -/
theorem isSchurFunction_one_add_div_two : IsSchurFunction fun z ↦ (1 + z) / 2 :=
  (convex_setOf_isSchurFunction (IsSchurFunction.const norm_one.le) isSchurFunction_id
    one_half_pos.le one_half_pos.le (add_halves 1)).congr fun z _ ↦ by
      simp [mul_add, div_eq_inv_mul]

/-- The function `(z + a) / (1 + conj a * z)`, a disc automorphism for `‖a‖ < 1`, is the inverse
Schur step at `a` of the constant `1`. -/
private lemma schurUnstep_one (a : ℂ) :
    schurUnstep a (fun _ ↦ 1) = fun z ↦ (z + a) / (1 + conj a * z) := by
  ext z
  rw [schurUnstep_apply, mul_one, mul_one, add_comm]

-- The disc automorphism `(z + 3 / 5) / (1 + 3 z / 5)` is a Schur function.
example : IsSchurFunction fun z ↦ (z + 3 / 5) / (1 + 3 * z / 5) := by
  refine ((IsSchurFunction.const norm_one.le).schurUnstep (γ := 3 / 5) (by norm_num)).congr
    fun z _ ↦ ?_
  simp [schurUnstep_one, map_ofNat, mul_div_right_comm]

-- The function `2 z` is not a Schur function: its value at `3 / 4` is `3 / 2`.
example : ¬IsSchurFunction fun z ↦ 2 * z := fun h ↦ by
  have := h.norm_apply_le_one (z := 3 / 4) (by rw [mem_ball_zero_iff]; norm_num)
  norm_num at this

-- Conjugation maps the disc into itself and is not a Schur function: it is not holomorphic.
example : MapsTo (fun z : ℂ ↦ conj z) (ball 0 1) (ball 0 1) ∧ ¬IsSchurFunction fun z ↦ conj z :=
  ⟨fun z hz ↦ by simpa using hz, fun h ↦
    Complex.not_differentiableAt_conj 0 (h.analyticAt (mem_ball_self one_pos)).differentiableAt⟩

/-! ### The Schur step and its inverse -/

-- The Schur step of `z` is `1`.
example : schurStep (fun z ↦ z) = 1 := by
  ext z
  rcases eq_or_ne z 0 with rfl | hz <;> simp [*]

-- For `‖a‖ < 1`, the Schur step of the disc automorphism `(z + a) / (1 + conj a * z)` is `1`.
example {a : ℂ} (ha : ‖a‖ < 1) :
    EqOn (schurStep fun z ↦ (z + a) / (1 + conj a * z)) (fun _ ↦ 1) (ball 0 1) := by
  rw [← schurUnstep_one]
  exact eqOn_schurStep_schurUnstep ha (IsSchurFunction.const norm_one.le).mapsTo continuousAt_const

-- The hypothesis `‖γ‖ < 1` in the inverse step is needed. At `γ = 2` the inverse step of `0` is the
-- constant `2`, which is not a Schur function.
example : schurUnstep 2 (fun _ ↦ 0) = (fun _ ↦ 2) ∧ ¬IsSchurFunction fun _ ↦ 2 := by
  refine ⟨by ext z; simp [schurUnstep_apply], fun h ↦ ?_⟩
  have := h.norm_apply_le_one (mem_ball_self one_pos)
  norm_num at this

-- At `γ = 1` the inverse step of `1` is `1` on the disc, and its Schur step is `0`, not `1`.
example : EqOn (schurUnstep 1 fun _ ↦ 1) (fun _ ↦ 1) (ball 0 1) ∧
    EqOn (schurStep (schurUnstep 1 fun _ ↦ 1)) 0 (ball 0 1) := by
  have h : EqOn (schurUnstep 1 fun _ ↦ 1) (fun _ ↦ 1) (ball 0 1) := fun z hz ↦ by
    have hz' := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (z := -1)
      (w := conj z) (by simp) (by simpa using hz)
    simp only [schurUnstep_one, map_one, one_mul]
    rw [add_comm, div_self]
    simpa using hz'
  exact ⟨h, ((IsSchurFunction.const norm_one.le).congr h.symm)
    |>.eqOn_schurStep_zero_of_norm_apply_zero_eq_one (by simp)⟩

/-! ### Schur parameters of monomials and disc automorphisms -/

-- The Schur parameters of `z`, of `z ^ 2` and of `z / 2`.
example : schurParam (fun z ↦ z) = Pi.single 1 1 := by
  simpa using schurParam_const_mul_pow 1 1

example : schurParam (fun z ↦ z ^ 2) = Pi.single 2 1 := by
  simpa using schurParam_const_mul_pow 1 2

/-- The Schur parameters of `z / 2` are `0, 1 / 2, 0, 0, …`. -/
theorem schurParam_div_two : schurParam (fun z ↦ z / 2) = Pi.single 1 (1 / 2) := by
  simpa [div_eq_inv_mul] using schurParam_const_mul_pow (1 / 2) 1

-- For `‖a‖ < 1`, the disc automorphism `(z + a) / (1 + conj a * z)` has parameters `a, 1, 0, 0, …`.
example {a : ℂ} (ha : ‖a‖ < 1) :
    schurParam (fun z ↦ (z + a) / (1 + conj a * z)) = Pi.single 0 a + Pi.single 1 1 := by
  rw [← schurUnstep_one]
  ext (_ | _ | n)
  · simp
  · simp [schurParam_schurUnstep_succ ha continuousAt_const]
  · simp [schurParam_schurUnstep_succ ha continuousAt_const]

-- A Schur function with parameters `0, 1, 0, 0, …` is the identity on the disc.
example {f : ℂ → ℂ} (hf : IsSchurFunction f) (h : schurParam f = Pi.single 1 1) :
    EqOn f (fun z ↦ z) (ball 0 1) :=
  hf.eqOn_of_schurParam_eq isSchurFunction_id <| by
    simpa [h] using (schurParam_const_mul_pow 1 1).symm

/-! ### Schur parameters of `(1 + z) / 2` -/

/-- The iterate of order `n + 1` of the Schur step of `(1 + z) / 2`. -/
private noncomputable def halfIterate (n : ℕ) (z : ℂ) : ℂ :=
  2 / ((2 * n + 3) - (2 * n + 1) * z)

/-- The denominator of `halfIterate n` has modulus at least `2` on the disc. -/
private lemma two_le_norm_halfIterate_den (n : ℕ) {z : ℂ} (hz : z ∈ ball 0 1) :
    2 ≤ ‖((2 * n + 3) - (2 * n + 1) * z : ℂ)‖ := by
  rw [mem_ball_zero_iff] at hz
  have h₁ : ‖(2 * n + 1 : ℂ)‖ = 2 * n + 1 := by exact_mod_cast Complex.norm_natCast (2 * n + 1)
  have h₃ : ‖(2 * n + 3 : ℂ)‖ = 2 * n + 3 := by exact_mod_cast Complex.norm_natCast (2 * n + 3)
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_mul, h₁, h₃]
  nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- The denominator of `halfIterate n` does not vanish on the disc. -/
private lemma halfIterate_den_ne_zero (n : ℕ) {z : ℂ} (hz : z ∈ ball 0 1) :
    ((2 * n + 3) - (2 * n + 1) * z : ℂ) ≠ 0 :=
  norm_pos_iff.mp (two_pos.trans_le (two_le_norm_halfIterate_den n hz))

/-- The functions `halfIterate n` are Schur functions. -/
private lemma isSchurFunction_halfIterate (n : ℕ) : IsSchurFunction (halfIterate n) := by
  refine ⟨DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz ↦ halfIterate_den_ne_zero n hz,
    fun z hz ↦ mem_closedBall_zero_iff.mpr ?_⟩
  have h := two_le_norm_halfIterate_den n hz
  rw [halfIterate, norm_div, Complex.norm_two]
  exact (div_le_one (two_pos.trans_le h)).mpr h

/-- The function `(1 + z) / 2` is the inverse Schur step at `1 / 2` of `halfIterate 0`. -/
private lemma eqOn_one_add_div_two :
    EqOn (fun z ↦ (1 + z) / 2) (schurUnstep (1 / 2) (halfIterate 0)) (ball 0 1) := by
  intro z hz
  have hD := halfIterate_den_ne_zero 0 hz
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at hD
  have h : 1 + conj (1 / 2 : ℂ) * z * halfIterate 0 z = 3 / (3 - z) := by
    simp only [halfIterate, map_div₀, map_one, map_ofNat, Nat.cast_zero, mul_zero, zero_add,
      one_mul]
    field_simp
    ring
  rw [schurUnstep_apply, h]
  simp only [halfIterate, Nat.cast_zero, mul_zero, zero_add, one_mul]
  field_simp
  ring

/-- The function `halfIterate n` is the inverse Schur step at `2 / (2 n + 3)` of
`halfIterate (n + 1)`. -/
private lemma eqOn_halfIterate (n : ℕ) :
    EqOn (halfIterate n) (schurUnstep (2 / (2 * n + 3)) (halfIterate (n + 1))) (ball 0 1) := by
  intro z hz
  have hD := halfIterate_den_ne_zero n hz
  have hD' := halfIterate_den_ne_zero (n + 1) hz
  have h₃ : (2 * n + 3 : ℂ) ≠ 0 := by exact_mod_cast (2 * n + 2).succ_ne_zero
  have h₅ : (2 * n + 5 : ℂ) ≠ 0 := by exact_mod_cast (2 * n + 4).succ_ne_zero
  have hs : ((2 * (n + 1 : ℕ) + 3) - (2 * (n + 1 : ℕ) + 1) * z : ℂ) =
      (2 * n + 5) - (2 * n + 3) * z := by
    push_cast
    ring
  rw [hs] at hD'
  have h : 1 + conj (2 / (2 * n + 3) : ℂ) * z * (2 / ((2 * n + 5) - (2 * n + 3) * z)) =
      (2 * n + 5) * ((2 * n + 3) - (2 * n + 1) * z) /
        ((2 * n + 3) * ((2 * n + 5) - (2 * n + 3) * z)) := by
    simp only [map_div₀, map_ofNat, map_add, map_mul, map_natCast]
    field_simp
    ring
  rw [schurUnstep_apply, halfIterate, halfIterate, hs, h]
  field_simp
  ring

/-- The iterate of order `n + 1` of the Schur step of `(1 + z) / 2` is
`2 / ((2 n + 3) - (2 n + 1) z)`. -/
private lemma eqOn_iterate_schurStep_one_add_div_two (n : ℕ) :
    EqOn (schurStep^[n + 1] fun z ↦ (1 + z) / 2) (halfIterate n) (ball 0 1) := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  induction n with
  | zero =>
    have hg := isSchurFunction_halfIterate 0
    exact (eqOn_schurStep_of_eqOn (ball_mem_nhds 0 one_pos) eqOn_one_add_div_two).trans
      (eqOn_schurStep_schurUnstep (by norm_num) hg.mapsTo (hg.analyticAt h0).continuousAt)
  | succ n ih =>
    have hg := isSchurFunction_halfIterate (n + 1)
    have hγ : ‖(2 / (2 * n + 3) : ℂ)‖ < 1 := by
      have h₃ : ‖(2 * n + 3 : ℂ)‖ = 2 * n + 3 := by exact_mod_cast Complex.norm_natCast (2 * n + 3)
      rw [norm_div, h₃, Complex.norm_two, div_lt_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    rw [Function.iterate_succ_apply']
    exact (eqOn_schurStep_of_eqOn (ball_mem_nhds 0 one_pos) (ih.trans (eqOn_halfIterate n))).trans
      (eqOn_schurStep_schurUnstep hγ hg.mapsTo (hg.analyticAt h0).continuousAt)

-- The Schur step of `(1 + z) / 2` is `2 / (3 - z)`.
example : EqOn (schurStep fun z ↦ (1 + z) / 2) (fun z ↦ 2 / (3 - z)) (ball 0 1) := by
  simpa [halfIterate, EqOn] using eqOn_iterate_schurStep_one_add_div_two 0

/-- The Schur parameters of `(1 + z) / 2` are `1 / 2, 2 / 3, 2 / 5, 2 / 7, …`. -/
theorem schurParam_one_add_div_two (n : ℕ) :
    schurParam (fun z ↦ (1 + z) / 2) n = if n = 0 then (1 / 2 : ℂ) else 2 / (2 * n + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [schurParam_apply, eqOn_iterate_schurStep_one_add_div_two n (mem_ball_self one_pos),
      halfIterate, ite_eq_right n.succ_ne_zero]
    push_cast
    ring

-- A Schur function with parameters `1 / 2, 2 / 3, 2 / 5, 2 / 7, …` is `(1 + z) / 2` on the disc.
example {f : ℂ → ℂ} (hf : IsSchurFunction f)
    (h : ∀ n, schurParam f n = if n = 0 then (1 / 2 : ℂ) else 2 / (2 * n + 1)) :
    EqOn f (fun z ↦ (1 + z) / 2) (ball 0 1) :=
  hf.eqOn_of_schurParam_eq isSchurFunction_one_add_div_two
    (funext fun n ↦ (h n).trans (schurParam_one_add_div_two n).symm)

/-- The Schur parameters of `(z + z ^ 2) / 2` of positive index are those of `(1 + z) / 2`, shifted
by one. -/
private lemma schurParam_add_sq_div_two_succ (n : ℕ) :
    schurParam (fun z ↦ (z + z ^ 2) / 2) (n + 1) = schurParam (fun z ↦ (1 + z) / 2) n := by
  have h : (fun z : ℂ ↦ (z + z ^ 2) / 2) = schurUnstep 0 fun z ↦ (1 + z) / 2 := by
    ext z
    rw [schurUnstep_zero]
    ring
  rw [h, schurParam_schurUnstep_succ (by simp) (by fun_prop)]

-- The Schur functions `z / 2` and `(z + z ^ 2) / 2` have the same parameters `0`, `1 / 2` of index
-- `0` and `1`, and their parameters of index `2` are `0` and `2 / 3`.
example : schurParam (fun z ↦ z / 2) 2 = 0 ∧ schurParam (fun z ↦ (z + z ^ 2) / 2) 0 = 0 ∧
    schurParam (fun z ↦ (z + z ^ 2) / 2) 1 = 1 / 2 ∧
    schurParam (fun z ↦ (z + z ^ 2) / 2) 2 = 2 / 3 := by
  refine ⟨by simp [schurParam_div_two], by simp, by simp [schurParam_add_sq_div_two_succ], ?_⟩
  rw [schurParam_add_sq_div_two_succ, schurParam_one_add_div_two]
  norm_num

/-! ### Schur sequences -/

-- The constant sequence `1 / 2` is a Schur sequence, so it is the sequence of Schur parameters of a
-- Schur function.
example : ∃ f, IsSchurFunction f ∧ schurParam f = fun _ ↦ 1 / 2 :=
  (isSchurSequence_iff.mpr (.inl fun _ ↦ by norm_num)).exists_isSchurFunction_schurParam_eq

-- The sequence `0, 2, 0, 0, …` is not a Schur sequence: a Schur parameter has modulus at most one.
example : ¬IsSchurSequence (Pi.single 1 2) := fun h ↦ by
  obtain ⟨f, hf, hγ⟩ := h.exists_isSchurFunction_schurParam_eq
  have := hf.norm_schurParam_le_one 1
  norm_num [hγ] at this

/-! ### Finite Blaschke products -/

-- The function `z ^ 2` is a finite Blaschke product of degree `2`.
example : IsFiniteBlaschkeProduct (fun z ↦ z ^ 2) 2 := by
  have h : IsSchurFunction fun z ↦ z ^ 2 :=
    (isSchurFunction_id.mul isSchurFunction_id).congr fun z _ ↦ (sq z).symm
  have hγ : schurParam (fun z ↦ z ^ 2) = Pi.single 2 1 := by
    simpa using schurParam_const_mul_pow 1 2
  refine (h.isFiniteBlaschkeProduct_iff_schurParam 2).mpr ⟨by simp [hγ], fun k hk ↦ ?_⟩
  simp [hγ, Pi.single_eq_of_ne hk.ne]

-- For `‖a‖ < 1`, the disc automorphism `(z + a) / (1 + conj a * z)` is a finite Blaschke product of
-- degree `1`.
example {a : ℂ} (ha : ‖a‖ < 1) :
    IsFiniteBlaschkeProduct (fun z ↦ (z + a) / (1 + conj a * z)) 1 := by
  rw [← schurUnstep_one]
  exact (isFiniteBlaschkeProduct_zero_iff.mpr ⟨1, norm_one, eqOn_refl _ _⟩).schurUnstep ha

/-- No Schur parameter of `(1 + z) / 2` has modulus one. -/
private lemma norm_schurParam_one_add_div_two_ne_one (n : ℕ) :
    ‖schurParam (fun z ↦ (1 + z) / 2) n‖ ≠ 1 := fun h ↦ by
  rw [schurParam_one_add_div_two] at h
  split_ifs at h
  · norm_num at h
  · have h₁ : ‖(2 * n + 1 : ℂ)‖ = 2 * n + 1 := by exact_mod_cast Complex.norm_natCast (2 * n + 1)
    rw [norm_div, h₁, Complex.norm_two, div_eq_one_iff_eq (by positivity)] at h
    have : 2 = 2 * n + 1 := by exact_mod_cast h
    omega

-- The functions `z / 2`, `(1 + z) / 2` and `(z + z ^ 2) / 2` are not finite Blaschke products of
-- any degree: none of their Schur parameters has modulus one.
example (n : ℕ) : ¬IsFiniteBlaschkeProduct (fun z ↦ z / 2) n := fun h ↦ by
  have := h.norm_schurParam_eq_one_and_lt_one.1
  rw [schurParam_div_two, Pi.single_apply] at this
  split_ifs at this <;> norm_num at this

example (n : ℕ) : ¬IsFiniteBlaschkeProduct (fun z ↦ (1 + z) / 2) n := fun h ↦
  norm_schurParam_one_add_div_two_ne_one n h.norm_schurParam_eq_one_and_lt_one.1

example (n : ℕ) : ¬IsFiniteBlaschkeProduct (fun z ↦ (z + z ^ 2) / 2) n := fun h ↦ by
  have h := h.norm_schurParam_eq_one_and_lt_one.1
  cases n with
  | zero => simp at h
  | succ n => exact norm_schurParam_one_add_div_two_ne_one n (schurParam_add_sq_div_two_succ n ▸ h)

-- The characterization by Schur parameters needs a Schur function: the function equal to `1` at `0`
-- and to `0` elsewhere has `‖γ₀‖ = 1` and is not a constant of modulus one on the disc.
example : ‖schurParam (fun z ↦ if z = 0 then 1 else 0) 0‖ = 1 ∧
    ¬IsFiniteBlaschkeProduct (fun z ↦ if z = 0 then 1 else 0) 0 := by
  refine ⟨by simp, fun h ↦ ?_⟩
  obtain ⟨c, -, hc⟩ := isFiniteBlaschkeProduct_zero_iff.mp h
  have h₀ := hc (mem_ball_self one_pos)
  have h₁ := hc (x := 1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, ↓reduceIte] at h₀ h₁
  exact one_ne_zero (h₀.trans h₁.symm)

end TauCeti

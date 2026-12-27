/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CanonicalDecomposition
public import TauCeti.Analysis.Complex.Conformal.Moebius
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Polynomial.ConjugateReflection
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Data.Multiset.Fintype

/-!
# Boundary-compatible Blaschke factors and finite Blaschke products

For a parameter `a` in the closed unit disc, the **Blaschke factor** is
`b_a(z) = (z - a) / (1 - conj a * z)` when `‖a‖ < 1` and the constant `-a` when `‖a‖ = 1`.
The boundary formula is the removable extension of the same rational expression: for
`‖a‖ = 1` and `z ≠ a` one has `(z - a) / (1 - conj a * z) = -a`, whereas Lean's totalized
division would assign the value `0` at `z = a`.  Every such factor is analytic on a
neighbourhood of the closed unit disc and has modulus one on the unit circle; an interior factor
maps the open disc into itself and vanishes in the closed unit disc exactly at `a`, while a
boundary factor is a unimodular constant.

A **finite Blaschke product** is `B(z) = ∏ i, b_(a i)(z) ^ n i` for a finite family of
parameters `a i` in the closed unit disc with multiplicities `n i`.  It is analytic near the
closed unit disc, has modulus one on the unit circle, maps the open disc into the closed disc, and
maps it into the open disc exactly when some interior parameter has positive multiplicity.

These products are the boundary-compatible zero-removal factors used in Nevanlinna's quotient
representation of a function holomorphic near the closed disc: on the open disc, the interior
factor is the existing disc automorphism `TauCeti.unitDiscMoebius` and the reciprocal of
Mathlib's canonical factor `Complex.canonicalFactor 1 a`.

On the open disc alone, `TauCeti.IsFiniteBlaschkeProduct f n` says that `f` is a unimodular
constant times `n` interior Blaschke factors, counted with multiplicity, so that `n` is its degree.
This is the form in which finite Blaschke products enter the Schur algorithm. Such products are
closed under multiplication, and composing one on either side with a disc automorphism
`blaschkeFactor γ`, `‖γ‖ < 1`, gives one of the same degree. For the composition on the left, the
zeros of `blaschkeFactor γ ∘ f` are the roots of the polynomial
`c * ∏ i, (z - a i) - γ * ∏ i, (1 - conj (a i) * z)`, which has degree `n` and all of its roots in
the open disc, and the denominator is its reflection in the unit circle. Composing each factor of
`f` with `g` in this way shows that `f ∘ g` has degree `m * n` when `f` has degree `m` and `g` has
degree `n ≠ 0`; the composition on the right is the case `g = blaschkeFactor γ`.

## Main definitions

* `TauCeti.blaschkeFactor a`: the boundary-compatible Blaschke factor with parameter `a`.
* `TauCeti.blaschkeProduct a n`: the finite Blaschke product with parameters `a` and
  multiplicities `n`.
* `TauCeti.IsFiniteBlaschkeProduct f n`: on the open unit disc, `f` is a finite Blaschke product
  of degree `n`.

## Main results

* `TauCeti.blaschkeFactor_eq_div`: for `‖a‖ ≤ 1`, the factor agrees with the rational
  expression wherever its denominator is nonzero.
* `TauCeti.coe_unitDiscMoebius_eq_blaschkeFactor`,
  `TauCeti.blaschkeFactor_eq_inv_canonicalFactor`, and
  `TauCeti.blaschkeFactor_div_eq_inv_canonicalFactor`: comparison with the native disc automorphism
  and with Mathlib's canonical factor (at radius `1` and general radius `r > 0`).
* `TauCeti.norm_blaschkeProduct_eq_one`: finite Blaschke products are unimodular on the unit
  circle.
* `TauCeti.norm_blaschkeProduct_lt_one_iff`: on the open disc, a finite Blaschke product has
  modulus less than one exactly when some interior parameter has positive multiplicity.
* `TauCeti.blaschkeProduct_eq_zero_iff`: the zeros of a finite Blaschke product in the closed
  disc are its interior parameters of positive multiplicity.
* `TauCeti.analyticOnNhd_blaschkeProduct_div` and
  `AnalyticOnNhd.exists_blaschkeProduct_div_mul_eq`: analyticity of rescaled Blaschke products and
  Blaschke factorization on `closedBall 0 r` when `g` has no zeros on `sphere 0 r`.
* `TauCeti.blaschkeFactor_neg_apply_blaschkeFactor`: for `‖a‖ < 1`, the factor with parameter `-a`
  inverts the factor with parameter `a` on the closed unit disc.
* `TauCeti.IsFiniteBlaschkeProduct.mul`, `TauCeti.IsFiniteBlaschkeProduct.blaschkeFactor_comp` and
  `TauCeti.IsFiniteBlaschkeProduct.comp_blaschkeFactor`: degrees add under multiplication and are
  preserved by composition with a disc automorphism on the left and on the right.
* `TauCeti.IsFiniteBlaschkeProduct.comp`: degrees multiply under composition, if the inner product
  has positive degree.
* `TauCeti.isFiniteBlaschkeProduct_comp_blaschkeFactor_iff`: a function is a finite Blaschke product
  of degree `n` exactly when its composition on the right with a disc automorphism is.
* `TauCeti.IsFiniteBlaschkeProduct.exists_eqOn_blaschkeFactor_mul`: a zero in the disc splits off
  a Blaschke factor.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), proof of Lemma 2.3.1.
-/

public section

namespace TauCeti

open Complex Metric Set
open scoped ComplexConjugate

/-! ### Blaschke factors -/

/-- The boundary-compatible Blaschke factor with parameter `a`: it is
`z ↦ (z - a) / (1 - conj a * z)` when `‖a‖ < 1` and the constant `-a` otherwise.  For `‖a‖ = 1`
this constant is the removable extension of the same rational expression
(see `TauCeti.blaschkeFactor_eq_div`).  Parameters of norm greater than one are not intended. -/
noncomputable def blaschkeFactor (a z : ℂ) : ℂ :=
  if ‖a‖ < 1 then (z - a) / (1 - conj a * z) else -a

variable {a z : ℂ}

/-- An interior Blaschke factor is given by the rational expression. -/
lemma blaschkeFactor_of_norm_lt_one (ha : ‖a‖ < 1) (z : ℂ) :
    blaschkeFactor a z = (z - a) / (1 - conj a * z) :=
  ite_eq_left ha

/-- A Blaschke factor whose parameter has norm at least one is the constant `-a`. -/
lemma blaschkeFactor_of_one_le_norm (ha : 1 ≤ ‖a‖) (z : ℂ) : blaschkeFactor a z = -a :=
  ite_eq_right ha.not_gt

/-- A boundary Blaschke factor is the constant `-a`. -/
lemma blaschkeFactor_of_norm_eq_one (ha : ‖a‖ = 1) (z : ℂ) : blaschkeFactor a z = -a :=
  blaschkeFactor_of_one_le_norm ha.ge z

/-- The Blaschke factor with parameter zero is the identity. -/
@[simp]
lemma blaschkeFactor_zero (z : ℂ) : blaschkeFactor 0 z = z := by
  simp [blaschkeFactor_of_norm_lt_one (a := 0) (by simp)]

/-- For a parameter in the closed unit disc, the Blaschke factor agrees with the rational
expression `(z - a) / (1 - conj a * z)` wherever its denominator is nonzero.  For `‖a‖ = 1`
this says that the constant `-a` is the removable extension of that expression. -/
lemma blaschkeFactor_eq_div (ha : ‖a‖ ≤ 1) (hz : 1 - conj a * z ≠ 0) :
    blaschkeFactor a z = (z - a) / (1 - conj a * z) := by
  rcases ha.lt_or_eq with ha | ha
  · exact blaschkeFactor_of_norm_lt_one ha z
  · have h : a * conj a = 1 := by simp [Complex.mul_conj', ha]
    rw [blaschkeFactor_of_norm_eq_one ha, eq_div_iff hz]
    linear_combination z * h

/-- On the open unit disc, the Blaschke factor with an interior parameter is the native disc
automorphism `TauCeti.unitDiscMoebius`. -/
lemma coe_unitDiscMoebius_eq_blaschkeFactor (a z : Complex.UnitDisc) :
    (unitDiscMoebius a z : ℂ) = blaschkeFactor a z := by
  rw [coe_unitDiscMoebius, blaschkeFactor_of_norm_lt_one a.norm_lt_one]

/-- For an interior parameter, the Blaschke factor is the reciprocal of Mathlib's canonical
factor `Complex.canonicalFactor 1 a`. -/
lemma blaschkeFactor_eq_inv_canonicalFactor (ha : ‖a‖ < 1) :
    blaschkeFactor a = (canonicalFactor 1 a)⁻¹ := by
  ext z
  simp [blaschkeFactor_of_norm_lt_one ha, canonicalFactor_apply]

/-- A boundary Blaschke factor has modulus one everywhere. -/
lemma norm_blaschkeFactor_of_norm_eq_one (ha : ‖a‖ = 1) (z : ℂ) : ‖blaschkeFactor a z‖ = 1 := by
  rw [blaschkeFactor_of_norm_eq_one ha, norm_neg, ha]

/-- A Blaschke factor with parameter in the closed unit disc has modulus one on the unit
circle. -/
lemma norm_blaschkeFactor_eq_one (ha : ‖a‖ ≤ 1) (hz : ‖z‖ = 1) : ‖blaschkeFactor a z‖ = 1 := by
  rcases ha.lt_or_eq with ha | ha
  · rw [blaschkeFactor_eq_inv_canonicalFactor ha, Pi.inv_apply, norm_inv,
      norm_canonicalFactor_eval_circle_eq_one (by simpa using ha) (by simpa using hz), inv_one]
  · exact norm_blaschkeFactor_of_norm_eq_one ha z

/-- A Blaschke factor with an interior parameter maps the open unit disc into itself. -/
lemma norm_blaschkeFactor_lt_one (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖blaschkeFactor a z‖ < 1 := by
  rw [blaschkeFactor_of_norm_lt_one ha, ← mem_ball_zero_iff]
  exact mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha (mem_ball_zero_iff.2 hz)

/-- A Blaschke factor with parameter in the closed unit disc maps the closed unit disc into
itself. -/
lemma norm_blaschkeFactor_le_one (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1) : ‖blaschkeFactor a z‖ ≤ 1 := by
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hz.lt_or_eq with hz | hz
    · exact (norm_blaschkeFactor_lt_one ha' hz).le
    · exact (norm_blaschkeFactor_eq_one ha hz).le
  · exact (norm_blaschkeFactor_of_norm_eq_one ha' z).le

/-- In the closed unit disc, a Blaschke factor vanishes exactly at an interior parameter. -/
lemma blaschkeFactor_eq_zero_iff (hz : ‖z‖ ≤ 1) : blaschkeFactor a z = 0 ↔ ‖a‖ < 1 ∧ z = a := by
  by_cases ha : ‖a‖ < 1
  · rw [blaschkeFactor_of_norm_lt_one ha,
      div_eq_zero_iff, or_iff_left (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz ha),
      sub_eq_zero, and_iff_right ha]
  · have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    simp [blaschkeFactor_of_one_le_norm (not_lt.1 ha), ha, ha0]

/-- For `‖a‖ < 1`, the Blaschke factor with parameter `-a` inverts the one with parameter `a` on the
closed unit disc. -/
lemma blaschkeFactor_neg_apply_blaschkeFactor (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    blaschkeFactor (-a) (blaschkeFactor a z) = z := by
  rw [blaschkeFactor_of_norm_lt_one (by rwa [norm_neg]), blaschkeFactor_of_norm_lt_one ha,
    map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add]
  exact unitDiscMoebiusFormula_neg_apply_unitDiscMoebiusFormula
    (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz ha)
    (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha)

/-- A Blaschke factor is analytic on a neighbourhood of the closed unit disc. -/
lemma analyticOnNhd_blaschkeFactor (a : ℂ) :
    AnalyticOnNhd ℂ (blaschkeFactor a) (closedBall 0 1) := by
  intro z hz
  by_cases ha : ‖a‖ < 1
  · have hden := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.1 hz) ha
    rw [show blaschkeFactor a = fun z => (z - a) / (1 - conj a * z) from
      funext (blaschkeFactor_of_norm_lt_one ha)]
    fun_prop (disch := exact hden)
  · rw [show blaschkeFactor a = fun _ => -a from
      funext (blaschkeFactor_of_one_le_norm (not_lt.1 ha))]
    exact analyticAt_const

/-! ### Finite Blaschke products -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The finite Blaschke product `z ↦ ∏ i, blaschkeFactor (a i) z ^ n i` with parameters `a i` and
multiplicities `n i`. -/
noncomputable def blaschkeProduct (a : ι → ℂ) (n : ι → ℕ) (z : ℂ) : ℂ :=
  ∏ i, blaschkeFactor (a i) z ^ n i

/-- The defining formula of a finite Blaschke product. -/
lemma blaschkeProduct_apply (a : ι → ℂ) (n : ι → ℕ) (z : ℂ) :
    blaschkeProduct a n z = ∏ i, blaschkeFactor (a i) z ^ n i :=
  (rfl)

/-- The finite Blaschke product of an empty family is `1`. -/
@[simp]
lemma blaschkeProduct_of_isEmpty [IsEmpty ι] (a : ι → ℂ) (n : ι → ℕ) :
    blaschkeProduct a n = 1 := by
  ext z
  simp [blaschkeProduct_apply]

/-- The finite Blaschke product of a disjoint union of two families is the product of their
finite Blaschke products. -/
lemma blaschkeProduct_sumElim (a : ι → ℂ) (n : ι → ℕ) (b : κ → ℂ) (m : κ → ℕ) :
    blaschkeProduct (Sum.elim a b) (Sum.elim n m) = blaschkeProduct a n * blaschkeProduct b m := by
  ext z
  simp [blaschkeProduct_apply, Fintype.prod_sum_type]

/-- The finite Blaschke product of two concatenated `Fin`-indexed families is the product of their
finite Blaschke products. -/
lemma blaschkeProduct_finAppend {k l : ℕ} (a : Fin k → ℂ) (n : Fin k → ℕ) (b : Fin l → ℂ)
    (m : Fin l → ℕ) :
    blaschkeProduct (Fin.append a b) (Fin.append n m) =
      blaschkeProduct a n * blaschkeProduct b m := by
  ext z
  simp [blaschkeProduct_apply, Fin.prod_univ_add]

/-- A finite Blaschke product is analytic on a neighbourhood of the closed unit disc. -/
lemma analyticOnNhd_blaschkeProduct (a : ι → ℂ) (n : ι → ℕ) :
    AnalyticOnNhd ℂ (blaschkeProduct a n) (closedBall 0 1) := by
  rw [funext (blaschkeProduct_apply a n)]
  exact Finset.analyticOnNhd_fun_prod _ fun i _ => (analyticOnNhd_blaschkeFactor (a i)).pow (n i)

variable {a : ι → ℂ} {n : ι → ℕ}

/-- A finite Blaschke product with parameters in the closed unit disc has modulus one on the unit
circle. -/
lemma norm_blaschkeProduct_eq_one (ha : ∀ i, ‖a i‖ ≤ 1) (hz : ‖z‖ = 1) :
    ‖blaschkeProduct a n z‖ = 1 := by
  simp [blaschkeProduct_apply, norm_blaschkeFactor_eq_one (ha _) hz]

/-- A finite Blaschke product whose parameters all lie on the unit circle has modulus one
everywhere. -/
lemma norm_blaschkeProduct_of_forall_norm_eq_one (ha : ∀ i, ‖a i‖ = 1) (z : ℂ) :
    ‖blaschkeProduct a n z‖ = 1 := by
  simp [blaschkeProduct_apply, norm_blaschkeFactor_of_norm_eq_one (ha _)]

/-- A finite Blaschke product with parameters in the closed unit disc maps the closed unit disc
into itself. -/
lemma norm_blaschkeProduct_le_one (ha : ∀ i, ‖a i‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖blaschkeProduct a n z‖ ≤ 1 := by
  rw [blaschkeProduct_apply, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_blaschkeFactor_le_one (ha i) hz)

/-- On the open unit disc, a finite Blaschke product with parameters in the closed unit disc has
modulus less than one exactly when some interior parameter has positive multiplicity; otherwise
it has modulus one there. -/
lemma norm_blaschkeProduct_lt_one_iff (ha : ∀ i, ‖a i‖ ≤ 1) (hz : ‖z‖ < 1) :
    ‖blaschkeProduct a n z‖ < 1 ↔ ∃ i, ‖a i‖ < 1 ∧ n i ≠ 0 := by
  constructor
  · intro h
    by_contra! hne
    refine h.ne ?_
    rw [blaschkeProduct_apply, norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rcases (ha i).lt_or_eq with hai | hai
    · simp [hne i hai]
    · rw [norm_pow, norm_blaschkeFactor_of_norm_eq_one hai, one_pow]
  · rintro ⟨i, hai, hni⟩
    classical
    rw [blaschkeProduct_apply, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt ?_
    · exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (norm_blaschkeFactor_le_one (ha j) hz.le)
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (norm_blaschkeFactor_lt_one hai hz) hni

/-- In the closed unit disc, a finite Blaschke product vanishes exactly at its interior parameters
of positive multiplicity. -/
lemma blaschkeProduct_eq_zero_iff (hz : ‖z‖ ≤ 1) :
    blaschkeProduct a n z = 0 ↔ ∃ i, n i ≠ 0 ∧ ‖a i‖ < 1 ∧ z = a i := by
  simp [blaschkeProduct_apply, Finset.prod_eq_zero_iff, pow_eq_zero_iff',
    blaschkeFactor_eq_zero_iff hz, and_comm]

/-- For an interior parameter `u ∈ ball 0 r` (`0 < r`), the rescaled Blaschke factor
`z ↦ blaschkeFactor (u / r) (z / r)` is the reciprocal of Mathlib's canonical factor
`Complex.canonicalFactor r u`. -/
lemma blaschkeFactor_div_eq_inv_canonicalFactor {u : ℂ} {r : ℝ} (hu : u ∈ ball 0 r) (z : ℂ) :
    blaschkeFactor (u / r) (z / r) = (canonicalFactor r u z)⁻¹ := by
  have hr : 0 < r := pos_of_mem_ball hu
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hur : ‖u / r‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
    exact mem_ball_zero_iff.mp hu
  have hnum : (r : ℂ) ^ 2 * (z / r - u / r) = r * (z - u) := by field_simp
  have hden : (r : ℂ) ^ 2 * (1 - conj (u / r) * (z / r)) = r ^ 2 - conj u * z := by
    rw [map_div₀, conj_ofReal]
    field_simp
  rw [blaschkeFactor_of_norm_lt_one hur, canonicalFactor_apply, inv_div,
    ← mul_div_mul_left _ _ (pow_ne_zero 2 hr0), hnum, hden]

/-- For any `c : ℂ`, the rescaled Blaschke product `z ↦ blaschkeProduct a n (z / c)` is analytic on
a neighbourhood of `closedBall 0 ‖c‖`. -/
lemma analyticOnNhd_blaschkeProduct_div (a : ι → ℂ) (n : ι → ℕ) (c : ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ blaschkeProduct a n (z / c)) (closedBall 0 ‖c‖) := by
  intro z hz
  have hzr : z / c ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, norm_div]
    exact div_le_one_of_le₀ (mem_closedBall_zero_iff.mp hz) (norm_nonneg c)
  exact (analyticOnNhd_blaschkeProduct a n (z / c) hzr).fun_comp
    (f := fun w : ℂ ↦ w / c) analyticAt_id.div_const

/-! ### Finite Blaschke products on the open disc -/

/-- `f` is a finite Blaschke product of degree `n` on the open unit disc: there it equals
`z ↦ c * ∏ i, blaschkeFactor (a i) z`, that is `c * ∏ i, (z - a i) / (1 - conj (a i) * z)`, for a
constant `c` of modulus one and `n` parameters `a i` in the open unit disc.  The values of `f` off
the open disc play no role.  Degree `0` means a constant of modulus one on the disc. -/
def IsFiniteBlaschkeProduct (f : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ (c : ℂ) (a : Fin n → ℂ), ‖c‖ = 1 ∧ (∀ i, ‖a i‖ < 1) ∧
    EqOn f (fun z ↦ c * ∏ i, blaschkeFactor (a i) z) (ball 0 1)

variable {f g : ℂ → ℂ} {m : ℕ}

/-- The defining property of a finite Blaschke product of degree `n` on the open unit disc. -/
theorem isFiniteBlaschkeProduct_iff {n : ℕ} :
    IsFiniteBlaschkeProduct f n ↔ ∃ (c : ℂ) (a : Fin n → ℂ), ‖c‖ = 1 ∧ (∀ i, ‖a i‖ < 1) ∧
      EqOn f (fun z ↦ c * ∏ i, blaschkeFactor (a i) z) (ball 0 1) :=
  Iff.rfl

/-- A function agreeing on the open unit disc with a finite Blaschke product of degree `n` is one
of degree `n`. -/
theorem IsFiniteBlaschkeProduct.congr {n : ℕ} (hf : IsFiniteBlaschkeProduct f n)
    (h : EqOn f g (ball 0 1)) : IsFiniteBlaschkeProduct g n := by
  obtain ⟨c, a, hc, ha, hf⟩ := hf
  exact ⟨c, a, hc, ha, h.symm.trans hf⟩

/-- The finite Blaschke products of degree `0` are the functions that are constant of modulus one
on the open unit disc. -/
theorem isFiniteBlaschkeProduct_zero_iff :
    IsFiniteBlaschkeProduct f 0 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun _ ↦ c) (ball 0 1) := by
  simp [isFiniteBlaschkeProduct_iff]

/-- A Blaschke factor with an interior parameter is a finite Blaschke product of degree `1`. -/
theorem isFiniteBlaschkeProduct_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) :
    IsFiniteBlaschkeProduct (blaschkeFactor a) 1 :=
  ⟨1, fun _ ↦ a, norm_one, fun _ ↦ ha, fun z _ ↦ by simp⟩

/-- The product of finite Blaschke products of degrees `m` and `n` is a finite Blaschke product of
degree `m + n`. -/
theorem IsFiniteBlaschkeProduct.mul {n : ℕ} (hf : IsFiniteBlaschkeProduct f m)
    (hg : IsFiniteBlaschkeProduct g n) : IsFiniteBlaschkeProduct (f * g) (m + n) := by
  obtain ⟨c, a, hc, ha, hf⟩ := hf
  obtain ⟨d, b, hd, hb, hg⟩ := hg
  refine ⟨c * d, Fin.append a b, by rw [norm_mul, hc, hd, one_mul],
    Fin.addCases (by simpa using ha) (by simpa using hb), fun z hz ↦ ?_⟩
  simp only [Pi.mul_apply, hf hz, hg hz, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

/-- A finite Blaschke product is holomorphic on the open unit disc. -/
theorem IsFiniteBlaschkeProduct.differentiableOn {n : ℕ} (hf : IsFiniteBlaschkeProduct f n) :
    DifferentiableOn ℂ f (ball 0 1) := by
  obtain ⟨c, a, -, -, hf⟩ := hf
  refine DifferentiableOn.congr (fun z hz ↦ ?_) hf
  have hprod : AnalyticAt ℂ (fun z ↦ ∏ i, blaschkeFactor (a i) z) z :=
    Finset.analyticAt_fun_prod _ fun i _ ↦
      analyticOnNhd_blaschkeFactor (a i) z (ball_subset_closedBall hz)
  exact (analyticAt_const.mul hprod).differentiableAt.differentiableWithinAt

/-- At a point of the open unit disc, a finite Blaschke product of positive degree has modulus
less than one. -/
theorem IsFiniteBlaschkeProduct.norm_apply_lt_one {n : ℕ} (hf : IsFiniteBlaschkeProduct f n)
    (hn : n ≠ 0) {z : ℂ} (hz : z ∈ ball 0 1) : ‖f z‖ < 1 := by
  obtain ⟨c, a, hc, ha, hf⟩ := hf
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [hf hz, norm_mul, hc, one_mul]
  simpa [blaschkeProduct_apply] using (norm_blaschkeProduct_lt_one_iff (n := fun _ ↦ 1)
    (fun i ↦ (ha i).le) hz').mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩, ha _, one_ne_zero⟩

/-- A finite Blaschke product maps the open unit disc into the closed unit disc. -/
theorem IsFiniteBlaschkeProduct.mapsTo {n : ℕ} (hf : IsFiniteBlaschkeProduct f n) :
    MapsTo f (ball 0 1) (closedBall 0 1) := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨c, hc, hf⟩ := isFiniteBlaschkeProduct_zero_iff.mp hf
    rw [hf hz, hc]
  · exact (hf.norm_apply_lt_one hn hz).le

/-- If a finite Blaschke product of degree `n + 1` vanishes at a point `w` of the open unit disc,
it is the Blaschke factor at `w` times a finite Blaschke product of degree `n` on the disc. -/
theorem IsFiniteBlaschkeProduct.exists_eqOn_blaschkeFactor_mul {n : ℕ}
    (hf : IsFiniteBlaschkeProduct f (n + 1)) {w : ℂ} (hw : w ∈ ball 0 1) (h : f w = 0) :
    ∃ g, IsFiniteBlaschkeProduct g n ∧ EqOn f (fun z ↦ blaschkeFactor w z * g z) (ball 0 1) := by
  obtain ⟨c, a, hc, ha, hf⟩ := hf
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  rw [hf hw, mul_eq_zero, or_iff_right hc0, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  obtain ⟨-, rfl⟩ := (blaschkeFactor_eq_zero_iff (mem_closedBall_zero_iff.mp
    (ball_subset_closedBall hw))).mp hi
  refine ⟨fun z ↦ c * ∏ j, blaschkeFactor (a (i.succAbove j)) z,
    ⟨c, fun j ↦ a (i.succAbove j), hc, fun j ↦ ha _, fun _ _ ↦ rfl⟩, fun z hz ↦ ?_⟩
  simp only [hf hz, Fin.prod_univ_succAbove _ i]
  ring

/-- For a constant `c` of modulus one, parameters `a i` in the open unit disc and `‖γ‖ < 1`, every
solution `w` of `c * ∏ i, (w - a i) = γ * ∏ i, (1 - conj (a i) * w)` lies in the open unit disc:
for `‖w‖ ≥ 1` the left side has the larger modulus. -/
private theorem norm_lt_one_of_mul_prod_eq {c γ w : ℂ} (hc : ‖c‖ = 1) (hγ : ‖γ‖ < 1)
    {a : Fin m → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (hw : c * ∏ i, (w - a i) = γ * ∏ i, (1 - conj (a i) * w)) : ‖w‖ < 1 := by
  by_contra! hw1
  have hP0 : ∏ i, (w - a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    sub_ne_zero.mpr fun h ↦ (lt_of_lt_of_le (ha i) (h ▸ hw1)).false
  have hQP : ‖∏ i, (1 - conj (a i) * w)‖ ≤ ‖∏ i, (w - a i)‖ := by
    rw [norm_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have hid := norm_sq_one_sub_conj_mul_sub_norm_sq_sub w (a i)
    have h1 : 0 ≤ ‖w‖ ^ 2 - 1 := by nlinarith [norm_nonneg w]
    have h2 : 0 ≤ 1 - ‖a i‖ ^ 2 := by nlinarith [norm_nonneg (a i), ha i]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by nlinarith)
  have hlt : ‖γ * ∏ i, (1 - conj (a i) * w)‖ < ‖c * ∏ i, (w - a i)‖ := by
    rw [norm_mul, norm_mul, hc, one_mul]
    exact (mul_le_mul_of_nonneg_left hQP (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hP0) hγ)
  rw [hw] at hlt
  exact hlt.false

open Polynomial in
/-- For a constant `c` of modulus one, parameters `a i` in the open unit disc and `‖γ‖ < 1`, the
polynomial `c * ∏ i, (z - a i) - γ * ∏ i, (1 - conj (a i) * z)` has degree exactly `m`, and all of
its roots lie in the open unit disc. -/
private theorem exists_mul_prod_sub_mul_prod_eq {c γ : ℂ} (hc : ‖c‖ = 1) (hγ : ‖γ‖ < 1)
    {a : Fin m → ℂ} (ha : ∀ i, ‖a i‖ < 1) :
    ∃ (l : ℂ) (b : Fin m → ℂ), l ≠ 0 ∧ (∀ j, ‖b j‖ < 1) ∧ ∀ z : ℂ,
      c * ∏ i, (z - a i) - γ * ∏ i, (1 - conj (a i) * z) = l * ∏ j, (z - b j) := by
  classical
  set R : ℂ[X] := C c * ∏ i, (X - C (a i)) - C γ * ∏ i, (1 - C (conj (a i)) * X) with hR
  have heval : ∀ z, R.eval z = c * ∏ i, (z - a i) - γ * ∏ i, (1 - conj (a i) * z) := by
    intro z
    simp [hR, eval_prod]
  -- `R` has degree at most `m`, and its coefficient of degree `m` is `l ≠ 0`.
  have hlin (p : Fin m → ℂ[X]) (hp : ∀ i, (p i).natDegree ≤ 1) : (∏ i, p i).natDegree ≤ m :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ hp i).trans (by simp))
  have hP1 : ∀ i, (X - C (a i)).natDegree ≤ 1 := fun i ↦ by compute_degree
  have hQ1 : ∀ i, ((1 : ℂ[X]) - C (conj (a i)) * X).natDegree ≤ 1 := fun i ↦ by compute_degree
  set l := c - γ * ∏ i, -conj (a i) with hl
  have hcoeff : R.coeff m = l := by
    have hPc := coeff_prod_of_natDegree_le (s := Finset.univ) _ 1 fun i _ ↦ hP1 i
    have hQc := coeff_prod_of_natDegree_le (s := Finset.univ) _ 1 fun i _ ↦ hQ1 i
    simp only [Finset.card_univ, Fintype.card_fin, mul_one] at hPc hQc
    simp only [hR, coeff_sub, coeff_C_mul, hPc, hQc, coeff_one, hl]
    simp
  have hl0 : l ≠ 0 := by
    intro h0
    have hlt : ‖γ * ∏ i, -conj (a i)‖ < 1 := by
      rw [norm_mul, norm_prod]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt hγ
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
        rw [norm_neg, Complex.norm_conj]; exact (ha i).le
    rw [hl, sub_eq_zero] at h0
    rw [← h0, hc] at hlt
    exact hlt.false
  have hdeg : R.natDegree = m := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (hcoeff ▸ hl0)
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hlin _ hP1))
      ((natDegree_C_mul_le _ _).trans (hlin _ hQ1)))
  have hR0 : R ≠ 0 := fun h ↦ hl0 (by rw [← hcoeff, h, coeff_zero])
  -- Over `ℂ`, `R` is `l` times the product of `X - C b` over its `m` roots `b`.
  have hroots := IsAlgClosed.card_roots_eq_natDegree (p := R)
  obtain ⟨b, hb⟩ := Multiset.exists_fin_univ_val_map_eq (hroots.trans hdeg)
  refine ⟨l, b, hl0, fun j ↦ ?_, fun z ↦ ?_⟩
  · have hroot : R.eval (b j) = 0 :=
      (mem_roots hR0).mp (hb ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ j))
    rw [heval, sub_eq_zero] at hroot
    exact norm_lt_one_of_mul_prod_eq hc hγ ha hroot
  · rw [← heval, ← C_leadingCoeff_mul_prod_multiset_X_sub_C hroots, leadingCoeff, hdeg, hcoeff,
      eval_mul, eval_C, eval_multiset_prod, ← hb, Multiset.map_map]
    simp [Finset.prod_eq_multiset_prod, Function.comp_def]

/-- The reflected identity: for `c`, `γ`, `a`, `l` and `b` as in
`exists_mul_prod_sub_mul_prod_eq`, the denominator `∏ i, (1 - conj (a i) * z) - conj γ * c *
∏ i, (z - a i)` is `c * conj l * ∏ j, (1 - conj (b j) * z)`. -/
private theorem prod_sub_mul_prod_eq {c γ l : ℂ} (hc : ‖c‖ = 1) {a b : Fin m → ℂ}
    (h : ∀ z : ℂ, c * ∏ i, (z - a i) - γ * ∏ i, (1 - conj (a i) * z) = l * ∏ j, (z - b j))
    (z : ℂ) :
    ∏ i, (1 - conj (a i) * z) - conj γ * c * ∏ i, (z - a i) =
      c * conj l * ∏ j, (1 - conj (b j) * z) := by
  have hcc : c * conj c = 1 := by
    rw [Complex.mul_conj', hc, Complex.ofReal_one, one_pow]
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ))
    (f := fun z ↦ ∏ i, (1 - conj (a i) * z) - conj γ * c * ∏ i, (z - a i))
    (g := fun z ↦ c * conj l * ∏ j, (1 - conj (b j) * z)) (by fun_prop) (by fun_prop)
    fun z hz ↦ ?_) z
  have hz0 : z ≠ 0 := hz
  have hw := congrArg conj (h (conj z)⁻¹)
  simp only [map_sub, map_mul] at hw
  have h1 := pow_card_mul_conj_prod_inv_conj_sub hz0 Finset.univ a
  have h2 := pow_card_mul_conj_prod_one_sub_conj_mul_inv_conj hz0 Finset.univ a
  have h3 := pow_card_mul_conj_prod_inv_conj_sub hz0 Finset.univ b
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2 h3
  linear_combination (c * z ^ m) * hw - h1 + conj γ * c * h2 + c * conj l * h3 -
    z ^ m * conj (∏ i, ((conj z)⁻¹ - a i)) * hcc

/-- Composing a finite Blaschke product of degree `m` with the disc automorphism
`blaschkeFactor γ`, `‖γ‖ < 1`, gives a finite Blaschke product of degree `m`. -/
theorem IsFiniteBlaschkeProduct.blaschkeFactor_comp (hf : IsFiniteBlaschkeProduct f m)
    {γ : ℂ} (hγ : ‖γ‖ < 1) : IsFiniteBlaschkeProduct (fun z ↦ blaschkeFactor γ (f z)) m := by
  obtain ⟨c, a, hc, ha, hf⟩ := hf
  obtain ⟨l, b, hl0, hb, hR⟩ := exists_mul_prod_sub_mul_prod_eq hc hγ ha
  have hD := prod_sub_mul_prod_eq hc hR
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hl0' : conj l ≠ 0 := (map_ne_zero _).mpr hl0
  refine ⟨l / (c * conj l), b, ?_, hb, fun z hz ↦ ?_⟩
  · rw [norm_div, norm_mul, hc, Complex.norm_conj, one_mul, div_self (norm_ne_zero_iff.mpr hl0)]
  have hz' : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hQ : ∏ i, (1 - conj (a i) * z) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz' (ha i)
  have hQb : ∏ j, (1 - conj (b j) * z) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz' (hb j)
  have hfz : f z = c * (∏ i, (z - a i)) / ∏ i, (1 - conj (a i) * z) := by
    simp only [hf hz, blaschkeFactor_of_norm_lt_one (ha _), Finset.prod_div_distrib,
      mul_div_assoc]
  simp only [blaschkeFactor_of_norm_lt_one hγ, blaschkeFactor_of_norm_lt_one (hb _),
    Finset.prod_div_distrib]
  have hnum : f z - γ = l * (∏ j, (z - b j)) / ∏ i, (1 - conj (a i) * z) := by
    rw [← hR z, hfz]
    generalize ∏ i, (1 - conj (a i) * z) = Q at hQ ⊢
    field_simp
  have hden : 1 - conj γ * f z =
      c * conj l * (∏ j, (1 - conj (b j) * z)) / ∏ i, (1 - conj (a i) * z) := by
    rw [← hD z, hfz]
    generalize ∏ i, (1 - conj (a i) * z) = Q at hQ ⊢
    field_simp
  rw [hnum, hden]
  generalize ∏ i, (1 - conj (a i) * z) = Q at hQ ⊢
  generalize ∏ j, (1 - conj (b j) * z) = Qb at hQb ⊢
  field_simp

/-- If `f` and `g` are finite Blaschke products of degrees `m` and `n` with `n ≠ 0`, then `f ∘ g` is
a finite Blaschke product of degree `m * n`. -/
theorem IsFiniteBlaschkeProduct.comp {n : ℕ} (hf : IsFiniteBlaschkeProduct f m)
    (hg : IsFiniteBlaschkeProduct g n) (hn : n ≠ 0) : IsFiniteBlaschkeProduct (f ∘ g) (m * n) := by
  obtain ⟨c, a, hc, ha, hf⟩ := hf
  -- Each factor of `f`, composed with `g`, is a unimodular constant times `n` factors.
  choose u b hu hb h using fun i ↦ isFiniteBlaschkeProduct_iff.mp (hg.blaschkeFactor_comp (ha i))
  refine ⟨c * ∏ i, u i, fun k ↦ b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    by simp [hc, hu], fun k ↦ hb _ _, fun z hz ↦ ?_⟩
  have hz' := mem_ball_zero_iff.mpr (hg.norm_apply_lt_one hn hz)
  beta_reduce
  rw [finProdFinEquiv.symm.prod_comp fun p ↦ blaschkeFactor (b p.1 p.2) z, Fintype.prod_prod_type]
  simp only [Function.comp_apply, hf hz', fun i ↦ h i hz, Finset.prod_mul_distrib, mul_assoc]

/-- For `‖γ‖ < 1`, precomposing a finite Blaschke product of degree `m` with the disc automorphism
`blaschkeFactor γ` gives a finite Blaschke product of degree `m`. -/
theorem IsFiniteBlaschkeProduct.comp_blaschkeFactor (hf : IsFiniteBlaschkeProduct f m) {γ : ℂ}
    (hγ : ‖γ‖ < 1) : IsFiniteBlaschkeProduct (fun z ↦ f (blaschkeFactor γ z)) m := by
  simpa only [mul_one, Function.comp_def] using
    hf.comp (isFiniteBlaschkeProduct_blaschkeFactor hγ) one_ne_zero

/-- For `‖γ‖ < 1`, the function `z ↦ f (blaschkeFactor γ z)` is a finite Blaschke product of degree
`m` if and only if `f` is. -/
theorem isFiniteBlaschkeProduct_comp_blaschkeFactor_iff {γ : ℂ} (hγ : ‖γ‖ < 1) :
    IsFiniteBlaschkeProduct (fun z ↦ f (blaschkeFactor γ z)) m ↔ IsFiniteBlaschkeProduct f m := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_blaschkeFactor hγ⟩
  have hγ' : ‖-γ‖ < 1 := by rwa [norm_neg]
  refine (h.comp_blaschkeFactor hγ').congr fun z hz ↦ congrArg f ?_
  simpa only [neg_neg] using
    blaschkeFactor_neg_apply_blaschkeFactor hγ' (mem_ball_zero_iff.mp hz).le

end TauCeti

open Complex Filter Metric Set Topology

/-- **Blaschke factorization on a disc of radius `r`.** If `g` is analytic on a neighbourhood of
`closedBall 0 r` and has no zeros on `sphere 0 r`, then `g` factors on `closedBall 0 r` as
`g z = blaschkeProduct a n (z / r) * G z`, where `a` is a finite family of interior parameters
(`‖a i‖ < 1`) and `G` is analytic and zero-free on `closedBall 0 r`. -/
theorem AnalyticOnNhd.exists_blaschkeProduct_div_mul_eq {g : ℂ → ℂ} {r : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 r)) (hs : ∀ w ∈ sphere 0 r, g w ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (n : ι → ℕ) (G : ℂ → ℂ),
      (∀ i, ‖a i‖ < 1) ∧ AnalyticOnNhd ℂ G (closedBall 0 r) ∧
      (∀ z ∈ closedBall 0 r, G z ≠ 0) ∧
      ∀ z ∈ closedBall 0 r, g z = TauCeti.blaschkeProduct a n (z / r) * G z := by
  classical
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr
  · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, 1, fun i ↦ i.elim, analyticOnNhd_const,
      by simp, by simp [closedBall_eq_empty.mpr hr_neg]⟩
  · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, g, fun i ↦ i.elim, hg, fun z hz ↦ ?_,
      fun z _ ↦ by simp⟩
    rw [closedBall_zero, mem_singleton_iff] at hz
    exact hs z (by simp [hz])
  · have hord : ∀ u : closedBall (0 : ℂ) r, meromorphicOrderAt g u ≠ ⊤ := fun u ↦
      hg.meromorphicOrderAt_ne_top_of_forall_mem_sphere_ne_zero hs u.property
    obtain ⟨G, D⟩ := hg.meromorphicOn.exists_ecanonicalDecomp hord
    have hdiv_sphere : ∀ v : ℂ, MeromorphicOn.divisor g (sphere 0 r) v = 0 := fun v ↦ by
      by_cases hv : v ∈ sphere 0 r
      · simp [MeromorphicOn.divisor_apply (hg.meromorphicOn.mono_set sphere_subset_closedBall) hv,
          (hg v (sphere_subset_closedBall hv)).meromorphicOrderAt_eq,
          (hg v (sphere_subset_closedBall hv)).analyticOrderAt_eq_zero.mpr (hs v hv)]
      · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hv
    set d := MeromorphicOn.divisor g (ball 0 r) with hd_def
    have hd_fin : d.support.Finite := hg.meromorphicOn.divisor_ball_support_finite
    let s : Finset ℂ := hd_fin.toFinset
    have hs_ball : ∀ i : s, (i : ℂ) ∈ ball 0 r := fun i ↦
      d.supportWithinDomain (hd_fin.mem_toFinset.mp i.property)
    have hd_nonneg : ∀ u : ℂ, 0 ≤ d u :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hg.mono ball_subset_closedBall)
    let a : s → ℂ := fun i ↦ (i : ℂ) / r
    let n : s → ℕ := fun i ↦ (d i).toNat
    have ha : ∀ i : s, ‖a i‖ < 1 := fun i ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
      exact mem_ball_zero_iff.mp (hs_ball i)
    -- Identify the product of reciprocal canonical factors with the rescaled Blaschke product.
    have hprod : ∀ z : ℂ, (∏ᶠ u, canonicalFactor r u ^ (-d u)) z =
        TauCeti.blaschkeProduct a n (z / r) := by
      have hmul_sub : (fun u ↦ canonicalFactor r u ^ (-d u)).mulSupport ⊆ (s : Set ℂ) := by
        intro u hu
        rw [Finset.mem_coe, hd_fin.mem_toFinset, Function.mem_support]
        exact fun hdu ↦ hu (by simp [hdu])
      intro z
      rw [finprod_eq_prod_of_mulSupport_subset _ hmul_sub, Finset.prod_apply,
        TauCeti.blaschkeProduct_apply, ← Finset.prod_coe_sort s]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hdi : (n i : ℤ) = d i := Int.toNat_of_nonneg (hd_nonneg i)
      simp only [a, ← hdi, zpow_neg, zpow_natCast, ← inv_pow, Pi.pow_apply,
        TauCeti.blaschkeFactor_div_eq_inv_canonicalFactor (hs_ball i) z]
    refine ⟨s, inferInstance, a, n, G, ha, D.analyticOnNhd, D.ne_zero, ?_⟩
    have hB_an : AnalyticOnNhd ℂ (fun z ↦ TauCeti.blaschkeProduct a n (z / r) * G z)
        (closedBall 0 r) :=
      ((TauCeti.analyticOnNhd_blaschkeProduct_div a n r).mono
        (closedBall_subset_closedBall (by simp [Complex.norm_real, le_abs_self]))).mul
        D.analyticOnNhd
    have h0_mem : (0 : ℂ) ∈ closedBall 0 r := mem_closedBall_self hr.le
    have hfreq : ∃ᶠ x in 𝓝[≠] (0 : ℂ), g x = TauCeti.blaschkeProduct a n (x / r) * G x := by
      refine Eventually.frequently ?_
      filter_upwards [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp D.eventuallyEq 0
        h0_mem, nhdsWithin_le_nhds (closedBall_mem_nhds 0 hr)] with x hx hxU
      simpa only [Function.factorizedRational, hdiv_sphere, zpow_zero, finprod_one, mul_one,
        smul_eq_mul, Pi.mul_apply, ← hd_def, hprod x] using hx hxU
    exact fun z hz ↦ hg.eqOn_of_preconnected_of_frequently_eq hB_an
      (convex_closedBall 0 r).isPreconnected h0_mem hfreq hz

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.Projective
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Soluble binary quartic forms

A binary quartic form `f` over a field `K` is *`K`-soluble* when `z² = f(x, y)` has a solution
with `x, y, z ∈ K` and `(x, y) ≠ (0, 0)`; the coordinate `z` may vanish. For a form of nonzero
discriminant in characteristic other than two, this says that the genus-one curve
`z² = f(x, y)` has a `K`-point, but the definition does not refer to curves.

In two-descent, the soluble binary quartics with invariants `I` and `J` are the ones whose
`PGL₂(K)`-orbits correspond to the classes in `E(K) / 2 E(K)` of the curve with these
invariants, and the locally soluble integral quartics count the `2`-Selmer elements.

## Main results

* `TauCeti.BinaryQuartic.IsSoluble`: solubility of `z² = f(x, y)` over the coefficient field.
* `TauCeti.BinaryQuartic.IsSoluble.of_eval_eq_zero` and
  `TauCeti.BinaryQuartic.IsSoluble.of_isSquare_coeff_zero`: a zero in `ℙ¹(K)` or a square
  leading coefficient gives a solution.
* `TauCeti.BinaryQuartic.IsSoluble.map`: solubility is stable under field extension, and
  `TauCeti.BinaryQuartic.isSoluble_comp_iff_of_comp_eq`: base changes that differ by a field
  isomorphism are soluble together.
* `TauCeti.BinaryQuartic.isSoluble_smul_projGenLinGroup_iff`: solubility is invariant under
  the determinant-twisted action of `PGL₂(K)`, and likewise under the ordinary action of
  `GL₂(K)` and scaling by nonzero squares.
* `TauCeti.BinaryQuartic.isSoluble_real_iff`: over `ℝ` a form is soluble exactly when it is not
  negative definite, that is, when it takes a nonnegative value away from the origin;
  `TauCeti.BinaryQuartic.not_isSoluble_real_iff` states the insoluble case.

## References

* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §3.1 and
  §3.6.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti.BinaryQuartic

variable {K L : Type*} [Field K] [Field L] {f : BinaryQuartic K}

/-- A binary quartic form `f` over a field `K` is `K`-soluble when `z² = f(x, y)` has a solution
with `x, y, z ∈ K` and `(x, y) ≠ (0, 0)`. -/
def IsSoluble (f : BinaryQuartic K) : Prop :=
  ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0) ∧ z ^ 2 = eval f x y

/-- Unfolds the definition of `IsSoluble`. -/
theorem isSoluble_iff :
    IsSoluble f ↔ ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0) ∧ z ^ 2 = eval f x y :=
  Iff.rfl

/-- A form is soluble exactly when it takes a square value away from the origin. -/
theorem isSoluble_iff_exists_isSquare :
    IsSoluble f ↔ ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ IsSquare (eval f x y) := by
  simp only [isSoluble_iff, IsSquare, ← sq, eq_comm (b := eval f _ _)]
  grind

/-- A square value of the form away from the origin gives a solution. -/
theorem IsSoluble.of_isSquare_eval {x y : K} (hxy : x ≠ 0 ∨ y ≠ 0) (h : IsSquare (eval f x y)) :
    IsSoluble f :=
  isSoluble_iff_exists_isSquare.mpr ⟨x, y, hxy, h⟩

/-- A zero of the form in `ℙ¹(K)` gives a solution with `z = 0`. -/
theorem IsSoluble.of_eval_eq_zero {x y : K} (hxy : x ≠ 0 ∨ y ≠ 0) (h : eval f x y = 0) :
    IsSoluble f :=
  ⟨x, y, 0, hxy, by rw [h, zero_pow two_ne_zero]⟩

/-- A form whose leading coefficient `f(1, 0)` is a square is soluble. -/
theorem IsSoluble.of_isSquare_coeff_zero (h : IsSquare (f 0)) : IsSoluble f :=
  .of_isSquare_eval (x := 1) (y := 0) (.inl one_ne_zero) (by simpa [eval_def] using h)

/-- Solubility is stable under field extension, or more generally under any field
homomorphism applied to the coefficients. -/
theorem IsSoluble.map (φ : K →+* L) (h : IsSoluble f) : IsSoluble (φ ∘ f) := by
  obtain ⟨x, y, z, hxy, hz⟩ := h
  refine ⟨φ x, φ y, φ z, ?_, by rw [eval_comp, ← hz, map_pow]⟩
  simpa only [ne_eq, map_eq_zero] using hxy

/-- Solubility is invariant under an isomorphism of coefficient fields. -/
@[simp] theorem isSoluble_comp_ringEquiv_iff (e : K ≃+* L) :
    IsSoluble (e ∘ f) ↔ IsSoluble f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.toRingHom⟩
  simpa [Function.comp_def] using h.map e.symm.toRingHom

/-- Two base changes of a form that differ by a field isomorphism are soluble together. -/
theorem isSoluble_comp_iff_of_comp_eq {M : Type*} [Field M] (e : L ≃+* M) {φ : K →+* L}
    {ψ : K →+* M} (h : (e : L →+* M).comp φ = ψ) :
    IsSoluble (φ ∘ f) ↔ IsSoluble (ψ ∘ f) := by
  subst h
  exact (isSoluble_comp_ringEquiv_iff e).symm

/-- Scaling a form by a nonzero square does not change its solubility. -/
@[simp] theorem isSoluble_sq_smul_iff {c : K} (hc : c ≠ 0) :
    IsSoluble (c ^ 2 • f) ↔ IsSoluble f := by
  refine ⟨fun ⟨x, y, z, hxy, hz⟩ ↦ ⟨x, y, z / c, hxy, ?_⟩,
    fun ⟨x, y, z, hxy, hz⟩ ↦ ⟨x, y, c * z, hxy, ?_⟩⟩
  · rw [eval_smul] at hz
    rw [div_pow, hz, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)]
  · rw [eval_smul, mul_pow, hz]

/-- A solution of `g • f` at `(x, y)` is a solution of `f` at the row vector `(x, y) g`, which
is nonzero since `det g ≠ 0`: multiplying back by the adjugate shows that `x det g` and
`y det g` vanish whenever `(x, y) g` does. -/
private theorem IsSoluble.of_smul_generalLinearGroup (g : GL (Fin 2) K)
    (h : IsSoluble (g • f)) : IsSoluble f := by
  obtain ⟨x, y, z, hxy, hz⟩ := h
  refine ⟨g 0 0 * x + g 1 0 * y, g 0 1 * x + g 1 1 * y, z, ?_,
    by rwa [eval_smul_generalLinearGroup] at hz⟩
  by_contra! h
  have hdet := (isUnits_det_units g).ne_zero
  rw [det_fin_two] at hdet
  have hx : x * (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 0 := by
    linear_combination g 1 1 * h.1 - g 1 0 * h.2
  have hy : y * (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 0 := by
    linear_combination g 0 0 * h.2 - g 0 1 * h.1
  exact hxy.elim (fun hx0 ↦ hx0 ((mul_eq_zero.mp hx).resolve_right hdet))
    (fun hy0 ↦ hy0 ((mul_eq_zero.mp hy).resolve_right hdet))

/-- Solubility is invariant under the ordinary action of `GL₂(K)`. -/
@[simp] theorem isSoluble_smul_generalLinearGroup_iff (g : GL (Fin 2) K) :
    IsSoluble (g • f) ↔ IsSoluble f :=
  ⟨.of_smul_generalLinearGroup g, fun h ↦ .of_smul_generalLinearGroup g⁻¹ (by rwa [inv_smul_smul])⟩

/-- Solubility is invariant under the determinant-twisted action of `GL₂(K)`. -/
@[simp] theorem isSoluble_twistedSMul_iff (g : GL (Fin 2) K) :
    IsSoluble (twistedSMul g f) ↔ IsSoluble f := by
  rw [twistedSMul_def, isSoluble_sq_smul_iff (Units.ne_zero _),
    isSoluble_smul_generalLinearGroup_iff]

/-- Solubility is invariant under the determinant-twisted action of `PGL₂(K)`. -/
@[simp] theorem isSoluble_smul_projGenLinGroup_iff (g : PGL(2, K)) :
    IsSoluble (g • f) ↔ IsSoluble f := by
  induction g using ProjGenLinGroup.induction_on with
  | mk g => rw [mk_smul, isSoluble_twistedSMul_iff]

/-- Over an ordered field, a soluble form takes a nonnegative value away from the origin. -/
theorem IsSoluble.exists_nonneg_eval [LinearOrder K] [IsOrderedRing K]
    (h : IsSoluble f) : ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ 0 ≤ eval f x y := by
  obtain ⟨x, y, z, hxy, hz⟩ := h
  exact ⟨x, y, hxy, hz ▸ sq_nonneg z⟩

/-- **Real solubility of binary quartic forms.** A real binary quartic form is `ℝ`-soluble
exactly when it is not negative definite, that is, when it takes a nonnegative value away from
the origin. -/
theorem isSoluble_real_iff {f : BinaryQuartic ℝ} :
    IsSoluble f ↔ ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ 0 ≤ eval f x y := by
  refine ⟨IsSoluble.exists_nonneg_eval, fun ⟨x, y, hxy, h⟩ ↦ ⟨x, y, √(eval f x y), hxy, ?_⟩⟩
  rw [Real.sq_sqrt h]

/-- A real binary quartic form is insoluble exactly when it is negative definite. -/
theorem not_isSoluble_real_iff {f : BinaryQuartic ℝ} :
    ¬ IsSoluble f ↔ ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → eval f x y < 0 := by
  simp only [isSoluble_real_iff, not_exists, not_and, not_le]

end TauCeti.BinaryQuartic

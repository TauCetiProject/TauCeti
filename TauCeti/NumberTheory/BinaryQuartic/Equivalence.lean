/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.Covariant
public import TauCeti.NumberTheory.BinaryQuartic.Projective
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Criteria for the projective equivalence of binary quartics

Let `K` be a field of characteristic other than `3` and let `I, J ∈ K` with `4I³ ≠ J²`. This file
gives two criteria for binary quartics with invariants `I` and `J` to be equivalent under the
twisted action of `PGL₂(K)`. In characteristic `3` no quartic has such invariants, because
`27Δ = 4I³ - J²`.

* The quartics with a linear factor over `K`, that is a zero in `ℙ¹(K)`, form a single orbit, the
  one of `X³Y - (I/3)XY³ - (J/27)Y⁴`.
* Let `f` and `g` be two such quartics, in characteristic other than `2`, and suppose that the
  sextic covariant of `f` does not vanish at `(1, 0)`. If the comparison quartic
  `f₄(1, 0) g - f(1, 0) g₄` has a zero in `ℙ¹(K)`, then `f` and `g` are equivalent.

## Main definitions

* `TauCeti.BinaryQuartic.linearFactorForm I J`: the quartic `X³Y - (I/3)XY³ - (J/27)Y⁴`.

## Main results

* `TauCeti.BinaryQuartic.mem_orbit_linearFactorForm_iff`: the orbit of `linearFactorForm I J`
  consists of the quartics with invariants `I` and `J` and a zero in `ℙ¹(K)`.
* `TauCeti.BinaryQuartic.mem_orbit_of_eval_sub_eq_zero`: two quartics whose comparison quartic has
  a zero in `ℙ¹(K)` are equivalent, when the sextic covariant of the first does not vanish at
  `(1, 0)`.

## References

* J. E. Cremona, T. A. Fisher, *On the equivalence of binary quartics*, J. Symbolic Comput. 44
  (2009), 673–682, §2, Lemma 10.
-/

public section

open Matrix MulAction
open scoped MatrixGroups

namespace TauCeti.BinaryQuartic

variable {K : Type*} [Field K] {I J : K} {f g : BinaryQuartic K} {x y : K}

/-! ### Quartics with a linear factor -/

/-- If a form in the orbit of `f` has leading coefficient zero, then `f` has a zero in `ℙ¹(K)`. -/
private theorem exists_eval_eq_zero_of_mem_orbit (hg : g ∈ orbit (PGL(2, K)) f)
    (h : g 0 = 0) : ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ eval f x y = 0 := by
  obtain ⟨γ, rfl⟩ := hg
  induction γ using ProjGenLinGroup.induction_on with
  | mk γ =>
    dsimp only at h
    rw [mk_smul, twistedSMul_apply_zero] at h
    refine ⟨γ 0 0, γ 0 1, ?_, (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (Units.ne_zero _))⟩
    by_contra! h0
    exact (isUnits_det_units γ).ne_zero (by rw [det_fin_two, h0.1, h0.2]; ring)

/-- The quartic `X³Y - (I/3)XY³ - (J/27)Y⁴`, with the linear factor `Y`. In characteristic other
than `3` it has invariants `I` and `J`, and when `4I³ ≠ J²` its orbit consists of all quartics with
these invariants and a linear factor (`mem_orbit_linearFactorForm_iff`). -/
def linearFactorForm (I J : K) : BinaryQuartic K :=
  ![0, 1, 0, -I / 3, -J / 27]

/-- The coefficients of `linearFactorForm I J`. -/
theorem linearFactorForm_def (I J : K) : linearFactorForm I J = ![0, 1, 0, -I / 3, -J / 27] :=
  (rfl)

/-- The invariant `I` of `linearFactorForm I J` is `I`. -/
@[simp]
theorem invI_linearFactorForm [NeZero (3 : K)] (I J : K) : invI (linearFactorForm I J) = I := by
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  simp [invI_def, linearFactorForm_def]
  field_simp

/-- The invariant `J` of `linearFactorForm I J` is `J`. -/
@[simp]
theorem invJ_linearFactorForm [NeZero (3 : K)] (I J : K) : invJ (linearFactorForm I J) = J := by
  have h27 : (27 : K) ≠ 0 := by
    convert pow_ne_zero 3 (three_ne_zero (α := K)) using 1; norm_num
  simp [invJ_def, linearFactorForm_def]
  field_simp

/-- A quartic of nonzero discriminant with leading coefficient zero is equivalent to
`linearFactorForm I J`. -/
private theorem linearFactorForm_mem_orbit [NeZero (3 : K)] (hdisc : f.disc ≠ 0) (h0 : f 0 = 0) :
    linearFactorForm (invI f) (invJ f) ∈ orbit (PGL(2, K)) f := by
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  have h27 : (27 : K) ≠ 0 := by
    convert pow_ne_zero 3 (three_ne_zero (α := K)) using 1; norm_num
  have h1 : f 1 ≠ 0 := fun h1 ↦ hdisc (by simp [disc_def, h0, h1])
  refine ⟨ProjGenLinGroup.mk (GeneralLinearGroup.transposeMulEquiv (Fin 2)
    (GL2Borel.mk 1 (Units.mk0 _ h1) (-f 2 / 3))).unop, ?_⟩
  dsimp only
  rw [mk_smul, twistedSMul_def, smul_eq_subst, linearFactorForm_def, subst_def, invI_def, invJ_def]
  funext i
  fin_cases i <;>
    simp only [GeneralLinearGroup.det_unop_transposeMulEquiv, GL2Borel.det_mk, one_mul,
      GeneralLinearGroup.coe_unop_transposeMulEquiv, GL2Borel.coe_mk, eval_def, h0, Pi.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, transpose_apply, Units.val_one,
      Units.val_mk0, Units.val_inv_eq_inv_val, of_apply, cons_val_zero, cons_val_one, cons_val] <;>
    field_simp <;> ring

/-- **The orbit of quartics with a linear factor.** A binary quartic with invariants `I` and `J`,
where `4I³ ≠ J²`, is equivalent to `X³Y - (I/3)XY³ - (J/27)Y⁴` exactly when it has a zero in
`ℙ¹(K)`. -/
theorem mem_orbit_linearFactorForm_iff (hΔ : 4 * I ^ 3 - J ^ 2 ≠ 0) (hI : invI f = I)
    (hJ : invJ f = J) :
    f ∈ orbit (PGL(2, K)) (linearFactorForm I J) ↔
      ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ eval f x y = 0 := by
  have h27 : (27 : K) * f.disc ≠ 0 := by rwa [disc_relation, hI, hJ]
  have hdisc : f.disc ≠ 0 := right_ne_zero_of_mul h27
  have : NeZero (3 : K) := ⟨fun h3 ↦ left_ne_zero_of_mul h27 (by linear_combination 9 * h3)⟩
  refine ⟨fun h ↦ exists_eval_eq_zero_of_mem_orbit (mem_orbit_symm.mp h)
    (by simp [linearFactorForm_def]), fun ⟨x, y, hxy, h⟩ ↦ ?_⟩
  obtain ⟨γ, rfl, rfl⟩ := exists_row_eq_of_ne_zero_fin_two hxy 0
  have h0 : (ProjGenLinGroup.mk γ • f) 0 = 0 := by
    rw [mk_smul, twistedSMul_apply_zero, h, mul_zero]
  have := linearFactorForm_mem_orbit (f := ProjGenLinGroup.mk γ • f) (by simpa using hdisc) h0
  rw [invI_smul_projGenLinGroup, invJ_smul_projGenLinGroup, hI, hJ, orbit_smul] at this
  exact mem_orbit_symm.mp this

/-! ### Equivalence from a zero of the comparison quartic -/

/-- Suppose that `s ≠ 0` and `f(1, 0) ≠ 0`, that the leading coefficient and the seminvariants of
`g` are `s²`, `s²` and `s³` times those of `f`, and that `f` and `g` have the same invariant `I`.
Then `f` is the image of `g` under the twisted action of the matrix with rows `(1, 0)` and
`(κ, s)`, for some `κ`: that is, `f(X, Y) = s⁻² g(X + κY, sY)`. -/
private theorem mem_orbit_of_scaling [NeZero (2 : K)] [NeZero (3 : K)] {s : K} (hs0 : s ≠ 0)
    (hf0 : f 0 ≠ 0) (h0 : g 0 = s ^ 2 * f 0) (h4 : g₄ g 0 = s ^ 2 * g₄ f 0)
    (h6 : MvPolynomial.eval ![1, 0] (g₆ g) = s ^ 3 * MvPolynomial.eval ![1, 0] (g₆ f))
    (hI : invI f = invI g) : f ∈ orbit (PGL(2, K)) g := by
  have h2 : (4 : K) ≠ 0 := by
    convert pow_ne_zero 2 (two_ne_zero (α := K)) using 1; norm_num
  let γ := (GeneralLinearGroup.transposeMulEquiv (Fin 2)
    (GL2Borel.mk 1 (Units.mk0 s hs0) ((f 1 - g 1 / s) / (4 * f 0)))).unop
  have hdet : (((GeneralLinearGroup.det γ)⁻¹ : Kˣ) : K) = s⁻¹ := by simp [γ]
  have hval : (γ : Matrix (Fin 2) (Fin 2) K) = !![1, 0; (f 1 - g 1 / s) / (4 * f 0), s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [γ]
  refine ⟨ProjGenLinGroup.mk γ, ?_⟩
  dsimp only
  rw [mk_smul]
  have hγ (k : BinaryQuartic K) : twistedSMul γ k 0 = s⁻¹ ^ 2 * k 0 := by
    rw [twistedSMul_apply_zero, hdet, hval]
    simp [eval_def]
  refine (eq_of_seminvariants_eq (.of_ne_zero two_ne_zero) (.of_ne_zero three_ne_zero)
    (.of_ne_zero hf0) ?_ ?_ ?_ ?_ ?_).symm
  · rw [hγ, h0]
    field_simp
  · rw [twistedSMul_def, smul_eq_subst, hdet, hval, subst_def]
    simp only [Pi.smul_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one, h0]
    field_simp
    ring
  · rw [g₄_twistedSMul, hγ, h4]
    field_simp
  · have hv : (γ : Matrix (Fin 2) (Fin 2) K)ᵀ *ᵥ ![1, 0] = ![1, 0] := by
      rw [hval]
      ext i
      fin_cases i <;> simp [mulVec, dotProduct]
    rw [g₆_twistedSMul, MvPolynomial.smul_eval, eval_polynomialAction, hv, h6, hdet]
    field_simp
  · rw [invI_twistedSMul, hI]

/-- Let `f` and `g` have the same invariants and nonzero leading coefficients, and suppose that
`f₆(1, 0) ≠ 0`. If the pairs `(f(1, 0), f₄(1, 0))` and `(g(1, 0), g₄(1, 0))` are proportional, then
the leading coefficient and the seminvariants of `g` are `s²`, `s²` and `s³` times those of `f`,
for some `s ≠ 0`. By the syzygy, the square of `g₆(1, 0) / f₆(1, 0)` is the cube of
`g(1, 0) / f(1, 0)`, which is therefore a square. -/
private theorem exists_scaling [NeZero (3 : K)] (hI : invI f = invI g) (hJ : invJ f = invJ g)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) (h6 : MvPolynomial.eval ![1, 0] (g₆ f) ≠ 0)
    (h : g₄ f 0 * g 0 = f 0 * g₄ g 0) :
    ∃ s : K, s ≠ 0 ∧ g 0 = s ^ 2 * f 0 ∧ g₄ g 0 = s ^ 2 * g₄ f 0 ∧
      MvPolynomial.eval ![1, 0] (g₆ g) = s ^ 3 * MvPolynomial.eval ![1, 0] (g₆ f) := by
  have h27 : (27 : K) ≠ 0 := by
    convert pow_ne_zero 3 (three_ne_zero (α := K)) using 1; norm_num
  have hsf := syzygy_eval f 1 0
  have hsg := syzygy_eval g 1 0
  rw [eval_one_zero, eval_one_zero] at hsf hsg
  set r := MvPolynomial.eval ![1, 0] (g₆ f)
  set r' := MvPolynomial.eval ![1, 0] (g₆ g)
  have hr : (r' / r) ^ 2 = (g 0 / f 0) ^ 3 := by
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero 2 h6) (pow_ne_zero 3 hf0)]
    apply mul_left_cancel₀ h27
    rw [hI, hJ] at hsf
    linear_combination f 0 ^ 3 * hsg - g 0 ^ 3 * hsf - (g 0 ^ 2 * g₄ f 0 ^ 2 +
      g 0 * g₄ f 0 * f 0 * g₄ g 0 + f 0 ^ 2 * g₄ g 0 ^ 2 -
      48 * invI g * f 0 ^ 2 * g 0 ^ 2) * h
  obtain ⟨s, hs3, hs2⟩ := (pow_eq_pow_iff_of_coprime (by decide : Nat.Coprime 2 3)).mp hr
  have hs : g 0 = s ^ 2 * f 0 := (div_eq_iff hf0).mp hs2
  exact ⟨s, fun h0 ↦ hg0 (by simp [hs, h0]), hs,
    mul_left_cancel₀ hf0 (by linear_combination -h + g₄ f 0 * hs), (div_eq_iff h6).mp hs3⟩

/-- Two quartics with the same invariants, the first of nonzero discriminant, whose pairs
`(f(1, 0), f₄(1, 0))` are proportional are equivalent, when `f₆(1, 0) ≠ 0`. -/
private theorem mem_orbit_of_mul_eq_mul [NeZero (2 : K)] [NeZero (3 : K)]
    (hf : f.disc ≠ 0) (hI : invI f = invI g) (hJ : invJ f = invJ g)
    (h6 : MvPolynomial.eval ![1, 0] (g₆ f) ≠ 0) (h : g₄ f 0 * g 0 = f 0 * g₄ g 0) :
    f ∈ orbit (PGL(2, K)) g := by
  have h27 : (27 : K) ≠ 0 := by
    convert pow_ne_zero 3 (three_ne_zero (α := K)) using 1; norm_num
  have hg : g.disc ≠ 0 := right_ne_zero_of_mul (a := 27) <| by
    rw [disc_relation, ← hI, ← hJ, ← disc_relation]
    exact mul_ne_zero h27 hf
  by_cases hf0 : f 0 = 0
  · -- Both quartics have the linear factor `Y`.
    have hp : g₄ f 0 ≠ 0 := by
      intro hp
      have h1 : f 1 = 0 := by simpa [g₄_def, hf0, three_ne_zero] using hp
      exact hf (by simp [disc_def, hf0, h1])
    have hg0 : g 0 = 0 := by
      rw [hf0, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hp
    have h1 := linearFactorForm_mem_orbit hf hf0
    rw [hI, hJ] at h1
    exact mem_orbit_trans (mem_orbit_symm.mp h1) (linearFactorForm_mem_orbit hg hg0)
  · have hg0 : g 0 ≠ 0 := by
      intro hg0
      have hp : g₄ g 0 = 0 := by
        rw [hg0, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hf0
      have h1 : g 1 = 0 := by simpa [g₄_def, hg0, three_ne_zero] using hp
      exact hg (by simp [disc_def, hg0, h1])
    obtain ⟨s, hs0, h0, h4, h6'⟩ := exists_scaling hI hJ hf0 hg0 h6 h
    exact mem_orbit_of_scaling hs0 hf0 h0 h4 h6' hI

/-- **A zero of the comparison quartic gives an equivalence** (Cremona–Fisher, Lemma 10). Let `f`
and `g` be binary quartics over a field of characteristic other than `2`, with the same invariants
`I` and `J`, where `4I³ ≠ J²`, and suppose that the sextic covariant of `f` does not vanish at
`(1, 0)`. If the quartic `f₄(1, 0) g - f(1, 0) g₄`
has a zero in `ℙ¹(K)`, then `f` and `g` are equivalent. -/
theorem mem_orbit_of_eval_sub_eq_zero [NeZero (2 : K)]
    (hΔ : 4 * I ^ 3 - J ^ 2 ≠ 0) (hIf : invI f = I) (hJf : invJ f = J) (hIg : invI g = I)
    (hJg : invJ g = J) (h6 : MvPolynomial.eval ![1, 0] (g₆ f) ≠ 0) (hxy : x ≠ 0 ∨ y ≠ 0)
    (h : eval (g₄ f 0 • g - f 0 • g₄ g) x y = 0) : f ∈ orbit (PGL(2, K)) g := by
  have h27 : (27 : K) * f.disc ≠ 0 := by rwa [disc_relation, hIf, hJf]
  have : NeZero (3 : K) := ⟨fun h3 ↦ left_ne_zero_of_mul h27 (by linear_combination 9 * h3)⟩
  obtain ⟨γ, rfl, rfl⟩ := exists_row_eq_of_ne_zero_fin_two hxy 0
  rw [← orbit_smul (ProjGenLinGroup.mk γ) g]
  refine mem_orbit_of_mul_eq_mul (right_ne_zero_of_mul h27)
    (by simp [hIf, hIg]) (by simp [hJf, hJg]) h6 ?_
  rw [mk_smul, g₄_twistedSMul, twistedSMul_apply_zero, twistedSMul_apply_zero]
  have h' : g₄ f 0 * eval g (γ 0 0) (γ 0 1) = f 0 * eval (g₄ g) (γ 0 0) (γ 0 1) := by
    simp only [eval_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination h
  linear_combination (((GeneralLinearGroup.det γ)⁻¹ : Kˣ) : K) ^ 2 * h'

end TauCeti.BinaryQuartic

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.CubicInvariant.Basic
public import TauCeti.NumberTheory.BinaryQuartic.Equivalence
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinThree
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.RingTheory.AdjoinRoot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The cubic invariant classifies binary quartics

Let `K` be a field of characteristic other than `2` and `3`, and let `I, J ∈ K` with `4I³ ≠ J²`.
The cubic invariant of a binary quartic is a square class of units in the cubic algebra
`K[T]/(T³ - 27IT - 27J)` of the curve `E_{I,J}`, and it is defined for the quartics with an
admissible point. Two such quartics over `K` with invariants `I` and `J` are equivalent under the
twisted action of `PGL₂(K)` exactly when they have the same cubic invariant. The ones with trivial
cubic invariant are the ones with a linear factor over `K`, that is a zero in `ℙ¹(K)`; quartics
with a linear factor form the single orbit of `X³Y - (I/3)XY³ - (J/27)Y⁴`.

When `K` does not have five elements, every quartic with these invariants has an admissible point.
The cubic invariant then embeds the set of orbits with invariants `I` and `J` into the group of
square classes in which the `2`-descent on `E_{I,J}` takes place. This is what lets the `2`-Selmer
group of `E_{I,J}` count orbits of locally soluble quartics.

## Main results

* `TauCeti.BinaryQuartic.cubicInvariantAt_eq_iff_mem_orbit`: **the cubic invariant determines the
  orbit** of a quartic with an admissible point (Cremona–Fisher, Theorem 11).
* `TauCeti.BinaryQuartic.cubicInvariantAt_eq_one_iff_exists_eval_eq_zero`: the cubic invariant of a
  quartic with an admissible point is trivial exactly when the quartic has a zero in `ℙ¹(K)`.
* `TauCeti.BinaryQuartic.exists_eval_sub_eq_zero`: for two quartics that are both admissible at
  `(1, 0)` and have equal cubic invariants there, the comparison quartic has a zero in `ℙ¹(K)`. By
  `TauCeti.BinaryQuartic.mem_orbit_of_eval_sub_eq_zero` the two quartics are then equivalent.
* `TauCeti.BinaryQuartic.exists_isUnit_irrationalCovariant_smul`: a projective change of variables
  moves an admissible point to `(1, 0)`.

## Implementation notes

The classification is stated for arbitrary admissible points of the two quartics, so it needs no
assumption on the number of elements of `K`. Only the existence of an admissible point,
`TauCeti.BinaryQuartic.exists_isUnit_irrationalCovariant`, excludes the field with five elements.

## References

* J. E. Cremona, T. A. Fisher, *On the equivalence of binary quartics*, J. Symbolic Comput. 44
  (2009), 673–682, §2, Propositions 7 and 8, Lemma 9 and Theorem 11.
-/

public section

open Matrix MulAction WeierstrassCurve
open scoped MatrixGroups

namespace TauCeti.BinaryQuartic

variable {K : Type*} [Field K] {I J : K} {f g : BinaryQuartic K} {x y x' y' : K}

/-! ### The comparison quartic -/

/-- The matrix of `p + 4aφ`, where `φ` is a root of `X³ - 3IX + J`. -/
private def linMatrix {R : Type*} [CommRing R] (I J a p : R) : Matrix (Fin 3) (Fin 3) R :=
  !![p, 0, -(4 * a * J); 4 * a, p, 12 * a * I; 0, 4 * a, p]

/-- The determinant of the matrix of `p + 4aφ`. -/
private theorem det_linMatrix {R : Type*} [CommRing R] (I J a p : R) :
    (linMatrix I J a p).det = p ^ 3 - 48 * I * a ^ 2 * p - 64 * J * a ^ 3 := by
  simp [linMatrix, det_fin_three]
  ring

/-- By the syzygy, the matrix of a quartic has determinant `27 f₆(1, 0)²`. -/
private theorem det_linMatrix_leading (hI : invI f = I) (hJ : invJ f = J) :
    (linMatrix I J (f 0) (g₄ f 0)).det = 27 * MvPolynomial.eval ![1, 0] (g₆ f) ^ 2 := by
  rw [det_linMatrix, syzygy_eval, eval_one_zero, eval_one_zero, hI, hJ]

/-- The trace of the product of one such matrix with the adjugate of another. -/
private theorem trace_linMatrix_mul_adjugate {R : Type*} [CommRing R] (I J a p a' p' : R) :
    (linMatrix I J a' p' * (linMatrix I J a p).adjugate).trace =
      3 * (p ^ 2 * p' - 16 * I * a * (2 * p * a' + a * p') - 64 * J * a ^ 2 * a') := by
  rw [adjugate_fin_three, trace_fin_three]
  simp [linMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- **The comparison quartic at a special point** (Cremona–Fisher, Lemma 9): the value of
`k = p g - a g₄` at `(X + k₁, -4k₀)`, with denominators cleared. Three times this value is `k₀`
times a quartic in `X` with leading coefficient `3` and no cubic term. When `3` is invertible, the
value itself is `k₀` times a monic quartic in `X`. -/
private theorem three_mul_eval_comparison {R : Type*} [CommRing R] (g : BinaryQuartic R)
    (a p X : R) :
    3 * eval (p • g - a • g₄ g) (X + (p • g - a • g₄ g) 1) (-4 * (p • g - a • g₄ g) 0) =
      (p • g - a • g₄ g) 0 * (3 * X ^ 4 -
        6 * (p ^ 2 * (g₄ g 0) - 16 * invI g * a * (2 * p * g 0 + a * g₄ g 0) -
          64 * invJ g * a ^ 2 * g 0) * X ^ 2 -
        24 * (p ^ 3 - 48 * invI g * a ^ 2 * p - 64 * invJ g * a ^ 3) *
          (g 1 ^ 3 + 8 * g 0 ^ 2 * g 3 - 4 * g 0 * g 1 * g 2) * X +
        3 * (p ^ 2 * (g₄ g 0) - 16 * invI g * a * (2 * p * g 0 + a * g₄ g 0) -
          64 * invJ g * a ^ 2 * g 0) ^ 2 -
        4 * (p ^ 3 - 48 * invI g * a ^ 2 * p - 64 * invJ g * a ^ 3) *
          (g₄ g 0 ^ 2 * p - 16 * invI g * g 0 * (2 * g₄ g 0 * a + g 0 * p) -
            64 * invJ g * g 0 ^ 2 * a)) := by
  simp only [eval_def, g₄_def, invI_def, invJ_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    cons_val_zero, cons_val_one, cons_val]
  ring

/-- The cubic algebra of `E_{I,J}` is represented by `3 × 3` matrices so that three times the
irrational covariant of any quartic `f` at `(1, 0)` goes to the matrix of `f₄(1, 0) + 4f(1, 0)φ`. -/
private theorem exists_algHom_irrationalCovariant [NeZero (3 : K)] (I J : K) :
    ∃ ρ : (curveIJ I J).toAffine.A →ₐ[K] Matrix (Fin 3) (Fin 3) K, ∀ f : BinaryQuartic K,
      (3 : K) • ρ (irrationalCovariant I J f 1 0) = linMatrix I J (f 0) (g₄ f 0) := by
  -- the matrix of multiplication by `T = -3φ`
  let N : Matrix (Fin 3) (Fin 3) K := !![0, 0, 3 * J; -3, 0, -9 * I; 0, -3, 0]
  have hN : Polynomial.aeval N (curveIJ I J).toAffine.f = 0 := by
    rw [Affine.aeval_f, curveIJ_a₂, curveIJ_a₄, curveIJ_a₆]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, pow_succ, Matrix.mul_apply, algebraMap_matrix_apply] <;> ring
  let ρ := (AdjoinRoot.algHomEquiv (Matrix (Fin 3) (Fin 3) K) _).symm ⟨N, hN⟩
  have hρ : ρ (AdjoinRoot.root (curveIJ I J).toAffine.f) = N :=
    AdjoinRoot.algHomEquiv_symm_apply_root _
  refine ⟨ρ, fun f ↦ ?_⟩
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  have h9 : (9 : K) ≠ 0 := by convert pow_ne_zero 2 h3 using 1; norm_num
  simp only [irrationalCovariant_def, eval_one_zero, map_sub, map_mul, AlgHom.commutes, hρ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [N, linMatrix, Matrix.mul_apply, algebraMap_matrix_apply] <;>
    field_simp <;> ring

/-- If the cubic invariants of `f` and `g` agree at `(1, 0)`, the matrices of their irrational
covariants differ by the square of a matrix `M`, which can be chosen with determinant
`g₆(1, 0) / f₆(1, 0)`. -/
private theorem exists_mul_self_mul_linMatrix (hIf : invI f = I) (hJf : invJ f = J)
    (hIg : invI g = I) (hJg : invJ g = J)
    (hu : IsUnit (irrationalCovariant I J f 1 0)) (hv : IsUnit (irrationalCovariant I J g 1 0))
    (h : cubicInvariantAt I J f 1 0 hu = cubicInvariantAt I J g 1 0 hv) :
    ∃ M : Matrix (Fin 3) (Fin 3) K,
      M * M * linMatrix I J (f 0) (g₄ f 0) = linMatrix I J (g 0) (g₄ g 0) ∧
      M.det * MvPolynomial.eval ![1, 0] (g₆ f) = MvPolynomial.eval ![1, 0] (g₆ g) := by
  have : NeZero (3 : K) := ⟨three_ne_zero_of_isUnit_irrationalCovariant hu⟩
  have h27 : (27 : K) ≠ 0 := by
    convert pow_ne_zero 3 (three_ne_zero (α := K)) using 1; norm_num
  obtain ⟨w, hw⟩ := (cubicInvariantAt_eq_iff hu hv).mp h
  obtain ⟨ρ, hρ⟩ := exists_algHom_irrationalCovariant I J
  have hM : ρ w * ρ w * linMatrix I J (f 0) (g₄ f 0) = linMatrix I J (g 0) (g₄ g 0) := by
    rw [← hρ, ← hρ, ← hw, map_mul, map_pow, sq, mul_smul_comm]
  have hd : ((ρ w).det * MvPolynomial.eval ![1, 0] (g₆ f)) ^ 2 =
      MvPolynomial.eval ![1, 0] (g₆ g) ^ 2 := by
    apply mul_left_cancel₀ h27
    rw [← det_linMatrix_leading hIg hJg, ← hM, det_mul, det_mul, det_linMatrix_leading hIf hJf]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with hd | hd
  · exact ⟨ρ w, hM, hd⟩
  · refine ⟨-ρ w, by rw [neg_mul_neg, hM], ?_⟩
    rw [det_neg, Fintype.card_fin]
    linear_combination -hd

/-- **The comparison quartic has a zero** (Cremona–Fisher, Lemma 9). Let `f` and `g` be binary
quartics with the same invariants whose sextic covariants do not vanish at `(1, 0)`. If their
cubic invariants at `(1, 0)` agree, then the quartic `f₄(1, 0) g - f(1, 0) g₄` has a zero in
`ℙ¹(K)`. -/
theorem exists_eval_sub_eq_zero [NeZero (2 : K)] (hIf : invI f = I) (hJf : invJ f = J)
    (hIg : invI g = I) (hJg : invJ g = J)
    (hu : IsUnit (irrationalCovariant I J f 1 0)) (hv : IsUnit (irrationalCovariant I J g 1 0))
    (h : cubicInvariantAt I J f 1 0 hu = cubicInvariantAt I J g 1 0 hv) :
    ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ eval (g₄ f 0 • g - f 0 • g₄ g) x y = 0 := by
  have h3 := three_ne_zero_of_isUnit_irrationalCovariant hu
  have h4 : (4 : K) ≠ 0 := by
    convert pow_ne_zero 2 (two_ne_zero (α := K)) using 1; norm_num
  by_cases hk : (g₄ f 0 • g - f 0 • g₄ g) 0 = 0
  · exact ⟨1, 0, .inl one_ne_zero, by rw [eval_one_zero, hk]⟩
  obtain ⟨M, hM, hdet⟩ := exists_mul_self_mul_linMatrix hIf hJf hIg hJg hu hv h
  have hdetP := det_linMatrix_leading hIf hJf
  set r := MvPolynomial.eval ![1, 0] (g₆ f)
  -- The traces of `M²` and of its adjugate in terms of the seminvariants.
  have h1 := trace_linMatrix_mul_adjugate I J (f 0) (g₄ f 0) (g 0) (g₄ g 0)
  rw [← hM, Matrix.mul_assoc, mul_adjugate, hdetP, mul_smul_comm, mul_one, trace_smul,
    smul_eq_mul] at h1
  have h2 := trace_linMatrix_mul_adjugate I J (g 0) (g₄ g 0) (f 0) (g₄ f 0)
  rw [← hM, adjugate_mul_distrib, ← Matrix.mul_assoc, mul_adjugate, hdetP, smul_mul_assoc,
    one_mul, trace_smul, smul_eq_mul] at h2
  -- The zero is `(X + k₁, -4k₀)`, where `k` is the comparison quartic and `X = 3r tr(M)`.
  have h0 := three_mul_eval_comparison g (f 0) (g₄ f 0) (3 * r * M.trace)
  refine ⟨_, _, .inr (mul_ne_zero (neg_ne_zero.mpr h4) hk),
    (mul_eq_zero.mp (h0.trans (mul_eq_zero_of_right _ ?_))).resolve_left h3⟩
  rw [hIg, hJg, ← det_linMatrix, hdetP, ← eval_g₆_one_zero, ← hdet,
    mul_left_cancel₀ h3 (h1.symm.trans (by ring : _ = 3 * (9 * r ^ 2 * (M * M).trace))),
    mul_left_cancel₀ h3 (h2.symm.trans (by ring : _ = 3 * (9 * r ^ 2 * (M * M).adjugate.trace)))]
  have he := two_mul_trace_adjugate_fin_three M
  rw [trace_adjugate_mul_self_fin_three]
  linear_combination -243 * r ^ 4 * (M.trace ^ 2 - (M * M).trace + 2 * M.adjugate.trace) * he

/-! ### The classification -/

/-- An admissible point is nonzero. -/
private theorem ne_zero_or_ne_zero_of_isUnit (hu : IsUnit (irrationalCovariant I J f x y)) :
    x ≠ 0 ∨ y ≠ 0 := by
  by_contra! h
  have : Nontrivial (curveIJ I J).toAffine.A :=
    AdjoinRoot.nontrivial _ (by rw [Affine.degree_f]; exact three_ne_zero)
  exact hu.ne_zero (by simp [irrationalCovariant_def, eval_def, h.1, h.2])

/-- An admissible point can be moved to `(1, 0)` by a projective change of variables. When `f` has
invariants `I` and `J`, `isUnit_irrationalCovariant_iff` then says that the sextic covariant of
`γ • f` does not vanish at `(1, 0)`. -/
theorem exists_isUnit_irrationalCovariant_smul
    (hu : IsUnit (irrationalCovariant I J f x y)) :
    ∃ γ : PGL(2, K), IsUnit (irrationalCovariant I J (γ • f) 1 0) := by
  obtain ⟨γ, rfl, rfl⟩ := exists_row_eq_of_ne_zero_fin_two (ne_zero_or_ne_zero_of_isUnit hu) 0
  refine ⟨ProjGenLinGroup.mk γ, ?_⟩
  rw [mk_smul, irrationalCovariant_twistedSMul]
  simp only [mul_one, mul_zero, add_zero]
  exact ((Units.isUnit _).map _ |>.pow 2).mul hu

/-- **The cubic invariant determines the orbit** (Cremona–Fisher, Theorem 11). Let `K` be a field
of characteristic other than `2`, and let `f` and `g` be binary quartics over `K` with the same
invariants `I` and `J`, where `4I³ ≠ J²`; characteristic `3` has no admissible points. The cubic
invariants of `f` and `g`, taken at any admissible points, agree exactly when `f` and `g` are
equivalent under `PGL₂(K)`. -/
theorem cubicInvariantAt_eq_iff_mem_orbit [NeZero (2 : K)]
    (hΔ : 4 * I ^ 3 - J ^ 2 ≠ 0) (hIf : invI f = I) (hJf : invJ f = J) (hIg : invI g = I)
    (hJg : invJ g = J) (hu : IsUnit (irrationalCovariant I J f x y))
    (hv : IsUnit (irrationalCovariant I J g x' y')) :
    cubicInvariantAt I J f x y hu = cubicInvariantAt I J g x' y' hv ↔
      f ∈ orbit (PGL(2, K)) g := by
  have : NeZero (3 : K) := ⟨three_ne_zero_of_isUnit_irrationalCovariant hu⟩
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := exists_isUnit_irrationalCovariant_smul hu
    obtain ⟨δ, hδ⟩ := exists_isUnit_irrationalCovariant_smul hv
    rw [← cubicInvariantAt_smul hIf hJf γ hγ hu, ← cubicInvariantAt_smul hIg hJg δ hδ hv] at h
    have hIf' : invI (γ • f) = I := by simpa using hIf
    have hJf' : invJ (γ • f) = J := by simpa using hJf
    have hIg' : invI (δ • g) = I := by simpa using hIg
    have hJg' : invJ (δ • g) = J := by simpa using hJg
    obtain ⟨a, b, hab, h0⟩ := exists_eval_sub_eq_zero hIf' hJf' hIg' hJg' hγ hδ h
    have := mem_orbit_of_eval_sub_eq_zero hΔ hIf' hJf' hIg' hJg'
      ((isUnit_irrationalCovariant_iff hIf' hJf').mp hγ) hab h0
    rw [orbit_smul] at this
    exact mem_orbit_trans (mem_orbit_smul γ f) this
  · rintro ⟨γ, rfl⟩
    exact cubicInvariantAt_smul hIg hJg γ hu hv

/-- The irrational covariant of the normal form `X³Y - (I/3)XY³ - (J/27)Y⁴` at `(1, 0)` is `1`. -/
@[simp]
theorem irrationalCovariant_linearFactorForm_one_zero [NeZero (3 : K)] (I J : K) :
    irrationalCovariant I J (linearFactorForm I J) 1 0 = 1 := by
  simp [irrationalCovariant_def, eval_def, g₄_def, linearFactorForm_def, three_ne_zero]

/-- **Quartics with trivial cubic invariant.** The cubic invariant of a binary quartic with
invariants `I` and `J`, where `4I³ ≠ J²`, is trivial exactly when the quartic has a linear factor
over `K`, that is a zero in `ℙ¹(K)`. -/
theorem cubicInvariantAt_eq_one_iff_exists_eval_eq_zero [NeZero (2 : K)]
    (hΔ : 4 * I ^ 3 - J ^ 2 ≠ 0) (hI : invI f = I) (hJ : invJ f = J)
    (hu : IsUnit (irrationalCovariant I J f x y)) :
    cubicInvariantAt I J f x y hu = 1 ↔ ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ eval f x y = 0 := by
  have : NeZero (3 : K) := ⟨three_ne_zero_of_isUnit_irrationalCovariant hu⟩
  have h1 := irrationalCovariant_linearFactorForm_one_zero I J
  have hv : IsUnit (irrationalCovariant I J (linearFactorForm I J) 1 0) := h1 ▸ isUnit_one
  rw [← mem_orbit_linearFactorForm_iff hΔ hI hJ, ← cubicInvariantAt_eq_iff_mem_orbit hΔ hI hJ
    (invI_linearFactorForm I J) (invJ_linearFactorForm I J) hu hv,
    (cubicInvariantAt_eq_one_iff hv).mpr (h1 ▸ IsSquare.one)]

end TauCeti.BinaryQuartic

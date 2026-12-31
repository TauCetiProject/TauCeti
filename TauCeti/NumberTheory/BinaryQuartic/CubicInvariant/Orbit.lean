/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.CubicInvariant.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinThree
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.RingTheory.AdjoinRoot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The cubic invariant classifies binary quartics

Let `K` be a field of characteristic other than `2` and `3`, and let `I, J ∈ K` with `4I³ ≠ J²`.
Two binary quartics over `K` with invariants `I` and `J` are equivalent under the twisted action of
`PGL₂(K)` exactly when they have the same cubic invariant, a square class of units in the cubic
algebra `K[T]/(T³ - 27IT - 27J)` of the curve `E_{I,J}`. The quartics with trivial cubic invariant
are the ones with a linear factor over `K`, that is a zero in `ℙ¹(K)`, and they form the single
orbit of `X³Y - (I/3)XY³ - (J/27)Y⁴`.

So the cubic invariant embeds the set of orbits with invariants `I` and `J` into the group of square
classes in which the `2`-descent on `E_{I,J}` takes place. This is what lets the `2`-Selmer group of
`E_{I,J}` count orbits of locally soluble quartics.

## Main definitions

* `TauCeti.BinaryQuartic.linearFactorForm I J`: the quartic `X³Y - (I/3)XY³ - (J/27)Y⁴`.

## Main results

* `TauCeti.BinaryQuartic.cubicInvariantAt_eq_iff_mem_orbit`: **the cubic invariant determines the
  orbit** (Cremona–Fisher, Theorem 11).
* `TauCeti.BinaryQuartic.mem_orbit_linearFactorForm_iff`: the orbit of `linearFactorForm I J`
  consists of the quartics with invariants `I` and `J` and a zero in `ℙ¹(K)`.
* `TauCeti.BinaryQuartic.cubicInvariantAt_eq_one_iff_exists_eval_eq_zero`: the cubic invariant is
  trivial exactly for these quartics.
* `TauCeti.BinaryQuartic.exists_eval_sub_eq_zero`: the comparison quartic of two quartics with
  equal cubic invariants has a zero in `ℙ¹(K)`.
* `TauCeti.BinaryQuartic.mem_orbit_of_eval_sub_eq_zero`: two quartics whose comparison quartic has
  a zero in `ℙ¹(K)` are equivalent.

## Implementation notes

The classification is stated for arbitrary admissible points of the two quartics, so it needs no
assumption on the number of elements of `K`. Only the existence of an admissible point,
`TauCeti.BinaryQuartic.exists_isUnit_irrationalCovariant`, excludes the field with five elements.

## References

* J. E. Cremona, T. A. Fisher, *On the equivalence of binary quartics*, J. Symbolic Comput. 44
  (2009), 673–682, §2, Propositions 7 and 8, Lemmas 9 and 10 and Theorem 11.
-/

public section

open Matrix MulAction WeierstrassCurve
open scoped MatrixGroups

namespace TauCeti.BinaryQuartic

variable {K : Type*} [Field K] {I J : K} {f g : BinaryQuartic K} {x y x' y' : K}

/-! ### Moving a point to `(1, 0)` -/

/-- Every nonzero vector `(x, y)` is the first row of an invertible matrix. -/
private theorem exists_row_eq (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ γ : GL (Fin 2) K, γ 0 0 = x ∧ γ 0 1 = y := by
  obtain ⟨γ, hγ⟩ := exists_row_eq_of_ne_zero (v := ![x, y]) (by
    intro h
    exact hxy.elim (· (congrFun h 0)) (· (congrFun h 1))) (0 : Fin 2)
  exact ⟨γ, congrFun hγ 0, congrFun hγ 1⟩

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

/-- The lower triangular matrix with first row `(1, 0)` and second row `(κ, δ)`. -/
private noncomputable def lowerGL (κ : K) {δ : K} (hδ : δ ≠ 0) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; κ, δ] (by simpa [det_fin_two] using hδ)

/-- The entries of `lowerGL`. -/
private theorem lowerGL_val (κ : K) {δ : K} (hδ : δ ≠ 0) :
    (lowerGL κ hδ : Matrix (Fin 2) (Fin 2) K) = !![1, 0; κ, δ] := rfl

/-- The inverse determinant of `lowerGL`. -/
private theorem det_lowerGL_inv (κ : K) {δ : K} (hδ : δ ≠ 0) :
    (((GeneralLinearGroup.det (lowerGL κ hδ))⁻¹ : Kˣ) : K) = δ⁻¹ := by
  rw [Units.val_inv_eq_inv_val, GeneralLinearGroup.val_det_apply, lowerGL_val]
  simp [det_fin_two]

/-! ### Quartics with a linear factor -/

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
  refine ⟨ProjGenLinGroup.mk (lowerGL (-f 2 / 3) h1), ?_⟩
  dsimp only
  rw [mk_smul, twistedSMul_def, smul_eq_subst, det_lowerGL_inv, lowerGL_val, linearFactorForm_def,
    subst_def, invI_def, invJ_def]
  funext i
  fin_cases i <;>
    simp only [eval_def, h0, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      of_apply, cons_val_zero, cons_val_one, cons_val] <;>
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
  obtain ⟨γ, rfl, rfl⟩ := exists_row_eq hxy
  have h0 : (ProjGenLinGroup.mk γ • f) 0 = 0 := by
    rw [mk_smul, twistedSMul_apply_zero, h, mul_zero]
  have := linearFactorForm_mem_orbit (f := ProjGenLinGroup.mk γ • f) (by simpa using hdisc) h0
  rw [invI_smul_projGenLinGroup, invJ_smul_projGenLinGroup, hI, hJ, orbit_smul] at this
  exact mem_orbit_symm.mp this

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
`k = p g - a g₄` at `(X + k₁, -4k₀)`, as `k₀` times a monic quartic in `X` without cubic term. -/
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
    simp only [Affine.f, curveIJ_a₂, curveIJ_a₄, curveIJ_a₆, map_add, map_mul, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C, map_zero, zero_mul, add_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, pow_succ, Matrix.mul_apply, algebraMap_matrix_apply] <;> ring
  let ρ := (AdjoinRoot.algHomEquiv (Matrix (Fin 3) (Fin 3) K) _).symm ⟨N, hN⟩
  have hρ : ρ (AdjoinRoot.root (curveIJ I J).toAffine.f) = N :=
    AdjoinRoot.algHomEquiv_symm_apply_root _
  refine ⟨ρ, fun f ↦ ?_⟩
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  have h9 : (9 : K) ≠ 0 := by convert pow_ne_zero 2 h3 using 1; norm_num
  rw [irrationalCovariant_def, eval_one_zero, eval_one_zero, map_sub, map_mul, AlgHom.commutes,
    AlgHom.commutes, hρ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [N, linMatrix, Matrix.mul_apply, algebraMap_matrix_apply] <;>
    field_simp <;> ring

/-- If the cubic invariants of `f` and `g` agree at `(1, 0)`, the matrices of their irrational
covariants differ by the square of a matrix `M`, which can be chosen with determinant
`g₆(1, 0) / f₆(1, 0)`. -/
private theorem exists_mul_self_mul_linMatrix [NeZero (3 : K)] (hIf : invI f = I)
    (hJf : invJ f = J) (hIg : invI g = I) (hJg : invJ g = J)
    (hu : IsUnit (irrationalCovariant I J f 1 0)) (hv : IsUnit (irrationalCovariant I J g 1 0))
    (h : cubicInvariantAt I J f 1 0 hu = cubicInvariantAt I J g 1 0 hv) :
    ∃ M : Matrix (Fin 3) (Fin 3) K,
      M * M * linMatrix I J (f 0) (g₄ f 0) = linMatrix I J (g 0) (g₄ g 0) ∧
      M.det * MvPolynomial.eval ![1, 0] (g₆ f) = MvPolynomial.eval ![1, 0] (g₆ g) := by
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
  have : NeZero (3 : K) := ⟨h3⟩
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

/-! ### Equivalence from a zero of the comparison quartic -/

/-- A binary quartic with nonzero leading coefficient `a` is determined by `a`, `b`, the
seminvariants `3b² - 8ac` and `b³ + 8a²d - 4abc`, and the invariant `I`. -/
private theorem eq_of_seminvariants_eq [NeZero (2 : K)] [NeZero (3 : K)] (hf : f 0 ≠ 0)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h4 : g₄ f 0 = g₄ g 0)
    (h6 : MvPolynomial.eval ![1, 0] (g₆ f) = MvPolynomial.eval ![1, 0] (g₆ g))
    (hI : invI f = invI g) : f = g := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h8 : (8 : K) ≠ 0 := by rw [show (8 : K) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  have h12 : (12 : K) ≠ 0 := by
    rw [show (12 : K) = 2 ^ 2 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 2 h2) three_ne_zero
  simp only [g₄_def, cons_val_zero, ← h0, ← h1] at h4
  have hc : f 2 = g 2 := mul_left_cancel₀ (mul_ne_zero h8 hf) (by linear_combination -h4)
  rw [eval_g₆_one_zero, eval_g₆_one_zero, ← h0, ← h1, ← hc] at h6
  have hd : f 3 = g 3 :=
    mul_left_cancel₀ (mul_ne_zero h8 (pow_ne_zero 2 hf)) (by linear_combination h6)
  rw [invI_def, invI_def, ← h0, ← h1, ← hc, ← hd] at hI
  have he : f 4 = g 4 := mul_left_cancel₀ (mul_ne_zero h12 hf) (by linear_combination hI)
  funext i
  fin_cases i
  exacts [h0, h1, hc, hd, he]

/-- If the leading coefficient and the seminvariants of `g` are `s²`, `s²` and `s³` times those of
`f`, and `f` and `g` have the same invariant `I`, then a substitution `(X + κY, sY)` carries `g` to
`f`. -/
private theorem mem_orbit_of_scaling [NeZero (2 : K)] [NeZero (3 : K)] {s : K} (hs0 : s ≠ 0)
    (hf0 : f 0 ≠ 0) (h0 : g 0 = s ^ 2 * f 0) (h4 : g₄ g 0 = s ^ 2 * g₄ f 0)
    (h6 : MvPolynomial.eval ![1, 0] (g₆ g) = s ^ 3 * MvPolynomial.eval ![1, 0] (g₆ f))
    (hI : invI f = invI g) : f ∈ orbit (PGL(2, K)) g := by
  have h2 : (4 : K) ≠ 0 := by
    convert pow_ne_zero 2 (two_ne_zero (α := K)) using 1; norm_num
  let γ := lowerGL ((f 1 - g 1 / s) / (4 * f 0)) hs0
  refine ⟨ProjGenLinGroup.mk γ, ?_⟩
  dsimp only
  rw [mk_smul]
  have hγ (k : BinaryQuartic K) : twistedSMul γ k 0 = s⁻¹ ^ 2 * k 0 := by
    rw [twistedSMul_apply_zero, det_lowerGL_inv, lowerGL_val]
    simp [eval_def]
  refine (eq_of_seminvariants_eq hf0 ?_ ?_ ?_ ?_ ?_).symm
  · rw [hγ, h0]
    field_simp
  · rw [twistedSMul_def, smul_eq_subst, det_lowerGL_inv, lowerGL_val, subst_def]
    simp only [Pi.smul_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one, h0]
    field_simp
    ring
  · rw [g₄_twistedSMul, hγ, h4]
    field_simp
  · have hv : (γ : Matrix (Fin 2) (Fin 2) K)ᵀ *ᵥ ![1, 0] = ![1, 0] := by
      rw [lowerGL_val]
      ext i
      fin_cases i <;> simp [mulVec, dotProduct]
    rw [g₆_twistedSMul, MvPolynomial.smul_eval, eval_polynomialAction, hv, h6, det_lowerGL_inv]
    field_simp
  · rw [invI_twistedSMul, hI]

/-- If `f` and `g` have the same invariants and the pairs `(f(1, 0), f₄(1, 0))` and
`(g(1, 0), g₄(1, 0))` are proportional, then the leading coefficient and the seminvariants of `g`
are `s²`, `s²` and `s³` times those of `f`, for some `s`. By the syzygy, the square of
`g₆(1, 0) / f₆(1, 0)` is the cube of `g(1, 0) / f(1, 0)`, which is therefore a square. -/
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
  have hr : r' ^ 2 * f 0 ^ 3 = r ^ 2 * g 0 ^ 3 := by
    apply mul_left_cancel₀ h27
    rw [hI, hJ] at hsf
    linear_combination f 0 ^ 3 * hsg - g 0 ^ 3 * hsf - (g 0 ^ 2 * g₄ f 0 ^ 2 +
      g 0 * g₄ f 0 * f 0 * g₄ g 0 + f 0 ^ 2 * g₄ g 0 ^ 2 -
      48 * invI g * f 0 ^ 2 * g 0 ^ 2) * h
  have hr0 : r' ≠ 0 := by
    intro h0
    rw [h0] at hr
    exact mul_ne_zero (pow_ne_zero 2 h6) (pow_ne_zero 3 hg0) (by linear_combination -hr)
  have hs : g 0 = (r' * f 0 / (r * g 0)) ^ 2 * f 0 := by
    field_simp
    linear_combination -hr
  refine ⟨r' * f 0 / (r * g 0), div_ne_zero (mul_ne_zero hr0 hf0) (mul_ne_zero h6 hg0), hs,
    mul_left_cancel₀ hf0 (by linear_combination -h + g₄ f 0 * hs), ?_⟩
  field_simp
  linear_combination -hr

/-- Two quartics with the same invariants and nonzero discriminant whose pairs
`(f(1, 0), f₄(1, 0))` are proportional are equivalent, when `f₆(1, 0) ≠ 0`. -/
private theorem mem_orbit_of_mul_eq_mul [NeZero (2 : K)] [NeZero (3 : K)]
    (hf : f.disc ≠ 0) (hg : g.disc ≠ 0) (hI : invI f = invI g) (hJ : invJ f = invJ g)
    (h6 : MvPolynomial.eval ![1, 0] (g₆ f) ≠ 0) (h : g₄ f 0 * g 0 = f 0 * g₄ g 0) :
    f ∈ orbit (PGL(2, K)) g := by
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
and `g` be binary quartics with the same invariants `I` and `J`, where `4I³ ≠ J²`, and suppose that
the sextic covariant of `f` does not vanish at `(1, 0)`. If the quartic `f₄(1, 0) g - f(1, 0) g₄`
has a zero in `ℙ¹(K)`, then `f` and `g` are equivalent. -/
theorem mem_orbit_of_eval_sub_eq_zero [NeZero (2 : K)]
    (hΔ : 4 * I ^ 3 - J ^ 2 ≠ 0) (hIf : invI f = I) (hJf : invJ f = J) (hIg : invI g = I)
    (hJg : invJ g = J) (h6 : MvPolynomial.eval ![1, 0] (g₆ f) ≠ 0) (hxy : x ≠ 0 ∨ y ≠ 0)
    (h : eval (g₄ f 0 • g - f 0 • g₄ g) x y = 0) : f ∈ orbit (PGL(2, K)) g := by
  have h27 : (27 : K) * f.disc ≠ 0 := by rwa [disc_relation, hIf, hJf]
  have : NeZero (3 : K) := ⟨fun h3 ↦ left_ne_zero_of_mul h27 (by linear_combination 9 * h3)⟩
  obtain ⟨γ, rfl, rfl⟩ := exists_row_eq hxy
  rw [← orbit_smul (ProjGenLinGroup.mk γ) g]
  refine mem_orbit_of_mul_eq_mul (right_ne_zero_of_mul h27)
    (right_ne_zero_of_mul (a := 27) (by simpa [disc_relation, hIg, hJg] using hΔ))
    (by simp [hIf, hIg]) (by simp [hJf, hJg]) h6 ?_
  rw [mk_smul, g₄_twistedSMul, twistedSMul_apply_zero, twistedSMul_apply_zero]
  have h' : g₄ f 0 * eval g (γ 0 0) (γ 0 1) = f 0 * eval (g₄ g) (γ 0 0) (γ 0 1) := by
    simp only [eval_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination h
  linear_combination (((GeneralLinearGroup.det γ)⁻¹ : Kˣ) : K) ^ 2 * h'

/-! ### The classification -/

/-- An admissible point can be moved to `(1, 0)` by a projective change of variables. -/
private theorem exists_isUnit_irrationalCovariant_smul
    (hu : IsUnit (irrationalCovariant I J f x y)) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ γ : PGL(2, K), IsUnit (irrationalCovariant I J (γ • f) 1 0) := by
  obtain ⟨γ, rfl, rfl⟩ := exists_row_eq hxy
  refine ⟨ProjGenLinGroup.mk γ, ?_⟩
  rw [mk_smul, irrationalCovariant_twistedSMul]
  simp only [mul_one, mul_zero, add_zero]
  exact ((Units.isUnit _).map _ |>.pow 2).mul hu

/-- An admissible point is nonzero. -/
private theorem ne_zero_or_ne_zero_of_isUnit (hu : IsUnit (irrationalCovariant I J f x y)) :
    x ≠ 0 ∨ y ≠ 0 := by
  by_contra! h
  have : Nontrivial (curveIJ I J).toAffine.A :=
    AdjoinRoot.nontrivial _ (by rw [Affine.degree_f]; exact three_ne_zero)
  exact hu.ne_zero (by simp [irrationalCovariant_def, eval_def, h.1, h.2])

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
    obtain ⟨γ, hγ⟩ := exists_isUnit_irrationalCovariant_smul hu (ne_zero_or_ne_zero_of_isUnit hu)
    obtain ⟨δ, hδ⟩ := exists_isUnit_irrationalCovariant_smul hv (ne_zero_or_ne_zero_of_isUnit hv)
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

/-- **Quartics with trivial cubic invariant.** The cubic invariant of a binary quartic with
invariants `I` and `J`, where `4I³ ≠ J²`, is trivial exactly when the quartic has a linear factor
over `K`, that is a zero in `ℙ¹(K)`. -/
theorem cubicInvariantAt_eq_one_iff_exists_eval_eq_zero [NeZero (2 : K)]
    (hΔ : 4 * I ^ 3 - J ^ 2 ≠ 0) (hI : invI f = I) (hJ : invJ f = J)
    (hu : IsUnit (irrationalCovariant I J f x y)) :
    cubicInvariantAt I J f x y hu = 1 ↔ ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ eval f x y = 0 := by
  have h3 := three_ne_zero_of_isUnit_irrationalCovariant hu
  have : NeZero (3 : K) := ⟨h3⟩
  have h1 : irrationalCovariant I J (linearFactorForm I J) 1 0 = 1 := by
    simp [irrationalCovariant_def, eval_def, g₄_def, linearFactorForm_def, h3]
  have hv : IsUnit (irrationalCovariant I J (linearFactorForm I J) 1 0) := h1 ▸ isUnit_one
  rw [← mem_orbit_linearFactorForm_iff hΔ hI hJ, ← cubicInvariantAt_eq_iff_mem_orbit hΔ hI hJ
    (invI_linearFactorForm I J) (invJ_linearFactorForm I J) hu hv,
    (cubicInvariantAt_eq_one_iff hv).mpr (h1 ▸ IsSquare.one)]

end TauCeti.BinaryQuartic

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Bernstein.Basis
public import TauCeti.Algebra.Polynomial.Coeff.SignVariations

/-!
# Descartes' rule of signs on an interval

For a polynomial `f` of degree `n` over an ordered ring and `a, b` in it, the *Descartes bound*
`V_{a,b}(f)` is the number of sign variations of the coefficients of
`(y + 1) ^ n f((b y + a) / (y + 1))`, the homogeneous substitution `Polynomial.homogSubst` of
degree `n` along `!![b, a; 1, 1]`. When `a < b`, the Möbius map `y ↦ (b y + a) / (y + 1)` is an
increasing bijection from `(0, ∞)` onto `(a, b)`, so Descartes' rule of signs for the transformed
polynomial bounds the number of roots of `f` in `(a, b)`.

Over an ordered field and for `a ≠ b`, the substitution sends the Bernstein polynomial of index
`i` to `C(n, i) yⁱ`, so `V_{a,b}(f)` is the number of sign variations of the Bernstein
coefficients of `f` on `[a, b]`.

## Main definitions and results

* `Polynomial.intervalSignVariations f a b`: the Descartes bound `V_{a,b}(f)`.
* `Polynomial.intervalSignVariations_eq_signVariations_of_eq_sum`: `V_{a,b}(f)` is the number of
  sign variations of the Bernstein coefficients of `f` of degree `natDegree f` on `[a, b]`.
* `Polynomial.countP_pos_roots_homogSubst`: for `a ≤ b`, the positive roots of the transformed
  polynomial, counted with multiplicity, are as many as the roots of `f` in `(a, b)`.
* `Polynomial.countP_roots_Ioo_le_intervalSignVariations`: **Descartes' rule of signs on an
  interval**, the number of roots of `f` in `(a, b)`, counted with multiplicity, is at most
  `V_{a,b}(f)`.
* `Polynomial.intervalSignVariations_map`: a strictly monotone ring homomorphism keeps
  `V_{a,b}(f)`.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][BPR2006],
  Proposition 10.27 and Proposition 10.32.
-/

public section

open TauCeti.Polynomial

namespace Polynomial

section CommSemiring

variable {R : Type*} [CommSemiring R] [LinearOrder R]

/-- The *Descartes bound* `V_{a,b}(f)` of a polynomial `f` of degree `n` on the interval with
endpoints `a` and `b`: the number of sign variations of the coefficients of
`(y + 1) ^ n f((b y + a) / (y + 1))`, the substitution of degree `n` along `!![b, a; 1, 1]`. -/
noncomputable def intervalSignVariations (f : R[X]) (a b : R) : ℕ :=
  (f.homogSubst f.natDegree !![b, a; 1, 1]).signVariations

/-- Unfolding the Descartes bound into the sign variations of the transformed polynomial. -/
theorem intervalSignVariations_def (f : R[X]) (a b : R) :
    intervalSignVariations f a b = (f.homogSubst f.natDegree !![b, a; 1, 1]).signVariations :=
  (rfl)

/-- A strictly monotone homomorphism of linearly ordered commutative semirings keeps the
Descartes bound. -/
theorem intervalSignVariations_map {S : Type*} [CommSemiring S] [LinearOrder S] {φ : R →+* S}
    (hφ : StrictMono φ) (f : R[X]) (a b : R) :
    intervalSignVariations (f.map φ) (φ a) (φ b) = intervalSignVariations f a b := by
  have hM : (!![b, a; 1, 1] : Matrix (Fin 2) (Fin 2) R).map φ = !![φ b, φ a; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [intervalSignVariations_def, intervalSignVariations_def,
    natDegree_map_eq_of_injective hφ.injective, ← hM, ← map_homogSubst, signVariations_map hφ]

end CommSemiring

/-- Removing a linear factor `X - r` removes the affine factor `(b - r) X + (a - r)` from the
transform along `!![b, a; 1, 1]`. -/
private theorem X_sub_C_mul_homogSubst_interval {R : Type*} [CommRing R] [IsDomain R] {g : R[X]}
    (hg : g ≠ 0) (r a b : R) :
    ((X - C r) * g).homogSubst ((X - C r) * g).natDegree !![b, a; 1, 1] =
      (C (b - r) * X + C (a - r)) * g.homogSubst g.natDegree !![b, a; 1, 1] := by
  rw [X_sub_C_mul_homogSubst hg]
  simp

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Bernstein coefficients and the Descartes bound.** For `a ≠ b`, in either order, `V_{a,b}(f)`
is the number of sign variations of the Bernstein coefficients of `f` of degree `natDegree f` on
`[a, b]`. -/
theorem intervalSignVariations_eq_signVariations_of_eq_sum (f : K[X]) {a b : K} (hab : a ≠ b)
    (c : ℕ → K)
    (hc : f = ∑ i ∈ Finset.range (f.natDegree + 1), C (c i) * bernsteinBasis f.natDegree a b i) :
    intervalSignVariations f a b = ((List.range (f.natDegree + 1)).map c).signVariations := by
  set n := f.natDegree
  have hT : f.homogSubst n !![b, a; 1, 1] =
      ∑ i ∈ Finset.range (n + 1), C (c i * n.choose i) * X ^ i := by
    conv_lhs => rw [hc]
    exact homogSubst_sum_bernsteinBasis _ n hab c id
  rw [intervalSignVariations_def,
    signVariations_eq_signVariations_map_coeff_range (natDegree_homogSubst_le f n _)]
  refine List.signVariations_congr ?_
  simp only [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi : i < n + 1 := List.mem_range.mp hi
  have hchoose : (0 : K) < n.choose i := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  simp only [Function.comp_apply, hT, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, hi, ite_true, sign_mul, sign_pos hchoose, mul_one]

/-- A positive root `y` of `(y + 1) ^ n f((b y + a) / (y + 1))`, `n = natDegree f`, gives the root
`(b y + a) / (y + 1)` of `f`. -/
private theorem isRoot_of_isRoot_homogSubst {f : K[X]} {a b y : K} (hy : 0 < y)
    (hroot : (f.homogSubst f.natDegree !![b, a; 1, 1]).IsRoot y) :
    f.IsRoot ((b * y + a) / (y + 1)) := by
  have h := eval_homogSubst (p := f) le_rfl !![b, a; 1, 1] (x := y)
    (by simpa using (by positivity : y + 1 ≠ 0))
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, one_mul] at h
  rw [IsRoot, h] at hroot
  exact (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero _ (by positivity))

/-- For `a < b`, the affine factor `(b - r) X + (a - r)` has a positive root, namely
`(r - a) / (b - r)`, exactly when `a < r < b`. -/
private theorem countP_pos_roots_affine {a b : K} (hab : a < b) (r : K) :
    (C (b - r) * X + C (a - r)).roots.countP (0 < ·) =
      ({r} : Multiset K).countP (fun x => a < x ∧ x < b) := by
  rw [← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero, zero_add]
  rcases eq_or_ne r b with rfl | hrb
  · simp only [sub_self, map_zero, zero_mul, zero_add, roots_C]
    simp
  have hbr : b - r ≠ 0 := sub_ne_zero.mpr hrb.symm
  have key : 0 < -((b - r)⁻¹ * (a - r)) ↔ a < r ∧ r < b := by
    rw [show -((b - r)⁻¹ * (a - r)) = (r - a) / (b - r) by field_simp; ring, div_pos_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by linarith, by linarith⟩
      · linarith
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨by linarith, by linarith⟩
  rw [roots_C_mul_X_add_C _ hbr, ← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero,
    zero_add]
  exact if_congr key rfl rfl

/-- For `a = b` the transform `f(a) (y + 1) ^ n` has no positive root. -/
private theorem countP_pos_roots_homogSubst_self (f : K[X]) (a : K) :
    (f.homogSubst f.natDegree !![a, a; 1, 1]).roots.countP (0 < ·) = 0 := by
  refine Multiset.countP_eq_zero.mpr fun y hy hy0 => ?_
  have hT := mem_roots'.mp hy
  have hr := isRoot_of_isRoot_homogSubst hy0 hT.2
  rw [show (a * y + a) / (y + 1) = a by field_simp] at hr
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr hr
  have hg : g ≠ 0 := by
    rintro rfl
    simp at hT
  exact hT.1 (by rw [X_sub_C_mul_homogSubst_interval hg]; simp)

/-- For `a ≤ b`, the positive roots of `(y + 1) ^ n f((b y + a) / (y + 1))`, `n = natDegree f`,
counted with multiplicity, are as many as the roots of `f` in `(a, b)`. -/
theorem countP_pos_roots_homogSubst (f : K[X]) {a b : K} (hab : a ≤ b) :
    (f.homogSubst f.natDegree !![b, a; 1, 1]).roots.countP (0 < ·) =
      f.roots.countP (fun x => a < x ∧ x < b) := by
  rcases hab.lt_or_eq with hab | rfl
  swap
  · rw [countP_pos_roots_homogSubst_self, eq_comm]
    exact Multiset.countP_eq_zero.mpr fun x _ h => lt_asymm h.1 h.2
  have hdet : (!![b, a; 1, 1] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    simpa [Matrix.det_fin_two_of] using sub_ne_zero.mpr hab.ne'
  -- Induction on the degree, splitting off one root of `f` in `K` at a time.
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hroot : ∃ r, f.IsRoot r
  · obtain ⟨r, hr⟩ := hroot
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr hr
    have hg : g ≠ 0 := right_ne_zero_of_mul hf0
    have hdeg : g.natDegree < n := by
      rw [← hn, natDegree_mul (X_sub_C_ne_zero r) hg, natDegree_X_sub_C]
      omega
    have hTg := (homogSubst_eq_zero_iff le_rfl hdet).not.mpr hg
    have hL : (C (b - r) * X + C (a - r) : K[X]) ≠ 0 := by
      intro h
      have h1 := congrArg (fun p => p.coeff 1) h
      have h0 := congrArg (fun p => p.coeff 0) h
      simp at h1 h0
      linarith
    rw [← hn, X_sub_C_mul_homogSubst_interval hg, roots_mul (mul_ne_zero hL hTg),
      Multiset.countP_add, ih _ hdeg g rfl, roots_mul hf0, roots_X_sub_C, Multiset.countP_add,
      countP_pos_roots_affine hab]
  · -- Without roots in `K`, neither side counts anything.
    push Not at hroot
    rw [← hn, Multiset.eq_zero_of_forall_notMem fun x hx => hroot x (isRoot_of_mem_roots hx),
      Multiset.countP_zero]
    exact Multiset.countP_eq_zero.mpr fun y hy hy0 =>
      hroot _ (isRoot_of_isRoot_homogSubst hy0 (isRoot_of_mem_roots hy))

/-- **Descartes' rule of signs on an interval.** Over an ordered field and for `a ≤ b`, the number
of roots of `f` in `(a, b)`, counted with multiplicity, is at most `V_{a,b}(f)`. -/
theorem countP_roots_Ioo_le_intervalSignVariations (f : K[X]) {a b : K} (hab : a ≤ b) :
    f.roots.countP (fun x => a < x ∧ x < b) ≤ intervalSignVariations f a b := by
  rw [← countP_pos_roots_homogSubst f hab]
  exact roots_countP_pos_le_signVariations _

end OrderedField

end Polynomial

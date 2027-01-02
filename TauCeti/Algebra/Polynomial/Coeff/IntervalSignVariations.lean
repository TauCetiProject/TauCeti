/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Homogenize.SignVariations
public import TauCeti.Algebra.Polynomial.Reverse.SignVariations

/-!
# Descartes' rule of signs on an interval

For a polynomial `f` of degree `n` over a linearly ordered commutative semiring and `a, b` in it,
the *Descartes bound* `V_{a,b}(f)` is the number of sign variations of the coefficients of the
homogeneous substitution `Polynomial.homogSubst` of degree `n` along `!![b, a; 1, 1]`, the
polynomial `∑ᵢ fᵢ (b y + a) ^ i (y + 1) ^ (n - i)`. Over a field this is
`(y + 1) ^ n f((b y + a) / (y + 1))` wherever `y + 1 ≠ 0`. Over an ordered field and for `a < b`,
the Möbius map `y ↦ (b y + a) / (y + 1)` is an increasing bijection from `(0, ∞)` onto `(a, b)`,
so Descartes' rule of signs for the transformed polynomial bounds the number of roots of `f` in
`(a, b)`.

Root counts are taken in the multiset `Polynomial.roots`, with multiplicity; it is empty for the
zero polynomial, so every count below is zero there. The reading of `V_{a,b}(f)` through the
Bernstein coefficients of `f` on `[a, b]` is
`Polynomial.intervalSignVariations_eq_signVariations_of_eq_sum`, in
`TauCeti.RingTheory.Polynomial.Bernstein.Interval`.

## Main definitions and results

* `Polynomial.intervalSignVariations f a b`: the Descartes bound `V_{a,b}(f)`.
* `Polynomial.countP_pos_roots_homogSubst`: for `a ≤ b`, the positive entries of the roots of the
  transformed polynomial, counted with multiplicity, are as many as the roots of `f` in `(a, b)`;
  the transform may be taken in any degree `n ≥ natDegree f`.
* `Polynomial.countP_roots_Ioo_le_intervalSignVariations`: **Descartes' rule of signs on an
  interval**, the number of roots of `f` in `(a, b)`, counted with multiplicity, is at most
  `V_{a,b}(f)`.
* `Polynomial.two_le_intervalSignVariations_of_dvd`: a factor `(X - c)(X - d)` with `c, d ∈ (a, b)`
  forces `V_{a,b}(f) ≥ 2`; `Polynomial.intervalSignVariations_X_sub_C_mul_X_sub_C`: such a
  quadratic has `V_{a,b} = 2`.
* `Polynomial.intervalSignVariations_map`: a strictly monotone ring homomorphism keeps
  `V_{a,b}(f)`.
* `Polynomial.intervalSignVariations_comm`: `V_{a,b}(f) = V_{b,a}(f)`, so the order of the
  endpoints does not matter; `Polynomial.intervalSignVariations_self`: `V_{a,a}(f) = 0`.
* `Polynomial.intervalSignVariations_le_natDegree`: `V_{a,b}(f) ≤ natDegree f`.
* `Polynomial.intervalSignVariations_C`, `Polynomial.intervalSignVariations_zero`,
  `Polynomial.intervalSignVariations_one`: a constant polynomial has `V_{a,b} = 0`.
* `Polynomial.intervalSignVariations_X_sub_C_mul_left`,
  `Polynomial.intervalSignVariations_X_sub_C_mul_right`: a root at an endpoint is not seen by
  `V_{a,b}`, so removing the factor `X - a` or `X - b` keeps it.
* `Polynomial.intervalSignVariations_X_sub_C_pow_mul_left`,
  `Polynomial.intervalSignVariations_X_sub_C_pow_mul_right`: the same for a root of any
  multiplicity, the factor `(X - a) ^ m` or `(X - b) ^ m`.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][BPR2006],
  Proposition 10.27 and Proposition 10.32.
-/

public section

namespace Matrix

/-- For `a ≠ b` the matrix `!![b, a; 1, 1]` of the transform has nonzero determinant `b - a`. -/
theorem det_fin_two_of_one_one_ne_zero {R : Type*} [CommRing R] {a b : R} (hab : a ≠ b) :
    (!![b, a; 1, 1] : Matrix (Fin 2) (Fin 2) R).det ≠ 0 := by
  simpa [Matrix.det_fin_two_of] using sub_ne_zero.mpr hab.symm

end Matrix

namespace Polynomial

section CommSemiring

variable {R : Type*} [CommSemiring R] [LinearOrder R]

/-- The *Descartes bound* `V_{a,b}(f)` of a polynomial `f` of degree `n` on the interval with
endpoints `a` and `b`: the number of sign variations of the coefficients of the substitution of
degree `n` along `!![b, a; 1, 1]`, the polynomial `∑ᵢ fᵢ (b y + a) ^ i (y + 1) ^ (n - i)`. Over a
field it is `(y + 1) ^ n f((b y + a) / (y + 1))` wherever `y + 1 ≠ 0`. -/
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

/-- The Descartes bound is symmetric in the endpoints: exchanging `a` and `b` reflects the
transformed polynomial at its formal degree, which reverses its coefficients. -/
theorem intervalSignVariations_comm (f : R[X]) (a b : R) :
    intervalSignVariations f a b = intervalSignVariations f b a := by
  rw [intervalSignVariations_def, intervalSignVariations_def, ← reflect_homogSubst f _ a b 1 1,
    signVariations_reflect (natDegree_homogSubst_le _ _ _)]

/-- The Descartes bound is at most the degree: the transform has degree at most `natDegree f`,
so it has at most `natDegree f + 1` coefficients to compare. -/
theorem intervalSignVariations_le_natDegree (f : R[X]) (a b : R) :
    intervalSignVariations f a b ≤ f.natDegree := by
  rw [intervalSignVariations_def,
    signVariations_eq_signVariations_map_coeff_range (natDegree_homogSubst_le _ _ _)]
  exact (List.signVariations_le_length_sub_one _).trans (by simp)

/-- A constant polynomial has Descartes bound `0`: its transform is a constant. -/
@[simp]
theorem intervalSignVariations_C (r a b : R) : intervalSignVariations (C r) a b = 0 :=
  Nat.le_zero.mp (natDegree_C r ▸ intervalSignVariations_le_natDegree (C r) a b)

/-- The polynomial `0` has Descartes bound `0`. -/
@[simp]
theorem intervalSignVariations_zero (a b : R) : intervalSignVariations (0 : R[X]) a b = 0 := by
  simpa using intervalSignVariations_C 0 a b

/-- The polynomial `1` has Descartes bound `0`. -/
@[simp]
theorem intervalSignVariations_one (a b : R) : intervalSignVariations (1 : R[X]) a b = 0 := by
  simpa using intervalSignVariations_C 1 a b

end CommSemiring

/-- Removing a linear factor `X - r` removes the affine factor `(b - r) X + (a - r)` from the
transform along `!![b, a; 1, 1]`. -/
private theorem X_sub_C_mul_homogSubst_interval {R : Type*} [CommRing R] (g : R[X]) (r a b : R) :
    ((X - C r) * g).homogSubst ((X - C r) * g).natDegree !![b, a; 1, 1] =
      (C (b - r) * X + C (a - r)) * g.homogSubst g.natDegree !![b, a; 1, 1] := by
  rw [X_sub_C_mul_homogSubst]
  simp

section StrictOrderedCommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- On the degenerate interval with equal endpoints the transformed polynomial is
`f(a) (y + 1) ^ n`, so the Descartes bound `V_{a,a}(f)` is `0`. -/
@[simp]
theorem intervalSignVariations_self (f : R[X]) (a : R) : intervalSignVariations f a a = 0 :=
  signVariations_homogSubst_const_columns_eq_zero f _ a 1

/-- A root at the left endpoint is not seen by the Descartes bound: the factor `X - a` becomes the
monomial `(b - a) y` of the transformed polynomial, so `V_{a,b}((X - a) g) = V_{a,b}(g)`. -/
@[simp]
theorem intervalSignVariations_X_sub_C_mul_left (g : R[X]) (a b : R) :
    intervalSignVariations ((X - C a) * g) a b = intervalSignVariations g a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have hX := signVariations_X_pow_mul (g.homogSubst g.natDegree !![b, a; 1, 1]) 1
  rw [pow_one] at hX
  rw [intervalSignVariations_def, X_sub_C_mul_homogSubst_interval, sub_self, map_zero, add_zero,
    mul_assoc, signVariations_C_mul _ (sub_ne_zero.mpr hab.symm), hX, intervalSignVariations_def]

/-- A root at the right endpoint is not seen by the Descartes bound: the factor `X - b` becomes
the constant `a - b` of the transformed polynomial, nonzero when `a ≠ b`, so
`V_{a,b}((X - b) g) = V_{a,b}(g)`. When `a = b` both bounds vanish. -/
@[simp]
theorem intervalSignVariations_X_sub_C_mul_right (g : R[X]) (a b : R) :
    intervalSignVariations ((X - C b) * g) a b = intervalSignVariations g a b := by
  rw [intervalSignVariations_comm, intervalSignVariations_X_sub_C_mul_left,
    intervalSignVariations_comm]

/-- A root of any multiplicity `m` at the left endpoint is not seen by the Descartes bound:
`V_{a,b}((X - a) ^ m g) = V_{a,b}(g)`. -/
@[simp]
theorem intervalSignVariations_X_sub_C_pow_mul_left (g : R[X]) (a b : R) (m : ℕ) :
    intervalSignVariations ((X - C a) ^ m * g) a b = intervalSignVariations g a b := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, intervalSignVariations_X_sub_C_mul_left, ih]

/-- A root of any multiplicity `m` at the right endpoint is not seen by the Descartes bound:
`V_{a,b}((X - b) ^ m g) = V_{a,b}(g)`. -/
@[simp]
theorem intervalSignVariations_X_sub_C_pow_mul_right (g : R[X]) (a b : R) (m : ℕ) :
    intervalSignVariations ((X - C b) ^ m * g) a b = intervalSignVariations g a b := by
  rw [intervalSignVariations_comm, intervalSignVariations_X_sub_C_pow_mul_left,
    intervalSignVariations_comm]

end StrictOrderedCommRing

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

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

/-- For `a = b` the transform is `f(a) (y + 1) ^ n`, whose multiset of roots has no positive
entries; it is empty when the transform is zero. -/
private theorem countP_pos_roots_homogSubst_self (f : K[X]) (a : K) :
    (f.homogSubst f.natDegree !![a, a; 1, 1]).roots.countP (0 < ·) = 0 := by
  refine Multiset.countP_eq_zero.mpr fun y hy hy0 => ?_
  have hT := mem_roots'.mp hy
  have hr := isRoot_of_isRoot_homogSubst hy0 hT.2
  rw [show (a * y + a) / (y + 1) = a by field_simp] at hr
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr hr
  exact hT.1 (by rw [X_sub_C_mul_homogSubst_interval]; simp)

/-- The case `n = natDegree f` of `Polynomial.countP_pos_roots_homogSubst`. -/
private theorem countP_pos_roots_homogSubst_natDegree (f : K[X]) {a b : K} (hab : a ≤ b) :
    (f.homogSubst f.natDegree !![b, a; 1, 1]).roots.countP (0 < ·) =
      f.roots.countP (fun x => a < x ∧ x < b) := by
  rcases hab.lt_or_eq with hab | rfl
  swap
  · rw [countP_pos_roots_homogSubst_self, eq_comm]
    exact Multiset.countP_eq_zero.mpr fun x _ h => lt_asymm h.1 h.2
  have hdet := Matrix.det_fin_two_of_one_one_ne_zero hab.ne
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
    rw [← hn, X_sub_C_mul_homogSubst_interval, roots_mul (mul_ne_zero hL hTg),
      Multiset.countP_add, ih _ hdeg g rfl, roots_mul hf0, roots_X_sub_C, Multiset.countP_add,
      countP_pos_roots_affine hab]
  · -- Without roots in `K`, neither side counts anything.
    push Not at hroot
    rw [← hn, Multiset.eq_zero_of_forall_notMem fun x hx => hroot x (isRoot_of_mem_roots hx),
      Multiset.countP_zero]
    exact Multiset.countP_eq_zero.mpr fun y hy hy0 =>
      hroot _ (isRoot_of_isRoot_homogSubst hy0 (isRoot_of_mem_roots hy))

/-- For `a ≤ b` and `f` of degree at most `n`, the positive entries of the roots of
`(y + 1) ^ n f((b y + a) / (y + 1))`, counted with multiplicity, are as many as the roots of `f` in
`(a, b)`. Both counts are zero when `f = 0`, whose multiset of roots is empty. -/
theorem countP_pos_roots_homogSubst {f : K[X]} {n : ℕ} (hn : f.natDegree ≤ n) {a b : K}
    (hab : a ≤ b) :
    (f.homogSubst n !![b, a; 1, 1]).roots.countP (0 < ·) =
      f.roots.countP (fun x => a < x ∧ x < b) := by
  rw [← countP_pos_roots_homogSubst_natDegree f hab]
  -- Raising the formal degree by `m` multiplies the transform by `(y + 1) ^ m`.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : f.homogSubst (m + f.natDegree) !![b, a; 1, 1] =
      (X + C 1) ^ m * f.homogSubst f.natDegree !![b, a; 1, 1] := by
    simpa using homogSubst_add_left f m le_rfl !![b, a; 1, 1]
  rw [h]
  by_cases h0 : f.homogSubst f.natDegree !![b, a; 1, 1] = 0
  · rw [h0, mul_zero]
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ (X_add_C_ne_zero 1)) h0), roots_pow, roots_X_add_C,
    Multiset.countP_add, Multiset.countP_nsmul]
  simp [← Multiset.cons_zero, Multiset.countP_cons_of_neg]

/-- **Descartes' rule of signs on an interval.** Over an ordered field, the number of roots of `f`
in `(a, b)`, counted with multiplicity in `Polynomial.roots`, is at most `V_{a,b}(f)`. For `b < a`
the interval is empty and the bound is trivial. -/
theorem countP_roots_Ioo_le_intervalSignVariations (f : K[X]) (a b : K) :
    f.roots.countP (fun x => a < x ∧ x < b) ≤ intervalSignVariations f a b := by
  rcases le_or_gt a b with hab | hba
  · rw [← countP_pos_roots_homogSubst le_rfl hab]
    exact roots_countP_pos_le_signVariations _
  · rw [Multiset.countP_eq_zero.mpr fun x _ h => lt_asymm (h.1.trans h.2) hba]
    exact Nat.zero_le _

/-- If `(X - c)(X - d)` divides a nonzero `f` and `c, d ∈ (a, b)`, then `V_{a,b}(f) ≥ 2`, by
Descartes' rule of signs on an interval. -/
theorem two_le_intervalSignVariations_of_dvd {f : K[X]} (hf : f ≠ 0) {a b c d : K}
    (hdvd : (X - C c) * (X - C d) ∣ f) (hc : c ∈ Set.Ioo a b) (hd : d ∈ Set.Ioo a b) :
    2 ≤ intervalSignVariations f a b := by
  refine le_trans ?_ ((Multiset.countP_le_of_le _ (roots.le_of_dvd hf hdvd)).trans
    (countP_roots_Ioo_le_intervalSignVariations f a b))
  simp [roots_mul (mul_ne_zero (X_sub_C_ne_zero c) (X_sub_C_ne_zero d)), ← Multiset.cons_zero,
    hc.1, hc.2, hd.1, hd.2]

/-- The Descartes bound of `(X - c)(X - d)` is `2` on every interval whose interior contains `c`
and `d`, however short, and for `c = d` as well. -/
theorem intervalSignVariations_X_sub_C_mul_X_sub_C {a b c d : K} (hc : c ∈ Set.Ioo a b)
    (hd : d ∈ Set.Ioo a b) : intervalSignVariations ((X - C c) * (X - C d)) a b = 2 := by
  have hdeg : ((X - C c) * (X - C d)).natDegree = 2 := by compute_degree!
  exact le_antisymm ((intervalSignVariations_le_natDegree _ _ _).trans hdeg.le)
    (two_le_intervalSignVariations_of_dvd
      (mul_ne_zero (X_sub_C_ne_zero c) (X_sub_C_ne_zero d)) dvd_rfl hc hd)

end OrderedField

end Polynomial

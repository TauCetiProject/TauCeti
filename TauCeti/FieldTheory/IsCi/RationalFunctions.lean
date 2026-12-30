/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.FieldTheory.IsCi.Basic
public import TauCeti.RingTheory.MvPolynomial.DiagonalForm
import Mathlib.Algebra.QuadraticAlgebra.BaseChange
import Mathlib.RingTheory.DedekindDomain.Instances
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.QuadraticAlgebra.FractionRing
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.RingTheory.IsTensorProduct.Pushout
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.MvPolynomial.Box
import TauCeti.RingTheory.MvPolynomial.CommonZero

/-!
# Rational function fields over an algebraically closed field are `C_n`

Let `K` be an algebraically closed field and `F = K(x₁, …, xₙ)`. A finite system of polynomials
`p_j` over `F` without constant term, in more than `∑ (deg p_j) ^ n` variables, has a nonzero
common zero over `F`. For one homogeneous polynomial this says that `F` is a `C_n` field, the case
of the Tsen–Lang theorem for purely transcendental extensions of algebraically closed fields.

The proof counts coefficients. Clear denominators, so that the coefficients of the `p_j` are
polynomials in `x₁, …, xₙ`, of degree at most `c` in each variable. Look for a zero whose `N`
coordinates are polynomials of degree at most `s` in each variable, with unknown coefficients in
`K`. There are `N (s + 1) ^ n` unknowns. The value of `p_j` has degree at most `c + s deg p_j` in
each variable, so its vanishing amounts to `(c + s deg p_j + 1) ^ n` polynomial equations in the
unknowns, and none of them has a constant term. For large `s` there are fewer equations than
unknowns, and then they have a nonzero common solution, by the dimension theorem.

The statement on systems holds more generally over every localization `F` of `K[x₁, …, xₙ]` at a
submonoid of non-zero-divisors. If `R` is a real closed field and `F` is such a localization of
`R[x₁, …, xₙ]`, for instance `R(x₁, …, xₙ)`, then `R(i)` is algebraically closed and `F ⊕ iF` is the
localization of `R(i)[x₁, …, xₙ]` at the same elements, so the statement on systems holds over
`F ⊕ iF`. For a diagonal quadratic form in more than `2 ^ n` variables, the zero is also written out
in real and imaginary parts, which are elements of `F`.

## Main results

* `TauCeti.exists_ne_zero_forall_eval_eq_zero`: finitely many polynomials `p_j` over
  `K[x₁, …, xₙ]` without constant term, in more than `∑ (deg p_j) ^ n` variables, have a nonzero
  common zero.
* `TauCeti.exists_ne_zero_forall_eval_eq_zero_of_isLocalization`: the statement on systems over a
  localization of `K[x₁, …, xₙ]` at a submonoid of non-zero-divisors.
* `TauCeti.isCi_natCard_of_isFractionRing`: the field `K(x₁, …, xₙ)` is `C_n`.
* `TauCeti.exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra`: the statement on systems over
  `F ⊕ iF`, for `R` real closed and `F` a localization of `R[x₁, …, xₙ]` at a submonoid of
  non-zero-divisors.
* `TauCeti.exists_sum_re_eq_zero_and_sum_im_eq_zero_of_eval_diagonalForm`: a zero of a diagonal
  quadratic form over `F ⊕ iF`, written out in real and imaginary parts.
* `TauCeti.exists_ne_zero_sum_re_eq_zero_and_sum_im_eq_zero`: for the same `F`, a diagonal quadratic
  form over `F ⊕ iF` in more than `2 ^ n` variables has a nonzero zero, written out in real and
  imaginary parts.

## References

* M. J. Greenberg, *Lectures on Forms in Many Variables*, W. A. Benjamin, 1969, Theorem 3.6,
  with the proof written out in A. Kruckman, *The Ax–Kochen Theorem: An Application of
  Model Theory to Algebra*, arXiv:1308.3897, Theorem 3.3.9 (p. 10). There the base is any
  `C_i` field and the variables are adjoined one at a time. Here the base is algebraically closed
  and the coefficients in all variables are counted at once, which allows systems of polynomials of
  any degrees.
* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  American Mathematical Society Colloquium Publications 56, 2008, Theorem 97.7 (p. 386), for
  extensions of any transcendence degree over a `C_i` field.
* S. Lang, *On quasi algebraic closure*, Ann. of Math. (2) **55** (1952), 373–390.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, proof of
  Theorem 6.4.17 (pp. 120–121), for the use over real closed fields.
-/

public section

open MvPolynomial

namespace TauCeti

/-! ### The count of coefficients -/

section Polynomial

variable {σ ι κ K : Type*} [Finite σ] [Field K] [IsAlgClosed K]

/-- Let `K` be an algebraically closed field and `σ` a finite type with `n` elements. Let the `p_j`
be finitely many polynomials in `N` variables over `K[X_σ]` with constant coefficient zero, whose
coefficients have degree at most `c` in each variable of `σ`. If
`∑ (c + s deg p_j + 1) ^ n < N (s + 1) ^ n`, then the `p_j` have a common zero over `K[X_σ]` other
than the origin. -/
private theorem exists_ne_zero_of_sum_pow_lt_mul_pow {S : Finset κ}
    {p : κ → MvPolynomial ι (MvPolynomial σ K)} (h0 : ∀ j ∈ S, constantCoeff (p j) = 0) {c s : ℕ}
    (hc : ∀ j ∈ S, ∀ m ∈ (p j).support, ∀ x, degreeOf x ((p j).coeff m) ≤ c)
    (h : ∑ j ∈ S, (c + (p j).totalDegree * s + 1) ^ Nat.card σ <
      Nat.card ι * (s + 1) ^ Nat.card σ) :
    ∃ w : ι → MvPolynomial σ K, w ≠ 0 ∧ ∀ j ∈ S, eval w (p j) = 0 := by
  classical
  have := Fintype.ofFinite σ
  have : Finite ι := Nat.finite_of_card_ne_zero fun hι ↦ by simp [hι] at h
  -- `w u` is the vector with coefficients `u`, and `W` the one with unknown coefficients.
  let w (u : ι × (σ → Fin (s + 1)) → K) (i : ι) : MvPolynomial σ K :=
    ofBox (fun _ ↦ s) fun e ↦ u (i, e)
  let W (i : ι) : MvPolynomial σ (MvPolynomial (ι × (σ → Fin (s + 1))) K) :=
    ofBox (fun _ ↦ s) fun e ↦ X (i, e)
  -- The value of `p j` at `W` specializes to its value at `w u`.
  let Q (j : κ) := (p j).eval₂ (map C) W
  have hQ (u : ι × (σ → Fin (s + 1)) → K) (j : κ) : map (eval u) (Q j) = eval (w u) (p j) := by
    have hC : (map (eval u)).comp (map C) = RingHom.id (MvPolynomial σ K) :=
      RingHom.ext (map_leftInverse (eval_C (f := u)))
    have hW : map (eval u) ∘ W = w u := funext fun i ↦ by simp [W, w]
    rw [eval₂_comp_left, hC, hW, eval₂_id]
  -- The equations are the coefficients of the `Q j`. They vanish at the origin.
  let T : Finset (MvPolynomial (ι × (σ → Fin (s + 1))) K) := S.biUnion fun j ↦
    Finset.univ.image fun m : σ → Fin (c + (p j).totalDegree * s + 1) ↦
      (Q j).coeff (boxMonomial (fun _ ↦ c + (p j).totalDegree * s) m)
  have hT0 : ∀ q ∈ T, constantCoeff q = 0 := by
    simp only [T, Finset.mem_biUnion, Finset.mem_image]
    rintro _ ⟨j, hj, m, -, rfl⟩
    have hw : w 0 = 0 := funext fun _ ↦ by simp [w, ← Pi.zero_def]
    rw [← eval_zero, ← coeff_map, hQ]
    simp [hw, h0 j hj]
  have hT : T.card < Nat.card (ι × (σ → Fin (s + 1))) := by
    refine Finset.card_biUnion_le.trans_lt ((Finset.sum_le_sum fun j _ ↦
      Finset.card_image_le).trans_lt ?_)
    simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fun,
      Nat.card_fin] using h
  obtain ⟨u, hu, hu0⟩ := exists_ne_zero_forall_aeval_eq_zero (K := K) hT hT0
  refine ⟨w u, (Function.comp_ne_zero_iff (Function.curry u) (ofBox_injective (d := fun _ : σ ↦ s))
    (map_zero _)).mpr (Function.curry_injective.ne hu), fun j hj ↦ ?_⟩
  have hdeg (x : σ) : degreeOf x (eval (w u) (p j)) ≤ c + (p j).totalDegree * s := by
    rw [← eval₂_id]
    exact degreeOf_eval₂_le x _ _ (fun m hm ↦ hc j hj m hm x) fun i _ ↦ degreeOf_ofBox_le _ x
  rw [← ofBox_coeff hdeg]
  refine (congrArg _ (funext fun m ↦ ?_)).trans (map_zero _)
  rw [Pi.zero_apply, ← hQ, coeff_map, ← aeval_eq_eval]
  exact hu0 _ (Finset.mem_biUnion.mpr
    ⟨j, hj, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩)

/-- Let `K` be an algebraically closed field and `σ` a finite type with `n` elements. Finitely many
polynomials `p_j` over `K[X_σ]` with constant coefficient zero, in more than `∑ (deg p_j) ^ n`
variables, have a common zero over `K[X_σ]` other than the origin. Here `deg` is the total degree in
the variables of `p_j`, and the degrees of the coefficients do not matter. -/
theorem exists_ne_zero_forall_eval_eq_zero {S : Finset κ}
    {p : κ → MvPolynomial ι (MvPolynomial σ K)} (h0 : ∀ j ∈ S, constantCoeff (p j) = 0)
    (h : ∑ j ∈ S, (p j).totalDegree ^ Nat.card σ < Nat.card ι) :
    ∃ w : ι → MvPolynomial σ K, w ≠ 0 ∧ ∀ j ∈ S, eval w (p j) = 0 := by
  -- Bound the degrees of all coefficients by their total degrees.
  let c := S.sup fun j ↦ (p j).support.sup fun m ↦ ((p j).coeff m).totalDegree
  have hc : ∀ j ∈ S, ∀ m ∈ (p j).support, ∀ x, degreeOf x ((p j).coeff m) ≤ c :=
    fun j hj m hm x ↦ (degreeOf_le_totalDegree _ x).trans <|
      (Finset.le_sup (f := fun m ↦ ((p j).coeff m).totalDegree) hm).trans <|
        Finset.le_sup (f := fun j ↦ (p j).support.sup fun m ↦ ((p j).coeff m).totalDegree) hj
  obtain ⟨s, hs⟩ := (S.eventually_sum_pow_lt_mul_pow (fun j ↦ (p j).totalDegree) c h).exists
  exact exists_ne_zero_of_sum_pow_lt_mul_pow h0 hc hs

end Polynomial

/-! ### Localizations and the field of rational functions -/

section Localization

variable {σ ι κ : Type*} [Finite σ] (K : Type*) [Field K] [IsAlgClosed K]

include K in
/-- Let `K` be an algebraically closed field, `σ` a finite type with `n` elements and `F` a
localization of `K[X_σ]` at a submonoid of non-zero-divisors. Finitely many polynomials `p_j` over
`F` with constant coefficient zero, in more than `∑ (deg p_j) ^ n` variables, have a common zero
over `F` other than the origin. -/
theorem exists_ne_zero_forall_eval_eq_zero_of_isLocalization {F : Type*} [CommRing F]
    [Algebra (MvPolynomial σ K) F] {M : Submonoid (MvPolynomial σ K)} [IsLocalization M F]
    (hM : M ≤ nonZeroDivisors (MvPolynomial σ K)) {S : Finset κ} {p : κ → MvPolynomial ι F}
    (h0 : ∀ j ∈ S, constantCoeff (p j) = 0)
    (h : ∑ j ∈ S, (p j).totalDegree ^ Nat.card σ < Nat.card ι) :
    ∃ x : ι → F, x ≠ 0 ∧ ∀ j ∈ S, eval x (p j) = 0 := by
  have hinj := IsLocalization.injective F hM
  -- Clear the denominators of all coefficients.
  obtain ⟨a, ha, hb⟩ := exists_map_eq_C_mul_of_subset_map (M := M) (I := ⊤)
    (S.finite_toSet.image p) (by simp [Ideal.map_top])
  choose! q _ hq using fun j (hj : j ∈ S) ↦
    hb (p j) (Set.mem_image_of_mem p (Finset.mem_coe.mpr hj))
  have hq0 : ∀ j ∈ S, constantCoeff (q j) = 0 := fun j hj ↦ hinj <| by
    rw [← constantCoeff_map, hq j hj]
    simp [h0 j hj]
  have hqd : ∀ j ∈ S, (q j).totalDegree ≤ (p j).totalDegree := fun j hj ↦ by
    rw [← totalDegree_map_of_injective _ hinj, hq j hj, ← smul_eq_C_mul]
    exact totalDegree_smul_le _ _
  obtain ⟨w, hw, hw0⟩ := exists_ne_zero_forall_eval_eq_zero hq0
    ((Finset.sum_le_sum fun j hj ↦ Nat.pow_le_pow_left (hqd j hj) _).trans_lt h)
  refine ⟨algebraMap _ F ∘ w, (Function.comp_ne_zero_iff w hinj (map_zero _)).mpr hw,
    fun j hj ↦ ?_⟩
  have hwj := map_eval (algebraMap _ F) w (q j)
  simp only [hw0 j hj, hq j hj, map_zero, map_mul, eval_C] at hwj
  exact (IsLocalization.map_units F ⟨a, ha⟩).mul_right_eq_zero.mp hwj.symm

variable (σ) (F : Type*) [Field F] [Algebra (MvPolynomial σ K) F]
  [IsFractionRing (MvPolynomial σ K) F] in
include K in
/-- **The Tsen–Lang theorem for rational function fields over an algebraically closed field**: let
`K` be algebraically closed and `σ` a finite type with `n` elements. Then the field of fractions of
`K[X_σ]` is `C_n`. -/
theorem isCi_natCard_of_isFractionRing : IsCi (Nat.card σ) F := by
  refine isCi_iff.mpr fun N d f hd hf hN ↦ ?_
  obtain ⟨x, hx, h⟩ := exists_ne_zero_forall_eval_eq_zero_of_isLocalization K
    (le_refl (nonZeroDivisors (MvPolynomial σ K))) (S := {()}) (p := fun _ ↦ f)
    (fun _ _ ↦ hf.constantCoeff_eq_zero hd.ne') (by
      rw [Finset.sum_singleton, Nat.card_fin]
      exact (Nat.pow_le_pow_left hf.totalDegree_le _).trans_lt hN)
  exact ⟨x, hx, h () (Finset.mem_singleton_self _)⟩

end Localization

/-! ### Adjoining `i` over a real closed field -/

section RealClosed

open scoped RealClosure

variable {σ ι κ : Type*} [Finite σ] (R : Type*) [Field R] [IsRealClosed R]

attribute [local instance] algebraMvPolynomial QuadraticAlgebra.algebra in
/-- Let `R` be a real closed field, `σ` a finite type with `n` elements and `F` a localization of
`R[X_σ]` at a submonoid of non-zero-divisors. Let `F ⊕ iF`, where `i ^ 2 = -1`, be the algebra
`QuadraticAlgebra F (-1) 0`. Finitely many polynomials `p_j` over `F ⊕ iF` with constant coefficient
zero, in more than `∑ (deg p_j) ^ n` variables, have a common zero over `F ⊕ iF` other than the
origin. -/
theorem exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra {F : Type*} [CommRing F]
    [Algebra (MvPolynomial σ R) F] {M : Submonoid (MvPolynomial σ R)} [IsLocalization M F]
    (hM : M ≤ nonZeroDivisors (MvPolynomial σ R)) {S : Finset κ}
    {p : κ → MvPolynomial ι (QuadraticAlgebra F (-1) 0)} (h0 : ∀ j ∈ S, constantCoeff (p j) = 0)
    (h : ∑ j ∈ S, (p j).totalDegree ^ Nat.card σ < Nat.card ι) :
    ∃ z : ι → QuadraticAlgebra F (-1) 0, z ≠ 0 ∧ ∀ j ∈ S, eval z (p j) = 0 := by
  let : Algebra R F := .compHom F (algebraMap R (MvPolynomial σ R))
  have : IsScalarTower R (MvPolynomial σ R) F := .of_algebraMap_eq' rfl
  -- Write the parameters of `F ⊕ iF` as images from `R`, as in the base change of `R(i)` to `F`.
  revert p
  rw [show (-1 : F) = algebraMap R F (-1) by simp, show (0 : F) = algebraMap R F 0 by simp]
  intro p h0 h
  let Ri := QuadraticAlgebra R (-1) 0
  let Fi := QuadraticAlgebra F (algebraMap R F (-1)) (algebraMap R F 0)
  -- `R(i)[X_σ]` is the pushout of `R[X_σ]` and `R(i)` over `R`, so it maps to `F ⊕ iF`.
  let g : MvPolynomial σ Ri →ₐ[Ri] Fi :=
    Algebra.IsPushout.lift Ri (IsScalarTower.toAlgHom R (MvPolynomial σ R) Fi)
  let : Algebra (MvPolynomial σ Ri) Fi := g.toAlgebra
  have : IsScalarTower Ri (MvPolynomial σ Ri) Fi := .of_algHom g
  have : IsScalarTower (MvPolynomial σ R) (MvPolynomial σ Ri) Fi := .of_algebraMap_eq fun p ↦ by
    rw [g.algebraMap_toAlgebra_apply, Algebra.IsPushout.lift_algebraMap,
      IsScalarTower.toAlgHom_apply]
  have := M.isLocalization_mvPolynomial_quadraticAlgebra (F := F) (-1) 0
  exact exists_ne_zero_forall_eval_eq_zero_of_isLocalization Ri
    (algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul (MvPolynomial σ Ri) hM) h0 h

omit [Finite σ] in
/-- Let `F` be a commutative ring and let `z ≠ 0` be a zero of the diagonal quadratic form
`∑ j, (a j + i b j) z j ^ 2` over the algebra `F ⊕ iF`, where `i ^ 2 = -1`. Then the real part `u`
and the imaginary part `v` of `z` are not both zero, and they satisfy two equations over `F`, which
say that the real and the imaginary part of the value of the form at `u + i v` vanish. -/
theorem exists_sum_re_eq_zero_and_sum_im_eq_zero_of_eval_diagonalForm [Fintype ι] {F : Type*}
    [CommRing F] {a b : ι → F} {z : ι → QuadraticAlgebra F (-1) 0} (hz : z ≠ 0)
    (h0 : eval z (diagonalForm 2 fun j ↦ ⟨a j, b j⟩) = 0) :
    ∃ u v : ι → F, (u ≠ 0 ∨ v ≠ 0) ∧
      ∑ j, (a j * (u j ^ 2 - v j ^ 2) - 2 * b j * u j * v j) = 0 ∧
      ∑ j, (b j * (u j ^ 2 - v j ^ 2) + 2 * a j * u j * v j) = 0 := by
  -- Both coordinates of the value of the form at `z` vanish.
  have hzero (f : QuadraticAlgebra F (-1) 0 →ₗ[F] F) : ∑ j, f (⟨a j, b j⟩ * z j ^ 2) = 0 := by
    rw [← map_sum, ← eval_diagonalForm, h0, map_zero]
  refine ⟨fun j ↦ (z j).re, fun j ↦ (z j).im, ?_,
    (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hzero (QuadraticAlgebra.reₗ _ _)),
    (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hzero (QuadraticAlgebra.imₗ _ _))⟩
  · by_contra! huv
    exact hz <| funext fun j ↦ QuadraticAlgebra.ext (congrFun huv.1 j) (congrFun huv.2 j)
  all_goals
    simp [pow_two]
    ring

/-- Let `R` be a real closed field, `σ` a finite type with `n` elements and `F` a localization of
`R[X_σ]` at a submonoid of non-zero-divisors. A diagonal quadratic form
`∑ j, (a j + i b j) z j ^ 2` with coefficients in `F ⊕ iF`, where `i ^ 2 = -1`, in more than `2 ^ n`
variables has a zero `z = u + i v` over `F ⊕ iF` other than the origin. The two equations say that
the real and the imaginary part of the value of the form at `u + i v` vanish. -/
theorem exists_ne_zero_sum_re_eq_zero_and_sum_im_eq_zero [Fintype ι] {F : Type*} [CommRing F]
    [Algebra (MvPolynomial σ R) F] {M : Submonoid (MvPolynomial σ R)} [IsLocalization M F]
    (hM : M ≤ nonZeroDivisors (MvPolynomial σ R)) (h : 2 ^ Nat.card σ < Fintype.card ι)
    (a b : ι → F) :
    ∃ u v : ι → F, (u ≠ 0 ∨ v ≠ 0) ∧
      ∑ j, (a j * (u j ^ 2 - v j ^ 2) - 2 * b j * u j * v j) = 0 ∧
      ∑ j, (b j * (u j ^ 2 - v j ^ 2) + 2 * a j * u j * v j) = 0 := by
  have hp := isHomogeneous_diagonalForm 2 fun j ↦ (⟨a j, b j⟩ : QuadraticAlgebra F (-1) 0)
  obtain ⟨z, hz, h0⟩ := exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra R hM (S := {()})
    (p := fun _ ↦ diagonalForm 2 _) (fun _ _ ↦ hp.constantCoeff_eq_zero two_ne_zero) (by
      rw [Finset.sum_singleton, Nat.card_eq_fintype_card (α := ι)]
      exact (Nat.pow_le_pow_left hp.totalDegree_le _).trans_lt h)
  exact exists_sum_re_eq_zero_and_sum_im_eq_zero_of_eval_diagonalForm hz
    (h0 () (Finset.mem_singleton_self _))

end RealClosed

end TauCeti

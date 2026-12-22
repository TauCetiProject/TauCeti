/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.DeterminantTransfer

/-!
# Geometric reductivity of the general linear group

Let `k` be an infinite field of characteristic `p` and let `GL n k` act on a commutative `k`-algebra
`A` by algebra automorphisms. The action is assumed to be rational: for each `a` there are a
polynomial `P` in the matrix entries with coefficients in `A` and a number `d` such that
`P g = det g ^ d * (g • a)` for all `g`. This file proves that an ideal of the invariant ring that
generates the unit ideal of `A` is the unit ideal. It follows that invariant functions separate
disjoint invariant closed subsets, and that each maximal ideal of the invariant ring is the
restriction of a maximal ideal of `A`.

The group is not linearly reductive in characteristic `p` for `n ≥ 2`, so there is no projection
onto the invariants. The proof uses the determinant transfer instead. From `∑ b i * f i = 1`
it makes matrices `M i` over `A` such that `det (1 - ∑ t i * M i)` has invariant coefficients in the
variables `t i`, has the value `1` at `t = 0`, and has the value `0` at `t = f`.

## Main results

* `Matrix.GeneralLinearGroup.ideal_eq_top_of_map_eq_top`: the statement on ideals.

## References

* W. J. Haboush, *Reductive groups are geometrically reductive*, Annals of Mathematics 102 (1975).
* E. Formanek and C. Procesi, *Mumford's conjecture for the general linear group*, Advances in
  Mathematics 19 (1976).
-/

public section

open MvPolynomial TauCeti.MvPolynomial

namespace Matrix.GeneralLinearGroup

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ}

/-- Evaluate a polynomial in the matrix entries, with coefficients in a `k`-algebra, at an
invertible matrix over `k`. -/
private noncomputable abbrev atGL (g : GL (Fin n) k) : MvPolynomial (Fin n × Fin n) A →+* A :=
  eval fun a ↦ algebraMap k A (g.val a.1 a.2)

private theorem atGL_det (g : GL (Fin n) k) :
    atGL g (mvPolynomialX (Fin n) (Fin n) A).det = algebraMap k A g.val.det := by
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact eval_X _

/-- Invertible matrices over an infinite field are dense, also for coefficients in an algebra. -/
private theorem eq_of_atGL [Infinite k] {P Q : MvPolynomial (Fin n × Fin n) A}
    (h : ∀ g : GL (Fin n) k, atGL g P = atGL g Q) : P = Q := by
  rw [← sub_eq_zero]
  ext d
  change (P - Q).coeff d = 0
  rw [← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  let D := P - Q
  let E : MvPolynomial (Fin n × Fin n) k := ∑ e ∈ D.support, monomial e (φ (D.coeff e))
  have hE : E = 0 := by
    refine (mul_eq_zero.mp (?_ : (mvPolynomialX (Fin n) (Fin n) k).det * E = 0)).resolve_left
      (det_mvPolynomialX_ne_zero (Fin n) k)
    refine MvPolynomial.funext fun x ↦ ?_
    have hx : (eval x).mapMatrix (mvPolynomialX (Fin n) (Fin n) k) = .of fun i j ↦ x (i, j) := by
      ext i j
      exact eval_X _
    rw [map_mul, map_zero, RingHom.map_det, hx]
    by_cases h0 : (Matrix.of fun i j ↦ x (i, j)).det = 0
    · rw [h0, zero_mul]
    have hg := h (GeneralLinearGroup.mkOfDetNeZero _ h0)
    rw [← sub_eq_zero, ← map_sub] at hg
    have he : eval x E = φ (eval (fun a ↦ algebraMap k A (x a)) D) := by
      rw [map_sum, eval_eq', map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      simp_rw [← map_pow]
      rw [← map_prod, mul_comm (D.coeff e), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [he]
    exact mul_eq_zero_of_right _ ((congrArg φ hg).trans (map_zero φ))
  have hd := congrArg (fun F ↦ F.coeff d) hE
  simp only [E, coeff_sum, coeff_monomial] at hd
  by_cases hs : d ∈ D.support
  · have h1 : φ (D.coeff d) = 0 := by simpa [hs] using hd
    exact h1
  · exact (congrArg φ (notMem_support_iff.mp hs)).trans (map_zero φ)

variable [MulSemiringAction (GL (Fin n) k) A] [SMulCommClass (GL (Fin n) k) k A]

omit [SMulCommClass (GL (Fin n) k) k A] in
/-- The common determinant denominator for a rational action, with a large exponent. -/
private theorem exists_polynomial_of_le {b : A} {d : ℕ} {P : MvPolynomial (Fin n × Fin n) A}
    (hP : ∀ g : GL (Fin n) k, atGL g P = algebraMap k A (g.val.det ^ d) * g • b) {s : ℕ}
    (hd : d ≤ s) : ∃ F : MvPolynomial (Fin n × Fin n) A,
      ∀ g : GL (Fin n) k, atGL g F = algebraMap k A (g.val.det ^ s) * g • b := by
  refine ⟨P * (mvPolynomialX (Fin n) (Fin n) A).det ^ (s - d), fun g ↦ ?_⟩
  rw [map_mul, map_pow, atGL_det, hP, ← map_pow, mul_right_comm, ← map_mul, ← pow_add,
    Nat.add_sub_of_le hd]

/-- The orbit polynomial of an element transforms under left multiplication by the determinant. -/
private theorem mvPolynomialMulLeft_orbit [Infinite k] {b : A} {s : ℕ}
    {F : MvPolynomial (Fin n × Fin n) A}
    (hF : ∀ g : GL (Fin n) k, atGL g F = algebraMap k A (g.val.det ^ s) * g • b)
    (g : GL (Fin n) k) :
    mvPolynomialMulLeft (GeneralLinearGroup.map (algebraMap k A) g).val F =
      C ((GeneralLinearGroup.map (algebraMap k A) g).val.det ^ s) *
        MvPolynomial.map (MulSemiringAction.toRingHom (GL (Fin n) k) A g) F := by
  have hc (c : k) : g • algebraMap k A c = algebraMap k A c := by
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
  refine eq_of_atGL (k := k) fun h ↦ ?_
  have h1 : atGL h (mvPolynomialMulLeft (GeneralLinearGroup.map (algebraMap k A) g).val F) =
      atGL (g * h) F := by
    refine (eval_mvPolynomialMulLeft _ (h.val.map (algebraMap k A)) F).trans ?_
    rw [atGL]
    congr 2
    funext a
    simp [Matrix.mul_apply]
  let φ := MulSemiringAction.toRingHom (GL (Fin n) k) A g
  have h2 : atGL h (MvPolynomial.map φ F) = g • atGL h F := by
    have hm := map_eval φ (fun a ↦ algebraMap k A (h.val a.1 a.2)) F
    rw [show (φ ∘ fun a : Fin n × Fin n ↦ algebraMap k A (h.val a.1 a.2)) =
      fun a ↦ algebraMap k A (h.val a.1 a.2) from funext fun a ↦ hc _] at hm
    exact hm.symm
  have hdet : (GeneralLinearGroup.map (algebraMap k A) g).val.det = algebraMap k A g.val.det :=
    (RingHom.map_det _ _).symm
  have h3 : atGL h (C (algebraMap k A (g.val.det ^ s)) : MvPolynomial (Fin n × Fin n) A) =
      algebraMap k A (g.val.det ^ s) := eval_C _
  rw [h1, hF, hdet, ← map_pow, map_mul, h3, h2, hF, smul_mul', hc, smul_smul, ← mul_assoc,
    ← map_mul, Units.val_mul, det_mul, mul_pow]

/-- The certificate polynomial `det (1 - ∑ t i * T (F i))` of a family of polynomials. -/
private noncomputable def certificate {ι : Type*} [Fintype ι] (q : ℕ)
    (F : ι → MvPolynomial (Fin n × Fin n) A) : MvPolynomial ι A :=
  (1 - ∑ i, (X i : MvPolynomial ι A) • (detTransfer q (F i)).map C).det

omit [Algebra k A] [MulSemiringAction (GL (Fin n) k) A] [SMulCommClass (GL (Fin n) k) k A] in
private theorem eval_certificate {ι : Type*} [Fintype ι] (q : ℕ)
    (F : ι → MvPolynomial (Fin n × Fin n) A) (t : ι → A) :
    eval t (certificate q F) = (1 - detTransfer q (∑ i, t i • F i)).det := by
  rw [certificate, RingHom.map_det, map_sub, map_one, map_sum, map_sum]
  congr 3
  funext i
  ext x y
  simp

omit [Algebra k A] [MulSemiringAction (GL (Fin n) k) A] [SMulCommClass (GL (Fin n) k) k A] in
private theorem map_certificate {ι : Type*} [Fintype ι] (q : ℕ)
    (F : ι → MvPolynomial (Fin n × Fin n) A) (φ : A →+* A) :
    MvPolynomial.map φ (certificate q F) =
      certificate q fun i ↦ MvPolynomial.map φ (F i) := by
  rw [certificate, RingHom.map_det, map_sub, map_one, map_sum, certificate]
  congr 3
  funext i
  ext x y : 2
  simp [detTransfer_map]

/-- The certificate of a family of orbit polynomials has invariant coefficients. -/
private theorem smul_coeff_certificate [Infinite k] {ι : Type*} [Fintype ι] {p r : ℕ}
    [Fact p.Prime] [CharP A p] {F : ι → MvPolynomial (Fin n × Fin n) A} {b : ι → A}
    (hF : ∀ i, ∀ g : GL (Fin n) k,
      atGL g (F i) = algebraMap k A (g.val.det ^ (p ^ r - 1)) * g • b i)
    (g : GL (Fin n) k) (e : ι →₀ ℕ) :
    g • (certificate (p ^ r) F).coeff e = (certificate (p ^ r) F).coeff e := by
  obtain ⟨U, hU⟩ := exists_detTransfer_mul_eq (p := p) (r := r)
    (GeneralLinearGroup.map (algebraMap k A) g)
  let φ := MulSemiringAction.toRingHom (GL (Fin n) k) A g
  have hV : IsUnit ((U.val.map C : Matrix _ _ (MvPolynomial ι A))).det :=
    (isUnit_iff_isUnit_det _).mp (U.isUnit.map (C : A →+* MvPolynomial ι A).mapMatrix)
  have hconj : MvPolynomial.map φ (certificate (p ^ r) F) = certificate (p ^ r) F := by
    rw [map_certificate]
    refine hV.mul_right_cancel ?_
    rw [certificate, certificate, ← det_mul, mul_comm, ← det_mul]
    congr 1
    rw [sub_mul, mul_sub, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul,
      hU _ _ (mvPolynomialMulLeft_orbit (hF i) g)]
  change φ ((certificate (p ^ r) F).coeff e) = _
  rw [← coeff_map, hconj]

omit [SMulCommClass (GL (Fin n) k) k A] in
/-- A relation with invariant coefficients gives a relation between orbit polynomials. -/
private theorem sum_smul_orbit [Infinite k] {ι : Type*} [Fintype ι] {s : ℕ}
    {F : ι → MvPolynomial (Fin n × Fin n) A} {b f : ι → A}
    (hF : ∀ i, ∀ g : GL (Fin n) k, atGL g (F i) = algebraMap k A (g.val.det ^ s) * g • b i)
    (hf : ∀ (g : GL (Fin n) k) i, g • f i = f i) (h1 : ∑ i, b i * f i = 1) :
    ∑ i, f i • F i = (mvPolynomialX (Fin n) (Fin n) A).det ^ s := by
  refine eq_of_atGL (k := k) fun g ↦ ?_
  rw [map_sum, map_pow, atGL_det, ← map_pow]
  have h := congrArg (g • ·) h1
  simp only [Finset.smul_sum, smul_mul', smul_one, hf] at h
  rw [← mul_one (algebraMap k A _), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eval, hF]
  ring

/-- **Geometric reductivity of the general linear group in characteristic `p`.** Let `GL n k` act on
a commutative `k`-algebra `A`, where `k` is an infinite field of characteristic `p`, and let the
orbit map of each element be a polynomial in the matrix entries over a power of the determinant.
An ideal of the invariant ring that generates the unit ideal of `A` is the unit ideal. -/
theorem ideal_eq_top_of_map_eq_top [Infinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hA : ∀ a : A, ∃ (d : ℕ) (P : MvPolynomial (Fin n × Fin n) A), ∀ g : GL (Fin n) k,
      eval (fun i ↦ algebraMap k A (g.val i.1 i.2)) P = algebraMap k A (g.val.det ^ d) * g • a)
    (I : Ideal (FixedPoints.subalgebra k A (GL (Fin n) k)))
    (hI : I.map (algebraMap (FixedPoints.subalgebra k A (GL (Fin n) k)) A) = ⊤) : I = ⊤ := by
  let B := FixedPoints.subalgebra k A (GL (Fin n) k)
  have hinj : Function.Injective (algebraMap B A) := Subtype.val_injective
  cases subsingleton_or_nontrivial A with
  | inl hs =>
    have : Subsingleton B := hinj.subsingleton
    exact Subsingleton.elim _ _
  | inr hn =>
  have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  obtain ⟨m, b, f, hbf⟩ := Submodule.mem_span_set'.mp ((Ideal.eq_top_iff_one _).mp hI)
  choose f' hfI hff' using fun i ↦ (f i).property
  choose d P hP using fun i ↦ hA (b i)
  let r := Finset.univ.sup d
  have hr (i) : d i ≤ p ^ r - 1 := (Finset.le_sup (Finset.mem_univ i)).trans
    (Nat.le_sub_one_of_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))
  choose F hF using fun i ↦ exists_polynomial_of_le (hP i) (hr i)
  have hfix (g : GL (Fin n) k) (i) : g • (f i : A) = f i := by
    rw [← hff' i]
    exact (f' i).property g
  obtain ⟨Q, hQ⟩ : certificate (p ^ r) F ∈ Set.range (MvPolynomial.map (algebraMap B A)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨e, -, rfl⟩ := mem_coeffs_iff.mp hx
    exact ⟨⟨_, fun g ↦ smul_coeff_certificate hF g e⟩, rfl⟩
  have hf : eval f' Q = 0 := by
    refine hinj ?_
    rw [map_eval, hQ, map_zero, show algebraMap B A ∘ f' = fun i ↦ (f i : A) from funext hff',
      eval_certificate, sum_smul_orbit hF hfix hbf, det_one_sub_detTransfer_det_pow
        (pow_pos (Fact.out : p.Prime).pos r)]
  have h0 : eval 0 Q = 1 := by
    refine hinj ?_
    rw [map_eval, hQ, map_one,
      show (algebraMap B A ∘ (0 : Fin m → B)) = 0 from funext fun _ ↦ map_zero _, eval_certificate]
    simp
  rw [Ideal.eq_top_iff_one, ← Ideal.Quotient.eq_zero_iff_mem, ← h0, map_eval, ← map_zero
    (Ideal.Quotient.mk I), ← hf, map_eval]
  congr 2
  exact funext fun i ↦ ((map_zero _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hfI i)).symm)

end Matrix.GeneralLinearGroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Basic
public import TauCeti.RingTheory.MennickeSymbol.Matrix
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Central
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.StableRange.Commutative

/-!
# The class of a first row in the rank-two congruence defect

Let `I` be an ideal of a commutative ring `A`, let `Γ₂(I)` be the principal congruence subgroup of
level `I` in `SL₂(A)`, and let `Eˢ(A, I)` be Serre's relative elementary subgroup. The class of
`x ∈ Γ₂(I)` in `Γ₂(I) / Eˢ(A, I)` depends only on the first row `(a, b)` of `x`, which is a Mennicke
pair of level `I`. This file studies that class as a function of the pair `(a, b)`: the
group `Γ₂(I) / Eˢ(A, I)` vanishes exactly when all the classes do.

The class does not change when `b` is replaced by `b + t a` with `t ∈ I`, and it is trivial if `b`
divides `a - 1`. If `Γ₂(I) / Eˢ(A, I)` is central in `SL₂(A) / Eˢ(A, I)`, it does not change either
when `a` is replaced by `a + t b` with `t ∈ A`. In ranks at least three the corresponding class is
multiplicative in `b`. In rank two its behaviour under the substitution of `n² b` for `b`, that is,
under conjugation by `diag(n, n⁻¹)` over the field of fractions, takes the place of
multiplicativity. Let `A` have finite quotients and a unit of infinite order, and let the
quotients `Γ₂(J) / Eˢ(A, J)` all be central. Then

* `(a, n² b)` and `(a, b)` have the same class if `a ≡ 1` modulo `n² I`, because conjugation by
  `diag(n, n⁻¹)` centralizes the classes from some nonzero level on, and both pairs can be moved
  into any nonzero level by the same operations;
* the quotient of the classes of `(a, n² b)` and `(a, n² b')` is that of the classes of `(a, b)` and
  `(a, b')`, because the first rows of the corresponding quotients of matrices satisfy the previous
  condition;
* for `I = (i)`, the `k`-th power of the class of `(a, i r)` is trivial if `r` is congruent to
  `n²` or `-n²` modulo `a` and `n ^ (2 k) ≡ 1` modulo `a`, because the classes of `(a, i)` and
  `(a, -i)` are trivial.

## Main definitions

* `Ideal.MennickePair.serreClass`: the class of a Mennicke pair of level `I` modulo `Eˢ(A, I)`.

## Main results

* `Ideal.MennickePair.forall_serreClass_eq_one_iff`: all the classes are trivial exactly when
  `Γ₂(I) ≤ Eˢ(A, I)`.
* `Ideal.MennickePair.serreClass_shiftSnd`,
  `Ideal.MennickePair.serreClass_shiftFst_of_commutator_le`,
  `Ideal.MennickePair.serreClass_eq_one_of_snd_dvd`: the elementary relations between the classes.
* `Ideal.MennickePair.serreClass_eq_of_snd_eq_sq_mul`,
  `Ideal.MennickePair.serreClass_mul_inv_eq_of_snd_eq_sq_mul`: the substitution of `n² b` for `b`.
* `Ideal.MennickePair.serreClass_pow_eq_one`: a criterion for a power of a class to be trivial.

## References

* J.-P. Serre, *Le problème des groupes de congruence pour SL2*, Ann. of Math. (2) 92 (1970),
  489–527, §1.4, Proposition 1, and pp. 493–497, Lemma 2 and Proposition 4, for the subgroups
  `Eˢ(A, I)` and the centrality of the quotients.
* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for
  `SLₙ (n ≥ 3)` and `Sp₂ₙ (n ≥ 2)`*, Publ. Math. IHÉS 33 (1967), 59–137, §2, pp. 65–71, for the
  calculus of the classes of first rows as Mennicke symbols.
-/

public section

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup
open scoped commutatorElement

namespace Ideal.MennickePair

variable {A : Type*} [CommRing A] {I : Ideal A}

/-- The class of a Mennicke pair `(a, b)` of level `I` modulo Serre's relative elementary subgroup
`Eˢ(A, I)`: the class of any matrix in the principal congruence subgroup of level `I` with first
row `(a, b)`, see `Ideal.MennickePair.serreClass_ofSL`. -/
noncomputable def serreClass (p : MennickePair I) :
    SpecialLinearGroup (Fin 2) A ⧸ I.serreElementarySubgroup :=
  ((p.toSL : SpecialLinearGroup (Fin 2) A) : SpecialLinearGroup (Fin 2) A ⧸ _)

/-- The class of a Mennicke pair is, by definition, the class of the matrix
`Ideal.MennickePair.toSL`. -/
theorem serreClass_def (p : MennickePair I) :
    p.serreClass = ((p.toSL : SpecialLinearGroup (Fin 2) A) : SpecialLinearGroup (Fin 2) A ⧸
      I.serreElementarySubgroup) :=
  (rfl)

/-- The class of the first row of a matrix in the principal congruence subgroup is the class of the
matrix. -/
@[simp]
theorem serreClass_ofSL (x : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    (ofSL x).serreClass = ((x : SpecialLinearGroup (Fin 2) A) : SpecialLinearGroup (Fin 2) A ⧸
      I.serreElementarySubgroup) := by
  rw [serreClass_def, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
  refine mul_inv_mem_serreElementarySubgroup_of_row_zero_eq x.property (ofSL x).toSL.property ?_
  ext j
  fin_cases j <;> simp

/-- The classes of all Mennicke pairs of level `I` are trivial exactly when the principal congruence
subgroup of level `I` is contained in Serre's relative elementary subgroup. -/
theorem forall_serreClass_eq_one_iff :
    (∀ p : MennickePair I, p.serreClass = 1) ↔
      (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker ≤
        I.serreElementarySubgroup := by
  simp only [ofSL_surjective.forall, serreClass_ofSL, QuotientGroup.eq_one_iff, Subtype.forall,
    IsMemLE.le_iff_mem_imp_mem]

/-- The class of `(1, 0)` is trivial. -/
@[simp]
theorem serreClass_one : (MennickePair.one : MennickePair I).serreClass = 1 := by
  rw [← ofSL_one, serreClass_ofSL, OneMemClass.coe_one, QuotientGroup.mk_one]

/-- The pairs `(a, b)` and `(a, b + t a)`, for `t ∈ I`, have the same class. -/
@[simp]
theorem serreClass_shiftSnd (p : MennickePair I) (t : A) (ht : t ∈ I) :
    (p.shiftSnd t ht).serreClass = p.serreClass := by
  have h : p.shiftSnd t ht = ofSL (p.toSL * transvectionKer zero_ne_one ht) := by
    ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm, mul_comm]
  rw [h, serreClass_ofSL, Subgroup.coe_mul, coe_transvectionKer,
    QuotientGroup.mk_mul_of_mem _ (transvection_zero_one_mem_serreElementarySubgroup ht),
    serreClass_def]

/-- The class of `(a + t b, b)` is the conjugate of the class of `(a, b)` by the inverse of the
lower triangular elementary matrix with entry `t`. -/
theorem serreClass_shiftFst (p : MennickePair I) (t : A) :
    (p.shiftFst t).serreClass =
      ((transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t)⁻¹ : SpecialLinearGroup (Fin 2) A) *
        p.serreClass * (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t :) := by
  set e := transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t with he
  have hmem : e⁻¹ * p.toSL * e ∈ (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker := by
    simpa using (MonoidHom.normal_ker _).conj_mem _ p.toSL.property e⁻¹
  have h : p.shiftFst t = ofSL ⟨_, hmem⟩ := by
    ext <;> simp [he, transvection_inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
      dotProduct, mul_comm t]
  rw [h, serreClass_ofSL, serreClass_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul]

/-- If `b` divides `a - 1`, then the class of `(a, b)` is trivial. -/
theorem serreClass_eq_one_of_snd_dvd {p : MennickePair I} (h : p.snd ∣ p.fst - 1) :
    p.serreClass = 1 := by
  obtain ⟨k, hk⟩ := h
  have : p = (MennickePair.one.shiftSnd p.snd p.snd_mem).shiftFst k := by
    ext
    · simp [mul_comm k, ← hk]
    · simp
  rw [this, serreClass_shiftFst, serreClass_shiftSnd, serreClass_one, mul_one,
    ← QuotientGroup.mk_mul, inv_mul_cancel, QuotientGroup.mk_one]

/-- If the principal congruence subgroup of level `I` is central in `SL₂(A)` modulo `Eˢ(A, I)`, then
the pairs `(a, b)` and `(a + t b, b)` have the same class for every `t ∈ A`. -/
theorem serreClass_shiftFst_of_commutator_le
    (hI : ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
      (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ ≤ I.serreElementarySubgroup)
    (p : MennickePair I) (t : A) : (p.shiftFst t).serreClass = p.serreClass := by
  have h : Commute _ p.serreClass := QuotientGroup.commute_mk_iff.2 (hI
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top
      (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t)⁻¹) p.toSL.property))
  rw [serreClass_shiftFst, h.eq, mul_assoc, ← QuotientGroup.mk_mul, inv_mul_cancel,
    QuotientGroup.mk_one, mul_one]

section Square

variable [Ring.HasFiniteQuotients A]

/-- If `a ≡ 1` modulo `n² I`, then the pairs `(a, b)` and `(a, n² b)` can be replaced, without
changing their classes, by pairs of the same form whose first one has any given nonzero level
`j`. -/
private theorem exists_shift_mem_span {n j : A} (hj : j ≠ 0)
    (hI : ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
      (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ ≤ I.serreElementarySubgroup)
    {p q : MennickePair I} (hfst : q.fst = p.fst) (hsnd : q.snd = n ^ 2 * p.snd)
    (hn : p.fst - 1 ∈ span {n ^ 2} * I) :
    ∃ p' q' : MennickePair I, p'.serreClass = p.serreClass ∧ q'.serreClass = q.serreClass ∧
      q'.fst = p'.fst ∧ q'.snd = n ^ 2 * p'.snd ∧ p'.fst - 1 ∈ span {j} ∧ p'.snd ∈ span {j} := by
  obtain ⟨i, hi, hin⟩ := Ideal.mem_span_singleton_mul.1 hn
  -- the upper left entry `a₁ = a + s n² b` is invertible modulo `j`
  have hcop : IsCoprime p.fst (n ^ 2 * p.snd) := hsnd ▸ hfst ▸ q.isCoprime
  obtain ⟨s, w, v, hwv⟩ := hcop.exists_isCoprime_add_mul hj
  -- then `b₁ = b + t a₁` satisfies `a₁ + n² b₁ ≡ 1` modulo `j`
  have ht : w * (-(i + s * p.snd) - p.snd) ∈ I :=
    I.mul_mem_left _ (I.sub_mem (I.neg_mem (I.add_mem hi (I.mul_mem_left _ p.snd_mem))) p.snd_mem)
  set t := w * (-(i + s * p.snd) - p.snd) with ht'
  let p₁ := ((p.shiftFst (s * n ^ 2)).shiftSnd t ht).shiftFst (n ^ 2)
  let q₁ := ((q.shiftFst s).shiftSnd (n ^ 2 * t) (I.mul_mem_left _ ht)).shiftFst 1
  have hp₁ : p₁.fst - 1 = n ^ 2 * v * (i + s * p.snd + p.snd) * j := by
    simp only [p₁, shiftFst_fst, shiftSnd_fst, shiftSnd_snd, shiftFst_snd]
    linear_combination -hin - n ^ 2 * (i + s * p.snd + p.snd) * hwv +
      (n ^ 2 * (p.fst + s * n ^ 2 * p.snd)) * ht'
  have hq₁ : q₁.fst = p₁.fst := by
    simp only [p₁, q₁, shiftFst_fst, shiftSnd_fst, shiftSnd_snd, shiftFst_snd, hfst, hsnd]
    ring
  have hq₁' : q₁.snd = n ^ 2 * p₁.snd := by
    simp only [p₁, q₁, shiftFst_fst, shiftSnd_snd, shiftFst_snd, hfst, hsnd]
    ring
  refine ⟨p₁.shiftSnd (-p₁.snd) (I.neg_mem p₁.snd_mem),
    q₁.shiftSnd (-q₁.snd) (I.neg_mem q₁.snd_mem), ?_, ?_, by simpa using hq₁, ?_, ?_, ?_⟩
  · simp only [p₁, serreClass_shiftSnd, serreClass_shiftFst_of_commutator_le hI]
  · simp only [q₁, serreClass_shiftSnd, serreClass_shiftFst_of_commutator_le hI]
  · simp only [shiftSnd_snd, hq₁, hq₁']
    ring
  · rw [shiftSnd_fst, hp₁]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self j)
  · have : p₁.snd + -p₁.snd * p₁.fst = -p₁.snd * (p₁.fst - 1) := by ring
    rw [shiftSnd_snd, this, hp₁, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self j)

omit [Ring.HasFiniteQuotients A] in
/-- If `y diag(n, n⁻¹) = diag(n, n⁻¹) x` over a field containing `A`, then the first row `(a, b)`
of `x` becomes the first row `(a, n² b)` of `y`. -/
private theorem apply_zero_of_map_mul_diag2nUnit {F : Type*} [Field F] [Algebra A F]
    (hinj : Function.Injective (algebraMap A F)) {n : A} (hn : algebraMap A F n ≠ 0)
    {x y : SpecialLinearGroup (Fin 2) A}
    (h : SpecialLinearGroup.map (algebraMap A F) y * diag2nUnit zero_ne_one (Units.mk0 _ hn) =
      diag2nUnit zero_ne_one (Units.mk0 _ hn) * SpecialLinearGroup.map (algebraMap A F) x) :
    y 0 0 = x 0 0 ∧ y 0 1 = n ^ 2 * x 0 1 := by
  have hent (i : Fin 2) := congrArg (fun z : SpecialLinearGroup (Fin 2) F ↦ z 0 i) h
  have h₀ := hent 0
  have h₁ := hent 1
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    SpecialLinearGroup.map_apply_coe, Matrix.map_apply, diag2nUnit_coe, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ zero_ne_one,
    Matrix.diagonal_apply_ne _ one_ne_zero, ite_true, ite_eq_right one_ne_zero, Units.val_mk0,
    Units.val_inv_eq_inv_val, mul_zero, zero_mul, add_zero, zero_add] at h₀ h₁
  refine ⟨hinj (mul_right_cancel₀ hn (h₀.trans (mul_comm _ _))), hinj ?_⟩
  rw [mul_inv_eq_iff_eq_mul₀ hn] at h₁
  rw [h₁, map_mul, map_pow]
  ring

/-- **Substitution of `n² b` for `b`.** Let `A` be a ring with finite quotients and a unit of
infinite order such that `Γ₂(J) / Eˢ(A, J)` is central in `SL₂(A) / Eˢ(A, J)` for every ideal `J`.
If `a ≡ 1` modulo `n² I`, then `(a, n² b)` and `(a, b)` have the same class. -/
theorem serreClass_eq_of_snd_eq_sq_mul {u : Aˣ} (hu : ¬ IsOfFinOrder u)
    (hc : ∀ J : Ideal A, ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
      (SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker⁆ ≤ J.serreElementarySubgroup)
    {p q : MennickePair I} {n : A} (hfst : q.fst = p.fst) (hsnd : q.snd = n ^ 2 * p.snd)
    (hn : p.fst - 1 ∈ span {n ^ 2} * I) : q.serreClass = p.serreClass := by
  -- if `n = 0` or `I = 0`, then `a = 1`
  rcases eq_or_ne p.fst 1 with ha | ha
  · rw [serreClass_eq_one_of_snd_dvd (p := p) (by simp [ha]),
      serreClass_eq_one_of_snd_dvd (p := q) (by simp [hfst, ha])]
  have hn₀ : n ≠ 0 := by
    rintro rfl
    exact ha (by simpa [sub_eq_zero] using hn)
  have hI : I ≠ ⊥ := by
    rintro rfl
    exact ha (by simpa [sub_eq_zero] using hn)
  have : Infinite A := not_finite_iff_infinite.1 fun _ ↦ hu (isOfFinOrder_of_finite u)
  have := Ring.HasFiniteQuotients.isDomain_of_infinite A
  let F := FractionRing A
  have hinj := IsFractionRing.injective A F
  have hnF : algebraMap A F n ≠ 0 := (map_ne_zero_iff _ hinj).2 hn₀
  -- conjugation by `diag(n, n⁻¹)` acts trivially on the classes from some level `J ≠ 0` on
  have hg₀ : diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) u ∉
      Subgroup.center (SpecialLinearGroup (Fin 2) A) := fun h ↦ hu
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, (diag2nUnit_mem_center_iff _).1 h⟩)
  obtain ⟨J, hJ, hgJ⟩ := exists_forall_commutatorElement_mem_map_serreElementarySubgroup hu hg₀
    (fun J hJ ↦ ⟨J, hJ, fun x hx ↦ hc J (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top _) hx)⟩) (diag2nUnit zero_ne_one (Units.mk0 _ hnF)) hI
  obtain ⟨j, hjJ, hj⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (inf_ne_bot_of_ne_bot hI hJ)
  have hle : span {j} ≤ I ⊓ J := (Ideal.span_singleton_le_iff_mem _).2 hjJ
  -- so shift both pairs into the level `j`
  obtain ⟨p', q', hp, hq, hfst', hsnd', hp₀, hp₁⟩ :=
    exists_shift_mem_span hj (hc I) hfst hsnd hn
  rw [← hp, ← hq]
  let x := (⟨p'.fst, p'.snd, hp₀, hp₁, p'.isCoprime⟩ : MennickePair (span {j})).toSL
  have hxI := ker_map_quotientMk_mono (hle.trans inf_le_left) x.property
  obtain ⟨e, he, hex⟩ := hgJ x (ker_map_quotientMk_mono (hle.trans inf_le_right) x.property)
  have hexI := mul_mem (serreElementarySubgroup_le_ker_map he) hxI
  have hrow := apply_zero_of_map_mul_diag2nUnit hinj hnF (x := x.val) (y := e * x.val)
    (by rw [map_mul, hex, commutatorElement_def, inv_mul_cancel_right, inv_mul_cancel_right])
  have hpx : p' = ofSL ⟨x.val, hxI⟩ := by ext <;> simp [x]
  have hqx : q' = ofSL ⟨e * x.val, hexI⟩ := by
    ext
    · rw [ofSL_fst, hrow.1, hfst', toSL_apply_zero_zero]
    · rw [ofSL_snd, hrow.2, hsnd', toSL_apply_zero_one]
  rw [hpx, hqx, serreClass_ofSL, serreClass_ofSL, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff e).2 he, one_mul]

omit [Ring.HasFiniteQuotients A] in
/-- For `y = (a, n² b; c, d)` in the principal congruence subgroup of level `I`, with `b ∈ I`, the
matrix `(a, b; n² c, d)` lies in it as well. -/
private theorem exists_mem_ker_of_apply_zero_one_eq_sq_mul {n b : A} (hb : b ∈ I)
    {y : SpecialLinearGroup (Fin 2) A}
    (hy : y ∈ (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker) (hyb : y 0 1 = n ^ 2 * b) :
    ∃ x ∈ (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      (x : Matrix (Fin 2) (Fin 2) A) = !![y 0 0, b; n ^ 2 * y 1 0, y 1 1] := by
  have hdet : (!![y 0 0, b; n ^ 2 * y 1 0, y 1 1]).det = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination y.fin_two_mul_sub_mul_eq_one + y 1 0 * hyb
  refine ⟨⟨_, hdet⟩, mem_ker_map_quotientMk_iff.2 fun i j ↦ ?_, SpecialLinearGroup.coe_mk hdet⟩
  have h := mem_ker_map_quotientMk_iff.1 hy
  fin_cases i <;> fin_cases j
  · simpa using h 0 0
  · simpa using hb
  · simpa using I.mul_mem_left (n ^ 2) (by simpa using h 1 0)
  · simpa using h 1 1

/-- Write `s(a, b)` for the class of `(a, b)`. Under the assumptions of
`Ideal.MennickePair.serreClass_eq_of_snd_eq_sq_mul` on the ring `A`, but without a condition on `a`,
the classes satisfy `s(a, n² b) s(a, n² b')⁻¹ = s(a, b) s(a, b')⁻¹`. -/
theorem serreClass_mul_inv_eq_of_snd_eq_sq_mul {u : Aˣ} (hu : ¬ IsOfFinOrder u)
    (hc : ∀ J : Ideal A, ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
      (SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker⁆ ≤ J.serreElementarySubgroup)
    {p p' q q' : MennickePair I} {n : A} (hp : p'.fst = p.fst) (hq : q.fst = p.fst)
    (hq' : q'.fst = p.fst) (hsnd : q.snd = n ^ 2 * p.snd) (hsnd' : q'.snd = n ^ 2 * p'.snd) :
    q.serreClass * q'.serreClass⁻¹ = p.serreClass * p'.serreClass⁻¹ := by
  obtain ⟨x, hx, hxy⟩ := exists_mem_ker_of_apply_zero_one_eq_sq_mul (n := n) p.snd_mem
    q.toSL.property (by simp [hsnd])
  obtain ⟨x', hx', hxy'⟩ := exists_mem_ker_of_apply_zero_one_eq_sq_mul (n := n) p'.snd_mem
    q'.toSL.property (by simp [hsnd'])
  have hpx : p = ofSL ⟨x, hx⟩ := by ext <;> simp [hxy, hq]
  have hpx' : p' = ofSL ⟨x', hx'⟩ := by ext <;> simp [hxy', hq', hp]
  have hdet := (q'.toSL : SpecialLinearGroup (Fin 2) A).fin_two_mul_sub_mul_eq_one
  have hmem := apply_mem_of_mem_ker_map_quotientMk q'.toSL.property (one_ne_zero (α := Fin 2))
  -- the first rows of `y y'⁻¹` and `x x'⁻¹` have the same first entry, which is `1` modulo `n² I`
  have key := serreClass_eq_of_snd_eq_sq_mul hu hc (n := n) (p := ofSL (⟨x, hx⟩ * ⟨x', hx'⟩⁻¹))
    (q := ofSL (q.toSL * q'.toSL⁻¹))
    (by simp [hxy, hxy', hq, hq', SL2_inv_expl, Matrix.mul_apply, Fin.sum_univ_two, hsnd]; ring)
    (by simp [hxy, hxy', hq, hq', SL2_inv_expl, Matrix.mul_apply, Fin.sum_univ_two, hsnd, hsnd']
        ring)
    (Ideal.mem_span_singleton_mul.2 ⟨(p'.snd - p.snd) * q'.toSL.val 1 0,
      I.mul_mem_left _ hmem, by
        simp [hxy, hxy', hq, hq', SL2_inv_expl, Matrix.mul_apply, Fin.sum_univ_two,
          hsnd'] at hdet ⊢
        linear_combination -hdet⟩)
  rw [hpx, hpx', ← ofSL_toSL q, ← ofSL_toSL q']
  simpa only [serreClass_ofSL, Subgroup.coe_mul, Subgroup.coe_inv, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv] using key

omit [Ring.HasFiniteQuotients A] in
/-- The Mennicke pair `(a, i s)` of level `(i)`, for `a ≡ 1` modulo `i` and `s` prime to `a`. -/
@[simps]
private def ofMul {i a s : A} (ha : a - 1 ∈ span {i}) (hs : IsCoprime a s) :
    MennickePair (span {i}) where
  fst := a
  snd := i * s
  fst_sub_one_mem := ha
  snd_mem := Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self i)
  isCoprime := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 ha
    exact IsCoprime.mul_right ⟨1, -c, by linear_combination hc⟩ hs

omit [Ring.HasFiniteQuotients A] in
/-- The class of `(a, i s)` depends on `s` only modulo `a`. -/
private theorem serreClass_ofMul_congr {i a s s' : A} (ha : a - 1 ∈ span {i}) (hs : IsCoprime a s)
    (hs' : IsCoprime a s') (h : a ∣ s - s') :
    (ofMul ha hs).serreClass = (ofMul ha hs').serreClass := by
  obtain ⟨d, hd⟩ := h
  rw [← serreClass_shiftSnd (ofMul ha hs') (i * d)
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self i))]
  congr 1
  ext
  · simp
  · simp only [shiftSnd_snd, ofMul_snd, ofMul_fst]
    linear_combination i * hd

/-- **A criterion for a power of a class to be trivial.** Make the assumptions of
`Ideal.MennickePair.serreClass_eq_of_snd_eq_sq_mul` on the ring `A`. Let `(a, i r)` be a Mennicke
pair of level `(i)` such that `r` is congruent to `n²` or `-n²` modulo `a`. If `n ^ (2 k) ≡ 1`
modulo `a`, then the `k`-th power of the class of `(a, i r)` is trivial. -/
theorem serreClass_pow_eq_one {u : Aˣ} (hu : ¬ IsOfFinOrder u)
    (hc : ∀ J : Ideal A, ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
      (SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker⁆ ≤ J.serreElementarySubgroup)
    {i n r : A} {k : ℕ} {p : MennickePair (span {i})} (hr : p.snd = i * r)
    (hn : p.fst ∣ r - n ^ 2 ∨ p.fst ∣ r + n ^ 2) (hk : p.fst ∣ (n ^ 2) ^ k - 1) :
    p.serreClass ^ k = 1 := by
  rcases eq_or_ne k 0 with rfl | hk₀
  · exact pow_zero _
  set a := p.fst
  have ha : a - 1 ∈ span {i} := p.fst_sub_one_mem
  have hna : IsCoprime a (n ^ 2) := by
    obtain ⟨d, hd⟩ := hk
    exact (IsCoprime.pow_right_iff (m := k) (Nat.pos_of_ne_zero hk₀)).1
      ⟨-d, 1, by linear_combination hd⟩
  have h₁ : IsCoprime a 1 := isCoprime_one_right
  have hone : (ofMul ha h₁).serreClass = 1 :=
    serreClass_eq_one_of_snd_dvd (by simpa [Ideal.mem_span_singleton] using ha)
  have hneg : (ofMul ha h₁.neg_right).serreClass = 1 :=
    serreClass_eq_one_of_snd_dvd (by simpa [Ideal.mem_span_singleton] using ha)
  -- multiplying `s` by `n²` multiplies the class of `(a, i s)` by that of `(a, i n²)`
  have hmul {s : A} (hs : IsCoprime a s) : (ofMul ha (hna.mul_right hs)).serreClass =
      (ofMul ha hs).serreClass * (ofMul ha hna).serreClass := by
    have h := serreClass_mul_inv_eq_of_snd_eq_sq_mul hu hc (n := n) (p := ofMul ha hs)
      (p' := ofMul ha h₁) (q := ofMul ha (hna.mul_right hs)) (q' := ofMul ha hna)
      (by simp) (by simp) (by simp) (by simp [mul_left_comm]) (by simp [mul_comm])
    rwa [hone, inv_one, mul_one, mul_inv_eq_iff_eq_mul] at h
  have hpow (m : ℕ) : (ofMul ha (hna.pow_right (n := m))).serreClass =
      (ofMul ha hna).serreClass ^ m := by
    induction m with
    | zero => simpa using hone
    | succ m ih => simp only [pow_succ' (n ^ 2) m, hmul hna.pow_right, ih, ← pow_succ]
  have hs : IsCoprime a r := (hr ▸ p.isCoprime).of_mul_right_right
  have hP : p.serreClass = (ofMul ha hna).serreClass := by
    rw [show p = ofMul ha hs by ext <;> simp [a, hr]]
    rcases hn with h | h
    · exact serreClass_ofMul_congr _ _ _ h
    · rw [serreClass_ofMul_congr ha hs (hna.mul_right h₁.neg_right) (by simpa using h),
        hmul h₁.neg_right, hneg, one_mul]
  rw [hP, ← hpow, serreClass_ofMul_congr ha _ h₁ hk, hone]

end Square

end Ideal.MennickePair

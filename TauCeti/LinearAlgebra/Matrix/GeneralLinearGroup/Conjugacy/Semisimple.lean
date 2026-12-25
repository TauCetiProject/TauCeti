/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `GL`, `ConjClasses`, `Matrix.charpoly` and `Module.End.IsSemisimple` occur in the statements
-- below; the conjugacy criterion for semisimple matrices is what the classification runs on.
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Semisimple
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Group.ConjFinite
-- Non-public: the degree and determinant of a characteristic polynomial, and the count of monic
-- polynomials not vanishing at a point, are used only in the proofs.
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.RingTheory.Polynomial.Monic.Count

/-!
# The semisimple conjugacy classes of `GL_n` over a field

An element `g` of `GL_n(K)` is *semisimple* when its endomorphism of `Kⁿ` is
(`Module.End.IsSemisimple`); this is invariant under conjugation
(`Matrix.isSemisimple_toLin'_iff_of_isConj`), so a conjugacy class is semisimple when one, or
equivalently every, element of it is. Semisimple elements of `GL_n(K)` are conjugate exactly when
their characteristic polynomials agree
(`Matrix.GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple`), and every monic polynomial
of degree `n` with nonzero constant term is the characteristic polynomial of an invertible
semisimple matrix (`Polynomial.Monic.exists_isSemisimple_charpoly_eq`; the
determinant is `± f(0)`). So the characteristic polynomial is a bijection from the semisimple
conjugacy classes of `GL_n(K)` onto the monic polynomials of degree `n` with nonzero constant term.

Over a finite field with `q` elements there are `q ^ n - q ^ (n - 1)` such polynomials for
`n ≥ 1`, hence `q ^ n - q ^ (n - 1)` semisimple conjugacy classes in `GL_n(𝔽_q)`. They are a part of
all conjugacy classes, whose number `c_n(q)` is therefore at least `q ^ n - q ^ (n - 1)`.

## Main definitions

* `TauCeti.semisimpleConjClassesGLEquiv K ι`: the bijection from the semisimple conjugacy classes
  of `GL ι K` onto the monic polynomials of degree `Fintype.card ι` with nonzero constant term,
  sending a class to the characteristic polynomial of its elements.

## Main results

* `Matrix.GeneralLinearGroup.forall_mem_carrier_isSemisimple_iff`: a conjugacy class consists of
  semisimple elements as soon as one of its elements is semisimple.
* `TauCeti.semisimpleConjClassesGLEquiv_apply_of_mem`: the image of a class is the characteristic
  polynomial of any of its elements.
* `TauCeti.card_semisimple_conjClasses_GL`: over a finite field with `q` elements and for `n ≥ 1`,
  `GL_n(𝔽_q)` has `q ^ n - q ^ (n - 1)` semisimple conjugacy classes.
* `TauCeti.pow_sub_pow_le_card_conjClasses_GL`: hence `GL_n(𝔽_q)` has at least
  `q ^ n - q ^ (n - 1)` conjugacy classes.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* J. Fulman and R. Guralnick, *Bounds on the number and sizes of conjugacy classes in finite
  Chevalley groups with applications to derangements*, Trans. Amer. Math. Soc. 364 (2012),
  3023–3070, §3.2.
-/

public section

open Polynomial

namespace Matrix.GeneralLinearGroup

/-- The conjugacy class of `g` consists of semisimple elements exactly when `g` is semisimple. -/
theorem forall_mem_carrier_isSemisimple_iff {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (g : GL ι R) :
    (∀ h ∈ (ConjClasses.mk g).carrier,
      Module.End.IsSemisimple (Matrix.toLin' (h : Matrix ι ι R))) ↔
      Module.End.IsSemisimple (Matrix.toLin' (g : Matrix ι ι R)) := by
  refine ⟨fun H ↦ H g (ConjClasses.mem_carrier_mk), fun hg h hh ↦ ?_⟩
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hh
  exact (isSemisimple_toLin'_iff_of_isConj (IsConj.units_val_iff.mpr hh)).mpr hg

end Matrix.GeneralLinearGroup

namespace TauCeti

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The characteristic polynomial of an element of `GL ι K` is monic of degree `Fintype.card ι`
with nonzero constant term. -/
private theorem charpoly_mem (g : GL ι K) :
    (g : Matrix ι ι K).charpoly.Monic ∧ (g : Matrix ι ι K).charpoly.natDegree = Fintype.card ι ∧
      (g : Matrix ι ι K).charpoly.coeff 0 ≠ 0 := by
  refine ⟨Matrix.charpoly_monic _, Matrix.charpoly_natDegree_eq_dim _, fun h ↦ ?_⟩
  have hdet := (Matrix.isUnits_det_units g).ne_zero
  rw [Matrix.det_eq_sign_charpoly_coeff, h, mul_zero] at hdet
  exact hdet rfl

/-- A chosen element of a conjugacy class. -/
private noncomputable def rep (c : ConjClasses (GL ι K)) : GL ι K := c.exists_rep.choose

private theorem mk_rep (c : ConjClasses (GL ι K)) : ConjClasses.mk (rep c) = c :=
  c.exists_rep.choose_spec

/-- The characteristic polynomial of the elements of a semisimple conjugacy class. -/
private noncomputable def charpolyOfClass
    (c : {c : ConjClasses (GL ι K) //
      ∀ g ∈ c.carrier, Module.End.IsSemisimple (Matrix.toLin' (g : Matrix ι ι K))}) :
    {f : K[X] // f.Monic ∧ f.natDegree = Fintype.card ι ∧ f.coeff 0 ≠ 0} :=
  ⟨(rep c.val : Matrix ι ι K).charpoly, charpoly_mem _⟩

/-- In a semisimple conjugacy class, every element has the characteristic polynomial chosen by
`charpolyOfClass`. -/
private theorem charpolyOfClass_eq_of_mem
    (c : {c : ConjClasses (GL ι K) //
      ∀ g ∈ c.carrier, Module.End.IsSemisimple (Matrix.toLin' (g : Matrix ι ι K))})
    {g : GL ι K} (hg : g ∈ c.val.carrier) :
    (charpolyOfClass c : K[X]) = (g : Matrix ι ι K).charpoly := by
  have hrep : rep c.val ∈ c.val.carrier := ConjClasses.mem_carrier_iff_mk_eq.mpr (mk_rep c.val)
  refine (Matrix.GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple _ (c.property _ hrep)
    (c.property g hg)).mp ?_
  rw [← ConjClasses.mk_eq_mk_iff_isConj, mk_rep, ← ConjClasses.mem_carrier_iff_mk_eq.mp hg]

private theorem bijective_charpolyOfClass :
    Function.Bijective (charpolyOfClass (K := K) (ι := ι)) := by
  refine ⟨fun c₁ c₂ h ↦ ?_, fun f ↦ ?_⟩
  · -- Semisimple elements with equal characteristic polynomials are conjugate.
    have h₁ : rep c₁.val ∈ c₁.val.carrier := ConjClasses.mem_carrier_iff_mk_eq.mpr (mk_rep c₁.val)
    have h₂ : rep c₂.val ∈ c₂.val.carrier := ConjClasses.mem_carrier_iff_mk_eq.mpr (mk_rep c₂.val)
    have hconj := (Matrix.GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple _
      (c₁.property _ h₁) (c₂.property _ h₂)).mpr (congrArg Subtype.val h)
    rw [← ConjClasses.mk_eq_mk_iff_isConj, mk_rep, mk_rep] at hconj
    exact Subtype.ext hconj
  · -- A semisimple matrix with characteristic polynomial `f` is invertible, as `f(0) ≠ 0`.
    obtain ⟨A, hA, hAf⟩ := f.property.1.exists_isSemisimple_charpoly_eq f.property.2.1
    have hdet : A.det ≠ 0 := by
      rw [Matrix.det_eq_sign_charpoly_coeff, hAf]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) f.property.2.2
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet
    have hg : Module.End.IsSemisimple (Matrix.toLin' (g : Matrix ι ι K)) := hA
    refine ⟨⟨ConjClasses.mk g,
      (Matrix.GeneralLinearGroup.forall_mem_carrier_isSemisimple_iff g).mpr hg⟩, Subtype.ext ?_⟩
    rw [charpolyOfClass_eq_of_mem _ ConjClasses.mem_carrier_mk]
    exact hAf

variable (K ι) in
/-- The semisimple conjugacy classes of `GL ι K` correspond to the monic polynomials of degree
`Fintype.card ι` with nonzero constant term, through the characteristic polynomial of their
elements. -/
noncomputable def semisimpleConjClassesGLEquiv :
    {c : ConjClasses (GL ι K) //
      ∀ g ∈ c.carrier, Module.End.IsSemisimple (Matrix.toLin' (g : Matrix ι ι K))} ≃
      {f : K[X] // f.Monic ∧ f.natDegree = Fintype.card ι ∧ f.coeff 0 ≠ 0} :=
  Equiv.ofBijective _ bijective_charpolyOfClass

/-- `TauCeti.semisimpleConjClassesGLEquiv` sends a semisimple conjugacy class to the
characteristic polynomial of any of its elements. -/
theorem semisimpleConjClassesGLEquiv_apply_of_mem
    (c : {c : ConjClasses (GL ι K) //
      ∀ g ∈ c.carrier, Module.End.IsSemisimple (Matrix.toLin' (g : Matrix ι ι K))})
    {g : GL ι K} (hg : g ∈ c.val.carrier) :
    (semisimpleConjClassesGLEquiv K ι c : K[X]) = (g : Matrix ι ι K).charpoly :=
  charpolyOfClass_eq_of_mem c hg

/-- `TauCeti.semisimpleConjClassesGLEquiv` sends the class of a semisimple `g` to the
characteristic polynomial of `g`. -/
theorem semisimpleConjClassesGLEquiv_apply_mk {g : GL ι K}
    (hg : ∀ h ∈ (ConjClasses.mk g).carrier,
      Module.End.IsSemisimple (Matrix.toLin' (h : Matrix ι ι K))) :
    (semisimpleConjClassesGLEquiv K ι ⟨ConjClasses.mk g, hg⟩ : K[X]) =
      (g : Matrix ι ι K).charpoly :=
  semisimpleConjClassesGLEquiv_apply_of_mem _ ConjClasses.mem_carrier_mk

/-- **The number of semisimple conjugacy classes of `GL_n(𝔽_q)`.** Over a finite field with `q`
elements and for `n ≥ 1`, there are `q ^ n - q ^ (n - 1)` of them: one for each monic polynomial
of degree `n` with nonzero constant term. -/
theorem card_semisimple_conjClasses_GL [Finite K] [Nonempty ι] :
    Nat.card {c : ConjClasses (GL ι K) //
      ∀ g ∈ c.carrier, Module.End.IsSemisimple (Matrix.toLin' (g : Matrix ι ι K))} =
      Nat.card K ^ Fintype.card ι - Nat.card K ^ (Fintype.card ι - 1) := by
  have := Fintype.ofFinite K
  rw [Nat.card_congr (semisimpleConjClassesGLEquiv K ι), ← Set.coe_ofPred, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, ← TauCeti.Polynomial.ncard_monic_eval_ne Fintype.card_pos 0 0]
  simp_rw [coeff_zero_eq_eval_zero]

/-- `GL_n(𝔽_q)` has at least `q ^ n - q ^ (n - 1)` conjugacy classes for `n ≥ 1`: its semisimple
classes already number that many. -/
theorem pow_sub_pow_le_card_conjClasses_GL [Finite K] [Nonempty ι] :
    Nat.card K ^ Fintype.card ι - Nat.card K ^ (Fintype.card ι - 1) ≤
      Nat.card (ConjClasses (GL ι K)) :=
  card_semisimple_conjClasses_GL (K := K) (ι := ι) ▸ Finite.card_subtype_le _

end TauCeti

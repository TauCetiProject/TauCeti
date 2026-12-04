/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Curve
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Over

/-!
# Field-valued points of the relative effective Cartier divisor functor

At a field-valued point of the base, relative effective Cartier divisors are absolute
effective Cartier divisors on the fibre. On a quasi-compact smooth relative curve they
correspond to closed point multiplicities. For a proper smooth relative curve,
`relativeEffectiveCartierDegreeFieldEquiv` identifies the degree-`d` subfunctor with
multiplicities on the base-changed curve whose residue-degree-weighted sum is `d`.

## References

* The Stacks Project, Tag 0B9I, field-valued points of the Hilbert scheme of a curve.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry

noncomputable section

open EffectiveCartierDivisor

variable {S X : Scheme.{u}} (f : X ⟶ S)
  {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)

/-- Relative effective Cartier divisors over a field are the effective Cartier divisors on
the base change to that field. -/
def relativeEffectiveCartierFieldEquiv :
    (relativeEffectiveCartierSubfunctor f).toFunctor.obj (Opposite.op (Over.mk g)) ≃
      {I : (pullback g f).IdealSheafData // I.IsEffectiveCartier} :=
  (Equiv.refl ((pullback g f).IdealSheafData)).subtypeEquiv fun I ↦
    (mem_relativeEffectiveCartierSubfunctor_obj_iff (f := f)).trans
      (I.isRelativeEffectiveCartier_iff_isEffectiveCartier (pullback.fst g f))

/-- The field-point equivalence preserves the underlying ideal. -/
@[simp↓]
theorem relativeEffectiveCartierFieldEquiv_apply_coe
    (I : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (Opposite.op (Over.mk g))) :
    (relativeEffectiveCartierFieldEquiv f g I).val = I.val :=
  (rfl)

/-- The inverse field-point equivalence preserves the underlying ideal. -/
@[simp↓]
theorem relativeEffectiveCartierFieldEquiv_symm_apply_coe
    (I : {I : (pullback g f).IdealSheafData // I.IsEffectiveCartier}) :
    ((relativeEffectiveCartierFieldEquiv f g).symm I).val = I.val :=
  (rfl)

variable [QuasiCompact f] [SmoothOfRelativeDimension 1 f] in
/-- Field-valued relative effective Cartier divisors on a quasi-compact smooth relative
curve correspond to the closed point multiplicities on the base-changed curve. -/
def relativeEffectiveCartierFieldEquivMultiplicities :
    ((relativeEffectiveCartierSubfunctor f).obj (Opposite.op (Over.mk g))) ≃
      (CodimensionOnePoint (pullback g f) →₀ ℕ) :=
  (relativeEffectiveCartierFieldEquiv f g).trans (equivMultiplicities (pullback.fst g f))

variable [QuasiCompact f] [SmoothOfRelativeDimension 1 f] in
/-- The field-point equivalence reads the multiplicities of the corresponding fibre ideal. -/
@[simp]
theorem relativeEffectiveCartierFieldEquivMultiplicities_apply
    (I : (relativeEffectiveCartierSubfunctor f).obj (Opposite.op (Over.mk g))) :
    relativeEffectiveCartierFieldEquivMultiplicities f g I =
      multiplicities (pullback.fst g f) (relativeEffectiveCartierFieldEquiv f g I).property := by
  rw [relativeEffectiveCartierFieldEquivMultiplicities, Equiv.trans_apply,
    equivMultiplicities_apply]

variable [QuasiCompact f] [SmoothOfRelativeDimension 1 f] in
/-- The inverse field-point equivalence gives the ideal with the prescribed multiplicities. -/
@[simp↓]
theorem relativeEffectiveCartierFieldEquivMultiplicities_symm_apply_coe
    (D : CodimensionOnePoint (pullback g f) →₀ ℕ) :
    ((relativeEffectiveCartierFieldEquivMultiplicities f g).symm D).val =
      idealSheafOfMultiplicities D := by
  rw [relativeEffectiveCartierFieldEquivMultiplicities, Equiv.symm_trans_apply,
    relativeEffectiveCartierFieldEquiv_symm_apply_coe, equivMultiplicities_symm_apply_coe]

variable [IsProper f] [SmoothOfRelativeDimension 1 f]

private theorem relativeEffectiveCartierField_degree_iff {d : ℕ}
    (I : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (Opposite.op (Over.mk g))) :
    I ∈ (relativeEffectiveCartierDegreeSubfunctor f d).obj (Opposite.op (Over.mk g)) ↔
      (relativeEffectiveCartierFieldEquivMultiplicities f g I).sum
          (fun x n ↦ (pullback.fst g f).residueDegree x * n) = d := by
  rw [mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff,
    relativeEffectiveCartierFieldEquivMultiplicities_apply]
  have hI := ((relativeEffectiveCartierFieldEquiv f g) I).property
  have h (s : Spec (.of K)) := finrank_eq_sum_multiplicities (pullback.fst g f) hI s
  let s : Spec (.of K) := default
  exact ⟨fun hd ↦ (h s).symm.trans (congrFun hd s),
    fun hd ↦ funext fun s ↦ (h s).trans hd⟩

/-- At a field-valued point of the base, degree-`d` relative effective Cartier divisors
correspond to closed point multiplicities on the base-changed curve whose weighted sum is `d`. -/
def relativeEffectiveCartierDegreeFieldEquiv (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (Opposite.op (Over.mk g)) ≃
      {D : CodimensionOnePoint (pullback g f) →₀ ℕ //
        D.sum (fun x n ↦ (pullback.fst g f).residueDegree x * n) = d} :=
  (relativeEffectiveCartierFieldEquivMultiplicities f g).subtypeEquiv
    (relativeEffectiveCartierField_degree_iff f g)

private theorem relativeEffectiveCartierDegreeFieldEquiv_apply_val {d : ℕ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (Opposite.op (Over.mk g))) :
    (relativeEffectiveCartierDegreeFieldEquiv f g d D).val =
      relativeEffectiveCartierFieldEquivMultiplicities f g D.val :=
  (rfl)

private theorem relativeEffectiveCartierDegreeFieldEquiv_symm_apply_val {d : ℕ}
    (D : {D : CodimensionOnePoint (pullback g f) →₀ ℕ //
      D.sum (fun x n ↦ (pullback.fst g f).residueDegree x * n) = d}) :
    ((relativeEffectiveCartierDegreeFieldEquiv f g d).symm D).val =
      (relativeEffectiveCartierFieldEquivMultiplicities f g).symm D.val :=
  (rfl)

/-- The field-valued equivalence reads the local colength of the ideal at each closed point. -/
-- Simplify before unfolding the subfunctor object in the implicit application type.
@[simp↓]
theorem relativeEffectiveCartierDegreeFieldEquiv_apply {d : ℕ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (Opposite.op (Over.mk g)))
    (x : CodimensionOnePoint (pullback g f)) :
    (relativeEffectiveCartierDegreeFieldEquiv f g d D).val x =
      (Module.length ((pullback g f).presheaf.stalk x.val)
        ((pullback g f).presheaf.stalk x.val ⧸ D.val.val.stalkIdeal x.val)).toNat := by
  rw [relativeEffectiveCartierDegreeFieldEquiv_apply_val,
    relativeEffectiveCartierFieldEquivMultiplicities_apply, multiplicities_apply,
    relativeEffectiveCartierFieldEquiv_apply_coe]

/-- The inverse field-valued equivalence forms the ideal of the divisor with the specified
closed point multiplicities. -/
@[simp↓]
theorem relativeEffectiveCartierDegreeFieldEquiv_symm_apply {d : ℕ}
    (D : {D : CodimensionOnePoint (pullback g f) →₀ ℕ //
      D.sum (fun x n ↦ (pullback.fst g f).residueDegree x * n) = d}) :
    ((relativeEffectiveCartierDegreeFieldEquiv f g d).symm D).val.val =
      idealSheafOfMultiplicities D.val := by
  rw [relativeEffectiveCartierDegreeFieldEquiv_symm_apply_val,
    relativeEffectiveCartierFieldEquivMultiplicities_symm_apply_coe]

end

end TauCeti.AlgebraicGeometry

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Curve
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Functor.FieldPoints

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

variable [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- A field-valued effective Cartier divisor has degree `d` exactly when its multiplicities
weighted by the residue degrees sum to `d`. -/
theorem mem_relativeEffectiveCartierDegreeSubfunctor_obj_field_iff {d : ℕ}
    (I : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (Opposite.op (Over.mk g))) :
    I ∈ (relativeEffectiveCartierDegreeSubfunctor f d).obj (Opposite.op (Over.mk g)) ↔
      (relativeEffectiveCartierFieldEquivMultiplicities f g I).sum
        (fun x n ↦ (pullback.fst g f).residueDegree x * n) = d := by
  rw [mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff,
    relativeEffectiveCartierFieldEquivMultiplicities_apply]
  have hI := ((relativeEffectiveCartierFieldEquiv f g) I).property
  have hideal := relativeEffectiveCartierFieldEquiv_apply_coe f g I
  have h (s : Spec (.of K)) :=
    (congrArg (fun J : (pullback g f).IdealSheafData ↦
      (J.subschemeι ≫ pullback.fst g f).finrank s) hideal.symm).trans
      (finrank_eq_weight_multiplicities (pullback.fst g f) hI s)
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm] at h ⊢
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
    (mem_relativeEffectiveCartierDegreeSubfunctor_obj_field_iff f g)

/-- The degree-field equivalence has the same underlying multiplicities as the ungraded
field equivalence. -/
theorem relativeEffectiveCartierDegreeFieldEquiv_apply_coe {d : ℕ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (Opposite.op (Over.mk g))) :
    (relativeEffectiveCartierDegreeFieldEquiv f g d D).val =
      relativeEffectiveCartierFieldEquivMultiplicities f g D.val :=
  (rfl)

/-- The inverse degree-field equivalence has the same underlying divisor as the ungraded
inverse field equivalence. -/
theorem relativeEffectiveCartierDegreeFieldEquiv_symm_apply_coe {d : ℕ}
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
  rw [relativeEffectiveCartierDegreeFieldEquiv_apply_coe,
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
  rw [relativeEffectiveCartierDegreeFieldEquiv_symm_apply_coe,
    relativeEffectiveCartierFieldEquivMultiplicities_symm_apply_coe]

end

end TauCeti.AlgebraicGeometry

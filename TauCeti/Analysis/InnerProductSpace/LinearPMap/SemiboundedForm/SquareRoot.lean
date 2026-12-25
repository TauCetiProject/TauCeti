/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SquareRoot.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.OfLinearPMap
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.Representation
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.AdjointComp

/-!
# The form domain is the domain of the square root

Let `q` be a closed semibounded form on a dense subspace of a complex Hilbert space, with lower
bound `γ`, and let `A = q.operator hd` be the self-adjoint operator it represents. Then `A - γ` is
nonnegative, and `q` is recovered from its square root: the form domain of `q` is the domain of
`(A - γ) ^ (1 / 2)`, and

`q u v = ⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫`

(`TauCeti.SemiboundedForm.domain_eq_domain_sqrtPosPart_subScalar`,
`TauCeti.SemiboundedForm.form_eq_inner_sqrtPosPart_subScalar`). For a nonnegative form, `γ = 0`
gives the domain of `A ^ (1 / 2)` and the value `⟪A ^ (1 / 2) u, A ^ (1 / 2) v⟫`. When the
operator of `q` is known through an equation `q.operator hd = A`, use
`TauCeti.SemiboundedForm.domain_eq_domain_sqrtPosPart_of_operator_eq`,
`TauCeti.SemiboundedForm.form_eq_inner_sqrtPosPart_of_operator_eq` and
`TauCeti.SemiboundedForm.norm_sq_sqrtPosPart_of_operator_eq`. No compactness is assumed.
The square root is the one of the spectral calculus, `LinearPMap.sqrtPosPart`.

Conversely, for a self-adjoint `A` with lower bound `γ`, the right-hand side is a closed form that
represents `A` (`IsSelfAdjoint.operator_ofLinearPMap_sqrtPosPart_subScalar`).

`ContinuousLinearMap.domain_posPow_half_closedFormOperator` is the corresponding statement for
coercive forms whose operator has compact resolvent, with the square root `LinearPMap.posPow` built
from the functional calculus of the compact resolvent.

The proof follows Kato: the form of `(A - γ) ^ (1 / 2)` is closed and represents `A`, so it is `q`
because a closed form is determined by its operator.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §2.6,
  Theorem 2.23 (the second representation theorem).
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3.
-/

public section

open RCLike TauCeti
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsSelfAdjoint

variable {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {γ : ℝ}

/-- The form `⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫` on the domain of
`(A - γ) ^ (1 / 2)` is closed. -/
theorem isClosed_ofLinearPMap_sqrtPosPart_subScalar :
    (SemiboundedForm.ofLinearPMap
      ((A.subScalar (γ : ℂ)).sqrtPosPart (hA.subScalar_ofReal γ)) γ).IsClosed :=
  (SemiboundedForm.isClosed_ofLinearPMap_iff _ _).2
    (hA.subScalar_ofReal γ).isSelfAdjoint_sqrtPosPart.isClosed

/-- The form domain of `⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫` is dense. -/
theorem dense_domain_ofLinearPMap_sqrtPosPart_subScalar :
    Dense ((SemiboundedForm.ofLinearPMap
      ((A.subScalar (γ : ℂ)).sqrtPosPart (hA.subScalar_ofReal γ)) γ).domain : Set H) := by
  rw [SemiboundedForm.ofLinearPMap_domain]
  exact (hA.subScalar_ofReal γ).isSelfAdjoint_sqrtPosPart.dense_domain

/-- **The closed form of a semibounded self-adjoint operator.** If `γ` is a lower bound of `A`,
then the closed form `⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫` represents `A`. -/
theorem operator_ofLinearPMap_sqrtPosPart_subScalar
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ) :
    (SemiboundedForm.ofLinearPMap
      ((A.subScalar (γ : ℂ)).sqrtPosPart (hA.subScalar_ofReal γ)) γ).operator
        hA.dense_domain_ofLinearPMap_sqrtPosPart_subScalar = A :=
  SemiboundedForm.operator_ofLinearPMap_of_adjointComp_eq _
    ((hA.subScalar_ofReal γ).adjointComp_sqrtPosPart
      (LinearPMap.re_inner_subScalar_nonneg_of_lowerBound hγ))

end IsSelfAdjoint

namespace TauCeti.SemiboundedForm

variable {q : SemiboundedForm ℂ H} (hq : q.IsClosed) (hd : Dense (q.domain : Set H)) {γ : ℝ}

/-- **The second representation theorem** (Kato, Chapter VI, Theorem 2.23). A closed form `q` with
lower bound `γ` that represents `A` is the form `⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ +
γ * ⟪u, v⟫` on the domain of `(A - γ) ^ (1 / 2)`. -/
theorem eq_ofLinearPMap_sqrtPosPart_subScalar (hγ : q.IsLowerBound γ) :
    q = ofLinearPMap (((q.operator hd).subScalar (γ : ℂ)).sqrtPosPart
      ((q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ)) γ :=
  have hA := (q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ
  eq_ofLinearPMap_of_adjointComp_eq hq hd hA.isSelfAdjoint_sqrtPosPart.isClosed
    hA.isSelfAdjoint_sqrtPosPart.dense_domain
    (hA.adjointComp_sqrtPosPart (LinearPMap.re_inner_subScalar_nonneg_of_lowerBound
      (q.mul_norm_sq_le_re_inner_operator hd hγ)))

/-- **The form domain is the domain of the square root**: a closed form with lower bound `γ` that
represents `A` has form domain `D((A - γ) ^ (1 / 2))`. -/
theorem domain_eq_domain_sqrtPosPart_subScalar (hγ : q.IsLowerBound γ) :
    q.domain = (((q.operator hd).subScalar (γ : ℂ)).sqrtPosPart
      ((q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ)).domain :=
  (congrArg domain (eq_ofLinearPMap_sqrtPosPart_subScalar hq hd hγ)).trans
    (ofLinearPMap_domain _ _)

/-- **The form in terms of the square root**: a closed form `q` with lower bound `γ` that
represents `A` satisfies `q u v = ⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫`. -/
theorem form_eq_inner_sqrtPosPart_subScalar (hγ : q.IsLowerBound γ) (u v : q.domain) :
    q.form u v =
      ⟪((q.operator hd).subScalar (γ : ℂ)).sqrtPosPart
          ((q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ)
          ⟨u, domain_eq_domain_sqrtPosPart_subScalar hq hd hγ ▸ u.property⟩,
        ((q.operator hd).subScalar (γ : ℂ)).sqrtPosPart
          ((q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ)
          ⟨v, domain_eq_domain_sqrtPosPart_subScalar hq hd hγ ▸ v.property⟩⟫_ℂ +
        (γ : ℂ) * ⟪(u : H), (v : H)⟫_ℂ :=
  form_eq_of_eq_ofLinearPMap (eq_ofLinearPMap_sqrtPosPart_subScalar hq hd hγ) u v _ _

/-- The norm of the square root on the form domain:
`‖(A - γ) ^ (1 / 2) u‖ ^ 2 = re (q u u) - γ * ‖u‖ ^ 2`. -/
theorem norm_sq_sqrtPosPart_subScalar (hγ : q.IsLowerBound γ) (u : q.domain) :
    ‖((q.operator hd).subScalar (γ : ℂ)).sqrtPosPart
        ((q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ)
        ⟨u, domain_eq_domain_sqrtPosPart_subScalar hq hd hγ ▸ u.property⟩‖ ^ 2 =
      re (q.form u u) - γ * ‖(u : H)‖ ^ 2 :=
  eq_sub_of_add_eq (re_form_self_of_eq_ofLinearPMap
    (eq_ofLinearPMap_sqrtPosPart_subScalar hq hd hγ) u _).symm

/-! ### Nonnegative forms -/

/-- A nonnegative closed form `q` that represents `A` is the form
`⟪A ^ (1 / 2) u, A ^ (1 / 2) v⟫` on the domain of `A ^ (1 / 2)`. -/
theorem eq_ofLinearPMap_sqrtPosPart (h0 : q.IsLowerBound 0) :
    q = ofLinearPMap ((q.operator hd).sqrtPosPart (q.isSelfAdjoint_operator hd hq)) 0 := by
  have hA := q.isSelfAdjoint_operator hd hq
  exact eq_ofLinearPMap_of_adjointComp_eq hq hd hA.isSelfAdjoint_sqrtPosPart.isClosed
    hA.isSelfAdjoint_sqrtPosPart.dense_domain
    ((hA.adjointComp_sqrtPosPart fun x ↦ by
      simpa using q.mul_norm_sq_le_re_inner_operator hd h0 x).trans (by simp))

/-- **The form domain of a nonnegative closed form** that represents `A` is `D(A ^ (1 / 2))`. -/
theorem domain_eq_domain_sqrtPosPart (h0 : q.IsLowerBound 0) :
    q.domain = ((q.operator hd).sqrtPosPart (q.isSelfAdjoint_operator hd hq)).domain :=
  (congrArg domain (eq_ofLinearPMap_sqrtPosPart hq hd h0)).trans (ofLinearPMap_domain _ _)

/-- **A nonnegative closed form in terms of the square root**: if `q` represents `A`, then
`q u v = ⟪A ^ (1 / 2) u, A ^ (1 / 2) v⟫`. -/
theorem form_eq_inner_sqrtPosPart (h0 : q.IsLowerBound 0) (u v : q.domain) :
    q.form u v =
      ⟪(q.operator hd).sqrtPosPart (q.isSelfAdjoint_operator hd hq)
          ⟨u, domain_eq_domain_sqrtPosPart hq hd h0 ▸ u.property⟩,
        (q.operator hd).sqrtPosPart (q.isSelfAdjoint_operator hd hq)
          ⟨v, domain_eq_domain_sqrtPosPart hq hd h0 ▸ v.property⟩⟫_ℂ := by
  simpa using form_eq_of_eq_ofLinearPMap (eq_ofLinearPMap_sqrtPosPart hq hd h0) u v _ _

/-- The norm of the square root on a nonnegative form domain: `‖A ^ (1 / 2) u‖ ^ 2 = re (q u u)`. -/
theorem norm_sq_sqrtPosPart (h0 : q.IsLowerBound 0) (u : q.domain) :
    ‖(q.operator hd).sqrtPosPart (q.isSelfAdjoint_operator hd hq)
        ⟨u, domain_eq_domain_sqrtPosPart hq hd h0 ▸ u.property⟩‖ ^ 2 = re (q.form u u) := by
  simpa using
    (re_form_self_of_eq_ofLinearPMap (eq_ofLinearPMap_sqrtPosPart hq hd h0) u _).symm

section OperatorEq

variable {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (h : q.operator hd = A)

include hq h

/-- The form domain of a nonnegative closed form with `q.operator hd = A` is `D(A ^ (1 / 2))`. -/
theorem domain_eq_domain_sqrtPosPart_of_operator_eq (h0 : q.IsLowerBound 0) :
    q.domain = (A.sqrtPosPart hA).domain := by
  subst h
  exact domain_eq_domain_sqrtPosPart hq hd h0

/-- A nonnegative closed form with `q.operator hd = A` is `q u v = ⟪A ^ (1 / 2) u, A ^ (1 / 2) v⟫`.
-/
theorem form_eq_inner_sqrtPosPart_of_operator_eq (h0 : q.IsLowerBound 0) (u v : q.domain) :
    q.form u v =
      ⟪A.sqrtPosPart hA
          ⟨u, (domain_eq_domain_sqrtPosPart_of_operator_eq hq hd hA h h0).le u.property⟩,
        A.sqrtPosPart hA
          ⟨v, (domain_eq_domain_sqrtPosPart_of_operator_eq hq hd hA h h0).le v.property⟩⟫_ℂ := by
  subst h
  exact form_eq_inner_sqrtPosPart hq hd h0 u v

/-- The norm of the square root for a nonnegative closed form with `q.operator hd = A`:
`‖A ^ (1 / 2) u‖ ^ 2 = re (q u u)`. -/
theorem norm_sq_sqrtPosPart_of_operator_eq (h0 : q.IsLowerBound 0) (u : q.domain) :
    ‖A.sqrtPosPart hA
        ⟨u, (domain_eq_domain_sqrtPosPart_of_operator_eq hq hd hA h h0).le u.property⟩‖ ^ 2 =
      re (q.form u u) := by
  subst h
  exact norm_sq_sqrtPosPart hq hd h0 u

end OperatorEq

end TauCeti.SemiboundedForm

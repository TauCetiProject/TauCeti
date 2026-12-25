/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.RealForm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.OfLinearPMap
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.Representation
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.AdjointComp

/-!
# The form domain is the domain of the square root, on a real Hilbert space

Let `q` be a closed semibounded form on a dense subspace of a real Hilbert space, with lower bound
`γ`, and let `A = q.operator hd` be the self-adjoint operator it represents. The square root
`(A - γ) ^ (1 / 2)` is the real spectral restriction `LinearPMap.realSqrtPosPart`. Its domain is the
form domain of `q`, and

`q u v = ⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫`.

As vectors of the Hilbert complexification, the vectors of the form domain are the real vectors in
the domain of `(A_ℂ - γ) ^ (1 / 2)`, where `A_ℂ` is the complexification of `A`. The complex case is
in `TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.SquareRoot`.

## Main results

* `IsSelfAdjoint.operator_ofLinearPMap_realSqrtPosPart_subScalar`: for a self-adjoint `A` with lower
  bound `γ`, the right-hand side is a closed form that represents `A`.
* `TauCeti.SemiboundedForm.domain_eq_domain_realSqrtPosPart_subScalar`: the form domain is the
  domain of `(A - γ) ^ (1 / 2)`.
* `TauCeti.SemiboundedForm.form_eq_inner_realSqrtPosPart_subScalar` and
  `TauCeti.SemiboundedForm.norm_sq_realSqrtPosPart_subScalar`: the form and its diagonal in terms
  of the square root.
* `TauCeti.SemiboundedForm.mem_domain_iff_mem_domain_sqrtPosPart_complexifyL2`: the form domain
  inside the domain of the complex square root.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §2.6,
  Theorem 2.23 (the second representation theorem).
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3.
-/

public section

open TauCeti WithLp
open scoped InnerProductSpace

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {γ : ℝ}

/-- The form `⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫` of a self-adjoint operator on
a real Hilbert space, on the domain of `(A - γ) ^ (1 / 2)`, is closed. -/
theorem isClosed_ofLinearPMap_realSqrtPosPart_subScalar :
    (SemiboundedForm.ofLinearPMap
      ((A.subScalar γ).realSqrtPosPart (hA.subScalar_ofReal γ)) γ).IsClosed :=
  (SemiboundedForm.isClosed_ofLinearPMap_iff _ _).2
    (hA.subScalar_ofReal γ).isSelfAdjoint_realSqrtPosPart.isClosed

/-- The form domain of `⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫` is dense. -/
theorem dense_domain_ofLinearPMap_realSqrtPosPart_subScalar :
    Dense ((SemiboundedForm.ofLinearPMap
      ((A.subScalar γ).realSqrtPosPart (hA.subScalar_ofReal γ)) γ).domain : Set H) := by
  rw [SemiboundedForm.ofLinearPMap_domain]
  exact (hA.subScalar_ofReal γ).isSelfAdjoint_realSqrtPosPart.dense_domain

/-- **The closed form of a semibounded self-adjoint operator on a real Hilbert space.** If `γ` is a
lower bound of `A`, then the closed form `⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫`
represents `A`. -/
theorem operator_ofLinearPMap_realSqrtPosPart_subScalar
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ ⟪A x, (x : H)⟫_ℝ) :
    (SemiboundedForm.ofLinearPMap
      ((A.subScalar γ).realSqrtPosPart (hA.subScalar_ofReal γ)) γ).operator
        hA.dense_domain_ofLinearPMap_realSqrtPosPart_subScalar = A :=
  SemiboundedForm.operator_ofLinearPMap_of_adjointComp_eq _
    ((hA.subScalar_ofReal γ).adjointComp_realSqrtPosPart
      (LinearPMap.re_inner_subScalar_nonneg_of_lowerBound hγ))

end IsSelfAdjoint

namespace TauCeti.SemiboundedForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {q : SemiboundedForm ℝ H} (hq : q.IsClosed) (hd : Dense (q.domain : Set H)) {γ : ℝ}

/-- **The second representation theorem on a real Hilbert space.** A closed form `q` with lower
bound `γ` that represents `A` is the form
`⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫` on the domain of `(A - γ) ^ (1 / 2)`. -/
theorem eq_ofLinearPMap_realSqrtPosPart_subScalar (hγ : q.IsLowerBound γ) :
    q = ofLinearPMap (((q.operator hd).subScalar γ).realSqrtPosPart
      ((q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ)) γ :=
  have hA := (q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ
  eq_ofLinearPMap_of_adjointComp_eq hq hd hA.isSelfAdjoint_realSqrtPosPart.isClosed
    hA.isSelfAdjoint_realSqrtPosPart.dense_domain
    (hA.adjointComp_realSqrtPosPart (LinearPMap.re_inner_subScalar_nonneg_of_lowerBound
      (q.mul_norm_sq_le_re_inner_operator hd hγ)))

/-- **The form domain is the domain of the real square root**: a closed form with lower bound `γ`
that represents `A` has form domain `D((A - γ) ^ (1 / 2))`. -/
theorem domain_eq_domain_realSqrtPosPart_subScalar (hγ : q.IsLowerBound γ) :
    q.domain = (((q.operator hd).subScalar γ).realSqrtPosPart
      ((q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ)).domain :=
  (congrArg domain (eq_ofLinearPMap_realSqrtPosPart_subScalar hq hd hγ)).trans
    (ofLinearPMap_domain _ _)

/-- **The form in terms of the real square root**: a closed form `q` with lower bound `γ` that
represents `A` satisfies `q u v = ⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫`. -/
theorem form_eq_inner_realSqrtPosPart_subScalar (hγ : q.IsLowerBound γ) (u v : q.domain) :
    q.form u v =
      ⟪((q.operator hd).subScalar γ).realSqrtPosPart
          ((q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ)
          ⟨u, domain_eq_domain_realSqrtPosPart_subScalar hq hd hγ ▸ u.property⟩,
        ((q.operator hd).subScalar γ).realSqrtPosPart
          ((q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ)
          ⟨v, domain_eq_domain_realSqrtPosPart_subScalar hq hd hγ ▸ v.property⟩⟫_ℝ +
        γ * ⟪(u : H), (v : H)⟫_ℝ :=
  form_eq_of_eq_ofLinearPMap (eq_ofLinearPMap_realSqrtPosPart_subScalar hq hd hγ) u v _ _

/-- The norm of the real square root on the form domain:
`‖(A - γ) ^ (1 / 2) u‖ ^ 2 = q u u - γ * ‖u‖ ^ 2`. -/
theorem norm_sq_realSqrtPosPart_subScalar (hγ : q.IsLowerBound γ) (u : q.domain) :
    ‖((q.operator hd).subScalar γ).realSqrtPosPart
        ((q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ)
        ⟨u, domain_eq_domain_realSqrtPosPart_subScalar hq hd hγ ▸ u.property⟩‖ ^ 2 =
      q.form u u - γ * ‖(u : H)‖ ^ 2 :=
  eq_sub_of_add_eq (re_form_self_of_eq_ofLinearPMap
    (eq_ofLinearPMap_realSqrtPosPart_subScalar hq hd hγ) u _).symm

/-- **The real form domain inside the complex one**: `x` lies in the domain of a closed form with
lower bound `γ` that represents `A` exactly when it lies, as a vector of the Hilbert
complexification, in the domain of `(A_ℂ - γ) ^ (1 / 2)`. -/
theorem mem_domain_iff_mem_domain_sqrtPosPart_complexifyL2 (hγ : q.IsLowerBound γ) {x : H} :
    x ∈ q.domain ↔ complexificationOfRealₗᵢ H x ∈
      (((q.operator hd).complexifyL2.subScalar (γ : ℂ)).sqrtPosPart
        ((q.isSelfAdjoint_operator hd hq).complexifyL2_linearPMap.subScalar_ofReal γ)).domain := by
  have hA := (q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ
  have h : ((q.operator hd).complexifyL2.subScalar (γ : ℂ)).sqrtPosPart
        ((q.isSelfAdjoint_operator hd hq).complexifyL2_linearPMap.subScalar_ofReal γ) =
      (((q.operator hd).subScalar γ).realSqrtPosPart hA).complexifyL2 := by
    rw [LinearPMap.complexifyL2_realSqrtPosPart]
    simp only [LinearPMap.complexifyL2_subScalar]
  rw [h, LinearPMap.mem_complexifyL2_domain,
    ← domain_eq_domain_realSqrtPosPart_subScalar hq hd hγ]
  simp

/-! ### Nonnegative forms -/

/-- A nonnegative closed form `q` on a real Hilbert space that represents `A` is the form
`⟪A ^ (1 / 2) u, A ^ (1 / 2) v⟫` on the domain of `A ^ (1 / 2)`. -/
theorem eq_ofLinearPMap_realSqrtPosPart (h0 : q.IsLowerBound 0) :
    q = ofLinearPMap ((q.operator hd).realSqrtPosPart (q.isSelfAdjoint_operator hd hq)) 0 := by
  have hA := q.isSelfAdjoint_operator hd hq
  exact eq_ofLinearPMap_of_adjointComp_eq hq hd hA.isSelfAdjoint_realSqrtPosPart.isClosed
    hA.isSelfAdjoint_realSqrtPosPart.dense_domain
    ((hA.adjointComp_realSqrtPosPart fun x ↦ by
      simpa using q.mul_norm_sq_le_re_inner_operator hd h0 x).trans (by simp))

/-- **The form domain of a nonnegative closed form** on a real Hilbert space that represents `A` is
`D(A ^ (1 / 2))`. -/
theorem domain_eq_domain_realSqrtPosPart (h0 : q.IsLowerBound 0) :
    q.domain = ((q.operator hd).realSqrtPosPart (q.isSelfAdjoint_operator hd hq)).domain :=
  (congrArg domain (eq_ofLinearPMap_realSqrtPosPart hq hd h0)).trans (ofLinearPMap_domain _ _)

/-- **A nonnegative closed form in terms of the real square root**: if `q` represents `A`, then
`q u v = ⟪A ^ (1 / 2) u, A ^ (1 / 2) v⟫`. -/
theorem form_eq_inner_realSqrtPosPart (h0 : q.IsLowerBound 0) (u v : q.domain) :
    q.form u v =
      ⟪(q.operator hd).realSqrtPosPart (q.isSelfAdjoint_operator hd hq)
          ⟨u, domain_eq_domain_realSqrtPosPart hq hd h0 ▸ u.property⟩,
        (q.operator hd).realSqrtPosPart (q.isSelfAdjoint_operator hd hq)
          ⟨v, domain_eq_domain_realSqrtPosPart hq hd h0 ▸ v.property⟩⟫_ℝ := by
  simpa using form_eq_of_eq_ofLinearPMap (eq_ofLinearPMap_realSqrtPosPart hq hd h0) u v _ _

/-- The norm of the real square root on a nonnegative form domain:
`‖A ^ (1 / 2) u‖ ^ 2 = q u u`. -/
theorem norm_sq_realSqrtPosPart (h0 : q.IsLowerBound 0) (u : q.domain) :
    ‖(q.operator hd).realSqrtPosPart (q.isSelfAdjoint_operator hd hq)
        ⟨u, domain_eq_domain_realSqrtPosPart hq hd h0 ▸ u.property⟩‖ ^ 2 = q.form u u := by
  simpa using
    (re_form_self_of_eq_ofLinearPMap (eq_ofLinearPMap_realSqrtPosPart hq hd h0) u _).symm

end TauCeti.SemiboundedForm

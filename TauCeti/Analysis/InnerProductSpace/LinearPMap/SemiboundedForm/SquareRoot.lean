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

/-!
# The form domain is the domain of the square root

Let `q` be a closed semibounded form on a dense subspace of a complex Hilbert space, with lower
bound `γ`, and let `A = q.operator hd` be the self-adjoint operator it represents. Then `A - γ` is
nonnegative, and `q` is recovered from its square root: the form domain of `q` is the domain of
`(A - γ) ^ (1 / 2)`, and

`q u v = ⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫`

(`TauCeti.SemiboundedForm.domain_eq_domain_sqrtPosPart_subScalar`,
`TauCeti.SemiboundedForm.form_eq_inner_sqrtPosPart_subScalar`). For a nonnegative form, `γ = 0`
gives the domain of `A ^ (1 / 2)` and the value `⟪A ^ (1 / 2) u, A ^ (1 / 2) v⟫`. No compactness is
assumed. The square root is the one of the spectral calculus, `LinearPMap.sqrtPosPart`.

Conversely, for a self-adjoint `A` with lower bound `γ`, the right-hand side is a closed form that
represents `A` (`IsSelfAdjoint.operator_ofLinearPMap_sqrtPosPart_subScalar`).

`ContinuousLinearMap.domain_posPow_half_closedFormOperator` is the corresponding statement for
coercive forms whose operator has compact resolvent, with the square root defined by the eigenvalue
expansion.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3.
-/

public section

open RCLike TauCeti
open scoped InnerProductSpace

/-- A real shift of a self-adjoint operator is self-adjoint. -/
theorem IsSelfAdjoint.subScalar_ofReal {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A) (γ : ℝ) :
    IsSelfAdjoint (A.subScalar (γ : 𝕜)) := by
  have hT : IsSelfAdjoint (0 - (γ : 𝕜) • (1 : H →L[𝕜] H)) :=
    (IsSelfAdjoint.zero _).sub
      (IsSelfAdjoint.smul (conj_ofReal γ : IsSelfAdjoint (γ : 𝕜)) (IsSelfAdjoint.one _))
  have h := LinearPMap.subScalar_vadd (A := A) 0 (γ : 𝕜)
  rw [zero_vadd] at h
  rw [h]
  exact LinearPMap.isSelfAdjoint_perturb_bounded hA hT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsSelfAdjoint

variable {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {γ : ℝ}

omit [CompleteSpace H] in
private theorem re_inner_subScalar_nonneg
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ)
    (x : (A.subScalar (γ : ℂ)).domain) :
    0 ≤ (⟪A.subScalar (γ : ℂ) x, (x : H)⟫_ℂ).re := by
  have h := hγ ⟨x, LinearPMap.subScalar_domain A (γ : ℂ) ▸ x.property⟩
  rw [LinearPMap.subScalar_apply, inner_sub_left, inner_smul_left, Complex.sub_re,
    Complex.conj_ofReal, Complex.re_ofReal_mul]
  exact sub_nonneg.2 (h.trans_eq' (by rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl))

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
        hA.dense_domain_ofLinearPMap_sqrtPosPart_subScalar = A := by
  refine (SemiboundedForm.operator_ofLinearPMap _ γ
    (hA.subScalar_ofReal γ).isSelfAdjoint_sqrtPosPart.dense_domain).trans ?_
  rw [(hA.subScalar_ofReal γ).adjointComp_sqrtPosPart (re_inner_subScalar_nonneg hγ)]
  exact (LinearPMap.subScalar_subScalar A (γ : ℂ) (-(γ : ℂ))).trans (by simp)

end IsSelfAdjoint

namespace TauCeti.SemiboundedForm

variable {q : SemiboundedForm ℂ H} (hq : q.IsClosed) (hd : Dense (q.domain : Set H)) {γ : ℝ}

/-- **The second representation theorem.** A closed form `q` with lower bound `γ` that represents
`A` is the form `⟪(A - γ) ^ (1 / 2) u, (A - γ) ^ (1 / 2) v⟫ + γ * ⟪u, v⟫` on the domain of
`(A - γ) ^ (1 / 2)`. -/
theorem eq_ofLinearPMap_sqrtPosPart_subScalar (hγ : q.IsLowerBound γ) :
    q = ofLinearPMap (((q.operator hd).subScalar (γ : ℂ)).sqrtPosPart
      ((q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ)) γ :=
  have hA := q.isSelfAdjoint_operator hd hq
  eq_of_operator_eq hq hA.isClosed_ofLinearPMap_sqrtPosPart_subScalar hd
    hA.dense_domain_ofLinearPMap_sqrtPosPart_subScalar
    (hA.operator_ofLinearPMap_sqrtPosPart_subScalar
      (q.mul_norm_sq_le_re_inner_operator hd hγ)).symm

/-- **The form domain is the domain of the square root**: a closed form with lower bound `γ` that
represents `A` has form domain `D((A - γ) ^ (1 / 2))`. -/
theorem domain_eq_domain_sqrtPosPart_subScalar (hγ : q.IsLowerBound γ) :
    q.domain = (((q.operator hd).subScalar (γ : ℂ)).sqrtPosPart
      ((q.isSelfAdjoint_operator hd hq).subScalar_ofReal γ)).domain :=
  (congrArg domain (eq_ofLinearPMap_sqrtPosPart_subScalar hq hd hγ)).trans
    (ofLinearPMap_domain _ _)

omit [CompleteSpace H] in
/-- Values of a form that equals the form of `T`. -/
private theorem form_eq_of_eq_ofLinearPMap {T : H →ₗ.[ℂ] H} (h : q = ofLinearPMap T γ)
    (u v : q.domain) (hu : (u : H) ∈ T.domain) (hv : (v : H) ∈ T.domain) :
    q.form u v = ⟪T ⟨u, hu⟩, T ⟨v, hv⟩⟫_ℂ + (γ : ℂ) * ⟪(u : H), (v : H)⟫_ℂ := by
  subst h
  obtain ⟨u, rfl⟩ := (ofLinearPMapDomainEquiv T γ).surjective u
  obtain ⟨v, rfl⟩ := (ofLinearPMapDomainEquiv T γ).surjective v
  simp only [ofLinearPMap_form_ofLinearPMapDomainEquiv, coe_ofLinearPMapDomainEquiv]
  rfl

omit [CompleteSpace H] in
/-- The quadratic form of a form that equals the form of `T`. -/
private theorem re_form_self_of_eq_ofLinearPMap {T : H →ₗ.[ℂ] H} (h : q = ofLinearPMap T γ)
    (u : q.domain) (hu : (u : H) ∈ T.domain) :
    re (q.form u u) = ‖T ⟨u, hu⟩‖ ^ 2 + γ * ‖(u : H)‖ ^ 2 := by
  subst h
  obtain ⟨u, rfl⟩ := (ofLinearPMapDomainEquiv T γ).surjective u
  simp only [re_ofLinearPMap_form_self, coe_ofLinearPMapDomainEquiv]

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
  have h := eq_ofLinearPMap_sqrtPosPart_subScalar hq hd h0
  have hs : (q.operator hd).subScalar ((0 : ℝ) : ℂ) = q.operator hd := by
    rw [Complex.ofReal_zero, LinearPMap.subScalar_zero]
  convert h using 2
  simp only [hs]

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

end TauCeti.SemiboundedForm

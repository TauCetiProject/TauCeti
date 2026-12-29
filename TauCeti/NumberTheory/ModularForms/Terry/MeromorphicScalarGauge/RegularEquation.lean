/-
Copyright (c) 2026 Guojincheng Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guojincheng Yu
-/
module

public import TauCeti.Analysis.Meromorphic.Derivation
public import TauCeti.NumberTheory.ModularForms.Terry.MeromorphicScalarGauge.LocalZeros

/-!
# A concrete regular equation on meromorphic germs

The old equation is the ordinary first-order equation `u′ = 0`. The coefficient field is the
native field of meromorphic germs, its derivative is `TauCeti.meromorphicGerms.derivation`,
and the realization homomorphism is the identity. The gauge is the coordinate `z - a`.

Every constant is an old solution; the coordinate times a nonzero constant gives a nonzero
conjugate solution. Thus the regular realization and the analytic-extension theorem have actual
nonzero witnesses, with no arbitrary-function realization or analytic-extension premise.
-/

namespace ModularForm.MeromorphicScalarGauge

@[expose] public noncomputable section

open Filter Topology

/-- The first-order ordinary derivative, conjugated by the nonzero coordinate germ. -/
def regularFirstOrderProblem (a : ℂ) : Problem (TauCeti.meromorphicGerms ℂ a) where
  derivation := {
    deriv _ := TauCeti.meromorphicGerms.derivation
    deriv_zero _ := map_zero _
    deriv_add _ := map_add _
    leibniz _ _ x y := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    deriv_inv _ x _ := by
      rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul] }
  initialWeight := 0
  gaugeWeight := 0
  operator := {
    order := 1
    positive_order := by decide
    coeff := fun j ↦ if j = 1 then 1 else 0
    coeff_eq_zero := by intros j hj; simp [show j ≠ 1 by omega]
    monic := by simp }
  gauge := TauCeti.meromorphicGerms.coordinate a
  gauge_ne_zero := by
    intro h
    have hd := congrArg TauCeti.meromorphicGerms.derivation h
    simp at hd

/-- Evaluation is the actual derivative germ of the meromorphic representative. -/
theorem regularFirstOrderProblem_eval (a : ℂ) (u : ℂ → ℂ) (hu : MeromorphicAt u a) :
    (regularFirstOrderProblem a).operator.eval (regularFirstOrderProblem a).derivation 0
      (TauCeti.meromorphicGerms.mk u hu) =
        TauCeti.meromorphicGerms.mk (deriv u) hu.deriv := by
  simp [regularFirstOrderProblem, MonicOperator.eval,
    WeightedDerivation.iterate]

/-- The identity realization of `u′ = 0` has analytic zero coefficients and satisfies the
ordinary equation for every meromorphic solution representative. -/
def regularFirstOrderRealization (a : ℂ) :
    (regularFirstOrderProblem a).RegularScalarRealizationAt a ⟨RingHom.id _⟩ where
  coeff _ := 0
  coeff_analytic _ _ := analyticAt_const
  solution_equation u hu heq := by
    change (regularFirstOrderProblem a).operator.eval
      (regularFirstOrderProblem a).derivation 0 (TauCeti.meromorphicGerms.mk u hu) = 0 at heq
    rw [regularFirstOrderProblem_eval, ← TauCeti.meromorphicGerms.mk_zero,
      TauCeti.meromorphicGerms.mk_eq_mk_iff] at heq
    filter_upwards [heq] with z hz
    simpa [regularFirstOrderProblem, iteratedDeriv_succ, Finset.sum_apply,
      Pi.add_apply, Pi.mul_apply, Pi.zero_apply] using hz

/-- Every constant is an analytic solution of the actual regular first-order equation. -/
theorem regularFirstOrderProblem_const_solution (a c : ℂ) :
    (fun _ ↦ c) ∈ (regularFirstOrderProblem a).oldLocalAnalyticSolutions a ⟨RingHom.id _⟩ := by
  refine ⟨analyticAt_const, ?_⟩
  change (regularFirstOrderProblem a).operator.eval (regularFirstOrderProblem a).derivation 0
    (TauCeti.meromorphicGerms.mk (fun _ ↦ c) _) = 0
  rw [regularFirstOrderProblem_eval]
  simp

/-- The coordinate times a constant is a meromorphic solution of the constructed conjugate. -/
theorem regularFirstOrderProblem_coordinate_solution (a c : ℂ) :
    (fun z ↦ (z - a) * c) ∈
      (regularFirstOrderProblem a).conjugateEquationPuncturedSolutions a ⟨RingHom.id _⟩ := by
  apply (regularFirstOrderProblem a).mem_conjugateEquationPuncturedSolutions_of_mem_gaugeImage
    ⟨RingHom.id _⟩ ((MeromorphicAt.id a).sub (.const a a))
    (by
      change TauCeti.meromorphicGerms.mk _ _ = TauCeti.meromorphicGerms.coordinate a
      rw [TauCeti.meromorphicGerms.coordinate_eq_mk, TauCeti.meromorphicGerms.mk_eq_mk_iff]
      exact .of_forall fun _ ↦ rfl)
  exact ⟨fun _ ↦ c, regularFirstOrderProblem_const_solution a c, .rfl⟩

/-- The coordinate solution has a nonzero germ whenever its constant factor is nonzero. -/
theorem regularFirstOrderProblem_coordinate_solution_ne_zero (a c : ℂ) (hc : c ≠ 0) :
    TauCeti.meromorphicGerms.mk (fun z ↦ (z - a) * c)
      (((MeromorphicAt.id a).sub (.const a a)).mul (.const c a)) ≠ 0 := by
  intro h
  rw [← TauCeti.meromorphicGerms.mk_zero, TauCeti.meromorphicGerms.mk_eq_mk_iff] at h
  have hne : ∀ᶠ z in 𝓝[≠] a, (z - a) * c ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_ne_zero (sub_ne_zero.mpr (by simpa using hz)) hc
  exact (hne.and h).exists.elim fun z hz ↦ hz.1 hz.2

/-- Analytic extension across `a` applies to this actual equation and all its meromorphic
conjugate solutions. -/
theorem regularFirstOrderProblem_hasAnalyticExtensionAt (a : ℂ) :
    HasAnalyticExtensionAt
      ((regularFirstOrderProblem a).conjugateEquationPuncturedSolutions a ⟨RingHom.id _⟩) a := by
  exact (regularFirstOrderProblem a).conjugateEquationPuncturedSolutions_hasAnalyticExtensionAt
    ⟨RingHom.id _⟩ (g := fun z ↦ z - a)
    (analyticAt_id.sub analyticAt_const)
    (by
      change TauCeti.meromorphicGerms.mk _ _ = TauCeti.meromorphicGerms.coordinate a
      exact (TauCeti.meromorphicGerms.coordinate_eq_mk a).symm)
    (regularFirstOrderRealization a)

end

end ModularForm.MeromorphicScalarGauge

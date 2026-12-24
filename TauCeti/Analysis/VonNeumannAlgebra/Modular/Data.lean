/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Modular.StandardOrbit
public import TauCeti.Analysis.InnerProductSpace.Modular.BorelPhase
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.Analysis.InnerProductSpace.StrongStarTopology
public import TauCeti.Analysis.InnerProductSpace.ConjOperator
import TauCeti.Analysis.InnerProductSpace.StandardSubspace.Uniqueness

/-!
# Bounded modular data

For a fixed algebra and vector there is at most one bounded realization. Write `K`
for the closed real span of the self-adjoint orbit. The projections onto `K` and
`iK` determine the modular conjugation and a bounded resolvent. Regularization
specifies the unitaries on a dense range, fixing the sign of modular time.
The phase is the imaginary power of the spectral ratio `(1-s)/s`.

The spatial action is determined on each vector and preserves the vector functional.
The results here are conditional on a realization. Its construction for cyclic
separating vectors is the existence part of the commutation theorem.

See M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
Pacific J. Math. 69 (1977), 187–221, §§2–4.
-/

open scoped ClosedSubmodule ComplexOrder
open StarSubalgebra

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- A bounded realization of the modular conjugation, resolvent, unitary group and induced
automorphisms. The projection and regularization formulas tie all four to the same vector. -/
public structure BoundedModularData (M : VonNeumannAlgebra H) (Ω : H) where
  /-- Modular conjugation. -/
  J : H ≃ₗᵢ⋆[ℂ] H
  /-- The bounded resolvent, normalized as the average of the two projections. -/
  P : Op
  /-- The modular unitary group, with the positive imaginary-power convention. -/
  U : ℝ → H ≃ₗᵢ[ℂ] H
  /-- The spatial action on the algebra. -/
  σ : ℝ → M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra
  selfAdjoint : IsSelfAdjoint P
  projection : ∀ v, P v = (2 : ℝ)⁻¹ • ((M.selfAdjointOrbitClosure Ω).toSubmodule.starProjection v +
    (M.selfAdjointOrbitClosure Ω).mulI.toSubmodule.starProjection v)
  dense : DenseRange (fun v : H => P (v - P v))
  polar : ∀ v, J v = ((M.selfAdjointOrbitClosure Ω).toSubmodule.starProjection -
    (M.selfAdjointOrbitClosure Ω).mulI.toSubmodule.starProjection).polarFactor v
  involutive : Function.Involutive J
  symplectic : ∀ v, v ∈ M.selfAdjointOrbitClosure Ω ↔ J v ∈ (M.selfAdjointOrbitClosure Ω).symplComp
  positive : ∀ v ∈ M.selfAdjointOrbitClosure Ω, 0 ≤ (inner ℂ v (J v)).re
  conj_fixed : J Ω = Ω
  unitary_fixed : ∀ t, U t Ω = Ω
  unitary_add : ∀ s t v, U (s + t) v = U s (U t v)
  continuous : ∀ v, Continuous fun t => U t v
  invariant : ∀ t v, v ∈ M.selfAdjointOrbitClosure Ω ↔ U t v ∈ M.selfAdjointOrbitClosure Ω
  commute : ∀ t v, J (U t v) = U t (J v)
  regularized :
    let : CStarAlgebra (H →L[ℂ] H) := CStarAlgebra.mk
    ∀ t v, U t (P (v - P v)) = cfc (TauCeti.Modular.regularizedMultiplier t) P v
  /-- Conjugation by `J` takes precisely the commutant onto the algebra. -/
  conjOperator_mem_iff : ∀ y : Op, J.conjOperator y ∈ M ↔ y ∈ M.commutant
  implements : ∀ t a v, (σ t a).val v = U t (a.val (U (-t) v))
  action_add : ∀ s t a, σ (s + t) a = σ s (σ t a)
  strongStar : ∀ a, Continuous fun t => TauCeti.ContinuousLinearMapStrongStar.ofCLM (σ t a).val

attribute [simp] BoundedModularData.conj_fixed BoundedModularData.unitary_fixed
  BoundedModularData.conjOperator_mem_iff

namespace BoundedModularData

variable {M : VonNeumannAlgebra H} {Ω : H} (d : BoundedModularData M Ω)

open scoped InnerProductSpace

/-- At time zero the implementing unitary is the identity. -/
@[simp] public theorem unitary_zero (v : H) : d.U 0 v = v :=
  (d.U 0).injective (by rw [← d.unitary_add, zero_add])

/-- At time zero the action fixes each algebra element. -/
@[simp] public theorem action_zero (a : M.toStarSubalgebra) : d.σ 0 a = a :=
  (d.σ 0).injective (by rw [StarAlgEquiv.coe_toAlgEquiv, ← d.action_add, zero_add])

/-- The modular conjugation is its own inverse on vectors. -/
@[simp] public theorem J_apply_apply (x : H) : d.J (d.J x) = x := d.involutive x

/-- The inverse antiunitary is the same modular conjugation. -/
@[simp] public theorem J_symm : d.J.symm = d.J :=
  LinearIsometryEquiv.ext fun x => d.J.symm_apply_eq.mpr (d.involutive x).symm

/-- Conjugating an operator twice by the modular conjugation fixes it. -/
@[simp] public theorem conjOperator_conjOperator (a : H →L[ℂ] H) :
    d.J.conjOperator (d.J.conjOperator a) = a := by
  simpa only [LinearIsometryEquiv.conjOperator_symm, d.J_symm] using
    d.J.conjOperator.apply_symm_apply a

/-- Conjugation takes precisely the algebra onto its commutant. -/
public theorem conjOperator_mem_commutant_iff (a : H →L[ℂ] H) :
    d.J.conjOperator a ∈ M.commutant ↔ a ∈ M := by
  rw [← d.conjOperator_mem_iff, d.conjOperator_conjOperator]

/-- Every element of the commutant is of the form `J x J` for an algebra element. -/
public theorem commutant (y : H →L[ℂ] H) :
    y ∈ M.commutant ↔ ∃ x ∈ M, ∀ v, y v = d.J (x (d.J v)) := by
  refine ⟨fun h => ⟨_, (d.conjOperator_mem_iff y).mpr h, fun v => by simp⟩, ?_⟩
  rintro ⟨x, hx, he⟩
  have h : y = d.J.conjOperator x := ContinuousLinearMap.ext fun v => by simp [he]
  exact h.symm ▸ (d.conjOperator_mem_commutant_iff x).mpr hx

/-- Surjectivity of the spatial action gives setwise equality under conjugation. -/
public theorem stabilizes (t : ℝ) (y : H →L[ℂ] H) :
    y ∈ M ↔ ∃ x ∈ M, ∀ v, y v = d.U t (x (d.U (-t) v)) := by
  constructor
  · intro hy
    obtain ⟨a, ha⟩ := (d.σ t).surjective ⟨y, hy⟩
    rw [StarAlgEquiv.coe_toAlgEquiv] at ha
    exact ⟨a.val, a.property, fun v => by rw [← d.implements t a v, ha]⟩
  · rintro ⟨x, hx, he⟩
    have h : y = (d.σ t ⟨x, hx⟩).val :=
      ContinuousLinearMap.ext fun v => (he v).trans (d.implements t ⟨x, hx⟩ v).symm
    rw [h]
    exact (d.σ t ⟨x, hx⟩).property

/-- The induced automorphism preserves every existing supremum in the Loewner order. -/
public theorem normal (t : ℝ) (S : Set M.toStarSubalgebra) (a : M.toStarSubalgebra) :
    IsLUB S a → IsLUB (d.σ t '' S) (d.σ t a) :=
  (OrderIso.ofClass (d.σ t)).isLUB_image'.mpr

/-- The spatial action preserves the vector functional, without normalizing the vector. -/
public theorem inner_action_apply (t : ℝ) (a : M.toStarSubalgebra) :
    ⟪Ω, (d.σ t a).val Ω⟫_ℂ = ⟪Ω, a.val Ω⟫_ℂ := by
  rw [d.implements, d.unitary_fixed]
  have h := (d.U t).inner_map_map Ω (a.val Ω)
  rwa [d.unitary_fixed] at h

/-- Reversing modular time gives the inverse automorphism. -/
@[simp] public theorem action_symm (t : ℝ) : (d.σ t).symm = d.σ (-t) := by
  ext a : 1
  apply (d.σ t).symm_apply_eq.mpr
  rw [← d.action_add, add_neg_cancel, d.action_zero]

/-- Reversing modular time gives the inverse unitary. -/
@[simp] public theorem unitary_symm (t : ℝ) : (d.U t).symm = d.U (-t) := by
  ext v
  apply (d.U t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← d.unitary_add, add_neg_cancel, d.unitary_zero]

/-- The normalized spectral ratio gives the modular unitaries by bounded Borel calculus. -/
public theorem unitary_eq_borelPhase (t : ℝ) :
    let : IsStarNormal d.P := d.selfAdjoint.isStarNormal
    (d.U t).toContinuousLinearEquiv.toContinuousLinearMap =
      d.P.borelCalculus (d.P.borelPhase t) :=
  let := d.selfAdjoint.isStarNormal
  d.P.eq_borelCalculus_of_regularized d.dense _ t (d.regularized t) (d.P.borelPhase t)
    (fun _ _ _ => rfl)

/-- The values assigned to the phase at 0 and 1 have no effect. -/
public theorem unitary_eq_borelCalculus (t : ℝ)
    (f : TauCeti.BoundedBorelFunction (spectrum ℂ d.P))
    (hf : ∀ z : spectrum ℂ d.P, (z : ℂ) ≠ 0 → (z : ℂ) ≠ 1 →
      f z = Complex.exp (Complex.I * (t : ℂ) *
        (Real.log ‖(1 - (z : ℂ)) / (z : ℂ)‖ : ℂ))) :
    let : IsStarNormal d.P := d.selfAdjoint.isStarNormal
    (d.U t).toContinuousLinearEquiv.toContinuousLinearMap = d.P.borelCalculus f := by
  let := d.selfAdjoint.isStarNormal
  apply d.P.eq_borelCalculus_of_regularized d.dense _ t (d.regularized t) f
  intro z hn h1
  rw [hf z hn h1, ContinuousLinearMap.borelPhase_apply, Complex.ofReal_mul]
  congr 1
  ring

/-- The projection, polar and regularization formulas determine the entire realization,
including its action on the algebra. -/
public instance instSubsingleton : Subsingleton (BoundedModularData M Ω) where
  allEq d e := by
    have hP : d.P = e.P := ContinuousLinearMap.ext fun v =>
      (d.projection v).trans (e.projection v).symm
    have hJ : d.J = e.J := LinearIsometryEquiv.ext fun v =>
      (d.polar v).trans (e.polar v).symm
    have hU : d.U = e.U := by
      funext t
      apply DFunLike.coe_injective
      apply d.dense.equalizer (d.U t).continuous (e.U t).continuous
      funext x
      rw [Function.comp_apply, Function.comp_apply, d.regularized, hP, e.regularized]
    have hσ : d.σ = e.σ := by
      funext t
      apply StarAlgEquiv.ext
      intro x
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro v
      rw [d.implements, e.implements, hU]
    cases d
    cases e
    simp only at hP hJ hU hσ
    cases hP
    cases hJ
    cases hU
    cases hσ
    rfl

open ClosedSubmodule StarSubalgebra

/-- The geometry and sign condition on the real subspace determine the conjugation. -/
public theorem conj_unique (d : BoundedModularData M Ω)
    (j : H ≃ₗᵢ⋆[ℂ] H)
    (inv : Function.Involutive j)
    (g : ∀ x, x ∈ M.selfAdjointOrbitClosure Ω ↔ j x ∈ (M.selfAdjointOrbitClosure Ω).symplComp)
    (s : ∀ x ∈ M.selfAdjointOrbitClosure Ω, 0 ≤ (inner ℂ x (j x)).re) : d.J = j := by
  let K := M.selfAdjointOrbitClosure Ω
  have cyclic : K ⊔ K.mulI = ⊤ := by
    apply top_unique
    intro x _
    refine d.dense.induction_on (p := fun v => v ∈ K ⊔ K.mulI) x
      (K ⊔ K.mulI).isClosed ?_
    intro y
    rw [d.projection]
    apply (K ⊔ K.mulI).smul_mem
    exact (K ⊔ K.mulI).add_mem
      ((show K ≤ K ⊔ K.mulI from le_sup_left) (K.toSubmodule.starProjection_apply_mem _))
      ((show K.mulI ≤ K ⊔ K.mulI from le_sup_right)
        (K.mulI.toSubmodule.starProjection_apply_mem _))
  apply LinearIsometryEquiv.toLinearIsometry_injective
  exact K.eq_of_involutive_of_mem_symplComp_iff_of_re_inner_nonneg cyclic
    d.J.toLinearIsometry j.toLinearIsometry
    d.involutive inv d.symplectic g d.positive s

end BoundedModularData
end VonNeumannAlgebra

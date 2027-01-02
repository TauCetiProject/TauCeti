/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.LinearTest
public import TauCeti.Topology.Algebra.Group.Semidirect.SectionConjugacy

/-!
# Testing continuous lifts by a faithful representation

Given a finite constant group acting on an affine group, a closed immersion of the
semidirect product into a general linear group detects lifts with a prescribed
projection. To detect conjugacy by the normal factor, use intertwiners in the
image of that factor. Arbitrary changes of basis could identify more classes.

The matrices need only distinguish pairs with the same second component. This
remains true even over the zero ring.
-/

public noncomputable section

open CategoryTheory TauCeti.PointTopology TauCeti.SemidirectProduct
open scoped SemidirectProduct MatrixGroups

namespace TauCeti.ConstantGroup.LinearTest

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k}
  {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
  {a : Q →* Aut H} {K : Type*} [CommRing K] [Algebra k K] (s : LinearTest a K)
  {R : Type u} [CommRing R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]
  [TopologicalSpace R] [ContinuousAdd R] [ContinuousConstSMul K R]
  {Γ : Type*} [Monoid Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q}

/-- Compose a continuous lift of a fixed homomorphism with the chosen faithful action. -/
def onLift (ρ : ContinuousLift (CommHopfAlgCat.pointsAction a R) η) :
    Γ →ₜ* GL (Fin s.dim) R where
  toMonoidHom := (s.realize R).comp ρ.val.toMonoidHom
  continuous_toFun := (s.continuous_realize R).comp ρ.val.continuous

@[simp] theorem onLift_apply (ρ : ContinuousLift (CommHopfAlgCat.pointsAction a R) η) (g : Γ) :
    s.onLift ρ g = s.realize R (ρ.val g) := (rfl)

/-- Restricting the source of the lift restricts the matrix action by the same map. -/
@[simp] theorem onLift_restrict {Δ : Type*} [Monoid Δ] [TopologicalSpace Δ]
    (f : Δ →ₜ* Γ) (ρ : ContinuousLift (CommHopfAlgCat.pointsAction a R) η) :
    s.onLift (ContinuousLift.restrict f ρ) = (s.onLift ρ).comp f := by
  refine ContinuousMonoidHom.ext fun g ↦ ?_
  simp only [onLift_apply, ContinuousLift.restrict_val, ContinuousMonoidHom.coe_comp,
    Function.comp_apply]

/-- A single faithful representation detects equality of lifts of a fixed map. -/
theorem onLift_injective : Function.Injective (s.onLift (R := R) (η := η)) := by
  intro ρ σ h
  refine ContinuousLift.ext fun g ↦ left_eq_of_semidirectPoint_eq a ?_
  have hg := DFunLike.congr_fun h g
  rw [onLift_apply, onLift_apply] at hg
  exact (s.realize_eq_iff R).mp hg

section Conjugacy

variable {W : Type*} [Group W] [TopologicalSpace W] {f : W →ₜ* Q}

/-- Two lifts are conjugate by a point of the normal factor if and only if
that factor supplies a single intertwiner between the two matrix actions. -/
theorem classOf_eq_iff_onLift (ρ σ : ContinuousLift (CommHopfAlgCat.pointsAction a R) f) :
    ContinuousLift.classOf ρ = ContinuousLift.classOf σ ↔
      ∃ x : WithConv (H →ₐ[k] R), ∀ g,
        s.realize R (_root_.SemidirectProduct.inl x) * s.onLift ρ g =
          s.onLift σ g * s.realize R (_root_.SemidirectProduct.inl x) := by
  refine (ContinuousLift.classOf_eq_classOf_iff ρ σ).trans ?_
  refine exists_congr fun x ↦ forall_congr' fun g ↦ ?_
  rw [mul_inv_eq_iff_eq_mul, onLift_apply, onLift_apply, ← map_mul, ← map_mul, s.realize_eq_iff R]
  exact ⟨congrArg _, fun h ↦ _root_.SemidirectProduct.ext
    (left_eq_of_semidirectPoint_eq a h) (by simp)⟩

end Conjugacy

end TauCeti.ConstantGroup.LinearTest

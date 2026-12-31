/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AlgebraicEquivalence.Fiber
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Basic

/-!
# Fibrewise algebraic triviality for rigidified line bundles

A rigidified class belongs to the subgroup when its underlying bundle is algebraically
trivial on each geometric fibre. The condition is preserved by change of test scheme.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S)
variable (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)

/-- Rigidified classes whose underlying line bundles are algebraically trivial on geometric
fibres. -/
def rigidifiedAlgebraicallyTrivialSubgroup (T : Over S) :
    Subgroup (RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T)) :=
  (pullback.fst T.hom f).fiberwiseAlgebraicallyTrivial.comap
    RigidifiedLineBundleClass.toLineBundleClassHom

/-- Membership is detected by the underlying line bundle class. -/
@[simp]
theorem mem_rigidifiedAlgebraicallyTrivialSubgroup_iff_toLineBundleClass {T : Over S}
    (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T)) :
    a ∈ rigidifiedAlgebraicallyTrivialSubgroup f x₀ hx₀ T ↔
      a.toLineBundleClass ∈ (pullback.fst T.hom f).fiberwiseAlgebraicallyTrivial := by
  rw [rigidifiedAlgebraicallyTrivialSubgroup, Subgroup.mem_comap,
    RigidifiedLineBundleClass.toLineBundleClassHom_apply]

/-- Membership in the rigidified subgroup is detected on the geometric base changes. -/
theorem mem_rigidifiedAlgebraicallyTrivialSubgroup_iff {T : Over S}
    (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T)) :
    a ∈ rigidifiedAlgebraicallyTrivialSubgroup f x₀ hx₀ T ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T.left),
        LineBundleClass.pullback (fiberToBaseChange f t) a.toLineBundleClass ∈
          (pullback.fst (t ≫ T.hom) f).algebraicallyTrivial := by
  rw [mem_rigidifiedAlgebraicallyTrivialSubgroup_iff_toLineBundleClass]
  exact mem_fiberwiseAlgebraicallyTrivial_baseChange_iff f (T := T) a.toLineBundleClass

/-- Pullback preserves fibrewise algebraic triviality of rigidified classes. -/
theorem pullback_mem_rigidifiedAlgebraicallyTrivialSubgroup {T T' : Over S} (φ : T' ⟶ T)
    {a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T)}
    (ha : a ∈ rigidifiedAlgebraicallyTrivialSubgroup f x₀ hx₀ T) :
    RigidifiedLineBundleClass.pullback (baseChangeSection_comp_baseChangeMap f x₀ hx₀ φ) a ∈
      rigidifiedAlgebraicallyTrivialSubgroup f x₀ hx₀ T' := by
  rw [mem_rigidifiedAlgebraicallyTrivialSubgroup_iff_toLineBundleClass,
    RigidifiedLineBundleClass.toLineBundleClass_pullback]
  rw [mem_rigidifiedAlgebraicallyTrivialSubgroup_iff_toLineBundleClass] at ha
  exact (baseChangeMap f φ).pullback_mem_fiberwiseAlgebraicallyTrivial_of_mem φ.left
    (baseChangeMap_fst f φ) ha

end TauCeti.AlgebraicGeometry

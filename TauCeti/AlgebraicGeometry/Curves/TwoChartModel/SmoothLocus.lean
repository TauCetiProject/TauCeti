/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.SmoothLocus
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Equivariance
public import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
import Mathlib.RingTheory.Smooth.Field

/-!
# Finite orbits of nonsmooth places

A place whose point on the regular proper model is nonsmooth has a finite orbit under all
automorphisms of a function field with exact constants. When the field is separably generated,
the model is generically smooth and its nonsmooth locus is finite. Field automorphisms preserve
that locus through the point–place dictionary. If the field is not separably generated,
Rosenlicht's separability criterion already forces its automorphism group to be finite.

Thus a nonsmooth point can be used to pass to a subgroup of finite index fixing a place,
without assuming that the constants are perfect or that the place is rational. This applies
to regular curves which lose genus after an inseparable extension of constants.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, Section 3, p. 5.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry
open scoped IntermediateField

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
  {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0}

/-- A nonsmooth place has finite orbit when the function field is formally smooth over its
constants. No exactness or rationality hypothesis is needed. -/
theorem finite_orbit_of_notMem_smoothLocus_of_formallySmooth
    [Algebra.FormallySmooth k F] (hxt : Transcendental k x) (P : Place k F)
    (hP : ((equivPlace (hF := hF) (hx := hx) hxt).symm P : twoChartModel hF hx) ∉
      (twoChartModel hF hx ↘ Spec (.of k)).smoothLocus) :
    (MulAction.orbit (F ≃ₐ[k] F) P).Finite := by
  have : Algebra.FormallySmooth k (twoChartModel hF hx).functionField :=
    .of_equiv (functionFieldEquiv hxt).symm
  have hfin := Scheme.finite_setOf_exists_iso_of_notMem_smoothLocus
    (topologicalKrullDim_eq_one (hF := hF) (hx := hx) hxt).le hP
  simpa only [Equiv.apply_symm_apply] using
    finite_orbit_of_finite_setOf_exists_iso hxt ((equivPlace hxt).symm P) hfin

/-- Every nonsmooth place of a function field with exact constants has finite orbit under its
full automorphism group, also over imperfect constants and at places of higher degree. -/
theorem finite_orbit_of_notMem_smoothLocus
    (hxt : Transcendental k x) (hex : IsIntegrallyClosedIn k F) (P : Place k F)
    (hP : ((equivPlace (hF := hF) (hx := hx) hxt).symm P : twoChartModel hF hx) ∉
      (twoChartModel hF hx ↘ Spec (.of k)).smoothLocus) :
    (MulAction.orbit (F ≃ₐ[k] F) P).Finite := by
  classical
  cases finite_or_infinite (F ≃ₐ[k] F) with
  | inl hfin => exact Finite.finite_mulAction_orbit P
  | inr hinf =>
    obtain ⟨t, ht, hsep⟩ :=
      hF.exists_transcendental_and_isSeparable_adjoin_of_infinite_algEquiv hex
    have hai : AlgebraicIndependent k (fun _ : Unit ↦ t) :=
      algebraicIndependent_unique_type_iff.mpr ht
    have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (fun _ : Unit ↦ t))) F := by
      have hrange : Set.range (fun _ : Unit ↦ t) = {t} := by ext; simp
      rw [hrange]
      exact hsep
    have : Algebra.FormallySmooth k F := .of_algebraicIndependent_of_isSeparable hai
    exact finite_orbit_of_notMem_smoothLocus_of_formallySmooth hxt P hP

end TauCeti.AlgebraicGeometry.twoChartModel

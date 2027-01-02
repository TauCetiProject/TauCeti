/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.AdicCompletion
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.Ideal.Maps

/-!
# Derived completeness with a new coefficient action

The homology of a complex of derived `p`-complete modules stays derived `p`-complete for any
coefficient ring acting on it. The action need not be defined on the cochains. One application
is the cup action of a presented algebra on the cohomology of a reduced Čech diagram.
-/

public section

open CategoryTheory TauCeti

universe u v

variable {A : Type u} [CommRing A] {R : Type*} [CommRing R] {p : ℕ}

/-- Derived completeness at a natural number is invariant under additive equivalences,
including ones between modules over different coefficient rings. -/
theorem TauCeti.IsDerivedComplete.of_addEquiv_natCast
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module R N]
    (hM : IsDerivedComplete (Ideal.span {(p : A)}) M) (e : M ≃+ N) :
    IsDerivedComplete (Ideal.span {(p : R)}) N := by
  have h : IsDerivedComplete (Ideal.span {(p : ℤ)}) M := by
    rw [← isDerivedComplete_map_iff (S := A), Ideal.map_span_natCast]
    exact hM
  rw [← Ideal.map_span_natCast (algebraMap ℤ R), isDerivedComplete_map_iff]
  exact h.of_linearEquiv e.toIntLinearEquiv

/-- Derived completeness at a natural number descends to the reduction by any
finitely generated ideal of the base. -/
theorem CommAlgCat.isDerivedComplete_reduction_natCast {I : Ideal A} (hI : I.FG)
    {B : CommAlgCat.{v} A} (hB : IsDerivedComplete (Ideal.span {(p : A)}) B) :
    IsDerivedComplete (Ideal.span {(p : A)}) ((reduction I).obj B) := by
  rw [← isDerivedComplete_map_iff (S := B), Ideal.map_span_natCast] at hB
  change IsDerivedComplete (Ideal.span {(p : A)}) (B ⧸ I.map (algebraMap A B))
  rw [← isDerivedComplete_map_iff (S := B), Ideal.map_span_natCast]
  exact hB.quotient_of_fg hB (hI.map _)

/-- Derived completeness of homology with a possibly new scalar action. The formulation
also allows transporting the result through a trivialization of a twist. -/
theorem HomologicalComplex.isDerivedComplete_homology_natCast
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{v} A) c)
    (hK : ∀ i, IsDerivedComplete (Ideal.span {(p : A)}) (K.X i)) (i : ι)
    {N : Type*} [AddCommGroup N] [Module R N] (e : K.homology i ≃+ N) :
    IsDerivedComplete (Ideal.span {(p : R)}) N :=
  ((K.sc i).isDerivedComplete_homology (hK _) (hK _) (hK _)).of_addEquiv_natCast e

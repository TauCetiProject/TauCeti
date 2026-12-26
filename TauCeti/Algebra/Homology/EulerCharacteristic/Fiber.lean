/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.Finite
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Euler characteristics of fibres of bounded complexes

For a bounded complex `K` of finite modules over a commutative ring `R` and a field `L` over `R`,
the Euler characteristic of the homology of `L ⊗ K` is the alternating sum of the dimensions of
its terms. This applies to the residue fields `L = κ(p)`. If the terms of `K` are projective, the
dimensions of the terms of `κ(p) ⊗ K` are their ranks at `p`, so the Euler characteristic of the
homology of `κ(p) ⊗ K` is locally constant on `Spec R`.

This is the algebraic Euler-characteristic calculation for cohomology computed universally
by a bounded complex of finite projective modules. The result concerns homology of the
base-changed complex, not base change of its homology: no flatness of the field `L` is
assumed. The base ring need not be Noetherian or reduced.

We use Mathlib's `homologyEulerChar`, and also state the equality as a finite alternating
sum over the bounding interval, so no infinite-support or infinite-dimensional junk values
enter the calculation. Euler--Poincaré is applied over the field `L`, not over `R`.

## References

* D. Mumford, *Abelian Varieties*, §5, Corollary (b).
* R. Hartshorne, *Algebraic Geometry*, Theorem III.12.8.
-/

public section

open CategoryTheory Module
open scoped TensorProduct

namespace CochainComplex

universe u v

section Field

variable {R : Type u} [CommRing R]
  (K : CochainComplex (ModuleCat.{v} R) ℤ)
  (hK : ∀ i, Module.Finite R (K.X i))
  (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]
  (L : Type v) [Field L] [Algebra R L]

include hK

/-- Euler--Poincaré for the scalar extension to a field `L` of a bounded complex of finite
modules: the homology Euler characteristic is the alternating sum of the dimensions of the terms.
Projectivity of the terms, Noetherianity of the base, and flatness of `L` are not needed. For the
residue field `L = κ(p)` this is Euler--Poincaré on the fibre at `p`. -/
theorem homologyEulerChar_extendScalars_eq_sum_finrank :
    (((ModuleCat.extendScalars (algebraMap R L)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).homologyEulerChar =
        ∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) * finrank L (L ⊗[R] K.X i) := by
  let F := ModuleCat.extendScalars (algebraMap R L)
  let M := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have hfin (i : ℤ) : Module.Finite L (M.X i) := by
    have := hK i
    exact ModuleCat.finite_extendScalars_obj (algebraMap R L) (K.X i)
  rw [← CochainComplex.eulerChar_eq_homologyEulerChar M hfin a b,
    HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset M (Finset.Icc a b)
      (HomologicalComplex.finrankSupport_X_subset_Icc M a b)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ComplexShape.χ, ComplexShape.eulerCharSignsUpInt_χ]
  dsimp only [M, F, Functor.mapHomologicalComplex_obj_X]
  rw [(ModuleCat.extendScalarsAlgebraMapIso (S := L) (K.X i)).toLinearEquiv.finrank_eq]

/-- The finite alternating sum of the dimensions of the homology of the scalar extension to a
field `L` of a bounded complex of finite modules equals the alternating sum of the dimensions of
its terms. The sum includes all possibly nonzero homology groups. -/
theorem sum_finrank_homology_extendScalars_eq_sum_finrank :
    (∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) *
      finrank L ((((ModuleCat.extendScalars (algebraMap R L)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).homology i)) =
      ∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) * finrank L (L ⊗[R] K.X i) := by
  rw [← homologyEulerChar_extendScalars_eq_sum_finrank K hK a b L,
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _
      (Finset.Icc a b) (HomologicalComplex.finrankSupport_homology_subset_Icc _ a b)]
  simp only [ComplexShape.eulerCharSignsUpInt_χ]

end Field

variable {R : Type u} [CommRing R]
  (K : CochainComplex (ModuleCat.{u} R) ℤ)
  (hK : ∀ i, Module.Finite R (K.X i))
  (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]

omit hK in
/-- Over a domain, the two finite projective terms of a two-term complex have equal rank
if both homology groups of one residue fibre vanish. -/
theorem finrank_eq_of_acyclic_fiber [IsDomain R] [K.IsStrictlyGE 0] [K.IsStrictlyLE 1]
    (hP : ∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i))
    (p : PrimeSpectrum R) :
    let Kₚ := ((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
      (.up ℤ)).obj K
    Subsingleton (Kₚ.homology 0) → Subsingleton (Kₚ.homology 1) →
    finrank R (K.X 0) = finrank R (K.X 1) := by
  dsimp only
  intro h₀ h₁
  have hrank (j : ℤ) : finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] K.X j) =
      finrank R (K.X j) := by
    have : Module.Finite R (K.X j) := (hP j).1
    have : Module.Projective R (K.X j) := (hP j).2
    exact p.asIdeal.finrank_fiber_eq_finrank
  have h := K.sum_finrank_homology_extendScalars_eq_sum_finrank (fun i ↦ (hP i).1) 0 1
    p.asIdeal.ResidueField
  rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide] at h
  simp [finrank_eq_zero_of_subsingleton, hrank] at h
  omega

include hK a b in
/-- The homology Euler characteristic of the fibres of a bounded complex of finite
projective modules is locally constant on the prime spectrum. The homology modules themselves
need not be projective or commute with base change. -/
theorem isLocallyConstant_homologyEulerChar_fiber
    (hproj : ∀ i, Module.Projective R (K.X i)) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦
      (((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).homologyEulerChar := by
  simp_rw [homologyEulerChar_extendScalars_eq_sum_finrank K hK a b]
  have hsum (s : Finset ℤ) : IsLocallyConstant fun p : PrimeSpectrum R ↦
      ∑ i ∈ s, (i.negOnePow : ℤ) * rankAtStalk (K.X i) p := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact IsLocallyConstant.const (0 : ℤ)
    | @insert i s hi hs =>
      have := hK i
      have := hproj i
      have := Module.finitePresentation_of_projective R (K.X i)
      simpa only [Finset.sum_insert hi] using
        ((isLocallyConstant_rankAtStalk (R := R) (M := K.X i)).comp₂ hs
          (fun n : ℕ ↦ fun v : ℤ ↦ (i.negOnePow : ℤ) * n + v))
  convert hsum (Finset.Icc a b) using 1
  ext p
  apply Finset.sum_congr rfl
  intro i _
  have := hK i
  have := hproj i
  rw [rankAtStalk_eq]

end CochainComplex

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm.AbelianScheme
public import TauCeti.Geometry.Hodge.WeightOne.AbelianScheme
public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.Cohomological
public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.Homological
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.Geometry.Hodge.SelfDuality

/-!
# Polarizations of the Hodge structures of a complex abelian scheme

Let `A` be an abelian scheme over `Spec ℂ` with period lattice `Λ`, and let `E` be the integral form
on `Λ` of an ample line bundle on `A`. Since `E` is a Riemann form
(`TauCeti.AlgebraicGeometry.AbelianScheme.isRiemannForm_lineBundleForm`), the form `-E` polarizes
the homological Hodge structure of `A` on `Λ`, and a positive multiple of its dual form polarizes
the cohomological Hodge structure on `Hom(Λ, ℤ)`. Every abelian variety carries an ample line
bundle, so both Hodge structures are polarizable for every complex abelian scheme.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.homologicalPolarization`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.cohomologicalPolarization`: the polarizations defined by
  an ample line bundle.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.isPolarizable_homologicalHodgeStructure`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.isPolarizable_cohomologicalHodgeStructure`: the Hodge
  structures of a complex abelian scheme are polarizable.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§2.1, 4.1.
* D. Mumford, *Abelian Varieties*, §§1–3, 6.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology AlmostComplexStructure

variable (A : AbelianScheme (Spec (.of ℂ))) {Λℂ : Type*} [AddCommGroup Λℂ] [Module ℂ Λℂ]
  {ιℂ : A.periodLattice →ₗ[ℤ] Λℂ} (hℂ : IsBaseChange ℂ ιℂ)

/-- The homological Hodge structure is that of the complex torus `ℂᵍ / Λ`. -/
private theorem homologicalHodgeStructure_eq_homological :
    A.homologicalHodgeStructure hℂ =
      RiemannForm.homological (ComplexTorus.almostComplexStructure A.periodLattice) hℂ := by
  rw [homologicalHodgeStructure_def, IsUniformization.homologicalHodgeStructure_def,
    IsUniformization.almostComplexStructure_def]

/-- The cohomological Hodge structure is that of the complex torus `ℂᵍ / Λ`. -/
private theorem cohomologicalHodgeStructure_eq_cohomological :
    A.cohomologicalHodgeStructure hℂ =
      RiemannForm.cohomological (ComplexTorus.almostComplexStructure A.periodLattice) hℂ := by
  rw [cohomologicalHodgeStructure_def, IsUniformization.cohomologicalHodgeStructure_def,
    IsUniformization.almostComplexStructure_def]

variable {A} {N : InvertibleSheaf A.toOver.left} (hN : (LineBundleClass.mk N).IsAmple)

include hN in
/-- **An ample line bundle polarizes the homological Hodge structure**: for the form `E` of an ample
line bundle, `-E` polarizes the Hodge structure of weight `-1` on the period lattice. -/
theorem isPolarization_homologicalHodgeStructure :
    Hodge.IsPolarization hℂ (A.homologicalHodgeStructure hℂ) (-A.lineBundleForm N.obj) := by
  rw [homologicalHodgeStructure_eq_homological]
  exact (A.isRiemannForm_lineBundleForm hN).isPolarization_homological hℂ

/-- The polarization of the homological Hodge structure of a complex abelian scheme defined by an
ample line bundle: the negative of its form. -/
noncomputable def homologicalPolarization :
    Hodge.Polarization hℂ (A.homologicalHodgeStructure hℂ) where
  Qint := -A.lineBundleForm N.obj
  isPolarization := isPolarization_homologicalHodgeStructure hℂ hN

/-- The integral form of the homological polarization of an ample line bundle. -/
@[simp]
theorem homologicalPolarization_Qint :
    (homologicalPolarization hℂ hN).Qint = -A.lineBundleForm N.obj := (rfl)

/-- **An ample line bundle polarizes the cohomological Hodge structure**: for the form `E` of an
ample line bundle and a positive integer `a` that kills the cokernel of `Λ → Hom(Λ, ℤ)`, the form
`a (-E)^∨` polarizes the Hodge structure of weight one on `Hom(Λ, ℤ)`. -/
theorem isPolarization_cohomologicalHodgeStructure {a : ℤ}
    (ha : ∀ η : Module.Dual ℤ A.periodLattice,
      a • η ∈ LinearMap.range (A.lineBundleForm N.obj)) (ha0 : 0 < a) :
    Hodge.IsPolarization (Hodge.isBaseChange_dualLatticeMap hℂ) (A.cohomologicalHodgeStructure hℂ)
      ((-A.lineBundleForm N.obj).scaledDualForm (A.isRiemannForm_lineBundleForm hN).injective_neg a
        ((A.lineBundleForm N.obj).smul_mem_range_neg a ha)) := by
  rw [cohomologicalHodgeStructure_eq_cohomological]
  exact (A.isRiemannForm_lineBundleForm hN).isPolarization_cohomological hℂ ha ha0

/-- The polarization of the cohomological Hodge structure of a complex abelian scheme defined by an
ample line bundle and a positive integer `a` that kills the cokernel of its form. -/
noncomputable def cohomologicalPolarization {a : ℤ}
    (ha : ∀ η : Module.Dual ℤ A.periodLattice,
      a • η ∈ LinearMap.range (A.lineBundleForm N.obj)) (ha0 : 0 < a) :
    Hodge.Polarization (Hodge.isBaseChange_dualLatticeMap hℂ)
      (A.cohomologicalHodgeStructure hℂ) where
  Qint := (-A.lineBundleForm N.obj).scaledDualForm
    (A.isRiemannForm_lineBundleForm hN).injective_neg a
    ((A.lineBundleForm N.obj).smul_mem_range_neg a ha)
  isPolarization := isPolarization_cohomologicalHodgeStructure hℂ hN ha ha0

/-- The integral form of the cohomological polarization of an ample line bundle. -/
@[simp]
theorem cohomologicalPolarization_Qint {a : ℤ}
    (ha : ∀ η : Module.Dual ℤ A.periodLattice,
      a • η ∈ LinearMap.range (A.lineBundleForm N.obj)) (ha0 : 0 < a) :
    (cohomologicalPolarization hℂ hN ha ha0).Qint =
      (-A.lineBundleForm N.obj).scaledDualForm (A.isRiemannForm_lineBundleForm hN).injective_neg a
        ((A.lineBundleForm N.obj).smul_mem_range_neg a ha) := (rfl)

variable (A)

/-- **The homological Hodge structure of a complex abelian scheme is polarizable.** -/
theorem isPolarizable_homologicalHodgeStructure :
    Hodge.IsPolarizable hℂ (A.homologicalHodgeStructure hℂ) := by
  obtain ⟨c, hc⟩ : ∃ c : LineBundleClass A.toOver.left, c.IsAmple :=
    A.toAbelianVariety.exists_isAmple
  obtain ⟨N, rfl⟩ := LineBundleClass.mk_surjective c
  exact (homologicalPolarization hℂ hc).isPolarizable

/-- **The cohomological Hodge structure of a complex abelian scheme is polarizable.** -/
theorem isPolarizable_cohomologicalHodgeStructure :
    Hodge.IsPolarizable (Hodge.isBaseChange_dualLatticeMap hℂ)
      (A.cohomologicalHodgeStructure hℂ) := by
  have h := A.isPolarizable_homologicalHodgeStructure hℂ
  rw [homologicalHodgeStructure_eq_homological] at h
  rw [cohomologicalHodgeStructure_eq_cohomological, RiemannForm.cohomological_def]
  -- The weight of the dual, `-(-1)`, is `1` by evaluation.
  exact h.dual

end TauCeti.AlgebraicGeometry.AbelianScheme

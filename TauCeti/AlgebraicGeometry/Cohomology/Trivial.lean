/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Cohomology of the trivial line bundle and the structure sheaf

The trivial line bundle is constructed as the free sheaf on one generator. This file records the
canonical base-linear comparison between its cohomology and the cohomology of the structure sheaf,
and shows that on a nonempty scheme `H⁰(X, 𝒪_X)` has rank one over the global functions
(`AlgebraicGeometry.Scheme.Modules.finrank_globalSections_cohomology_zero_trivial_eq_one`).

Over a base ring `R`, `H⁰(X, 𝒪_X)` is identified with the ring of global functions as an
`R`-module (`AlgebraicGeometry.Scheme.Modules.trivialCohomologyZeroBaseLinearEquiv`). Over a
field `k` it therefore has dimension one exactly when every global function is a constant
(`TauCeti.AlgebraicGeometry.finrank_cohomology_zero_trivial_eq_one_iff_bijective`).
If `X ⟶ Spec R` is scheme-theoretically dominant, for instance if it has a section, `R` acts
faithfully on `H⁰(X, L)` for every trivial line bundle `L`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.faithfulSMul_cohomology_zero_of_mk_eq_one`).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- The cohomology of the trivial line bundle is base-linearly equivalent to that of the structure
sheaf. -/
def _root_.AlgebraicGeometry.Scheme.Modules.trivialCohomologyBaseLinearEquiv (i : ℕ) :
    let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
    Cohomology (InvertibleSheaf.trivial X).obj i ≃ₗ[R]
      Cohomology M i := by
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  exact
    cohomologyBaseLinearEquivOfIso R (M := (InvertibleSheaf.trivial X).obj)
      (N := M)
      (InvertibleSheaf.trivialObjIsoUnit X) i

@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.trivialCohomologyBaseLinearEquiv_apply (i : ℕ)
    (x : Cohomology (InvertibleSheaf.trivial X).obj i) :
    trivialCohomologyBaseLinearEquiv R X i x =
      cohomologyMapBaseLinear R X (InvertibleSheaf.trivialObjIsoUnit X).hom i x := by
  dsimp [trivialCohomologyBaseLinearEquiv]
  exact cohomologyBaseLinearEquivOfIso_apply R _ i x

@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.trivialCohomologyBaseLinearEquiv_symm_apply (i : ℕ)
    (x : Cohomology (SheafOfModules.unit X.ringCatSheaf : X.Modules) i) :
    (trivialCohomologyBaseLinearEquiv R X i).symm x =
      cohomologyMapBaseLinear R X (InvertibleSheaf.trivialObjIsoUnit X).inv i x := by
  dsimp [trivialCohomologyBaseLinearEquiv]
  exact cohomologyBaseLinearEquivOfIso_symm_apply R _ i x

/-- `H⁰(X, 𝒪_X)` is the ring of global functions, as modules over the base ring: the comparison
with the structure sheaf, followed by `H⁰ = Γ` and the identification of the sections of the
structure sheaf with the global functions. -/
def _root_.AlgebraicGeometry.Scheme.Modules.trivialCohomologyZeroBaseLinearEquiv :
    letI : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (.op ⊤)).hom.toAlgebra
    Cohomology (InvertibleSheaf.trivial X).obj 0 ≃ₗ[R] Γ(X, ⊤) :=
  (trivialCohomologyBaseLinearEquiv R X 0).trans
    ((cohomologyZeroBaseLinearEquiv R X _).trans (structureSheafSectionsBaseLinearEquiv R X))

/-- The comparison sends a cohomology class to the corresponding section of the structure
sheaf. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.trivialCohomologyZeroBaseLinearEquiv_apply
    (x : Cohomology (InvertibleSheaf.trivial X).obj 0) :
    trivialCohomologyZeroBaseLinearEquiv R X x =
      cohomologyZeroBaseLinearEquiv R X (SheafOfModules.unit X.ringCatSheaf)
        (trivialCohomologyBaseLinearEquiv R X 0 x) := by
  simp only [trivialCohomologyZeroBaseLinearEquiv, LinearEquiv.trans_apply,
    structureSheafSectionsBaseLinearEquiv_apply]
  rfl

/-- The inverse comparison sends a global function to its cohomology class in the trivial
line bundle. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.trivialCohomologyZeroBaseLinearEquiv_symm_apply
    (s : Γ(X, ⊤)) :
    (trivialCohomologyZeroBaseLinearEquiv R X).symm s =
      (trivialCohomologyBaseLinearEquiv R X 0).symm
        ((cohomologyZeroBaseLinearEquiv R X (SheafOfModules.unit X.ringCatSheaf)).symm s) := by
  simp only [trivialCohomologyZeroBaseLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    structureSheafSectionsBaseLinearEquiv_symm_apply]

variable {R X} in
/-- If `X ⟶ Spec R` is scheme-theoretically dominant, for instance if it has a section, then `R`
acts faithfully on the global sections of a trivial line bundle on `X`. -/
theorem InvertibleSheaf.faithfulSMul_cohomology_zero_of_mk_eq_one
    [IsSchemeTheoreticallyDominant (X ↘ Spec (.of R))] (L : InvertibleSheaf X)
    (hL : LineBundleClass.mk L = 1) : FaithfulSMul R (Cohomology L.obj 0) := by
  obtain ⟨i⟩ := LineBundleClass.mk_eq_mk_iff.mp (hL.trans LineBundleClass.mk_trivial.symm)
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (.op ⊤)).hom.toAlgebra
  have hinj : Function.Injective (baseRingToGlobalSections R X) := by
    refine (funext (baseRingToGlobalSections_apply R X) : _ = _ ∘ _) ▸ ?_
    exact ((isSchemeTheoreticallyDominant_iff_appTop_injective _).1 ‹_›).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).injective
  have : FaithfulSMul R Γ(X, ⊤) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rwa [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app_top])
  exact .of_injective (cohomologyBaseLinearEquivOfIso R i 0 ≪≫ₗ
    trivialCohomologyZeroBaseLinearEquiv R X).symm (LinearEquiv.injective _)

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

/-- On a nonempty scheme, `H⁰(X, 𝒪_X)` is free of rank one over the ring `Γ(X, 𝒪_X)` of global
functions: it is identified with `Γ(X, 𝒪_X)` itself. -/
@[simp]
theorem finrank_globalSections_cohomology_zero_trivial_eq_one {X : Scheme.{u}} [Nonempty X] :
    Module.finrank Γ(X, ⊤) (Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 := by
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let e : (InvertibleSheaf.trivial X).obj ≅ M :=
    eqToIso (InvertibleSheaf.trivial_obj X) ≪≫ TauCeti.SheafOfModules.freePUnitIsoUnit _
  let f : Cohomology (InvertibleSheaf.trivial X).obj 0 ≃ₗ[Γ(X, ⊤)] Cohomology M 0 :=
    .ofLinearMap (cohomologyMapLinear e.hom 0) (cohomologyMapLinear e.inv 0)
      (by rw [← cohomologyMapLinear_comp, e.inv_hom_id, cohomologyMapLinear_id])
      (by rw [← cohomologyMapLinear_comp, e.hom_inv_id, cohomologyMapLinear_id])
  rw [f.finrank_eq, (cohomologyZeroLinearEquiv M).finrank_eq]
  -- The global sections of the structure sheaf, as a module over the global functions, are the
  -- global functions acting on themselves.
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  have : Nontrivial Γ(X, ⊤) := X.component_nontrivial ⊤
  exact Module.finrank_self Γ(X, ⊤)

/-- On a nonempty scheme over a field `k`, finite-dimensional `H⁰(X, 𝒪_X)` has positive
dimension over `k`. -/
theorem finrank_cohomology_zero_trivial_pos (k : Type u) [Field k] {X : Scheme.{u}} [Nonempty X]
    [X.Over (Spec (.of k))] [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0)] :
    0 < Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) := by
  have : Nontrivial (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Module.nontrivial_of_finrank_pos (R := Γ(X, ⊤)) (by simp)
  exact Module.finrank_pos

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules
open Module (finrank)

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- `H⁰(X, 𝒪_X)` has dimension one over the field `k` exactly when every global function on `X`
is a constant: the map `k → Γ(X, 𝒪_X)` is bijective. -/
theorem finrank_cohomology_zero_trivial_eq_one_iff_bijective :
    finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 ↔
      Function.Bijective (baseRingToGlobalSections k X) := by
  let _ : Algebra k Γ(X, ⊤) := ((X.baseRingToStructurePresheaf k).app (.op ⊤)).hom.toAlgebra
  rw [(trivialCohomologyZeroBaseLinearEquiv k X).finrank_eq,
    Algebra.finrank_eq_one_iff_bijective_algebraMap, RingHom.algebraMap_toAlgebra,
    Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.hom_ofHom]

/-- If every global function on a nonempty scheme over a field is constant, then
`H⁰(X, 𝒪_X)` has dimension one over the field. -/
theorem finrank_cohomology_zero_trivial_eq_one_of_surjective [Nonempty X]
    (hφ : Function.Surjective (baseRingToGlobalSections k X)) :
    finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 :=
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  (finrank_cohomology_zero_trivial_eq_one_iff_bijective k).mpr
    ⟨(baseRingToGlobalSections k X).injective, hφ⟩

end TauCeti.AlgebraicGeometry

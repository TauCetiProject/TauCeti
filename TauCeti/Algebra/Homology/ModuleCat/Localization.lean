/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Localization
import TauCeti.Algebra.Homology.ModuleCat.Exact
import TauCeti.Algebra.Module.LocalizedModule.Exact

/-!
# Homology commutes with localization

Let `A` be a commutative ring and `U` a submonoid of `A`. A chain map `φ : X ⟶ Y` of complexes of
`A`-modules which is a localization at `U` in every degree (each `φ.f i` is `IsLocalizedModule U`)
induces a localization at `U` on homology in every degree
(`HomologicalComplex.isLocalizedModule_homologyMap`). This is the exactness of localization: the
five lemma for localizations (`IsLocalizedModule.of_exact`) applied to the exact sequence
`0 → Zₙ → Xₙ → X_{next n}` shows that `φ` is a localization on cycles, and applied to the exact
sequence `X_{prev n} → Zₙ → Hₙ → 0` that it is a localization on homology. The same statement
for the homology of a single square-zero endomorphism is `LinearMap.isLocalizedModule_homologyMap`.

For a localization `B` of `A` at `U`, the unit `K ⟶ B ⊗_A K` of extension and restriction of
scalars on complexes is such a chain map
(`HomologicalComplex.isLocalizedModule_extendRestrictScalarsAdj_unit_app_f`).
-/

public section

open CategoryTheory

namespace HomologicalComplex

section

variable {A : Type*} [CommRing A] (U : Submonoid A) {ι : Type*} {c : ComplexShape ι}
  {X Y : HomologicalComplex (ModuleCat A) c}

/-- **Homology commutes with localization.** A chain map of complexes of modules which is a
localization at `U` in every degree is a localization at `U` on homology in every degree. -/
theorem isLocalizedModule_homologyMap (φ : X ⟶ Y) (hφ : ∀ i, IsLocalizedModule U (φ.f i).hom)
    (n : ι) : IsLocalizedModule U (homologyMap φ n).hom := by
  let o : PUnit.{1} →ₗ[A] PUnit.{1} := 0
  have : IsLocalizedModule U o := IsLocalizedModule.of_subsingleton U o
  -- The five lemma for `0 → Zₙ → Xₙ → X_{next n}` gives the localization on cycles.
  have : IsLocalizedModule U (cyclesMap φ n).hom := by
    refine IsLocalizedModule.of_exact U (f₁ := o) (f₂ := (0 : PUnit.{1} →ₗ[A] X.cycles n))
      (g₁ := o) (g₂ := (0 : PUnit.{1} →ₗ[A] Y.cycles n)) (i₁ := o) (i₂ := o)
      (i₄ := (φ.f n).hom) (i₅ := (φ.f (c.next n)).hom) (Subsingleton.elim _ _)
      (LinearMap.ext fun _ ↦ by simp) ?_ ?_ ?_ ?_ (X.moduleCat_exact_iCycles_d rfl) ?_ ?_
      (Y.moduleCat_exact_iCycles_d rfl)
    · rw [← ModuleCat.hom_comp, cyclesMap_i, ModuleCat.hom_comp]
    · rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, Hom.comm]
    · exact fun _ ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ LinearMap.zero_apply _⟩
    · exact (LinearMap.exact_zero_iff_injective _ _).2 (X.moduleCat_iCycles_injective n)
    · exact fun _ ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ LinearMap.zero_apply _⟩
    · exact (LinearMap.exact_zero_iff_injective _ _).2 (Y.moduleCat_iCycles_injective n)
  -- The five lemma for `X_{prev n} → Zₙ → Hₙ → 0` gives the localization on homology.
  refine IsLocalizedModule.of_exact U (f₁ := (X.toCycles (c.prev n) n).hom)
    (f₃ := (0 : X.homology n →ₗ[A] PUnit.{1})) (f₄ := o) (g₁ := (Y.toCycles (c.prev n) n).hom)
    (g₃ := (0 : Y.homology n →ₗ[A] PUnit.{1})) (g₄ := o) (i₁ := (φ.f (c.prev n)).hom)
    (i₂ := (cyclesMap φ n).hom) (i₄ := o) (i₅ := o) ?_ ?_ (LinearMap.ext fun _ ↦ by simp)
    (Subsingleton.elim _ _)
    (X.moduleCat_exact_toCycles_homologyπ rfl) ?_ ?_ (Y.moduleCat_exact_toCycles_homologyπ rfl)
    ?_ ?_
  · rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, toCycles_cyclesMap]
  · rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, homologyπ_naturality]
  · exact (LinearMap.exact_zero_iff_surjective _ _).2 (X.moduleCat_homologyπ_surjective n)
  · exact fun _ ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩
  · exact (LinearMap.exact_zero_iff_surjective _ _).2 (Y.moduleCat_homologyπ_surjective n)
  · exact fun _ ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩

end

section ExtendScalars

universe u v w

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] (U : Submonoid A)
  [IsLocalization U B] {ι : Type*} {c : ComplexShape ι}

/-- For a localization `B` of `A` at `U`, the unit `K ⟶ B ⊗_A K` of extension and restriction of
scalars on complexes is the localization at `U` in every degree. -/
theorem isLocalizedModule_extendRestrictScalarsAdj_unit_app_f
    (K : HomologicalComplex (ModuleCat.{max w v} A) c) (i : ι) :
    IsLocalizedModule U
      ((((ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).mapHomologicalComplex c).unit.app
        K).f i).hom := by
  rw [Adjunction.mapHomologicalComplex_unit_app_f]
  exact ModuleCat.isLocalizedModule_extendRestrictScalarsAdj_unit_app.{u, v, w} U (K.X i)

end ExtendScalars

end HomologicalComplex

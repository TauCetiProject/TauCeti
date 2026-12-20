/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-!
# Changing scalar structures on sections

Transport maps between section algebras to the scalar structures induced by the
structure presheaves of the two schemes.
-/

public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

universe u

variable (R : Type u) [CommRing R]

/-- The algebra of sections uses the scalar map from the structure presheaf. -/
lemma algebraMap_sections_eq_baseRingToStructurePresheaf (X : Scheme.{u})
    [X.Over (Spec (.of R))] (U : X.Opens) :
    letI := (X ↘ Spec (.of R)).sectionsAlgebra U
    algebraMap R Γ(X, U) = ((X.baseRingToStructurePresheaf R).app (op U)).hom := by
  simp only [Scheme.Hom.algebraMap_sections, baseRingToStructurePresheaf_app_eq_appLE]

/-- Use a map of section algebras with the scalar structures from the structure presheaf.
These are defined through the structure presheaf and agree by
`Scheme.baseRingToStructurePresheaf_app_eq_appLE`. -/
def sectionsAlgHomOfOver {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    {U : X.Opens} {V : Y.Opens}
    (f : letI := (X ↘ Spec (.of R)).sectionsAlgebra U
         letI := (Y ↘ Spec (.of R)).sectionsAlgebra V
         Γ(X, U) →ₐ[R] Γ(Y, V)) :
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI : Algebra R Γ(Y, V) := ((Y.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
    Γ(X, U) →ₐ[R] Γ(Y, V) :=
  letI := (X ↘ Spec (.of R)).sectionsAlgebra U
  letI := (Y ↘ Spec (.of R)).sectionsAlgebra V
  let g := f.toRingHom
  have hc := f.commutes
  letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  letI : Algebra R Γ(Y, V) := ((Y.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
  { toRingHom := g
    commutes' r := by
      have h := hc r
      simp only [algebraMap_sections_eq_baseRingToStructurePresheaf] at h
      simpa only [RingHom.algebraMap_toAlgebra]
        using! h }

/-- Changing the description of the scalar structures leaves the map on functions unchanged. -/
@[simp]
lemma sectionsAlgHomOfOver_apply {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))]
    {U : X.Opens} {V : Y.Opens}
    (f : letI := (X ↘ Spec (.of R)).sectionsAlgebra U
         letI := (Y ↘ Spec (.of R)).sectionsAlgebra V
         Γ(X, U) →ₐ[R] Γ(Y, V)) (x : Γ(X, U)) :
    letI := (X ↘ Spec (.of R)).sectionsAlgebra U
    letI := (Y ↘ Spec (.of R)).sectionsAlgebra V
    let y := f x
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI : Algebra R Γ(Y, V) := ((Y.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
    sectionsAlgHomOfOver R (X := X) (Y := Y) (U := U) (V := V) f x = y := by
  rfl

end AlgebraicGeometry.Scheme

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import TauCeti.CategoryTheory.Adjunction.Linear
public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.Algebra.Homology.LinearHomComplex.Basic

/-!
# Adjunction on Hom complexes

A linear adjunction gives an isomorphism between the linear Hom complexes
`Hom(F K, L)` and `Hom(K, G L)`, where the functors act termwise. The isomorphism
transposes every component of a cochain and is natural in both complexes.
-/

public section

open CategoryTheory CochainComplex CochainComplex.HomComplex TauCeti

namespace CategoryTheory.Adjunction

universe u₁ u₂ v

variable (R : Type*) [Ring R] {C : Type u₁} {D : Type u₂} [Category.{v} C] [Category.{v} D]
  [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Linear R] (adj : F ⊣ G)

local notation "Gℤ" => @Functor.mapHomologicalComplex ℤ D C _ _ _ _ G
  (@Functor.preservesZeroMorphisms_of_additive D C _ _ _ _ G adj.right_adjoint_additive)
  (ComplexShape.up ℤ)

/-- Degreewise linear transposition along the adjunction. -/
def cochainLinearEquiv (K : CochainComplex C ℤ) (L : CochainComplex D ℤ) (n : ℤ) :
    Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n ≃ₗ[R]
      Cochain K ((Gℤ).obj L) n :=
  LinearEquiv.piCongrRight fun t : Triplet n ↦ adj.homLinearEquiv R (K.X t.p) (L.X t.q)

/-- Degreewise transposition is composition with the unit after applying the right adjoint. -/
theorem cochainLinearEquiv_apply_eq_comp {K : CochainComplex C ℤ}
    {L : CochainComplex D ℤ} {n : ℤ}
    (z : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI := adj.right_adjoint_additive
    adj.cochainLinearEquiv R K L n z =
      (Cochain.ofHom ((adj.mapHomologicalComplex (.up ℤ)).unit.app K)).comp
        (z.map G) (zero_add n) := by
  let := adj.right_adjoint_additive
  ext p q hpq
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.map_v,
    adj.mapHomologicalComplex_unit_app_f]
  exact (LinearEquiv.piCongrRight_apply
    (fun t : Triplet n ↦ adj.homLinearEquiv R (K.X t.p) (L.X t.q)) z ⟨p, q, hpq⟩).trans
      ((adj.homLinearEquiv_apply R _ _ _).trans (adj.homEquiv_unit _ _ _))

/-- A linear adjunction induces an isomorphism of Hom complexes by transposing each component
of a cochain. -/
def linearHomComplexIso (K : CochainComplex C ℤ) (L : CochainComplex D ℤ) :
    linearHomComplex R ((F.mapHomologicalComplex (.up ℤ)).obj K) L ≅
      linearHomComplex R K ((Gℤ).obj L) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (adj.cochainLinearEquiv R K L n).toModuleIso) (by
      intro n m _
      refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
      rw [linearHomComplex_d_hom_apply, linearHomComplex_d_hom_apply]
      simp only [adj.cochainLinearEquiv_apply_eq_comp R, δ_ofHom_comp, δ_map])

/-- The isomorphism of Hom complexes acts by the original adjunction on each component. -/
@[simp]
theorem linearHomComplexIso_hom_f_v (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)
    {n : ℤ} (z : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n)
    (p q : ℤ) (hpq : p + n = q) :
    (dsimp% only [linearHomComplex_X]
      (((adj.linearHomComplexIso R K L).hom.f n).hom z).v p q hpq) =
      adj.homEquiv (K.X p) (L.X q) (z.v p q hpq) := by
  simp only [linearHomComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.piCongrRight_apply
    (fun t : Triplet n ↦ adj.homLinearEquiv R (K.X t.p) (L.X t.q)) z ⟨p, q, hpq⟩).trans
      (adj.homLinearEquiv_apply R _ _ _)

/-- The inverse isomorphism acts by inverse transposition on each component. -/
@[simp]
theorem linearHomComplexIso_inv_f_v (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)
    {n : ℤ} (z : Cochain K ((Gℤ).obj L) n)
    (p q : ℤ) (hpq : p + n = q) :
    (dsimp% only [linearHomComplex_X]
      (((adj.linearHomComplexIso R K L).inv.f n).hom z).v p q hpq) =
      (adj.homEquiv (K.X p) (L.X q)).symm (z.v p q hpq) := by
  simp only [linearHomComplexIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.piCongrRight_apply
    (fun t : Triplet n ↦ (adj.homLinearEquiv R (K.X t.p) (L.X t.q)).symm) z ⟨p, q, hpq⟩).trans
      (adj.homLinearEquiv_symm_apply R _ _ _)

/-- Transposition takes precomposition by a termwise image to precomposition by the original
cochain map. -/
@[reassoc]
theorem linearHomComplexIso_naturality_left {K K' : CochainComplex C ℤ} (f : K ⟶ K')
    (L : CochainComplex D ℤ) :
    linearHomComplexPrecomp R ((F.mapHomologicalComplex (.up ℤ)).map f) L ≫
        (adj.linearHomComplexIso R K L).hom =
      (adj.linearHomComplexIso R K' L).hom ≫
        linearHomComplexPrecomp R f ((Gℤ).obj L) := by
  ext n : 2
  apply LinearMap.ext
  intro z
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [linearHomComplexPrecomp_f_apply, linearHomComplexPrecomp_f_apply]
  rw [adj.linearHomComplexIso_hom_f_v R]
  simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    Functor.mapHomologicalComplex_map_f, adj.homEquiv_naturality_left]
  rw [adj.linearHomComplexIso_hom_f_v R]

/-- Transposition takes postcomposition by a cochain map to postcomposition by its termwise
image. -/
@[reassoc]
theorem linearHomComplexIso_naturality_right (K : CochainComplex C ℤ)
    {L L' : CochainComplex D ℤ} (g : L ⟶ L') :
    linearHomComplexPostcomp R ((F.mapHomologicalComplex (.up ℤ)).obj K) g ≫
        (adj.linearHomComplexIso R K L').hom =
      (adj.linearHomComplexIso R K L).hom ≫
        linearHomComplexPostcomp R K ((Gℤ).map g) := by
  ext n : 2
  apply LinearMap.ext
  intro z
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [linearHomComplexPostcomp_f_apply, linearHomComplexPostcomp_f_apply]
  rw [adj.linearHomComplexIso_hom_f_v R]
  simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    Functor.mapHomologicalComplex_map_f, adj.homEquiv_naturality_right]
  rw [adj.linearHomComplexIso_hom_f_v R]

end CategoryTheory.Adjunction

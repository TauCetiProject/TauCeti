/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Adjunction.Linear
import TauCeti.Algebra.Homology.Adjunction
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
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] [G.Linear R] (adj : F ⊣ G)

private def cochainLinearEquiv (K : CochainComplex C ℤ) (L : CochainComplex D ℤ) (n : ℤ) :
    Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n ≃ₗ[R]
      Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun z := Cochain.mk fun p q hpq ↦ adj.homLinearEquiv R (K.X p) (L.X q) (z.v p q hpq)
  invFun z := Cochain.mk fun p q hpq ↦ (adj.homLinearEquiv R (K.X p) (L.X q)).symm (z.v p q hpq)
  left_inv z := by ext; simp
  right_inv z := by ext; simp
  map_add' z z' := by
    ext p q hpq
    simp
  map_smul' r z := by
    ext p q hpq
    simp only [Cochain.mk_v, Cochain.smul_v, map_smul, RingHom.id_apply]

private theorem cochainLinearEquiv_apply_eq_comp {K : CochainComplex C ℤ}
    {L : CochainComplex D ℤ} {n : ℤ}
    (z : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    adj.cochainLinearEquiv R K L n z =
      (Cochain.ofHom ((adj.mapHomologicalComplex (.up ℤ)).unit.app K)).comp
        (z.map G) (zero_add n) := by
  ext p q hpq
  simp [cochainLinearEquiv, Cochain.comp_v _ _ (zero_add n) p p q (add_zero p) hpq,
    adj.homEquiv_unit]

/-- A linear adjunction induces an isomorphism of Hom complexes by transposing each component
of a cochain. -/
def linearHomComplexIso (K : CochainComplex C ℤ) (L : CochainComplex D ℤ) :
    linearHomComplex R ((F.mapHomologicalComplex (.up ℤ)).obj K) L ≅
      linearHomComplex R K ((G.mapHomologicalComplex (.up ℤ)).obj L) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (adj.cochainLinearEquiv R K L n).toModuleIso) (by
      intro n m _
      refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
      -- The component isomorphisms are the cochain equivalences, bundled as module maps.
      change δ n m (adj.cochainLinearEquiv R K L n z) =
        adj.cochainLinearEquiv R K L m (δ n m z)
      simp only [adj.cochainLinearEquiv_apply_eq_comp R, δ_ofHom_comp, δ_map])

/-- The isomorphism of Hom complexes acts by the original adjunction on each component. -/
@[simp]
theorem linearHomComplexIso_hom_f_v (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)
    {n : ℤ} (z : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n)
    (p q : ℤ) (hpq : p + n = q) :
    (dsimp% only [linearHomComplex_X]
      (((adj.linearHomComplexIso R K L).hom.f n).hom z).v p q hpq) =
      adj.homEquiv (K.X p) (L.X q) (z.v p q hpq) := by
  -- Evaluate the module isomorphism underlying the component of the complex isomorphism.
  change (adj.cochainLinearEquiv R K L n z).v p q hpq = _
  simp [cochainLinearEquiv]

/-- The inverse isomorphism acts by inverse transposition on each component. -/
@[simp]
theorem linearHomComplexIso_inv_f_v (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)
    {n : ℤ} (z : Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj L) n)
    (p q : ℤ) (hpq : p + n = q) :
    (dsimp% only [linearHomComplex_X]
      (((adj.linearHomComplexIso R K L).inv.f n).hom z).v p q hpq) =
      (adj.homEquiv (K.X p) (L.X q)).symm (z.v p q hpq) := by
  -- The inverse component is the inverse of the bundled cochain equivalence.
  change ((adj.cochainLinearEquiv R K L n).symm z).v p q hpq = _
  simp [cochainLinearEquiv]

/-- Transposition takes precomposition by a termwise image to precomposition by the original
cochain map. -/
@[reassoc]
theorem linearHomComplexIso_naturality_left {K K' : CochainComplex C ℤ} (f : K ⟶ K')
    (L : CochainComplex D ℤ) :
    linearHomComplexPrecomp R ((F.mapHomologicalComplex (.up ℤ)).map f) L ≫
        (adj.linearHomComplexIso R K L).hom =
      (adj.linearHomComplexIso R K' L).hom ≫
        linearHomComplexPrecomp R f ((G.mapHomologicalComplex (.up ℤ)).obj L) := by
  ext n : 2
  apply LinearMap.ext
  intro z
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [linearHomComplexPrecomp_f_apply, linearHomComplexPrecomp_f_apply]
  rw [adj.linearHomComplexIso_hom_f_v R]
  simp only [Cochain.comp_v _ _ (zero_add n) p p q (add_zero p) hpq, Cochain.ofHom_v,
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
        linearHomComplexPostcomp R K ((G.mapHomologicalComplex (.up ℤ)).map g) := by
  ext n : 2
  apply LinearMap.ext
  intro z
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [linearHomComplexPostcomp_f_apply, linearHomComplexPostcomp_f_apply]
  rw [adj.linearHomComplexIso_hom_f_v R]
  simp only [Cochain.comp_v _ _ (add_zero n) p q q hpq (add_zero q), Cochain.ofHom_v,
    Functor.mapHomologicalComplex_map_f, adj.homEquiv_naturality_right]
  rw [adj.linearHomComplexIso_hom_f_v R]

end CategoryTheory.Adjunction

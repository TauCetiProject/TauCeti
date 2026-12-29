/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import TauCeti.Algebra.Homology.LinearHomComplex.Basic

/-!
# Adjunction on Hom complexes

An additive adjunction gives an isomorphism between the integral Hom complexes
`Hom(F K, L)` and `Hom(K, G L)`, where the functors act termwise. The isomorphism
transposes every component of a cochain and is natural in both complexes.
-/

public section

open CategoryTheory CochainComplex CochainComplex.HomComplex TauCeti

namespace CategoryTheory.Adjunction

universe u₁ u₂ v

variable {C : Type u₁} {D : Type u₂} [Category.{v} C] [Category.{v} D]
  [Preadditive C] [Preadditive D] {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  (adj : F ⊣ G)

private def cochainAddEquiv (K : CochainComplex C ℤ) (L : CochainComplex D ℤ) (n : ℤ) :
    Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n ≃+
      Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun z := Cochain.mk fun p q hpq ↦ adj.homEquiv (K.X p) (L.X q) (z.v p q hpq)
  invFun z := Cochain.mk fun p q hpq ↦ (adj.homEquiv (K.X p) (L.X q)).symm (z.v p q hpq)
  left_inv z := by ext; simp
  right_inv z := by ext; simp
  map_add' z z' := by
    ext p q hpq
    simp [adj.homAddEquiv_add]

/-- An additive adjunction induces an isomorphism of integral Hom complexes by transposing
each component of a cochain. -/
def linearHomComplexIso (K : CochainComplex C ℤ) (L : CochainComplex D ℤ) :
    linearHomComplex ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L ≅
      linearHomComplex ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (adj.cochainAddEquiv K L n).toIntLinearEquiv.toModuleIso) (by
      intro n m hnm
      have h : n + 1 = m := hnm
      refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
      -- The component isomorphisms are the cochain equivalences, bundled as module maps.
      change δ n m (adj.cochainAddEquiv K L n z) =
        adj.cochainAddEquiv K L m (δ n m z)
      refine Cochain.ext _ _ fun p q hpq ↦ ?_
      simp only [cochainAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, Cochain.mk_v,
        δ_v n m h _ p q hpq (q - 1) (p + 1) rfl rfl, adj.homAddEquiv_add,
        Functor.mapHomologicalComplex_obj_d, adj.homEquiv_naturality_right]
      simp only [← adj.homAddEquiv_apply, Units.smul_def, map_zsmul]
      simp only [adj.homAddEquiv_apply, adj.homEquiv_naturality_left])

/-- The isomorphism of Hom complexes acts by the original adjunction on each component. -/
@[simp]
theorem linearHomComplexIso_hom_f_v (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)
    {n : ℤ} (z : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n)
    (p q : ℤ) (hpq : p + n = q) :
    (dsimp% only [linearHomComplex_X]
      (((adj.linearHomComplexIso K L).hom.f n).hom z).v p q hpq) =
      adj.homEquiv (K.X p) (L.X q) (z.v p q hpq) := by
  -- Evaluate the module isomorphism underlying the component of the complex isomorphism.
  change (adj.cochainAddEquiv K L n z).v p q hpq = _
  simp [cochainAddEquiv]

/-- Transposition takes precomposition by a termwise image to precomposition by the original
cochain map. -/
@[reassoc]
theorem linearHomComplexIso_naturality_left {K K' : CochainComplex C ℤ} (f : K ⟶ K')
    (L : CochainComplex D ℤ) :
    linearHomComplexPrecomp ℤ ((F.mapHomologicalComplex (.up ℤ)).map f) L ≫
        (adj.linearHomComplexIso K L).hom =
      (adj.linearHomComplexIso K' L).hom ≫
        linearHomComplexPrecomp ℤ f ((G.mapHomologicalComplex (.up ℤ)).obj L) := by
  ext n : 2
  apply LinearMap.ext
  intro z
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [linearHomComplexPrecomp_f_apply, linearHomComplexPrecomp_f_apply]
  rw [adj.linearHomComplexIso_hom_f_v]
  simp only [Cochain.comp_v _ _ (zero_add n) p p q (add_zero p) hpq, Cochain.ofHom_v,
    Functor.mapHomologicalComplex_map_f, adj.homEquiv_naturality_left]
  rw [adj.linearHomComplexIso_hom_f_v]

/-- Transposition takes postcomposition by a cochain map to postcomposition by its termwise
image. -/
@[reassoc]
theorem linearHomComplexIso_naturality_right (K : CochainComplex C ℤ)
    {L L' : CochainComplex D ℤ} (g : L ⟶ L') :
    linearHomComplexPostcomp ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) g ≫
        (adj.linearHomComplexIso K L').hom =
      (adj.linearHomComplexIso K L).hom ≫
        linearHomComplexPostcomp ℤ K ((G.mapHomologicalComplex (.up ℤ)).map g) := by
  ext n : 2
  apply LinearMap.ext
  intro z
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [linearHomComplexPostcomp_f_apply, linearHomComplexPostcomp_f_apply]
  rw [adj.linearHomComplexIso_hom_f_v]
  simp only [Cochain.comp_v _ _ (add_zero n) p q q hpq (add_zero q), Cochain.ofHom_v,
    Functor.mapHomologicalComplex_map_f, adj.homEquiv_naturality_right]
  rw [adj.linearHomComplexIso_hom_f_v]

end CategoryTheory.Adjunction

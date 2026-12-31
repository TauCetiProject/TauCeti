/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ScalarAction

/-!
# Acyclic resolutions by sheaves of modules compute cohomology linearly

Let `R` be a commutative ring and `0 ⟶ F ⟶ K⁰ ⟶ K¹ ⟶ ⋯` a resolution of a sheaf of `R`-modules on
a site. The cohomology `Hⁿ(V, F)` of the underlying abelian sheaf is an `R`-module
(`CategoryTheory.Sheaf.cohomologyModule`), and so is the cohomology of the complex of sections
`K⁰(V) ⟶ K¹(V) ⟶ ⋯`. The class in `Hⁿ(V, F)` of a section of `Kⁿ` over `V` killed by the
differential is `R`-linear in the section. If the terms `Kʲ` have no cohomology over `V` in positive
degrees, then `Hⁿ(V, F)` is the cohomology of the complex of sections as an `R`-module.

This is the linear form of `CategoryTheory.Sheaf.H'.addEquivHomologyOfResolution`.

## Main declarations

* `CategoryTheory.Sheaf.H'.resolutionClassLinear`: the class in `Hⁿ(V, F)` of a section of `Kⁿ`
  over `V` killed by the differential, as a linear map.
* `CategoryTheory.Sheaf.H'.linearEquivHomologyOfResolution`: the linear equivalence of `Hⁿ(V, F)`
  with the cohomology of the complex of sections over `V` of an acyclic resolution.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.1.2A.
-/

public section

noncomputable section

open CategoryTheory Opposite CochainComplex

universe w w' v u

namespace CategoryTheory.Sheaf.H'

-- `HasSheafify J AddCommGrpCat` is a variable even though instance search finds it on a small site:
-- there it is a compound proof term, which Lean abstracts in the bodies of definitions but not in
-- their types, and comparing the two forms is slow.
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w'} [CommRing R]
  [HasSheafify J AddCommGrpCat.{v}]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  [(sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).PreservesHomology]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
  {F : Sheaf J (ModuleCat.{v} R)} {K : CochainComplex (Sheaf J (ModuleCat.{v} R)) ℕ}
  (ι : F ⟶ K.X 0) [Mono ι] (hι : ι ≫ K.d 0 1 = 0)
  (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact) (hK : ∀ j, K.ExactAt (j + 1)) (V : C)

omit [HasSheafify J AddCommGrpCat.{v}]
  [(sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).PreservesHomology]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] in
/-- Multiplication by `r` on a complex of sheaves of `R`-modules, as an endomorphism of the
underlying complex of abelian sheaves, multiplies sections by `r`. -/
private lemma mapHomologicalComplex_smul_id_f_app (n : ℕ) (r : R) (s : (K.X n).obj.obj (op V)) :
    ((((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex
      (.up ℕ)).map (r • 𝟙 K)).f n).hom.app (op V) s = (r • s : (K.X n).obj.obj (op V)) := by
  rw [Functor.mapHomologicalComplex_map_f]
  -- forgetting the module structures keeps the maps on sections
  change ((r • 𝟙 K).f n).hom.app (op V) s = _
  simp

/-- The class of a multiple of a section is the multiple of its class. -/
private lemma resolutionClass_smul {n : ℕ} (r : R) (s t : (K.X n).obj.obj (op V))
    (hs : (K.d n (n + 1)).hom.app (op V) s = 0) (ht : (K.d n (n + 1)).hom.app (op V) t = 0)
    (hst : r • s = t) :
    resolutionClass (K := ((sheafCompose J
        (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex (.up ℕ)).obj K)
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map ι)
      (map_augmentation_comp_d _ hι) (map_augmentation_exact _ hι') (map_exactAt_succ _ hK) V t ht =
    r • resolutionClass (K := ((sheafCompose J
        (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex (.up ℕ)).obj K)
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map ι)
      (map_augmentation_comp_d _ hι) (map_augmentation_exact _ hι') (map_exactAt_succ _ hK) V s
      hs := by
  let G := sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})
  -- multiplication by `r` is an endomorphism of the resolution
  have hψ : G.map ι ≫ ((G.mapHomologicalComplex (.up ℕ)).map (r • 𝟙 K)).f 0 =
      G.map (r • 𝟙 F) ≫ G.map ι := by
    rw [Functor.mapHomologicalComplex_map_f, ← G.map_comp, ← G.map_comp]
    simp
  have key := cohomologyPresheafFunctor_map_app_resolutionClass (G.map ι)
    (map_augmentation_comp_d G hι) (map_augmentation_exact G hι') (map_exactAt_succ G hK) V
    (G.map ι) (map_augmentation_comp_d G hι) (map_augmentation_exact G hι')
    (map_exactAt_succ G hK) hψ s hs
  have h := (mapHomologicalComplex_smul_id_f_app V n r s).trans hst
  subst h
  exact key.symm.trans (cohomology_smul F n V r _).symm

/-- The class in `Hⁿ(V, F)` of a section of `Kⁿ` over `V` killed by the differential, for a
resolution `0 ⟶ F ⟶ K⁰ ⟶ K¹ ⟶ ⋯` of a sheaf of `R`-modules, as an `R`-linear map. It is
`CategoryTheory.Sheaf.H'.resolutionClass` for the underlying resolution by abelian sheaves
(`CategoryTheory.Sheaf.H'.resolutionClassLinear_apply`). -/
def resolutionClassLinear (n : ℕ) :
    LinearMap.ker ((K.d n (n + 1)).hom.app (op V)).hom →ₗ[R]
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H' n V where
  toFun s := resolutionClass (K := ((sheafCompose J
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex (.up ℕ)).obj K)
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map ι)
    (map_augmentation_comp_d _ hι) (map_augmentation_exact _ hι') (map_exactAt_succ _ hK) V
    s.val s.property
  map_add' s t := resolutionClass_add (K := ((sheafCompose J
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex (.up ℕ)).obj K)
    _ _ _ _ V s.val t.val s.property t.property
  map_smul' r s := resolutionClass_smul ι hι hι' hK V r s.val (r • s).val s.property
    (r • s).property rfl

/-- The linear class map is `CategoryTheory.Sheaf.H'.resolutionClass` for the underlying resolution
by abelian sheaves. -/
theorem resolutionClassLinear_apply {n : ℕ}
    (s : LinearMap.ker ((K.d n (n + 1)).hom.app (op V)).hom) :
    resolutionClassLinear ι hι hι' hK V n s = resolutionClass (K := ((sheafCompose J
        (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex (.up ℕ)).obj K)
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map ι)
      (map_augmentation_comp_d _ hι) (map_augmentation_exact _ hι') (map_exactAt_succ _ hK) V
      s.val s.property :=
  (rfl)

variable (hKV : ∀ j k, Subsingleton
  (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj (K.X j)).H' (k + 1) V))

include hKV in
/-- Every class in `Hⁿ(V, F)` is the class of a section of `Kⁿ` over `V` killed by the
differential, when the terms of the resolution have no cohomology over `V` in positive degrees. -/
theorem resolutionClassLinear_surjective (n : ℕ) :
    Function.Surjective (resolutionClassLinear ι hι hι' hK V n) := fun x ↦ by
  obtain ⟨s, hs, hx⟩ := resolutionClass_surjective _ _ (map_augmentation_exact _ hι')
    (map_exactAt_succ (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})) hK) V hKV x
  exact ⟨⟨s, hs⟩, hx⟩

include hKV in
/-- For a resolution whose terms have no cohomology over `V` in positive degrees, a section of `Kⁿ`
over `V` killed by the differential has zero class exactly when it is in the image of the incoming
differential of the complex of sections over `V`. -/
theorem resolutionClassLinear_eq_zero_iff (n : ℕ)
    (s : LinearMap.ker ((K.d n (n + 1)).hom.app (op V)).hom) :
    resolutionClassLinear ι hι hι' hK V n s = 0 ↔ s.val ∈ LinearMap.range
      ((K.d ((ComplexShape.up ℕ).prev n) n).hom.app (op V)).hom := by
  let G := sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})
  rw [resolutionClassLinear_apply]
  cases n with
  | zero =>
    refine (resolutionClass_zero_eq_zero_iff (K := (G.mapHomologicalComplex (.up ℕ)).obj K) _ _
      (map_augmentation_exact _ hι') (map_exactAt_succ G hK) V _ _).trans ?_
    rw [CochainComplex.prev_nat_zero, K.shape 0 0 (by simp)]
    exact ⟨fun h ↦ ⟨0, (map_zero _).trans h.symm⟩, fun ⟨t, ht⟩ ↦ ht.symm⟩
  | succ n =>
    refine (resolutionClass_succ_eq_zero_iff (K := (G.mapHomologicalComplex (.up ℕ)).obj K) _ _
      (map_augmentation_exact _ hι') (map_exactAt_succ G hK) V hKV _ _).trans ?_
    rw [CochainComplex.prev_nat_succ]
    -- both sides say that the section is a value of the differential `Kⁿ(V) → Kⁿ⁺¹(V)`
    exact Iff.rfl

/-- **Sheaf cohomology from an acyclic resolution by sheaves of modules.** Let
`0 ⟶ F ⟶ K⁰ ⟶ K¹ ⟶ ⋯` be a resolution of a sheaf of `R`-modules whose terms have no cohomology in
positive degrees over an object `V` of the site. Then the `R`-module `Hⁿ(V, F)` is the cohomology in
degree `n` of the complex of `R`-modules `K⁰(V) ⟶ K¹(V) ⟶ ⋯`. The class of a section corresponds to
its cohomology class
(`CategoryTheory.Sheaf.H'.linearEquivHomologyOfResolution_resolutionClassLinear`). -/
def linearEquivHomologyOfResolution (n : ℕ) :
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H' n V ≃ₗ[R]
      ((((sheafSections J (ModuleCat.{v} R)).obj (op V)).mapHomologicalComplex (.up ℕ)).obj
        K).homology n :=
  (HomologicalComplex.homologyLinearEquivOfSurjective _ (CochainComplex.next ℕ n) rfl
    (resolutionClassLinear ι hι hι' hK V n)
    (resolutionClassLinear_surjective ι hι hι' hK V hKV n)
    (resolutionClassLinear_eq_zero_iff ι hι hι' hK V hKV n)).symm

/-- `CategoryTheory.Sheaf.H'.linearEquivHomologyOfResolution` sends the class in `Hⁿ(V, F)` of a
section of `Kⁿ` over `V` killed by the differential to its class in the cohomology of the complex of
sections. -/
@[simp]
theorem linearEquivHomologyOfResolution_resolutionClassLinear (n : ℕ)
    (s : LinearMap.ker ((K.d n (n + 1)).hom.app (op V)).hom) :
    linearEquivHomologyOfResolution ι hι hι' hK V hKV n (resolutionClassLinear ι hι hι' hK V n s) =
      HomologicalComplex.moduleCatKerHomologyClass
        ((((sheafSections J (ModuleCat.{v} R)).obj (op V)).mapHomologicalComplex (.up ℕ)).obj K)
        (CochainComplex.next ℕ n) s := by
  rw [linearEquivHomologyOfResolution, LinearEquiv.symm_apply_eq]
  exact (HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass
    ((((sheafSections J (ModuleCat.{v} R)).obj (op V)).mapHomologicalComplex (.up ℕ)).obj K)
    (CochainComplex.next ℕ n) rfl _ _ _ s).symm

/-- The class of a section is compatible with restriction along `i : U ⟶ V`. -/
theorem cohomologyPresheaf_map_resolutionClassLinear {U : C} (i : U ⟶ V) {n : ℕ}
    (s : LinearMap.ker ((K.d n (n + 1)).hom.app (op V)).hom)
    (t : LinearMap.ker ((K.d n (n + 1)).hom.app (op U)).hom)
    (h : (K.X n).obj.map i.op s.val = t.val) :
    (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).cohomologyPresheaf
      n).map i.op (resolutionClassLinear ι hι hι' hK V n s) =
      resolutionClassLinear ι hι hι' hK U n t := by
  obtain ⟨t, ht⟩ := t
  subst h
  exact cohomologyPresheaf_map_resolutionClass (K := ((sheafCompose J
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex (.up ℕ)).obj K)
    _ _ _ _ V i s.val s.property

end CategoryTheory.Sheaf.H'

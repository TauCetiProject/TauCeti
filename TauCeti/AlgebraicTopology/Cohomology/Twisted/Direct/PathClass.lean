/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.LinearYonedaObj
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import TauCeti.Algebra.Homology.Functor.AsFunctor
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients

/-!
# Cochains with values in a local system as maps out of path-class chains

For a point `x` of a space `X`, the local system of path classes ending at `x`
(`TauCeti.LocalCoefficientSystem.pathClassSystem`) has as fibre at `y` the free `R`-module on the
homotopy classes of paths from `y` to `x`. For a functor `F` from the fundamental groupoid of a
space `Y` to that of `X`, such as the functor induced by a continuous map, the twisted chains of
`Y` with coefficients in `F ⋙ pathClassSystem.obj x` depend functorially on `x`. They form a
complex of functors on the fundamental groupoid of `X`, the path-class chains
`TauCeti.LocalCoefficientSystem.pathChainComplex F`.

The terms of this complex behave like representable functors. In degree `n`, a map from the
path-class chains to a functor `M` is determined by its values on the generators
`TauCeti.LocalCoefficientSystem.pathChainGen F σ` of the singular `n`-simplices `σ` of `Y` (the
summand of `σ` with coefficient the constant path class), and these values are arbitrary elements
of `M` at the images of the initial vertices
(`TauCeti.LocalCoefficientSystem.pathChainHomEquiv`). So every term is projective
(`TauCeti.LocalCoefficientSystem.projective_pathChainComplex_X`), and maps from the path-class
chains to a local system `L` of `X` are the cochains of `Y` with values in `F ⋙ L`: the complex
of abelian groups `Hom(pathChainComplex F, L)` is the direct cochain complex `C*(Y; F ⋙ L)`
(`TauCeti.LocalCoefficientSystem.pathChainLinearYonedaObjIso`), a map corresponding to its values
on generators.

This plays the role of the description of cohomology with local coefficients through the chains
of a universal cover (Hatcher, Section 3.H), with no universal cover: the path-class systems
replace its fibres. It transports homological statements about twisted chains, such as the
small-chain theorem, to cohomology with values in an arbitrary local system, since a
quasi-isomorphism of complexes of projectives is a homotopy equivalence.

The fibres of the path-class systems are free modules over `R` on path classes in `X`, so the
comparison concerns local systems whose fibres lie in a universe containing those of `R` and of
`X`.

## Main definitions

* `TauCeti.LocalCoefficientSystem.pathClassSystem`: the local systems of path classes ending at
  the points of `X`.
* `TauCeti.LocalCoefficientSystem.pathChainComplex`: the path-class chains of `Y` over `X`.
* `TauCeti.LocalCoefficientSystem.pathChainHomEquiv`: maps out of a term of the path-class chains
  are families of elements indexed by the singular simplices.
* `TauCeti.LocalCoefficientSystem.pathChainLinearYonedaObjIso`: `Hom(pathChainComplex F, L)` is
  `C*(Y; F ⋙ L)`, as a complex of abelian groups.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}}

/-- **The local system of path classes ending at `x`**: its fibre at `y` is the free `R`-module on
the homotopy classes of paths from `y` to `x`, on which a path class `p : y ⟶ y'` acts by
`γ ↦ p⁻¹ ≫ γ`. A path class `g : x ⟶ x'` acts on these systems by `γ ↦ γ ≫ g`. -/
-- Exposed: its fibres are, by definition, the free modules on path classes, whose elements the
-- generators below are written in.
@[expose] def pathClassSystem :
    FundamentalGroupoid X ⥤ LocalCoefficientSystem.{u, v, max u v w} R X where
  obj x :=
    { obj y := ModuleCat.of R (ULift.{max u w} (y ⟶ x) →₀ R)
      map p := ModuleCat.ofHom (Finsupp.lmapDomain R R fun γ ↦ ULift.up (inv p ≫ γ.down))
      map_id y := by
        refine ModuleCat.hom_ext (Finsupp.lhom_ext fun γ r ↦ ?_)
        simp
      map_comp p q := by
        refine ModuleCat.hom_ext (Finsupp.lhom_ext fun γ r ↦ ?_)
        simp }
  map g :=
    { app y := ModuleCat.ofHom (Finsupp.lmapDomain R R fun γ ↦ ULift.up (γ.down ≫ g))
      naturality y y' p := by
        refine ModuleCat.hom_ext (Finsupp.lhom_ext fun γ r ↦ ?_)
        simp }
  map_id x := by
    ext y : 2
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun γ r ↦ ?_)
    simp
  map_comp g h := by
    ext y : 2
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun γ r ↦ ?_)
    simp

/-- A path class `p : y ⟶ y'` sends the generator of a path class `γ` from `y` to the generator of
`p⁻¹ ≫ γ`. -/
@[simp]
lemma pathClassSystem_obj_map_single (x : FundamentalGroupoid X) {y y' : FundamentalGroupoid X}
    (p : y ⟶ y') (γ : y ⟶ x) (r : R) :
    ((pathClassSystem.{u, v, w} (R := R)).obj x).map p (Finsupp.single (ULift.up γ) r) =
      Finsupp.single (ULift.up (inv p ≫ γ)) r := by
  simp only [pathClassSystem, ModuleCat.hom_ofHom]
  exact Finsupp.mapDomain_single

/-- A path class `g : x ⟶ x'` sends the generator of a path class `γ` ending at `x` to the
generator of `γ ≫ g`. -/
@[simp]
lemma pathClassSystem_map_app_single {x x' : FundamentalGroupoid X} (g : x ⟶ x')
    (y : FundamentalGroupoid X) (γ : y ⟶ x) (r : R) :
    ((pathClassSystem.{u, v, w} (R := R)).map g).app y (Finsupp.single (ULift.up γ) r) =
      Finsupp.single (ULift.up (γ ≫ g)) r := by
  simp only [pathClassSystem, ModuleCat.hom_ofHom]
  exact Finsupp.mapDomain_single

variable {Y : TopCat.{v}} (F : FundamentalGroupoid Y ⥤ FundamentalGroupoid X)

/-- The twisted chains of `Y` with coefficients in the path-class systems of `X`, pulled back along
`F`, as a functor of the end point `x`. -/
abbrev pathChainFunctor : FundamentalGroupoid X ⥤ ChainComplex (ModuleCat.{max u v w} R) ℕ :=
  pathClassSystem.{u, v, w} ⋙ (Functor.whiskeringLeft _ _ _).obj F ⋙
    twistedChainComplexFunctor.{u, v, max u w} R Y

/-- **The path-class chains** of `Y` over `X`, along a functor `F` between fundamental groupoids:
the complex of functors on the fundamental groupoid of `X` whose value at `x` is the complex of
twisted chains of `Y` with coefficients in the local system of path classes from `F y` to `x`. -/
abbrev pathChainComplex :
    ChainComplex (FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R) ℕ :=
  (pathChainFunctor.{u, v, w} (R := R) F).asHomologicalComplex

/-- The generator of the path-class chains attached to a singular simplex `σ` of `Y`: the summand of
`σ` with coefficient the constant path class at the image of its initial vertex. -/
def pathChainGen {n : ℕ} (σ : (TopCat.toSSet.obj Y) _⦋n⦌) :
    ((pathChainComplex.{u, v, w} (R := R) F).X n).obj (F.obj (initialVertex σ)) :=
  ιTwistedChainComplex (F ⋙ (pathClassSystem.{u, v, w} (R := R)).obj (F.obj (initialVertex σ)))
    n σ (Finsupp.single (ULift.up (𝟙 _)) 1)

/-- The generator of `σ` is the summand of `σ` with coefficient the constant path class. -/
lemma pathChainGen_def {n : ℕ} (σ : (TopCat.toSSet.obj Y) _⦋n⦌) :
    pathChainGen.{u, v, w} (R := R) F σ =
      ιTwistedChainComplex (F ⋙ (pathClassSystem.{u, v, w} (R := R)).obj (F.obj (initialVertex σ)))
        n σ (Finsupp.single (ULift.up (𝟙 _)) 1) := (rfl)

/-- A path class `g : x ⟶ x'` sends the summand of a simplex `σ` with coefficient the path class `γ`
to the summand of `σ` with coefficient `γ ≫ g`. -/
lemma pathChainComplex_X_map_ι {n : ℕ} {x x' : FundamentalGroupoid X} (g : x ⟶ x')
    (σ : (TopCat.toSSet.obj Y) _⦋n⦌) (γ : F.obj (initialVertex σ) ⟶ x) (r : R) :
    ((pathChainComplex.{u, v, w} (R := R) F).X n).map g
        (ιTwistedChainComplex (F ⋙ (pathClassSystem.{u, v, w} (R := R)).obj x) n σ
          (Finsupp.single (ULift.up γ) r)) =
      ιTwistedChainComplex (F ⋙ (pathClassSystem.{u, v, w} (R := R)).obj x') n σ
        (Finsupp.single (ULift.up (γ ≫ g)) r) := by
  exact (twistedChainComplexCoefficientMap_f_ι_apply
    (Functor.whiskerLeft F ((pathClassSystem.{u, v, w} (R := R)).map g)) n σ _).trans
      (congrArg (ιTwistedChainComplex _ n σ).hom (pathClassSystem_map_app_single g _ γ r))

/-- The summand of a simplex `σ` with coefficient a path class `γ` is the image of the generator of
`σ` under `γ`. -/
lemma ιTwistedChainComplex_single_eq_map_pathChainGen {n : ℕ} {x : FundamentalGroupoid X}
    (σ : (TopCat.toSSet.obj Y) _⦋n⦌) (γ : F.obj (initialVertex σ) ⟶ x) (r : R) :
    ιTwistedChainComplex (F ⋙ (pathClassSystem.{u, v, w} (R := R)).obj x) n σ
        (Finsupp.single (ULift.up γ) r) =
      r • ((pathChainComplex.{u, v, w} (R := R) F).X n).map γ (pathChainGen F σ) := by
  refine (congrArg (ιTwistedChainComplex _ n σ).hom (Finsupp.smul_single_one _ r).symm).trans
    ((map_smul _ r _).trans ?_)
  rw [pathChainGen, pathChainComplex_X_map_ι, Category.id_comp]
  -- The two sides differ only in how the coefficient system is written: `F ⋙ pathClassSystem.obj _`
  -- against the term of `pathChainComplex F` at `x`, which unfolds to it.
  rfl

variable {F}

/-- Two maps out of the path-class chains in degree `n` agree as soon as they agree on the generator
of every singular `n`-simplex. -/
lemma pathChainComplex_X_hom_ext {n : ℕ} {M : FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R}
    {φ ψ : (pathChainComplex.{u, v, w} (R := R) F).X n ⟶ M}
    (h : ∀ σ : (TopCat.toSSet.obj Y) _⦋n⦌,
      φ.app _ (pathChainGen F σ) = ψ.app _ (pathChainGen F σ)) : φ = ψ := by
  ext x : 2
  refine twistedChainComplex_hom_ext _ fun σ ↦
    ModuleCat.hom_ext (Finsupp.lhom_ext fun γ r ↦ ?_)
  obtain ⟨γ⟩ := γ
  have key (χ : (pathChainComplex.{u, v, w} (R := R) F).X n ⟶ M) :
      χ.app x (ιTwistedChainComplex _ n σ (Finsupp.single (ULift.up γ) r)) =
        r • M.map γ (χ.app _ (pathChainGen F σ)) :=
    (congrArg (χ.app x).hom (ιTwistedChainComplex_single_eq_map_pathChainGen F σ γ r)).trans
      ((map_smul _ r _).trans (congrArg (r • ·) (NatTrans.naturality_apply χ γ _)))
  exact (key φ).trans ((congrArg (r • M.map γ ·) (h σ)).trans (key ψ).symm)

variable (F)

/-- The components of `TauCeti.LocalCoefficientSystem.pathChainDesc`. -/
private def pathChainDescApp {n : ℕ} (M : FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R)
    (c : ∀ σ : (TopCat.toSSet.obj Y) _⦋n⦌, M.obj (F.obj (initialVertex σ)))
    (x : FundamentalGroupoid X) :
    ((pathChainComplex.{u, v, w} (R := R) F).X n).obj x ⟶ M.obj x :=
  twistedChainComplexDesc.{u, v, max u w} (F ⋙ (pathClassSystem.{u, v, w} (R := R)).obj x)
    fun σ ↦ ModuleCat.ofHom (Finsupp.linearCombination R fun γ ↦ (M.map γ.down).hom (c σ))

private lemma pathChainDescApp_ι {n : ℕ} (M : FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R)
    (c : ∀ σ : (TopCat.toSSet.obj Y) _⦋n⦌, M.obj (F.obj (initialVertex σ)))
    {x : FundamentalGroupoid X} (σ : (TopCat.toSSet.obj Y) _⦋n⦌)
    (γ : F.obj (initialVertex σ) ⟶ x) (r : R) :
    pathChainDescApp F M c x
        (ιTwistedChainComplex (F ⋙ (pathClassSystem.{u, v, w} (R := R)).obj x) n σ
          (Finsupp.single (ULift.up γ) r)) =
      r • M.map γ (c σ) := by
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ιTwistedChainComplex_twistedChainComplexDesc _ _ σ)) _).trans
      (Finsupp.linearCombination_single _ _ _)

/-- The map out of the path-class chains in degree `n` taking the generator of each singular
`n`-simplex `σ` to a prescribed element `c σ` of `M` at the image of the initial vertex of `σ`. -/
def pathChainDesc {n : ℕ} (M : FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R)
    (c : ∀ σ : (TopCat.toSSet.obj Y) _⦋n⦌, M.obj (F.obj (initialVertex σ))) :
    (pathChainComplex.{u, v, w} (R := R) F).X n ⟶ M where
  app := pathChainDescApp F M c
  naturality x x' g := by
    refine twistedChainComplex_hom_ext _ fun σ ↦
      ModuleCat.hom_ext (Finsupp.lhom_ext fun γ r ↦ ?_)
    obtain ⟨γ⟩ := γ
    -- Evaluate both composites on the summand of `σ` with coefficient `γ`; the components of the
    -- map being defined are `pathChainDescApp`, which `ModuleCat` composition does not expose.
    change pathChainDescApp F M c x' (((pathChainComplex F).X n).map g
        (ιTwistedChainComplex (F ⋙ (pathClassSystem.{u, v, w} (R := R)).obj x) n σ
          (Finsupp.single (ULift.up γ) r))) =
      M.map g (pathChainDescApp F M c x
        (ιTwistedChainComplex (F ⋙ (pathClassSystem.{u, v, w} (R := R)).obj x) n σ
          (Finsupp.single (ULift.up γ) r)))
    rw [pathChainComplex_X_map_ι, pathChainDescApp_ι, pathChainDescApp_ι, map_smul,
      Functor.map_comp, ModuleCat.comp_apply]

private lemma pathChainDesc_app {n : ℕ} (M : FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R)
    (c : ∀ σ : (TopCat.toSSet.obj Y) _⦋n⦌, M.obj (F.obj (initialVertex σ)))
    (x : FundamentalGroupoid X) : (pathChainDesc F M c).app x = pathChainDescApp F M c x := (rfl)

/-- The map `TauCeti.LocalCoefficientSystem.pathChainDesc` takes the summand of `σ` with coefficient
a path class `γ` to the image of `c σ` under `γ`. -/
lemma pathChainDesc_app_ι {n : ℕ} (M : FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R)
    (c : ∀ σ : (TopCat.toSSet.obj Y) _⦋n⦌, M.obj (F.obj (initialVertex σ)))
    {x : FundamentalGroupoid X} (σ : (TopCat.toSSet.obj Y) _⦋n⦌)
    (γ : F.obj (initialVertex σ) ⟶ x) (r : R) :
    (pathChainDesc F M c).app x
        (ιTwistedChainComplex (F ⋙ (pathClassSystem.{u, v, w} (R := R)).obj x) n σ
          (Finsupp.single (ULift.up γ) r)) =
      r • M.map γ (c σ) := by
  rw [pathChainDesc_app, pathChainDescApp_ι]

/-- The map `TauCeti.LocalCoefficientSystem.pathChainDesc` takes the generator of `σ` to `c σ`. -/
@[simp]
lemma pathChainDesc_app_pathChainGen {n : ℕ} (M : FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R)
    (c : ∀ σ : (TopCat.toSSet.obj Y) _⦋n⦌, M.obj (F.obj (initialVertex σ)))
    (σ : (TopCat.toSSet.obj Y) _⦋n⦌) :
    (pathChainDesc F M c).app _ (pathChainGen F σ) = c σ := by
  rw [pathChainDesc_app, pathChainGen, pathChainDescApp_ι, M.map_id, ModuleCat.id_apply, one_smul]

/-- **Maps out of the path-class chains are families of elements**: a map out of the path-class
chains of `Y` in degree `n` is determined by its values on the generators of the singular
`n`-simplices `σ`, which are arbitrary elements of `M` at the images of their initial vertices. -/
def pathChainHomEquiv (n : ℕ) (M : FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R) :
    ((pathChainComplex.{u, v, w} (R := R) F).X n ⟶ M) ≃+
      ∀ σ : (TopCat.toSSet.obj Y) _⦋n⦌, M.obj (F.obj (initialVertex σ)) where
  toFun φ σ := φ.app _ (pathChainGen F σ)
  invFun := pathChainDesc F M
  left_inv _ := pathChainComplex_X_hom_ext fun σ ↦ pathChainDesc_app_pathChainGen F M _ σ
  right_inv c := funext fun σ ↦ pathChainDesc_app_pathChainGen F M c σ
  map_add' _ _ := rfl

@[simp]
lemma pathChainHomEquiv_apply (n : ℕ) (M : FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R)
    (φ : (pathChainComplex.{u, v, w} (R := R) F).X n ⟶ M) (σ : (TopCat.toSSet.obj Y) _⦋n⦌) :
    pathChainHomEquiv F n M φ σ = φ.app _ (pathChainGen F σ) := (rfl)

@[simp]
lemma pathChainHomEquiv_symm_apply (n : ℕ) (M : FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R)
    (c : ∀ σ : (TopCat.toSSet.obj Y) _⦋n⦌, M.obj (F.obj (initialVertex σ))) :
    (pathChainHomEquiv F n M).symm c = pathChainDesc F M c := (rfl)

/-- Every term of the path-class chains is projective. -/
instance projective_pathChainComplex_X (n : ℕ) :
    Projective ((pathChainComplex.{u, v, w} (R := R) F).X n) where
  factors {E E'} f e _ := by
    have he x : Function.Surjective (e.app x) :=
      (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app e).1 ‹_› x)
    refine ⟨pathChainDesc F E fun σ ↦ (he _ (f.app _ (pathChainGen F σ))).choose,
      pathChainComplex_X_hom_ext fun σ ↦ ?_⟩
    rw [NatTrans.comp_app, ModuleCat.comp_apply, pathChainDesc_app_pathChainGen]
    exact (he _ _).choose_spec

/-- The differential of the path-class chains on the generator of a singular `(n + 1)`-simplex `σ`:
the alternating sum over the faces of `σ` of their generators, moved back to the initial vertex of
`σ` along the inverse vertex transports. -/
lemma pathChainComplex_d_app_pathChainGen {n : ℕ} (σ : (TopCat.toSSet.obj Y) _⦋n + 1⦌) :
    ((pathChainComplex.{u, v, w} (R := R) F).d (n + 1) n).app _ (pathChainGen F σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((pathChainComplex.{u, v, w} (R := R) F).X n).map
          (F.map (inv (vertexTransport (SimplexCategory.δ i).op σ)))
          (pathChainGen F ((TopCat.toSSet.obj Y).map (SimplexCategory.δ i).op σ)) := by
  refine (d_ιTwistedChainComplex_apply _ σ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 1
  refine (congrArg (ιTwistedChainComplex _ n _).hom (pathClassSystem_obj_map_single _
    (F.map (vertexTransport (SimplexCategory.δ i).op σ)) (𝟙 _) 1)).trans ?_
  exact (ιTwistedChainComplex_single_eq_map_pathChainGen F _ _ 1).trans
    (by rw [one_smul, Category.comp_id, F.map_inv])

section Cochains

variable (L : LocalCoefficientSystem.{u, v, max u v w} R X)

/-- The direct cochain of `Y` with values in `F ⋙ L` given by a map from the path-class chains to
`L`: its value on a singular simplex is the value of the map on the generator of the simplex. -/
def pathChainHomCochain {n : ℕ} (φ : (pathChainComplex.{u, v, w} (R := R) F).X n ⟶ L) :
    (cochainComplex (F ⋙ L)).X n :=
  (cochainComplexXIso (F ⋙ L) n).inv (pathChainHomEquiv F n L φ)

/-- The cochain of a map out of the path-class chains takes the value of the map on the generator
of each simplex. -/
@[simp↓]
lemma cochainComplexEval_pathChainHomCochain {n : ℕ}
    (φ : (pathChainComplex.{u, v, w} (R := R) F).X n ⟶ L) (σ : (TopCat.toSSet.obj Y) _⦋n⦌) :
    cochainComplexEval (F ⋙ L) n σ (pathChainHomCochain F L φ) = φ.app _ (pathChainGen F σ) :=
  cochainComplexXIso_inv_eval _ n _ σ

/-- In degree `n`, maps from the path-class chains of `Y` to `L` are the direct cochains of `Y` with
values in `F ⋙ L`, as abelian groups. -/
def pathChainHomLinearEquiv (n : ℕ) :
    ((pathChainComplex.{u, v, w} (R := R) F).linearYonedaObj ℤ L).X n ≃ₗ[ℤ]
      (ModuleCat.restrictScalars (algebraMap ℤ R)).obj ((cochainComplex (F ⋙ L)).X n) where
  toFun := pathChainHomCochain F L
  invFun c := (pathChainHomEquiv F n L).symm ((cochainComplexXIso (F ⋙ L) n).hom c)
  left_inv φ :=
    (congrArg (pathChainHomEquiv F n L).symm
      ((cochainComplexXIso (F ⋙ L) n).inv_hom_id_apply _)).trans
        ((pathChainHomEquiv F n L).symm_apply_apply φ)
  right_inv c := by
    simp only [pathChainHomCochain, AddEquiv.apply_symm_apply]
    exact (cochainComplexXIso (F ⋙ L) n).hom_inv_id_apply c
  map_add' φ ψ :=
    (congrArg (cochainComplexXIso (F ⋙ L) n).inv (map_add _ φ ψ)).trans (map_add _ _ _)
  map_smul' z φ :=
    (congrArg (cochainComplexXIso (F ⋙ L) n).inv (map_zsmul (pathChainHomEquiv F n L) z φ)).trans
      ((map_zsmul _ z _).trans (Int.cast_smul_eq_zsmul R z _).symm)

/-- The degreewise comparison takes a map to its values on generators. -/
@[simp↓]
lemma cochainComplexEval_pathChainHomLinearEquiv (n : ℕ)
    (φ : ((pathChainComplex.{u, v, w} (R := R) F).linearYonedaObj ℤ L).X n)
    (σ : (TopCat.toSSet.obj Y) _⦋n⦌) :
    cochainComplexEval (F ⋙ L) n σ (pathChainHomLinearEquiv F L n φ) =
      φ.app _ (pathChainGen F σ) :=
  cochainComplexXIso_inv_eval _ n _ σ

/-- **Cochains with values in a local system are maps out of the path-class chains**: maps of
complexes of functors from the path-class chains of `Y` over `X` to `L` are the direct cochains of
`Y` with values in `F ⋙ L`, as a complex of abelian groups. A map corresponds to its values on the
generators of the singular simplices. -/
def pathChainLinearYonedaObjIso :
    (pathChainComplex.{u, v, w} (R := R) F).linearYonedaObj ℤ L ≅
      ((ModuleCat.restrictScalars (algebraMap ℤ R)).mapHomologicalComplex _).obj
        (cochainComplex (F ⋙ L)) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (pathChainHomLinearEquiv F L n).toModuleIso)
    (by
      rintro n _ rfl
      ext φ : 2
      refine cochainComplex_ext (F ⋙ L) fun σ ↦ ?_
      -- The components are `pathChainHomCochain` by definition, restriction of scalars does not
      -- change the underlying differential, and the differential of `Hom(-, L)` is precomposition.
      change cochainComplexEval (F ⋙ L) (n + 1) σ
          ((cochainComplex (F ⋙ L)).d n (n + 1) (pathChainHomCochain F L φ)) =
        cochainComplexEval (F ⋙ L) (n + 1) σ
          (pathChainHomCochain F L ((pathChainComplex F).d (n + 1) n ≫ φ))
      rw [cochainComplex_d_eval, cochainComplexEval_pathChainHomCochain, NatTrans.comp_app,
        ModuleCat.comp_apply, pathChainComplex_d_app_pathChainGen, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul, NatTrans.naturality_apply, cochainComplexEval_pathChainHomCochain]
      rfl)

/-- The comparison `TauCeti.LocalCoefficientSystem.pathChainLinearYonedaObjIso` sends a map to its
cochain of values on generators. -/
lemma pathChainLinearYonedaObjIso_hom_f_apply (n : ℕ)
    (φ : ((pathChainComplex.{u, v, w} (R := R) F).linearYonedaObj ℤ L).X n) :
    (pathChainLinearYonedaObjIso F L).hom.f n φ = pathChainHomCochain F L φ := (rfl)

/-- The inverse comparison sends a cochain to the map with these values on generators. -/
lemma pathChainHomCochain_pathChainLinearYonedaObjIso_inv_f_apply (n : ℕ)
    (c : (cochainComplex (F ⋙ L)).X n) :
    pathChainHomCochain F L ((pathChainLinearYonedaObjIso F L).inv.f n c) = c :=
  (pathChainHomLinearEquiv F L n).apply_symm_apply c

/-- A map out of the path-class chains vanishes exactly when its cochain vanishes. -/
@[simp]
lemma pathChainHomCochain_eq_zero_iff {n : ℕ}
    (φ : (pathChainComplex.{u, v, w} (R := R) F).X n ⟶ L) :
    pathChainHomCochain F L φ = 0 ↔ φ = 0 := by
  rw [← pathChainLinearYonedaObjIso_hom_f_apply]
  exact map_eq_zero_iff _ (ModuleCat.mono_iff_injective _ |>.mp inferInstance)

end Cochains

end TauCeti.LocalCoefficientSystem

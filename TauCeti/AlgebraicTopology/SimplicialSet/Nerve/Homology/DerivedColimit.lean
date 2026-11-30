/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Corepresentable
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Zero
public import TauCeti.CategoryTheory.Preadditive.Projective.FunctorCategory
import TauCeti.Algebra.Homology.HomotopyCategory.Coproduct
import TauCeti.Algebra.Homology.ShortComplex.Colimit

/-!
# Category homology computes the left derived functors of the colimit

Let `C` be a category and `A` an abelian category with exact coproducts (`AB4OfSize.{max u v} A`)
such that `C ⥤ A` admits projective resolutions, for example if `A` has enough projectives.
This file identifies the homology `Hₙ(C, M)` of `C` with coefficients in
`M : C ⥤ A` with the left derived functors of `colim : (C ⥤ A) ⥤ A`:
`TauCeti.categoryHomologyNatIsoLeftDerivedColim` is a natural isomorphism
`Hₙ(C, -) ≅ Lₙ colim`. In degree `0` this is `TauCeti.categoryHomology₀NatIsoColim`.

The steps are the following.

* The colimit insertions give an augmentation `TauCeti.categoryChainComplexε` of the category
  chain complex to `colimit M`, exact at `(categoryChainComplex M).X 0`
  (`TauCeti.exact_categoryChainComplexε`). So `categoryChainComplex M` resolves `colimit M`,
  through `TauCeti.categoryChainComplexToSingle₀`, exactly when `Hₙ₊₁(C, M)` vanishes for all `n`
  (`TauCeti.quasiIso_categoryChainComplexToSingle₀_iff`).
* Every projective `Q : C ⥤ A` is a retract of the coproduct of free corepresentables on
  `Q.obj X`. Their chain homotopy equivalences with objects placed in degree zero assemble in
  the homotopy category, so `Hₙ₊₁(C, Q) = 0`
  (`TauCeti.isZero_categoryHomology_succ_of_projective`). This step requires neither enough
  projectives nor exact coproducts in `A`.
* For a projective resolution `P` of `M`, consider the bicomplex of category chains
  `(p, q) ↦ (categoryChainComplex (P.complex.X p)).X q`. Taking degree `q` chains is exact, so its
  rows resolve the chains of `M`; by the previous step its columns resolve the colimits of the
  terms of `P`. Comparing both augmentations of its total complex
  (`HomologicalComplex₂.quasiIso_totalAugmentation_of_quasiIso_rows`) gives
  `CategoryTheory.ProjectiveResolution.categoryHomologyIso`, `Hₙ(C, M) ≅ Hₙ(colim(P))`, natural
  along chain maps of resolutions
  (`CategoryTheory.ProjectiveResolution.categoryHomologyIso_hom_naturality`).

The left derived functors of `colim` use projective resolutions in `C ⥤ A` and additivity of
`colim`. When `A` has enough projectives, `TauCeti.functorCategoryHasProjectiveResolutions`
provides these resolutions using `CategoryTheory.functorCategoryEnoughProjectives`.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, p. 91.
* P. Gabriel and M. Zisman, *Calculus of Fractions and Homotopy Theory* (1967), Appendix II, §3.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38 (1994), Section 2.7, for the comparison of the two augmentations of a bicomplex.
-/

public section

noncomputable section

open CategoryTheory Category Limits HomologicalComplex

universe u v u' v' w

local instance {D : Type*} [Category* D] [Preadditive D] [HasCoproducts.{w} D] :
    HasZeroObject D := Preadditive.hasZeroObject_of_hasCoproduct.{w} D

section

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A]
  [HasCoproducts.{max u v} A]

local instance : HasColimitsOfShape (Discrete C) A := by
  have : HasCoproducts.{u} A := hasCoproducts_shrink.{u, v}
  infer_instance

local instance (a b : C) : HasCoproductsOfShape (a ⟶ b) A := by
  have : HasCoproducts.{v} A := hasCoproducts_shrink.{v, u}
  infer_instance

local instance [Abelian A] : HasColimitsOfShape C A := by
  have : HasColimitsOfSize.{max u v, max u v} A :=
    has_colimits_of_hasCoequalizers_and_coproducts
  have : HasColimitsOfSize.{v, u} A := hasColimitsOfSizeShrink.{v, u} A
  infer_instance

namespace TauCeti

section Augmentation

variable [Preadditive A]

/-- The augmentation `(categoryChainComplex M).X 0 ⟶ colimit M` of the category chain complex: on
the summand `M.obj X` of an object `X` it is the colimit insertion `colimit.ι M X`. -/
def categoryChainComplexε (M : C ⥤ A) [HasColimit M] :
    (categoryChainComplex M).X 0 ⟶ colimit M :=
  descCategoryChainComplex₀ M (colimit.ι M)

@[reassoc (attr := simp)]
lemma ιCategoryChainComplex₀_categoryChainComplexε (M : C ⥤ A) [HasColimit M] (X : C) :
    ιCategoryChainComplex₀ M X ≫ categoryChainComplexε M = colimit.ι M X :=
  ιCategoryChainComplex₀_desc₀ _ _ _

@[reassoc (attr := simp)]
lemma d_categoryChainComplexε (M : C ⥤ A) [HasColimit M] :
    (categoryChainComplex M).d 1 0 ≫ categoryChainComplexε M = 0 :=
  d_descCategoryChainComplex₀_cocone M (colimit.cocone M)

/-- The augmentation is natural in the coefficients. -/
@[reassoc]
lemma categoryChainComplexMap_f_zero_categoryChainComplexε {M N : C ⥤ A} [HasColimit M]
    [HasColimit N] (α : M ⟶ N) :
    (categoryChainComplexMap α).f 0 ≫ categoryChainComplexε N =
      categoryChainComplexε M ≫ colimMap α :=
  categoryChainComplex₀_hom_ext fun X ↦ by simp

variable [CategoryWithHomology A]

/-- The augmentation is the quotient map to `H₀(C, M)` followed by `H₀(C, M) ≅ colimit M`. -/
lemma πCategoryHomology₀_categoryHomology₀IsoColimit_hom (M : C ⥤ A) [HasColimit M] :
    πCategoryHomology₀ M ≫ (categoryHomology₀IsoColimit M).hom = categoryChainComplexε M :=
  categoryChainComplex₀_hom_ext fun X ↦ by simp

instance (M : C ⥤ A) [HasColimit M] : Epi (categoryChainComplexε M) := by
  rw [← πCategoryHomology₀_categoryHomology₀IsoColimit_hom]
  infer_instance

/-- The augmented degree-zero part `C₁ ⟶ C₀ ⟶ colimit M` of the category chain complex is exact:
`colimit M` is the cokernel of `(categoryChainComplex M).d 1 0`. -/
lemma exact_categoryChainComplexε (M : C ⥤ A) [HasColimit M] :
    (ShortComplex.mk _ _ (d_categoryChainComplexε M)).Exact := by
  refine ShortComplex.exact_of_g_is_cokernel _ <| IsColimit.ofIsoColimit
    ((categoryChainComplex M).opcyclesIsCokernel 1 0 (by simp))
    (Cofork.ext ((categoryChainComplex M).isoHomologyι₀.symm ≪≫ categoryHomology₀IsoColimit M) ?_)
  dsimp
  rw [← πCategoryHomology₀_categoryHomology₀IsoColimit_hom, πCategoryHomology₀_def, assoc]

end Augmentation

section Preadditive

variable [Preadditive A]

/-- The augmentation `categoryChainComplex M ⟶ colimit M`, with `colimit M` placed in degree
`0`. -/
def categoryChainComplexToSingle₀ (M : C ⥤ A) [HasColimit M] :
    categoryChainComplex M ⟶ (ChainComplex.single₀ A).obj (colimit M) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨categoryChainComplexε M, d_categoryChainComplexε M⟩

@[simp]
lemma categoryChainComplexToSingle₀_f_zero (M : C ⥤ A) [HasColimit M] :
    (categoryChainComplexToSingle₀ M).f 0 = categoryChainComplexε M :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

variable [CategoryWithHomology A]

/-- **The category chain complex resolves the colimit exactly when higher homology vanishes.**
The augmentation `categoryChainComplex M ⟶ colimit M` is a quasi-isomorphism if and only if
`Hₙ₊₁(C, M) = 0` for every `n`. -/
theorem quasiIso_categoryChainComplexToSingle₀_iff (M : C ⥤ A) [HasColimit M] :
    QuasiIso (categoryChainComplexToSingle₀ M) ↔ ∀ n, IsZero (categoryHomology M (n + 1)) := by
  refine ⟨fun _ n ↦ ?_, fun h ↦ ⟨fun n ↦ ?_⟩⟩
  · exact ((quasiIsoAt_iff_exactAt' (categoryChainComplexToSingle₀ M) (n + 1)
      (ChainComplex.exactAt_succ_single_obj _ _)).1 inferInstance).isZero_homology
  · cases n with
    | zero =>
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have he : homologyMap (categoryChainComplexToSingle₀ M) 0 ≫
          (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 (colimit M)).hom =
            (categoryHomology₀IsoColimit M).hom := by
        rw [← cancel_epi (πCategoryHomology₀ M),
          πCategoryHomology₀_categoryHomology₀IsoColimit_hom]
        simp only [πCategoryHomology₀_def, assoc, ChainComplex.isoHomologyι₀_inv_naturality_assoc,
          p_opcyclesMap_assoc, categoryChainComplexToSingle₀_f_zero]
        rw [← homologyι_singleObjOpcyclesSelfIso_inv]
        simp only [ChainComplex.isoHomologyι₀, isoHomologyι_inv_hom_id_assoc,
          pOpcycles_singleObjOpcyclesSelfIso_inv]
        simp
      have : IsIso (homologyMap (categoryChainComplexToSingle₀ M) 0 ≫
          (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 (colimit M)).hom) := by
        rw [he]
        infer_instance
      exact IsIso.of_isIso_comp_right _
        (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 (colimit M)).hom
    | succ n =>
      exact (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)).2
        ((exactAt_iff_isZero_homology _ _).2 (h n))

end Preadditive

section Abelian

variable [Abelian A]

/-- Coefficient diagrams admit projective resolutions if the coefficient category is abelian
with enough projectives and coproducts of size `max u v`. The coproduct shapes needed for
free corepresentables and their sum are obtained by universe shrinking. -/
instance functorCategoryHasProjectiveResolutions [EnoughProjectives A] :
    HasProjectiveResolutions (C ⥤ A) := by
  have : EnoughProjectives (C ⥤ A) := functorCategoryEnoughProjectives
  infer_instance

section Projective

/-- **Category homology vanishes in positive degrees on projective coefficients.** A projective
`Q : C ⥤ A` is a retract of the coproduct of free corepresentables on its values `Q.obj X`.
Their chain homotopy equivalences with objects placed in degree zero assemble in the homotopy
category, without exactness of coproducts or enough projectives in `A`. -/
theorem isZero_categoryHomology_succ_of_projective (Q : C ⥤ A) [Projective Q] (n : ℕ) :
    IsZero (categoryHomology Q (n + 1)) := by
  have : HasCoproducts.{u} A := hasCoproducts_shrink.{u, v}
  let F (X : C) := (evaluationLeftAdjoint A X).obj (Q.obj X)
  let π : (∐ F) ⟶ Q := Sigma.desc fun X ↦
    ((evaluationAdjunctionRight A X).homEquiv (Q.obj X) Q).symm (𝟙 (Q.obj X))
  have : Epi π := by
    have : ∀ c, Epi (π.app c) := by
      intro c
      have hπ : ((evaluationAdjunctionRight A c).unit.app (Q.obj c) ≫
          (Sigma.ι F c).app c) ≫ π.app c = 𝟙 (Q.obj c) := by
        rw [assoc, ← NatTrans.comp_app, Sigma.ι_comp_desc]
        exact ((evaluationAdjunctionRight A c).homEquiv_unit _ _ _).symm.trans
          (Equiv.apply_symm_apply _ _)
      have : IsSplitEpi (π.app c) := IsSplitEpi.mk' ⟨_, hπ⟩
      infer_instance
    exact NatTrans.epi_of_epi_app π
  have hF : IsZero (categoryHomology (∐ F) (n + 1)) := by
    let T := HomotopyCategory.quotient A (ComplexShape.down ℕ)
    let e := T.mapIso (PreservesCoproduct.iso (categoryChainComplexFunctor C A) F) ≪≫
      PreservesCoproduct.iso T (fun X ↦ categoryChainComplex (F X)) ≪≫
      Sigma.mapIso (fun X ↦ HomotopyCategory.isoOfHomotopyEquiv
        (categoryChainComplexHomotopyEquivSingle₀EvaluationLeftAdjoint X (Q.obj X))) ≪≫
      (PreservesCoproduct.iso T (fun X ↦ (ChainComplex.single₀ A).obj (Q.obj X))).symm ≪≫
      T.mapIso (PreservesCoproduct.iso (ChainComplex.single₀ A) (fun X ↦ Q.obj X)).symm
    exact (isZero_single_obj_homology (ComplexShape.down ℕ) 0 (∐ fun X ↦ Q.obj X)
      (n + 1) (Nat.succ_ne_zero n)).of_iso
        ((HomotopyCategory.homotopyEquivOfIso e).toHomologyIso (n + 1))
  rw [IsZero.iff_id_eq_zero, ← categoryHomologyMap_id,
    ← Projective.factorThru_comp (𝟙 Q) π, categoryHomologyMap_comp,
    hF.eq_of_tgt (categoryHomologyMap _ _) 0, zero_comp]

end Projective

section Comparison

/-! ### The bicomplex of category chains of a projective resolution

For a projective resolution `P` of `M`, the bicomplex
`(p, q) ↦ (categoryChainComplex (P.complex.X p)).X q` has two augmentations. Its rows `q` resolve
`(categoryChainComplex M).X q`, since taking degree `q` chains is an exact functor; its columns `p`
resolve `colimit (P.complex.X p)`, since category homology vanishes in positive degrees on
projective coefficients. So its total complex is quasi-isomorphic both to `categoryChainComplex M`
and to `colim(P)`. -/

variable {M : C ⥤ A} (P : ProjectiveResolution M)

/-- The first-quadrant bicomplex `(p, q) ↦ (categoryChainComplex (P.complex.X p)).X q`: the
category chain complexes of the terms of the resolution `P`. -/
private abbrev resolutionBicomplex :
    HomologicalComplex₂ A (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ((categoryChainComplexFunctor C A).mapHomologicalComplex _).obj P.complex

/-- The augmentation of the column `0` of `resolutionBicomplex P` to `categoryChainComplex M`
induced by the augmentation of `P`. -/
private abbrev resolutionAugmentation :
    (resolutionBicomplex P).X 0 ⟶ categoryChainComplex M :=
  categoryChainComplexMap (P.π.f 0)

private lemma resolutionBicomplex_d_comp_resolutionAugmentation :
    (resolutionBicomplex P).d 1 0 ≫ resolutionAugmentation P = 0 := by
  rw [Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp, P.complex_d_comp_π_f_zero,
    Functor.map_zero]

/-- The augmentation `Tot(resolutionBicomplex P) ⟶ categoryChainComplex M`. -/
private abbrev totalAugmentation₁ :
    (resolutionBicomplex P).total (ComplexShape.down ℕ) ⟶ categoryChainComplex M :=
  (resolutionBicomplex P).totalAugmentation _
    (resolutionBicomplex_d_comp_resolutionAugmentation P)

/-- A chain map `φ` of resolutions over `f` induces a map of bicomplexes compatible with the
augmentations to the category chain complexes. -/
private lemma total_map_totalAugmentation₁ {P : ProjectiveResolution M} {N : C ⥤ A} {f : M ⟶ N}
    {Q : ProjectiveResolution N} (φ : P.complex ⟶ Q.complex)
    (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) :
    HomologicalComplex₂.total.map
        (((categoryChainComplexFunctor C A).mapHomologicalComplex _).map φ) _ ≫
      totalAugmentation₁ Q = totalAugmentation₁ P ≫ categoryChainComplexMap f := by
  rw [HomologicalComplex₂.total_map_totalAugmentation, HomologicalComplex₂.totalAugmentation_comp]
  congr 1
  simp [← Functor.map_comp, comm]

/-- The rows of `resolutionBicomplex P` are the images of `P` under the exact functors
`M ↦ (categoryChainComplex M).X q`, so they resolve the degree `q` chains of `M`. -/
private lemma quasiIso_resolutionBicomplex_row [AB4OfSize.{max u v} A] (q : ℕ) :
    QuasiIso ((ChainComplex.toSingle₀Equiv
      (((HomologicalComplex.eval A _ q).mapHomologicalComplex _).obj (resolutionBicomplex P))
        ((categoryChainComplex M).X q)).symm ⟨(resolutionAugmentation P).f q,
          HomologicalComplex₂.row_d_comp_f_eq_zero _ _
            (resolutionBicomplex_d_comp_resolutionAugmentation P) q⟩) := by
  let G := categoryChainComplexFunctor C A ⋙ HomologicalComplex.eval A _ q
  -- The row `q` is by definition the image of `P.complex` under `G`.
  have e : (ChainComplex.toSingle₀Equiv (G.mapHomologicalComplex _ |>.obj P.complex)
      (G.obj M)).symm ⟨G.map (P.π.f 0), HomologicalComplex₂.row_d_comp_f_eq_zero _ _
        (resolutionBicomplex_d_comp_resolutionAugmentation P) q⟩ =
      (G.mapHomologicalComplex _).map P.π ≫ (singleMapHomologicalComplex G _ 0).hom.app M := by
    refine HomologicalComplex.to_single_hom_ext ?_
    rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
    simp
  exact e ▸ inferInstance

private instance [AB4OfSize.{max u v} A] : QuasiIso (totalAugmentation₁ P) :=
  HomologicalComplex₂.quasiIso_totalAugmentation_of_quasiIso_rows _ _ _
    (quasiIso_resolutionBicomplex_row P)

/-- The augmentation of the column `0` of the flip of `resolutionBicomplex P`: in each degree `p`
it is the augmentation `categoryChainComplexε (P.complex.X p)` to `colimit (P.complex.X p)`. -/
private def flipAugmentation :
    (resolutionBicomplex P).flip.X 0 ⟶ ((colim : (C ⥤ A) ⥤ A).mapHomologicalComplex _).obj
      P.complex where
  f p := categoryChainComplexε (P.complex.X p)
  -- The differential of the column `0` of the flip is by definition
  -- `(categoryChainComplexMap (P.complex.d p p')).f 0`.
  comm' p p' _ := (categoryChainComplexMap_f_zero_categoryChainComplexε (P.complex.d p p')).symm

private lemma flip_d_comp_flipAugmentation :
    (resolutionBicomplex P).flip.d 1 0 ≫ flipAugmentation P = 0 := by
  ext p
  exact d_categoryChainComplexε (P.complex.X p)

/-- The augmentation `Tot((resolutionBicomplex P).flip) ⟶ colim(P)`. -/
private abbrev totalAugmentation₂ :
    (resolutionBicomplex P).flip.total (ComplexShape.down ℕ) ⟶
      ((colim : (C ⥤ A) ⥤ A).mapHomologicalComplex _).obj P.complex :=
  (resolutionBicomplex P).flip.totalAugmentation _ (flip_d_comp_flipAugmentation P)

/-- A chain map `φ` of resolutions induces a map of the flipped bicomplexes compatible with the
augmentations to the colimits of the resolutions. -/
private lemma total_map_totalAugmentation₂ {P : ProjectiveResolution M} {N : C ⥤ A}
    {Q : ProjectiveResolution N} (φ : P.complex ⟶ Q.complex) :
    HomologicalComplex₂.total.map ((HomologicalComplex₂.flipFunctor A _ _).map
        (((categoryChainComplexFunctor C A).mapHomologicalComplex _).map φ)) _ ≫
      totalAugmentation₂ Q =
        totalAugmentation₂ P ≫ ((colim : (C ⥤ A) ⥤ A).mapHomologicalComplex _).map φ := by
  -- `(flipFunctor A _ _).obj K` is by definition `K.flip`, which `rw` does not see through.
  erw [HomologicalComplex₂.total_map_totalAugmentation]
  rw [HomologicalComplex₂.totalAugmentation_comp]
  congr 1
  ext p
  exact categoryChainComplexMap_f_zero_categoryChainComplexε (φ.f p)

private instance : QuasiIso (totalAugmentation₂ P) :=
  HomologicalComplex₂.quasiIso_totalAugmentation_of_quasiIso_rows _ _ _ fun p ↦
    -- The row `p` of the flip is by definition `categoryChainComplex (P.complex.X p)`.
    (quasiIso_categoryChainComplexToSingle₀_iff (P.complex.X p)).2
      (isZero_categoryHomology_succ_of_projective _)

end Comparison

end Abelian

end TauCeti

namespace CategoryTheory.ProjectiveResolution

open TauCeti

variable [Abelian A] [AB4OfSize.{max u v} A]

variable {M : C ⥤ A} (P : ProjectiveResolution M)

/-- **Category homology is computed by the colimit of a projective resolution.** For a projective
resolution `P` of `M : C ⥤ A`, `Hₙ(C, M)` is the `n`-th homology of the complex `colim(P)`. -/
def categoryHomologyIso (n : ℕ) :
    categoryHomology M n ≅
      (((colim : (C ⥤ A) ⥤ A).mapHomologicalComplex _).obj P.complex).homology n :=
  (asIso (homologyMap (totalAugmentation₁ P) n)).symm ≪≫
    homologyMapIso ((resolutionBicomplex P).totalFlipIso _).symm n ≪≫
      asIso (homologyMap (totalAugmentation₂ P) n)

/-- `ProjectiveResolution.categoryHomologyIso` is natural: a chain map `φ` between projective
resolutions over `f : M ⟶ N` makes the map `Hₙ(C, f)` correspond to the map induced by
`colim(φ)`. -/
@[reassoc]
lemma categoryHomologyIso_hom_naturality {N : C ⥤ A} (f : M ⟶ N) (Q : ProjectiveResolution N)
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) (n : ℕ) :
    categoryHomologyMap f n ≫ (Q.categoryHomologyIso n).hom =
      (P.categoryHomologyIso n).hom ≫
        homologyMap (((colim : (C ⥤ A) ⥤ A).mapHomologicalComplex _).map φ) n := by
  let Φ := ((categoryChainComplexFunctor C A).mapHomologicalComplex _).map φ
  have h₁ := congrArg (homologyMap · n) (total_map_totalAugmentation₁ φ comm)
  have h₂ := congrArg (homologyMap · n) (total_map_totalAugmentation₂ φ)
  have h₃ : ((resolutionBicomplex P).totalFlipIso (ComplexShape.down ℕ)).inv ≫
      HomologicalComplex₂.total.map ((HomologicalComplex₂.flipFunctor A _ _).map Φ)
        (ComplexShape.down ℕ) = HomologicalComplex₂.total.map Φ (ComplexShape.down ℕ) ≫
          ((resolutionBicomplex Q).totalFlipIso (ComplexShape.down ℕ)).inv := by
    rw [Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv,
      HomologicalComplex₂.total_map_flip_totalFlipIso_hom]
  simp only [homologyMap_comp] at h₁ h₂
  rw [← cancel_epi (homologyMap (totalAugmentation₁ P) n)]
  simp only [categoryHomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
    homologyMapIso_hom, assoc, IsIso.hom_inv_id_assoc, ← reassoc_of% h₁]
  rw [← homologyMap_comp_assoc, ← h₃, homologyMap_comp_assoc, ← h₂]

/-- `Hₙ(C, M)` is isomorphic to the `n`-th left derived functor of `colim` at `M`, computed
through the projective resolution `P`. -/
def categoryHomologyIsoLeftDerivedObj [HasProjectiveResolutions (C ⥤ A)] (n : ℕ) :
    categoryHomology M n ≅ ((colim : (C ⥤ A) ⥤ A).leftDerived n).obj M :=
  P.categoryHomologyIso n ≪≫ (P.isoLeftDerivedObj colim n).symm

lemma categoryHomologyIsoLeftDerivedObj_hom [HasProjectiveResolutions (C ⥤ A)] (n : ℕ) :
    (P.categoryHomologyIsoLeftDerivedObj n).hom =
      (P.categoryHomologyIso n).hom ≫ (P.isoLeftDerivedObj colim n).inv :=
  (rfl)

end CategoryTheory.ProjectiveResolution

namespace TauCeti

variable [Abelian A] [AB4OfSize.{max u v} A]
  [HasProjectiveResolutions (C ⥤ A)]

variable (C A) in
/-- **Category homology computes the left derived functors of the colimit.** If `A` is abelian
with exact coproducts of size `max u v` and `C ⥤ A` admits projective resolutions, the homology
`Hₙ(C, -)` of `C` with coefficients in functors `C ⥤ A` is naturally isomorphic to the `n`-th
left derived functor `Lₙ colim` of `colim : (C ⥤ A) ⥤ A`. Its naturality is compatibility with
every transformation of coefficients. -/
def categoryHomologyNatIsoLeftDerivedColim (n : ℕ) :
    categoryHomologyFunctor C A n ≅ (colim : (C ⥤ A) ⥤ A).leftDerived n :=
  NatIso.ofComponents (fun M ↦ (projectiveResolution M).categoryHomologyIsoLeftDerivedObj n)
    fun {M N} f ↦ by
      rw [ProjectiveResolution.categoryHomologyIsoLeftDerivedObj_hom,
        ProjectiveResolution.categoryHomologyIsoLeftDerivedObj_hom, Functor.comp_map,
        homologyFunctor_map, ProjectiveResolution.categoryHomologyIso_hom_naturality_assoc
          (projectiveResolution M) f _ _ (ProjectiveResolution.lift_commutes_zero f _ _), assoc,
        ProjectiveResolution.isoLeftDerivedObj_inv_naturality f _ _ _
          (ProjectiveResolution.lift_commutes_zero f _ _), Functor.comp_map,
        homologyFunctor_map]

@[simp]
lemma categoryHomologyNatIsoLeftDerivedColim_hom_app (n : ℕ) (M : C ⥤ A) :
    (categoryHomologyNatIsoLeftDerivedColim C A n).hom.app M =
      ((projectiveResolution M).categoryHomologyIsoLeftDerivedObj n).hom :=
  (rfl)

end TauCeti

end

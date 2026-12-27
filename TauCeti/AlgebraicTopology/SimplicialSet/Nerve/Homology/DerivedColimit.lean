/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import TauCeti.Algebra.Homology.ChainComplex.Exact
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
`Hₙ(C, -) ≅ Lₙ colim`. Compare `TauCeti.categoryHomology₀NatIsoColim`, which identifies
`H₀(C, -)` with `colim`.

The steps are the following.

* The colimit insertions give an augmentation `TauCeti.categoryChainComplexε` of the category
  chain complex to `colimit M`, exact at `(categoryChainComplex M).X 0`
  (`TauCeti.exact_categoryChainComplexε`). So `categoryChainComplex M` resolves `colimit M`,
  through `TauCeti.categoryChainComplexToSingle₀`, exactly when `Hₙ₊₁(C, M)` vanishes for all `n`
  (`TauCeti.quasiIso_categoryChainComplexToSingle₀_iff`).
* The chain homotopy equivalences of the category chains of free corepresentables with objects
  placed in degree zero assemble in the homotopy category, so `Hₙ₊₁(C, -)` vanishes on coproducts of
  free corepresentables (`TauCeti.isZero_categoryHomology_succ_sigma_evaluationLeftAdjoint`). Every
  projective `Q : C ⥤ A` is a retract of the coproduct of the free corepresentables on `Q.obj X`,
  so `Hₙ₊₁(C, Q) = 0` (`TauCeti.isZero_categoryHomology_succ_of_projective`). This step requires
  neither enough projectives nor exact coproducts in `A`.
* For a projective resolution `P` of `M`, consider the bicomplex of category chains
  `(p, q) ↦ (categoryChainComplex (P.complex.X p)).X q`. Taking degree `q` chains is exact, so its
  rows resolve the chains of `M`; by the previous step its columns resolve the colimits of the
  terms of `P`. Comparing both augmentations of its total complex
  (`HomologicalComplex₂.quasiIso_totalAugmentation_of_quasiIso_rows`) gives
  `CategoryTheory.ProjectiveResolution.categoryHomologyIso`, `Hₙ(C, M) ≅ Hₙ(colim(P))`, natural
  along chain maps of resolutions
  (`CategoryTheory.ProjectiveResolution.categoryHomologyIso_hom_naturality`).

The same comparison shows that `colim` preserves quasi-isomorphisms between complexes of functors
whose terms have no category homology in positive degrees
(`TauCeti.quasiIso_map_colim_of_isZero_categoryHomology`).

The left derived functors of `colim` use projective resolutions in `C ⥤ A` and additivity of
`colim`. When `A` has enough projectives, `CategoryTheory.functorCategoryHasProjectiveResolutions`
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

/-- The degree-zero homology map of the augmentation agrees with the colimit comparison. -/
lemma categoryChainComplexToSingle₀_homologyMap_zero (M : C ⥤ A) [HasColimit M] :
    homologyMap (categoryChainComplexToSingle₀ M) 0 ≫
      (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 (colimit M)).hom =
        (categoryHomology₀IsoColimit M).hom := by
  rw [← cancel_epi (πCategoryHomology₀ M),
    πCategoryHomology₀_categoryHomology₀IsoColimit_hom]
  simp only [πCategoryHomology₀_def, assoc, ChainComplex.isoHomologyι₀_inv_naturality_assoc,
    p_opcyclesMap_assoc, categoryChainComplexToSingle₀_f_zero]
  -- Express the single-complex comparison through opcycles to cancel the homology inclusion.
  rw [← homologyι_singleObjOpcyclesSelfIso_inv]
  dsimp only [ChainComplex.isoHomologyι₀]
  rw [isoHomologyι_inv_hom_id_assoc, pOpcycles_singleObjOpcyclesSelfIso_inv]
  simp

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
      have : IsIso (homologyMap (categoryChainComplexToSingle₀ M) 0 ≫
          (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 (colimit M)).hom) := by
        rw [categoryChainComplexToSingle₀_homologyMap_zero]
        infer_instance
      exact IsIso.of_isIso_comp_right _
        (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 (colimit M)).hom
    | succ n =>
      exact (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)).2
        ((exactAt_iff_isZero_homology _ _).2 (h n))

end Preadditive

section Projective

variable [Preadditive A] [CategoryWithHomology A]

/-- **Category homology vanishes in positive degrees on coproducts of free corepresentables**, that
is, on the coefficients `c ↦ ∐ⱼ ∐_{X j ⟶ c} V j`. No exactness of coproducts is needed. -/
theorem isZero_categoryHomology_succ_sigma_evaluationLeftAdjoint {J : Type w}
    [HasCoproductsOfShape J A] (X : J → C) (V : J → A) (n : ℕ) :
    IsZero (categoryHomology (∐ fun j ↦ (evaluationLeftAdjoint A (X j)).obj (V j)) (n + 1)) := by
  let F (j : J) := (evaluationLeftAdjoint A (X j)).obj (V j)
  let T := HomotopyCategory.quotient A (ComplexShape.down ℕ)
  let e := T.mapIso (PreservesCoproduct.iso (categoryChainComplexFunctor C A) F) ≪≫
    PreservesCoproduct.iso T (fun j ↦ categoryChainComplex (F j)) ≪≫
    Sigma.mapIso (fun j ↦ HomotopyCategory.isoOfHomotopyEquiv
      (categoryChainComplexHomotopyEquivSingle₀EvaluationLeftAdjoint (X j) (V j))) ≪≫
    (PreservesCoproduct.iso T (fun j ↦ (ChainComplex.single₀ A).obj (V j))).symm ≪≫
    T.mapIso (PreservesCoproduct.iso (ChainComplex.single₀ A) V).symm
  exact (isZero_single_obj_homology (ComplexShape.down ℕ) 0 (∐ V) (n + 1)
    (Nat.succ_ne_zero n)).of_iso ((HomotopyCategory.homotopyEquivOfIso e).toHomologyIso (n + 1))

/-- **Category homology vanishes in positive degrees on projective coefficients.** This holds
in a preadditive category with homology and coproducts, without exactness of coproducts or enough
projectives. -/
theorem isZero_categoryHomology_succ_of_projective (Q : C ⥤ A) [Projective Q] (n : ℕ) :
    IsZero (categoryHomology Q (n + 1)) := by
  have : HasCoproducts.{u} A := hasCoproducts_shrink.{u, v}
  let π := sigmaDescEvaluationLeftAdjoint (fun X ↦ 𝟙 (Q.obj X))
  rw [IsZero.iff_id_eq_zero, ← categoryHomologyMap_id,
    ← Projective.factorThru_comp (𝟙 Q) π, categoryHomologyMap_comp,
    (isZero_categoryHomology_succ_sigma_evaluationLeftAdjoint id Q.obj n).eq_of_tgt
      (categoryHomologyMap _ _) 0, zero_comp]

end Projective

section Abelian

variable [Abelian A]

section Comparison

/-! ### The bicomplex of category chains of a complex of functors

For a chain complex `K` of functors `C ⥤ A`, consider the bicomplex
`(p, q) ↦ (categoryChainComplex (K.X p)).X q`. If the terms of `K` have no category homology in
positive degrees, its columns `p` resolve `colimit (K.X p)`, and its total complex is
quasi-isomorphic to `colim(K)`. If `K` is the complex of a projective resolution of `M`, its rows
`q` also resolve `(categoryChainComplex M).X q`, since taking degree `q` chains is an exact functor,
and the total complex is quasi-isomorphic to `categoryChainComplex M` as well. -/

section Complex

variable (K : ChainComplex (C ⥤ A) ℕ)

/-- The first-quadrant bicomplex `(p, q) ↦ (categoryChainComplex (K.X p)).X q`: the category chain
complexes of the terms of a complex `K` of functors. -/
private abbrev categoryBicomplex :
    HomologicalComplex₂ A (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ((categoryChainComplexFunctor C A).mapHomologicalComplex _).obj K

/-- The augmentation of the column `0` of the flip of `categoryBicomplex K`: in each degree `p`
it is the augmentation `categoryChainComplexε (K.X p)` to `colimit (K.X p)`. -/
private def flipAugmentation :
    (categoryBicomplex K).flip.X 0 ⟶ ((colim : (C ⥤ A) ⥤ A).mapHomologicalComplex _).obj K where
  f p := categoryChainComplexε (K.X p)
  -- The differential of the column `0` of the flip is by definition
  -- `(categoryChainComplexMap (K.d p p')).f 0`.
  comm' p p' _ := (categoryChainComplexMap_f_zero_categoryChainComplexε (K.d p p')).symm

private lemma flip_d_comp_flipAugmentation :
    (categoryBicomplex K).flip.d 1 0 ≫ flipAugmentation K = 0 := by
  ext p
  exact d_categoryChainComplexε (K.X p)

/-- The augmentation `Tot((categoryBicomplex K).flip) ⟶ colim(K)`. -/
private abbrev totalAugmentation₂ :
    (categoryBicomplex K).flip.total (ComplexShape.down ℕ) ⟶
      ((colim : (C ⥤ A) ⥤ A).mapHomologicalComplex _).obj K :=
  (categoryBicomplex K).flip.totalAugmentation _ (flip_d_comp_flipAugmentation K)

variable {K}

/-- A chain map `φ` of complexes of functors induces a map of the flipped bicomplexes compatible
with the augmentations to the colimits. -/
private lemma total_map_totalAugmentation₂ {L : ChainComplex (C ⥤ A) ℕ} (φ : K ⟶ L) :
    HomologicalComplex₂.total.map ((HomologicalComplex₂.flipFunctor A _ _).map
        (((categoryChainComplexFunctor C A).mapHomologicalComplex _).map φ)) _ ≫
      totalAugmentation₂ L =
        totalAugmentation₂ K ≫ ((colim : (C ⥤ A) ⥤ A).mapHomologicalComplex _).map φ := by
  dsimp only [HomologicalComplex₂.flipFunctor_obj]
  rw [HomologicalComplex₂.total_map_totalAugmentation]
  rw [HomologicalComplex₂.totalAugmentation_comp]
  congr 1
  ext p
  exact categoryChainComplexMap_f_zero_categoryChainComplexε (φ.f p)

private lemma quasiIso_totalAugmentation₂
    (hK : ∀ p n, IsZero (categoryHomology (K.X p) (n + 1))) : QuasiIso (totalAugmentation₂ K) :=
  HomologicalComplex₂.quasiIso_totalAugmentation_of_quasiIso_rows _ _ _ fun p ↦
    -- The row `p` of the flip is by definition `categoryChainComplex (K.X p)`.
    ChainComplex.quasiIso_toSingle₀Equiv_symm _ (categoryChainComplexε _)
      (d_categoryChainComplexε _) (exact_categoryChainComplexε _) fun n ↦
        (exactAt_iff_isZero_homology _ _).2 (hK p n)

/-- **The colimit functor preserves quasi-isomorphisms between complexes of acyclic functors.** Let
`φ : K ⟶ L` be a quasi-isomorphism of chain complexes of functors `C ⥤ A` whose terms have no
category homology in positive degrees. Then `colim(K) ⟶ colim(L)` is a quasi-isomorphism. -/
theorem quasiIso_map_colim_of_isZero_categoryHomology [AB4OfSize.{max u v} A]
    {L : ChainComplex (C ⥤ A) ℕ} (φ : K ⟶ L) [QuasiIso φ]
    (hK : ∀ p n, IsZero (categoryHomology (K.X p) (n + 1)))
    (hL : ∀ p n, IsZero (categoryHomology (L.X p) (n + 1))) :
    QuasiIso (((colim : (C ⥤ A) ⥤ A).mapHomologicalComplex _).map φ) := by
  have := quasiIso_totalAugmentation₂ hK
  have := quasiIso_totalAugmentation₂ hL
  have : QuasiIso (HomologicalComplex₂.total.map ((HomologicalComplex₂.flipFunctor A _ _).map
      (((categoryChainComplexFunctor C A).mapHomologicalComplex _).map φ))
        (ComplexShape.down ℕ)) :=
    (HomologicalComplex₂.quasiIso_total_map_flip_iff _ _).2 <|
      HomologicalComplex₂.quasiIso_total_map_of_rows _ fun q ↦
        -- The row `q` is by definition the image of `φ` under the exact functor of `q`-chains.
        inferInstanceAs (QuasiIso (((categoryChainComplexFunctor C A ⋙
          HomologicalComplex.eval A _ q).mapHomologicalComplex _).map φ))
  rw [← quasiIso_iff_comp_left (totalAugmentation₂ K), ← total_map_totalAugmentation₂]
  infer_instance

end Complex

variable {M : C ⥤ A} (P : ProjectiveResolution M)

/-- The augmentation of the column `0` of the bicomplex of `P` to `categoryChainComplex M`
induced by the augmentation of `P`. -/
private abbrev resolutionAugmentation :
    (categoryBicomplex P.complex).X 0 ⟶ categoryChainComplex M :=
  categoryChainComplexMap (P.π.f 0)

private lemma categoryBicomplex_d_comp_resolutionAugmentation :
    (categoryBicomplex P.complex).d 1 0 ≫ resolutionAugmentation P = 0 := by
  rw [Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp, P.complex_d_comp_π_f_zero,
    Functor.map_zero]

/-- The augmentation `Tot(categoryBicomplex P.complex) ⟶ categoryChainComplex M`. -/
private abbrev totalAugmentation₁ :
    (categoryBicomplex P.complex).total (ComplexShape.down ℕ) ⟶ categoryChainComplex M :=
  (categoryBicomplex P.complex).totalAugmentation _
    (categoryBicomplex_d_comp_resolutionAugmentation P)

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

/-- The rows of `categoryBicomplex P.complex` are the images of `P` under the exact functors
`M ↦ (categoryChainComplex M).X q`, so they resolve the degree `q` chains of `M`. -/
private lemma quasiIso_categoryBicomplex_row [AB4OfSize.{max u v} A] (q : ℕ) :
    QuasiIso ((ChainComplex.toSingle₀Equiv
      (((HomologicalComplex.eval A _ q).mapHomologicalComplex _).obj (categoryBicomplex P.complex))
        ((categoryChainComplex M).X q)).symm ⟨(resolutionAugmentation P).f q,
          HomologicalComplex₂.row_d_comp_f_eq_zero _ _
            (categoryBicomplex_d_comp_resolutionAugmentation P) q⟩) := by
  let G := categoryChainComplexFunctor C A ⋙ HomologicalComplex.eval A _ q
  -- The row `q` is by definition the image of `P.complex` under `G`.
  have e : (ChainComplex.toSingle₀Equiv
      (((HomologicalComplex.eval A _ q).mapHomologicalComplex _).obj (categoryBicomplex P.complex))
        ((categoryChainComplex M).X q)).symm ⟨(resolutionAugmentation P).f q,
          HomologicalComplex₂.row_d_comp_f_eq_zero _ _
            (categoryBicomplex_d_comp_resolutionAugmentation P) q⟩ =
      (G.mapHomologicalComplex _).map P.π ≫ (singleMapHomologicalComplex G _ 0).hom.app M := by
    refine HomologicalComplex.to_single_hom_ext ?_
    rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
    simp [G, resolutionAugmentation]
  rw [e]
  infer_instance

private instance [AB4OfSize.{max u v} A] : QuasiIso (totalAugmentation₁ P) :=
  HomologicalComplex₂.quasiIso_totalAugmentation_of_quasiIso_rows _ _ _
    (quasiIso_categoryBicomplex_row P)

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
  have := quasiIso_totalAugmentation₂ (K := P.complex)
    fun p n ↦ isZero_categoryHomology_succ_of_projective (P.complex.X p) n
  (asIso (homologyMap (totalAugmentation₁ P) n)).symm ≪≫
    homologyMapIso ((categoryBicomplex P.complex).totalFlipIso _).symm n ≪≫
      asIso (homologyMap (totalAugmentation₂ P.complex) n)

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
  have h₃ : ((categoryBicomplex P.complex).totalFlipIso (ComplexShape.down ℕ)).inv ≫
      HomologicalComplex₂.total.map ((HomologicalComplex₂.flipFunctor A _ _).map Φ)
        (ComplexShape.down ℕ) = HomologicalComplex₂.total.map Φ (ComplexShape.down ℕ) ≫
          ((categoryBicomplex Q.complex).totalFlipIso (ComplexShape.down ℕ)).inv := by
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

/-- The derived-colimit comparison is natural along a chain map of projective resolutions
lifting a coefficient transformation. -/
@[reassoc]
lemma categoryHomologyIsoLeftDerivedObj_hom_naturality [HasProjectiveResolutions (C ⥤ A)]
    {N : C ⥤ A} (f : M ⟶ N) (Q : ProjectiveResolution N) (φ : P.complex ⟶ Q.complex)
    (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) (n : ℕ) :
    categoryHomologyMap f n ≫ (Q.categoryHomologyIsoLeftDerivedObj n).hom =
      (P.categoryHomologyIsoLeftDerivedObj n).hom ≫ (colim.leftDerived n).map f := by
  simp only [categoryHomologyIsoLeftDerivedObj_hom, categoryHomologyIso_hom_naturality_assoc
    P f Q φ comm, assoc, isoLeftDerivedObj_inv_naturality f P Q φ comm, Functor.comp_map,
    homologyFunctor_map]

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
      simpa using (projectiveResolution M).categoryHomologyIsoLeftDerivedObj_hom_naturality
        f (projectiveResolution N) _ (ProjectiveResolution.lift_commutes_zero f _ _) n

@[simp]
lemma categoryHomologyNatIsoLeftDerivedColim_hom_app (n : ℕ) (M : C ⥤ A) :
    (categoryHomologyNatIsoLeftDerivedColim C A n).hom.app M =
      ((projectiveResolution M).categoryHomologyIsoLeftDerivedObj n).hom :=
  (rfl)

end TauCeti

end

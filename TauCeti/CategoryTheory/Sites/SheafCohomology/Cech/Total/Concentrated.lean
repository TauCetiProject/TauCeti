/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence
public import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Colimit
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Colimit
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.LongExactSequence

/-!
# Čech hypercohomology of complexes concentrated in one degree

Let `P` be a presheaf of integer-graded complexes whose values all vanish outside the degree `k`,
for instance a presheaf `F` placed in degree `k`. Its total Čech complex on a family `U` is the
Čech complex of the presheaf `P ⋙ eval k` of degree `k` terms, extended by zero to the integers
and shifted by `-k` (`TauCeti.CategoryTheory.cechTotalComplexIsoOfIsZero`). These identifications
commute with refinement maps, so for any system of families they induce
`H^(k + m)(P) ≅ H^m(P ⋙ eval k)` between Čech hypercohomology and Čech cohomology
(`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero`). In degrees below `k` the Čech
hypercohomology of `P` vanishes, by
`TauCeti.CategoryTheory.isZero_cechHypercohomology_obj_of_lt`.

The comparison passes through the flip of the extended Čech bicomplex, which is concentrated in
its column `k`. Its total complex is that column shifted by `-k`, the column being the Čech
complex of the degree `k` terms.

For a sequence `S.X₁ ⟶ S.X₂ ⟶ S.X₃` of presheaves of complexes whose total Čech complexes are short
exact, with `S.X₃` concentrated in the degree `k` and `S.X₁` in the degree `k + 1`, and such that
`S.g` is invertible in the degree `k` and `S.f` in the degree `k + 1`, these identifications turn
the connecting map of total Čech cohomology on a fixed family
(`TauCeti.CategoryTheory.δ_comp_homologyCechTotalComplexIsoOfIsZero_hom`), and that of Čech
hypercohomology
(`TauCeti.CategoryTheory.cechHypercohomologyδ_comp_cechHypercohomologyIsoOfIsZero_hom`),
into the map on Čech cohomology induced by the differential of `S.X₂` from the degree `k` to the
degree `k + 1`, with no sign. On a fixed family the flipped bicomplexes form a short exact sequence
concentrated in the columns `k` and `k + 1`, whose connecting map is computed by
`HomologicalComplex₂.totalShortComplex_δ_comp_homologyMap_shiftIsoTotalOfIsZero_inv`.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25: total Čech complexes of complexes of
  presheaves, which for a complex in a single degree recover the Čech complex of §20.9.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex₂

universe w t v v' u u'

namespace TauCeti.CategoryTheory

section

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Preadditive A] [HasZeroObject A] [HasProducts.{w} A]
  [HasCoproducts.{0} A]

section FixedFamily

variable {ι κ : Type w} (U : ι → C) {V : κ → C} (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (k : ℤ)
  (hP : ∀ X q, q ≠ k → IsZero ((P.obj X).X q))

omit [HasCoproducts.{0} A] in
include hP in
/-- The rows of the zero-extended Čech bicomplex away from the degree `k` vanish. -/
private lemma isZero_flip_extend_cechComplexFunctor_obj_X (q : ℤ) (hq : q ≠ k) :
    IsZero (HomologicalComplex₂.flip
      (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat) |>.X q) := by
  refine IsZero.of_iso ?_ (extendedCechRowIso U P q)
  apply (ComplexShape.embeddingUpNat.extendFunctor A).map_isZero
  exact (cechComplexFunctor U).map_isZero (Functor.isZero _ fun X ↦ hP X q hq)

/-- **The total Čech complex of a complex concentrated in one degree.** If the values of a
presheaf of complexes `P` vanish outside the degree `k`, its total Čech complex on a family `U`
is the Čech complex of the presheaf of degree `k` terms, extended by zero to the integers and
shifted by `-k`. -/
def cechTotalComplexIsoOfIsZero :
    (cechTotalComplexFunctor U).obj P ≅
      (((cechComplexFunctor U).obj (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k)).extend
        ComplexShape.embeddingUpNat)⟦-k⟧ :=
  (HomologicalComplex₂.totalFlipIso
    (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat) _).symm ≪≫
    (shiftIsoTotalOfIsZero ((flipFunctor A _ _).obj
      (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat)) k
        (isZero_flip_extend_cechComplexFunctor_obj_X U P k hP)).symm ≪≫
    (shiftFunctor _ (-k)).mapIso (extendedCechRowIso U P k)

/-- The comparison `cechTotalComplexIsoOfIsZero` commutes with the maps induced by raw
refinements of families. -/
@[reassoc]
lemma cechTotalComplexMap_comp_cechTotalComplexIsoOfIsZero_hom
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechTotalComplexMap P φ ≫ (cechTotalComplexIsoOfIsZero U P k hP).hom =
      (cechTotalComplexIsoOfIsZero V P k hP).hom ≫
        (HomologicalComplex.extendMap
          (cechComplexMap (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k) φ)
            ComplexShape.embeddingUpNat)⟦-k⟧' := by
  simp only [cechTotalComplexIsoOfIsZero, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    cechTotalComplexMap_def, total_map_totalFlipIso_inv_assoc, Category.assoc]
  rw [shiftIsoTotalOfIsZero_inv_naturality_assoc ((flipFunctor A _ _).obj
      (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat)) k
      (isZero_flip_extend_cechComplexFunctor_obj_X U P k hP)
      (isZero_flip_extend_cechComplexFunctor_obj_X V P k hP),
    ← Functor.map_comp, extendedCechRowIso_hom_comp_cechComplexMap, Functor.map_comp]
  simp only [HomologicalComplex₂.flipFunctor_obj]

end FixedFamily

variable [CategoryWithHomology A] {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) [HasColimitsOfShape J A]
  (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (k : ℤ) (hP : ∀ X q, q ≠ k → IsZero ((P.obj X).X q))
  (n : ℤ) (m : ℕ) (h : k + m = n)

/-- The fixed-family comparison of total cohomology in degree `n = k + m` with Čech cohomology in
degree `m`, for a presheaf of complexes `P` whose values vanish outside the degree `k`: the
cohomology of `cechTotalComplexIsoOfIsZero`, followed by the identifications of the cohomology of a
shifted complex and of an extended complex. -/
def homologyCechTotalComplexIsoOfIsZero {ι : Type w} (U : ι → C) :
    ((cechTotalComplexFunctor U).obj P).homology n ≅
      ((cechComplexFunctor U).obj (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k)).homology
        m :=
  (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n).mapIso
      (cechTotalComplexIsoOfIsZero U P k hP) ≪≫
    ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso (-k) n m
      (by omega)).app _ ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat (j := m) rfl

/-- The fixed-family comparison commutes with the maps induced by raw refinements. -/
@[reassoc]
lemma homologyMap_cechTotalComplexMap_comp_homologyCechTotalComplexIsoOfIsZero_hom
    {ι κ : Type w} {U : ι → C} {V : κ → C}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    HomologicalComplex.homologyMap (cechTotalComplexMap P φ) n ≫
        (homologyCechTotalComplexIsoOfIsZero P k hP n m h U).hom =
      (homologyCechTotalComplexIsoOfIsZero P k hP n m h V).hom ≫
        HomologicalComplex.homologyMap
          (cechComplexMap (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k) φ) m := by
  simp only [homologyCechTotalComplexIsoOfIsZero, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    HomologicalComplex.homologyFunctor_map, Category.assoc]
  rw [← HomologicalComplex.homologyMap_comp_assoc,
    cechTotalComplexMap_comp_cechTotalComplexIsoOfIsZero_hom,
    HomologicalComplex.homologyMap_comp_assoc,
    CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app_assoc,
    HomologicalComplex.extendHomologyIso_hom_naturality]

/-- **Čech hypercohomology of a complex concentrated in one degree.** If the values of a
presheaf of complexes `P` vanish outside the degree `k`, then for any system of families its
degree `k + m` Čech hypercohomology is the degree `m` Čech cohomology of the presheaf
`P ⋙ eval k` of its degree `k` terms. -/
def cechHypercohomologyIsoOfIsZero :
    (cechHypercohomology A E hE n).obj P ≅
      (cechCohomology A E hE m).obj (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k) :=
  HasColimit.isoOfNatIso (NatIso.ofComponents
    (fun j ↦ homologyCechTotalComplexIsoOfIsZero P k hP n m h (E j).obj)
    fun {i j} f ↦ by
      rw [Functor.flip_obj_map, cechHypercohomologyDiagram_map A E hE n f (hE (leOfHom f)).some,
        cechCohomologyDiagram_flip_obj_map E hE m _ f (hE (leOfHom f)).some,
        cechTotalComplexHomologyMap_app]
      exact homologyMap_cechTotalComplexMap_comp_homologyCechTotalComplexIsoOfIsZero_hom
        P k hP n m h _)

/-- On the structure map of a family `E j`, `cechHypercohomologyIsoOfIsZero` is induced by
`cechTotalComplexIsoOfIsZero` on cohomology, followed by the identifications of the cohomology of
a shifted complex and of an extended complex. -/
@[reassoc (attr := simp)]
lemma cechHypercohomologyι_app_cechHypercohomologyIsoOfIsZero_hom (j : J) :
    (cechHypercohomologyι E hE n j).app P ≫ (cechHypercohomologyIsoOfIsZero E hE P k hP n m h).hom =
      HomologicalComplex.homologyMap (cechTotalComplexIsoOfIsZero (E j).obj P k hP).hom n ≫
        ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso (-k) n m
          (by omega)).hom.app _ ≫
        (HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat (j := m) rfl).hom ≫
        (cechCohomologyι E hE m j).app (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k) := by
  rw [cechHypercohomologyι_app, cechCohomologyι_app]
  -- the component of the natural isomorphism is the triple composite, up to associativity; its
  -- endpoints are the objects of `cechHypercohomologyDiagram` and `cechCohomologyDiagram` only up
  -- to unfolding these definitions, so the composite cannot be rewritten by `simp`
  exact (HasColimit.ι_isoOfNatIso_hom _ j).trans
    ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))

end

/-! ### Connecting maps between adjacent degrees -/

section Connecting

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Abelian A] [HasProducts.{w} A] [HasCoproducts.{0} A]

/-- The flipped zero-extended Čech bicomplexes of a short complex of presheaves of complexes. -/
private abbrev flipExtendCechShortComplex {ι : Type w} (U : ι → C)
    (S : ShortComplex (Cᵒᵖ ⥤ CochainComplex A ℤ)) :
    ShortComplex (HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) :=
  S.map (cechComplexFunctor U ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙
    (flipEquivalence A _ _).functor)

section ConnectingFixedFamily

variable {ι : Type w} (U : ι → C) (S : ShortComplex (Cᵒᵖ ⥤ CochainComplex A ℤ)) (k : ℤ)

/-- The comparison of the total complexes of the flipped bicomplexes with the total Čech
complexes, by the signed isomorphisms `HomologicalComplex₂.totalFlipIso`. -/
private def totalFlipExtendCechShortComplexIso :
    HomologicalComplex₂.totalShortComplex (ComplexShape.up ℤ) (flipExtendCechShortComplex U S) ≅
      S.map (cechTotalComplexFunctor U) :=
  ShortComplex.isoMk
    (HomologicalComplex₂.totalFlipIso _ (ComplexShape.up ℤ))
    (HomologicalComplex₂.totalFlipIso _ (ComplexShape.up ℤ))
    (HomologicalComplex₂.totalFlipIso _ (ComplexShape.up ℤ))
    (HomologicalComplex₂.total_map_flip_totalFlipIso_hom (HomologicalComplex.extendMap
      ((cechComplexFunctor U).map S.f) ComplexShape.embeddingUpNat) _).symm
    (HomologicalComplex₂.total_map_flip_totalFlipIso_hom (HomologicalComplex.extendMap
      ((cechComplexFunctor U).map S.g) ComplexShape.embeddingUpNat) _).symm

omit [HasCoproducts.{0} A] in
/-- A morphism of presheaves of complexes which is invertible in the internal degree `q` induces an
isomorphism between the columns `q` of the flipped zero-extended Čech bicomplexes, which are the
rows `q` of the zero-extended Čech bicomplexes. -/
private lemma isIso_flipFunctor_map_extendMap_f {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q)
    (q : ℤ) [IsIso (Functor.whiskerRight α (HomologicalComplex.eval A (ComplexShape.up ℤ) q))] :
    IsIso (((flipFunctor A _ _).map (HomologicalComplex.extendMap ((cechComplexFunctor U).map α)
      ComplexShape.embeddingUpNat)).f q) := by
  have e := extendedCechRowIso_hom_naturality U P α q
  rw [← Iso.eq_comp_inv] at e
  rw [e]
  have := (ComplexShape.embeddingUpNat.extendFunctor A).map_isIso
    ((cechComplexFunctor U).map
      (Functor.whiskerRight α (HomologicalComplex.eval A (ComplexShape.up ℤ) q)))
  exact IsIso.comp_isIso' (IsIso.comp_isIso' inferInstance this) inferInstance

/-- The map `S.X₃ ⋙ eval k ⟶ S.X₁ ⋙ eval (k + 1)` of degree-wise coefficients induced by the
differential of `S.X₂`, when `S.g` is invertible in degree `k` and `S.f` in degree `k + 1`. -/
private noncomputable abbrev connectingCoefficientMap
    [IsIso (Functor.whiskerRight S.f (HomologicalComplex.eval A (ComplexShape.up ℤ) (k + 1)))]
    [IsIso (Functor.whiskerRight S.g (HomologicalComplex.eval A (ComplexShape.up ℤ) k))] :
    S.X₃ ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k ⟶
      S.X₁ ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) (k + 1) :=
  inv (Functor.whiskerRight S.g (HomologicalComplex.eval A (ComplexShape.up ℤ) k)) ≫
    Functor.whiskerLeft S.X₂ (HomologicalComplex.dNatTrans A (ComplexShape.up ℤ) k (k + 1)) ≫
    inv (Functor.whiskerRight S.f (HomologicalComplex.eval A (ComplexShape.up ℤ) (k + 1)))

/-- Read through the identifications `extendedCechRowIso` of the columns of the flipped bicomplexes
with zero-extended Čech complexes, the map from the column `k` of the last term to the column
`k + 1` of the first term induced by the middle term is the map of Čech complexes induced by
`connectingCoefficientMap`. -/
private lemma flipExtendCechShortComplex_connecting_comp_extendedCechRowIso_hom
    [IsIso (Functor.whiskerRight S.f (HomologicalComplex.eval A (ComplexShape.up ℤ) (k + 1)))]
    [IsIso (Functor.whiskerRight S.g (HomologicalComplex.eval A (ComplexShape.up ℤ) k))]
    [IsIso ((flipExtendCechShortComplex U S).g.f k)]
    [IsIso ((flipExtendCechShortComplex U S).f.f (k + 1))] :
    (inv ((flipExtendCechShortComplex U S).g.f k) ≫
        (flipExtendCechShortComplex U S).X₂.d k (k + 1) ≫
          inv ((flipExtendCechShortComplex U S).f.f (k + 1))) ≫
        (extendedCechRowIso U S.X₁ (k + 1)).hom =
      (extendedCechRowIso U S.X₃ k).hom ≫ HomologicalComplex.extendMap
        ((cechComplexFunctor U).map (connectingCoefficientMap S k))
          ComplexShape.embeddingUpNat := by
  -- the maps of `flipExtendCechShortComplex` are those of `extendedCechRowIso_hom_naturality`
  dsimp only [ShortComplex.map_f, ShortComplex.map_g, ShortComplex.map_X₂, Functor.comp_map,
    Functor.comp_obj, ComplexShape.Embedding.extendFunctor_map,
    ComplexShape.Embedding.extendFunctor_obj, flipEquivalence_functor,
    HomologicalComplex₂.flipFunctor_obj]
  have := isIso_flipFunctor_map_extendMap_f U S.f (k + 1)
  have hg := extendedCechRowIso_hom_naturality U S.X₂ S.g k
  have hf := extendedCechRowIso_hom_naturality U S.X₁ S.f (k + 1)
  have hd := flip_d_extendedCechRowIso_hom U S.X₂ k (k + 1)
  have hf' : inv (((HomologicalComplex₂.flipFunctor A _ _).map (HomologicalComplex.extendMap
      ((cechComplexFunctor U).map S.f) ComplexShape.embeddingUpNat)).f (k + 1)) ≫
      (extendedCechRowIso U S.X₁ (k + 1)).hom =
      (extendedCechRowIso U S.X₂ (k + 1)).hom ≫ HomologicalComplex.extendMap
        ((cechComplexFunctor U).map (inv (Functor.whiskerRight S.f
          (HomologicalComplex.eval A (ComplexShape.up ℤ) (k + 1)))))
          ComplexShape.embeddingUpNat := by
    rw [IsIso.inv_comp_eq, reassoc_of% hf, ← HomologicalComplex.extendMap_comp,
      ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
      HomologicalComplex.extendMap_id, Category.comp_id]
  simp only [Category.assoc, IsIso.inv_comp_eq, hf', reassoc_of% hg]
  rw [reassoc_of% hd, ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    ← Functor.map_comp, ← Functor.map_comp, connectingCoefficientMap, IsIso.hom_inv_id_assoc]

/-- **The connecting map between adjacent concentrated degrees on a fixed family.** Let `S` be a
sequence of presheaves of complexes whose total Čech complexes on the family `U` are short exact,
whose first term is concentrated in the degree `k' = k + 1` and whose last term is concentrated in
the degree `k`, and assume that `S.g` is invertible in degree `k` and `S.f` in degree `k'`. Read
through the identifications `homologyCechTotalComplexIsoOfIsZero` of both sides with Čech
cohomology on `U`, the connecting map `H^(k + m)(S.X₃) ⟶ H^(k + m + 1)(S.X₁)` of total Čech
cohomology is the map on degree `m` Čech cohomology induced by the differential of `S.X₂` from the
degree `k` to the degree `k'`, without sign. -/
theorem δ_comp_homologyCechTotalComplexIsoOfIsZero_hom
    (hS : (S.map (cechTotalComplexFunctor U)).ShortExact) (k' : ℤ) (hk : k + 1 = k')
    (h₁ : ∀ X q, q ≠ k' → IsZero ((S.X₁.obj X).X q))
    (h₃ : ∀ X q, q ≠ k → IsZero ((S.X₃.obj X).X q))
    [IsIso (Functor.whiskerRight S.f (HomologicalComplex.eval A (ComplexShape.up ℤ) k'))]
    [IsIso (Functor.whiskerRight S.g (HomologicalComplex.eval A (ComplexShape.up ℤ) k))]
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) (m : ℕ) (hm : k + m = n₀) :
    hS.δ n₀ n₁ (by simpa using h) ≫
        (homologyCechTotalComplexIsoOfIsZero S.X₁ k' h₁ n₁ m (by omega) U).hom =
      (homologyCechTotalComplexIsoOfIsZero S.X₃ k h₃ n₀ m hm U).hom ≫
        HomologicalComplex.homologyMap ((cechComplexFunctor U).map
          (inv (Functor.whiskerRight S.g (HomologicalComplex.eval A (ComplexShape.up ℤ) k)) ≫
            Functor.whiskerLeft S.X₂ (HomologicalComplex.dNatTrans A (ComplexShape.up ℤ) k k') ≫
              inv (Functor.whiskerRight S.f
                (HomologicalComplex.eval A (ComplexShape.up ℤ) k')))) m := by
  subst hk
  have : IsIso ((flipExtendCechShortComplex U S).g.f k) :=
    isIso_flipFunctor_map_extendMap_f U S.g k
  have : IsIso ((flipExtendCechShortComplex U S).f.f (k + 1)) :=
    isIso_flipFunctor_map_extendMap_f U S.f (k + 1)
  have hL := ShortComplex.shortExact_of_iso (totalFlipExtendCechShortComplexIso U S).symm hS
  have key := HomologicalComplex₂.totalShortComplex_δ_comp_homologyMap_shiftIsoTotalOfIsZero_inv
    (flipExtendCechShortComplex U S) k
    (isZero_flip_extend_cechComplexFunctor_obj_X U S.X₁ (k + 1) h₁)
    (isZero_flip_extend_cechComplexFunctor_obj_X U S.X₃ k h₃) hL n₀ n₁ m h hm
  -- the outer terms of `flipExtendCechShortComplex` are those of `cechTotalComplexIsoOfIsZero`
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃, Functor.comp_obj,
    ComplexShape.Embedding.extendFunctor_obj, flipEquivalence_functor] at key
  -- the signed flips `totalFlipIso` of the outer terms cancel against those of the comparison
  have e₁ (n : ℤ) : HomologicalComplex.homologyMap
      (totalFlipExtendCechShortComplexIso U S).hom.τ₁ n ≫
        HomologicalComplex.homologyMap (totalFlipIso _ _).inv n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp]
    exact (congrArg (HomologicalComplex.homologyMap · n) (Iso.hom_inv_id _)).trans
      (HomologicalComplex.homologyMap_id _ n)
  have e₃ (n : ℤ) : HomologicalComplex.homologyMap
      (totalFlipExtendCechShortComplexIso U S).hom.τ₃ n ≫
        HomologicalComplex.homologyMap (totalFlipIso _ _).inv n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp]
    exact (congrArg (HomologicalComplex.homologyMap · n) (Iso.hom_inv_id _)).trans
      (HomologicalComplex.homologyMap_id _ n)
  rw [← cancel_epi (HomologicalComplex.homologyMap
    (totalFlipExtendCechShortComplexIso U S).hom.τ₃ n₀),
    ← HomologicalComplex.HomologySequence.δ_naturality_assoc _ hL]
  simp only [homologyCechTotalComplexIsoOfIsZero, cechTotalComplexIsoOfIsZero,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap_comp, Category.assoc,
    reassoc_of% e₁, reassoc_of% e₃,
    CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app_assoc]
  -- the connecting map of the flipped bicomplexes, then the comparison of their columns
  rw [reassoc_of% key, ← HomologicalComplex.extendHomologyIso_hom_naturality,
    ← HomologicalComplex.homologyMap_comp_assoc,
    flipExtendCechShortComplex_connecting_comp_extendedCechRowIso_hom,
    HomologicalComplex.homologyMap_comp_assoc]
  -- `ComplexShape.embeddingUpNat.f m` is `m` by definition
  rfl

end ConnectingFixedFamily

variable {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) [HasColimitsOfShape J A]

/-- **The connecting map between adjacent concentrated degrees.** Let `S` be a sequence of
presheaves of complexes whose total Čech complexes on the chosen families are short exact, whose
first term is concentrated in the degree `k' = k + 1` and whose last term is concentrated in the
degree `k`, and assume that `S.g` is invertible in degree `k` and `S.f` in degree `k'`. Read
through the identifications `cechHypercohomologyIsoOfIsZero` of both sides with Čech cohomology, the
connecting map `H^(k + m)(S.X₃) ⟶ H^(k + m + 1)(S.X₁)` is the map on degree `m` Čech cohomology
induced by the differential of `S.X₂` from the degree `k` to the degree `k'`, without sign. -/
theorem cechHypercohomologyδ_comp_cechHypercohomologyIsoOfIsZero_hom
    {S : ShortComplex (Cᵒᵖ ⥤ CochainComplex A ℤ)}
    (hS : ∀ j, (S.map (cechTotalComplexFunctor (E j).obj)).ShortExact) (k k' : ℤ) (hk : k + 1 = k')
    (h₁ : ∀ X q, q ≠ k' → IsZero ((S.X₁.obj X).X q))
    (h₃ : ∀ X q, q ≠ k → IsZero ((S.X₃.obj X).X q))
    [IsIso (Functor.whiskerRight S.f (HomologicalComplex.eval A (ComplexShape.up ℤ) k'))]
    [IsIso (Functor.whiskerRight S.g (HomologicalComplex.eval A (ComplexShape.up ℤ) k))]
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) (m : ℕ) (hm : k + m = n₀) :
    cechHypercohomologyδ E hE hS n₀ n₁ h ≫
        (cechHypercohomologyIsoOfIsZero E hE S.X₁ k' h₁ n₁ m (by omega)).hom =
      (cechHypercohomologyIsoOfIsZero E hE S.X₃ k h₃ n₀ m hm).hom ≫
        (cechCohomology A E hE m).map
          (inv (Functor.whiskerRight S.g (HomologicalComplex.eval A (ComplexShape.up ℤ) k)) ≫
            Functor.whiskerLeft S.X₂ (HomologicalComplex.dNatTrans A (ComplexShape.up ℤ) k k') ≫
              inv (Functor.whiskerRight S.f
                (HomologicalComplex.eval A (ComplexShape.up ℤ) k'))) := by
  refine cechHypercohomology_obj_hom_ext fun j ↦ ?_
  have key := δ_comp_homologyCechTotalComplexIsoOfIsZero_hom (E j).obj S k (hS j) k' hk h₁ h₃ n₀
    n₁ h m hm
  simp only [homologyCechTotalComplexIsoOfIsZero, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    HomologicalComplex.homologyFunctor_map, Category.assoc] at key
  rw [cechHypercohomologyι_app_δ_assoc, cechHypercohomologyι_app_cechHypercohomologyIsoOfIsZero_hom,
    cechHypercohomologyι_app_cechHypercohomologyIsoOfIsZero_hom_assoc]
  -- the components of `cechCohomologyDiagram` are the fixed-family Čech cohomology functors, so
  -- the objects of these composites agree only up to unfolding, and `rw` cannot see them
  exact ((reassoc_of% key) _).trans (congrArg (_ ≫ _ ≫ ·) ((congrArg (_ ≫ ·)
    ((cechCohomologyι E hE m j).naturality _)).trans (Category.assoc _ _ _).symm))

end Connecting

end TauCeti.CategoryTheory

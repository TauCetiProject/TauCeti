/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Sites.LeftExact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.Limits
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.InverseLimit
import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import TauCeti.CategoryTheory.Abelian.GrothendieckCategory.FunctorCategory
import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic
import TauCeti.CategoryTheory.CofilteredSystem
import TauCeti.CategoryTheory.Limits.Types.SectionOfCone
import TauCeti.CategoryTheory.Preadditive.Injective.FunctorCategory
import TauCeti.CategoryTheory.Sites.ExactImageSieve

/-!
# Cohomology of an inverse limit of abelian sheaves

Let `F` be an inverse sequence of abelian sheaves on a small site, with limit sheaf `c.pt`. This
file compares the cohomology of `c.pt` with the limit of the cohomology groups of the sheaves
`F.obj k`, when the objects of a class `P` cover every object, the cohomology groups over the
objects of `P` are Mittag-Leffler in all degrees, and compatible families of classes of
positive degree over the objects of `P` vanish locally. The transition maps
`F.obj (k + 1) ⟶ F.obj k` need not be surjective.

An injective resolution of `F` in the category of inverse sequences has as its limit an acyclic
resolution of `c.pt`, and the Milnor sequence for its complexes of sections gives the comparison.

## Main results

* `CategoryTheory.Sheaf.surjective_sectionOfCone_cohomologyPresheaf`: under these hypotheses,
  `Hⁿ(V, c.pt)` maps onto the limit of the groups `Hⁿ(V, F.obj k)`, for every object `V`.
* `CategoryTheory.Sheaf.injective_sectionOfCone_cohomologyPresheaf`: under these hypotheses, this
  map is injective, if the groups `Hⁿ⁻¹(V, F.obj k)` are Mittag-Leffler.

## References

* A. Grothendieck, *Éléments de géométrie algébrique III₁*, Publ. Math. IHÉS 11 (1961), Chapter 0,
  Proposition 13.3.1.
* U. Jannsen, *Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245, §1.
-/

public section

universe v

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf

variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] {F : ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{v}}

/-- The homology presheaf in degree `n` of a complex of sheaves. -/
private noncomputable abbrev homologyPresheaf (J : GrothendieckTopology C) (n : ℕ) :
    CochainComplex (Sheaf J AddCommGrpCat.{v}) ℕ ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{v} :=
  (sheafToPresheaf J AddCommGrpCat.{v}).mapHomologicalComplex _ ⋙
    HomologicalComplex.homologyFunctor _ _ n

/-- An injective sheaf has no higher cohomology. -/
private theorem subsingleton_H'_succ_of_injective (K : Sheaf J AddCommGrpCat.{v}) [Injective K]
    (V : C) (k : ℕ) :
    Subsingleton (K.H' (k + 1) V) := by
  have : Subsingleton
      (Abelian.Ext ((TauCeti.CategoryTheory.freeYonedaSheafFunctor J).obj V) K (k + 1)) :=
    subsingleton_of_forall_eq 0 fun e ↦ e.eq_zero_of_injective
  exact (K.H'AddEquivExt _ V).injective.subsingleton

variable (I : InjectiveResolution F)

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- The augmentation of the resolution of `F.obj k` composes to zero with the differential. -/
private theorem ι₀_app_comp_d (k : ℕᵒᵖ) :
    I.ι₀.app k ≫ (I.cocomplex.asFunctor.obj k).d 0 1 = 0 :=
  NatTrans.congr_app I.ι₀_comp_d k

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- The resolution of `F.obj k` is exact at its first term. -/
private theorem exact_ι₀_app (k : ℕᵒᵖ) : (ShortComplex.mk (I.ι₀.app k)
    ((I.cocomplex.asFunctor.obj k).d 0 1) (ι₀_app_comp_d I k)).Exact :=
  I.exact_ι₀.map ((evaluation _ _).obj k)

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- The resolution of `F.obj k` is exact in positive degrees. -/
private theorem exactAt_succ_term (k : ℕᵒᵖ) (j : ℕ) :
    (I.cocomplex.asFunctor.obj k).ExactAt (j + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 2) (by simp) (by simp)]
  exact (I.exact_succ j).map ((evaluation _ _).obj k)

/-- The terms of the resolution of `F.obj k` have no higher cohomology. -/
private theorem subsingleton_H'_term (k : ℕᵒᵖ) (V : C) (j n : ℕ) :
    Subsingleton (((I.cocomplex.asFunctor.obj k).X j).H' (n + 1) V) :=
  have : Injective ((I.cocomplex.asFunctor.obj k).X j) := Injective.functor_obj (I.cocomplex.X j) k
  subsingleton_H'_succ_of_injective _ V n

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- The augmentation of the resolution of `F.obj k` is a monomorphism. -/
private theorem mono_ι₀_app (k : ℕᵒᵖ) : Mono (I.ι₀.app k) :=
  (NatTrans.mono_iff_mono_app _).1 inferInstance k

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- `mono_ι₀_app`, with the target written as a term of the resolution. -/
private theorem mono_ι₀_app' (k : ℕᵒᵖ) :
    @Mono _ _ (F.obj k) ((I.cocomplex.asFunctor.obj k).X 0) (I.ι₀.app k) := mono_ι₀_app I k

/-- The homology presheaf of the resolution of `F.obj k` is its cohomology presheaf. -/
private noncomputable def homologyPresheafIsoTerm (n : ℕ) (k : ℕᵒᵖ) :
    (homologyPresheaf J n).obj (I.cocomplex.asFunctor.obj k) ≅ (F.obj k).cohomologyPresheaf n :=
  have := mono_ι₀_app' I k
  H'.homologyIsoCohomologyPresheaf (K := I.cocomplex.asFunctor.obj k) (I.ι₀.app k)
    (ι₀_app_comp_d I k) (exact_ι₀_app I k) (exactAt_succ_term I k)
    (fun V j n ↦ subsingleton_H'_term I k V j n) n

/-- `homologyPresheafIsoTerm` is natural for maps from another acyclic resolution. -/
private theorem homologyPresheafIsoTerm_naturality (n : ℕ) {G : Sheaf J AddCommGrpCat.{v}}
    {K : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℕ} (ι : G ⟶ K.X 0) [Mono ι]
    (h0 : ι ≫ K.d 0 1 = 0) (h1 : (ShortComplex.mk ι (K.d 0 1) h0).Exact)
    (h2 : ∀ j, K.ExactAt (j + 1)) (h3 : ∀ V j k, Subsingleton ((K.X j).H' (k + 1) V))
    (l : ℕᵒᵖ) (φ : G ⟶ F.obj l) (ψ : K ⟶ I.cocomplex.asFunctor.obj l)
    (h : ι ≫ ψ.f 0 = φ ≫ I.ι₀.app l) :
    (homologyPresheaf J n).map ψ ≫ (homologyPresheafIsoTerm I n l).hom =
      (H'.homologyIsoCohomologyPresheaf ι h0 h1 h2 h3 n).hom ≫
        (cohomologyPresheafFunctor J n).map φ :=
  have := mono_ι₀_app' I l
  H'.homologyMap_comp_homologyIsoCohomologyPresheaf_hom (K' := I.cocomplex.asFunctor.obj l)
    ι h0 h1 h2 h3 n (I.ι₀.app l) (ι₀_app_comp_d I l) (exact_ι₀_app I l) (exactAt_succ_term I l)
    (fun V j n ↦ subsingleton_H'_term I l V j n) (φ := φ) (ψ := ψ) h

/-- `homologyPresheafIsoTerm` as an isomorphism of inverse systems. -/
private noncomputable def homologyPresheafIso (n : ℕ) :
    I.cocomplex.asFunctor ⋙ homologyPresheaf J n ≅ F ⋙ cohomologyPresheafFunctor J n :=
  NatIso.ofComponents (fun k ↦ homologyPresheafIsoTerm I n k) fun {k l} f ↦
    have := mono_ι₀_app' I k
    homologyPresheafIsoTerm_naturality I n (K := I.cocomplex.asFunctor.obj k) (I.ι₀.app k)
      (ι₀_app_comp_d I k) (exact_ι₀_app I k) (exactAt_succ_term I k)
      (fun V j n ↦ subsingleton_H'_term I k V j n) l (F.map f)
      (I.cocomplex.asFunctor.map f) (I.ι₀.naturality f).symm

/-- Homology of the complex of sections over `V` is the value at `V` of the homology presheaf. -/
private noncomputable def sectionsHomologyIso (V : C) (n : ℕ) :
    ((sheafSections J AddCommGrpCat.{v}).obj (op V)).mapHomologicalComplex (.up ℕ) ⋙
      HomologicalComplex.homologyFunctor _ _ n ≅
    homologyPresheaf J n ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) :=
  Functor.isoWhiskerLeft ((sheafToPresheaf J AddCommGrpCat.{v}).mapHomologicalComplex _)
    (((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V)).mapHomologicalComplexCompHomologyFunctorIso
      (.up ℕ) n)

variable {I} {s : Cone I.cocomplex.asFunctor} (hs : IsLimit s)

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
include hs in
/-- Sections over `V` preserve the limit of the complexes. -/
private theorem nonempty_isLimit_sections (V : C) : Nonempty (IsLimit
    ((((sheafSections J AddCommGrpCat.{v}).obj (op V)).mapHomologicalComplex
      (.up ℕ)).mapCone s)) := by
  have : PreservesLimitsOfShape ℕᵒᵖ ((sheafSections J AddCommGrpCat.{v}).obj (op V)) :=
    inferInstanceAs (PreservesLimitsOfShape ℕᵒᵖ (sheafToPresheaf J AddCommGrpCat.{v} ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V)))
  exact ⟨HomologicalComplex.isLimitOfEval _ _ fun i ↦ isLimitOfPreserves
    (HomologicalComplex.eval _ _ i ⋙ (sheafSections J AddCommGrpCat.{v}).obj (op V)) hs⟩

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
variable (I) in
/-- The transition maps of the complexes of sections are surjective. -/
private theorem surjective_sections_map (V : C) (n i : ℕ) : Function.Surjective
    (((I.cocomplex.asFunctor ⋙ ((sheafSections J AddCommGrpCat.{v}).obj
      (op V)).mapHomologicalComplex (.up ℕ)).map (homOfLE (Nat.le_succ n)).op).f i) := by
  have := Abelian.hasFiniteBiproducts (C := Sheaf J AddCommGrpCat.{v})
  have (a b : ℕᵒᵖ) : HasCoproductsOfShape (a ⟶ b) (Sheaf J AddCommGrpCat.{v}) :=
    hasColimitsOfShape_discrete _ _
  have : IsSplitEpi ((I.cocomplex.X i).map (homOfLE (Nat.le_succ n)).op) :=
    Functor.isSplitEpi_map_of_injective _ _
  exact (AddCommGrpCat.epi_iff_surjective _).1 (inferInstanceAs (Epi
    (((sheafSections J AddCommGrpCat.{v}).obj (op V)).map
      ((I.cocomplex.X i).map (homOfLE (Nat.le_succ n)).op))))

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
include hs in
/-- The homology presheaf of the limit complex maps onto the limit of the homology presheaves. -/
private theorem surjective_homologyPresheaf (V : C) (n : ℕ) :
    Function.Surjective (Types.sectionOfCone
    ((homologyPresheaf J n ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget _).mapCone s)) :=
  (Types.surjective_sectionOfCone_mapCone_iff
    (Functor.isoWhiskerRight (sectionsHomologyIso V n) (CategoryTheory.forget _)) s).1
    (HomologicalComplex.surjective_sectionOfCone_homology
      (nonempty_isLimit_sections hs V).some (surjective_sections_map I V) n)

include hs in
/-- The map of `surjective_homologyPresheaf` is injective, if the cohomology one degree
lower is Mittag-Leffler. -/
private theorem injective_homologyPresheaf (V : C) (n : ℕ)
    (h : ∀ i, i + 1 = n → (F ⋙ cohomologyPresheafFunctor J i ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget AddCommGrpCat).IsMittagLeffler) :
    Function.Injective (Types.sectionOfCone
    ((homologyPresheaf J n ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget _).mapCone s)) :=
  (Types.injective_sectionOfCone_mapCone_iff
    (Functor.isoWhiskerRight (sectionsHomologyIso V n) (CategoryTheory.forget _)) s).1
    (HomologicalComplex.injective_sectionOfCone_homology
      (nonempty_isLimit_sections hs V).some (surjective_sections_map I V) n
      fun i hi ↦ (h i hi).of_iso
        ((Functor.isoWhiskerRight (homologyPresheafIso I i)
          ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙ CategoryTheory.forget _)).symm ≪≫
          Functor.isoWhiskerLeft I.cocomplex.asFunctor
          (Functor.isoWhiskerRight (sectionsHomologyIso V i) (CategoryTheory.forget _)).symm))

/-- The three hypotheses of the main theorems, for the class `P` of objects. -/
private structure LocallyML (F : ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{v}) (P : C → Prop) : Prop where
  cover : ∀ U, Sieve.generate (fun V (_ : V ⟶ U) ↦ P V) ∈ J U
  ml : ∀ V, P V → ∀ i, (F ⋙ cohomologyPresheafFunctor J i ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget AddCommGrpCat).IsMittagLeffler
  zero : ∀ V, P V → ∀ i, ∀ y ∈ (F ⋙ cohomologyPresheafFunctor J (i + 1) ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙ CategoryTheory.forget AddCommGrpCat).sections,
      ∃ S ∈ J V, ∀ ⦃W⦄ (f : W ⟶ V), S f → ∀ k,
        ((F.obj k).cohomologyPresheaf (i + 1)).map f.op (y k) = 0

include hs in
/-- Homology classes of the limit complex in positive degrees vanish locally. -/
private theorem exists_cover_map_eq_zero {P : C → Prop} (hF : LocallyML F P) {U : C} (i : ℕ)
    (z : ((homologyPresheaf J (i + 1)).obj s.pt).obj (op U)) :
    ∃ S ∈ J U, ∀ ⦃W⦄ (f : W ⟶ U), S f → ((homologyPresheaf J (i + 1)).obj s.pt).map f.op z = 0 := by
  let S : Sieve U :=
    { arrows := fun W f ↦ ((homologyPresheaf J (i + 1)).obj s.pt).map f.op z = 0
      downward_closed := fun {W W'} f hf g ↦ by
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hf, map_zero] }
  refine ⟨S, ?_, fun _ _ h ↦ h⟩
  -- restrict `z` to an object `V` of the class `P`; its images in the cohomology of the sheaves
  -- `F.obj k` are a compatible family, which vanishes on a covering sieve `R'` of `V`
  refine J.transitive (hF.cover U) _ fun V₀ f₀ hf₀ ↦ ?_
  obtain ⟨V, a, f, hV, rfl⟩ := hf₀
  rw [Sieve.pullback_comp]
  refine J.pullback_stable a ?_
  let zV := ((homologyPresheaf J (i + 1)).obj s.pt).map f.op z
  obtain ⟨R', hR', h0⟩ := hF.zero V hV i
    (fun k ↦ ((homologyPresheafIso I (i + 1)).hom.app k).app (op V)
      (((homologyPresheaf J (i + 1)).map (s.π.app k)).app (op V) zV)) (fun {k l} g ↦ by
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app ((homologyPresheafIso I (i + 1)).hom.naturality g) (op V))
          (((homologyPresheaf J (i + 1)).map (s.π.app k)).app (op V) zV)
        have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
          (congrArg (homologyPresheaf J (i + 1)).map (s.w g)) (op V)) zV
        rw [Functor.map_comp] at h2
        exact h1.symm.trans (congrArg
          (fun t ↦ ((homologyPresheafIso I (i + 1)).hom.app l).app (op V) t) h2))
  -- on an object `W'` of `P` over `R'`, the class is zero, because the comparison map is injective
  refine J.transitive hR' _ fun W g hg ↦ ?_
  refine J.superset_covering (fun W₀ g₀ hg₀ ↦ ?_) (hF.cover W)
  obtain ⟨W', a, g', hW', rfl⟩ := hg₀
  refine Sieve.downward_closed _ ?_ a
  refine injective_homologyPresheaf hs W' (i + 1) (fun j _ ↦ hF.ml W' hW' j)
    (Subtype.ext (funext fun k ↦ ?_))
  have hinj : Function.Injective (((homologyPresheafIso I (i + 1)).hom.app k).app (op W')) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1
  refine hinj ?_
  have h3 := h0 (g' ≫ g) (R'.downward_closed hg g') k
  have h4 : ((homologyPresheaf J (i + 1)).obj s.pt).map (g' ≫ g).op zV =
      ((homologyPresheaf J (i + 1)).obj s.pt).map ((g' ≫ g) ≫ f).op z :=
    (ConcreteCategory.congr_hom
      (((homologyPresheaf J (i + 1)).obj s.pt).map_comp f.op (g' ≫ g).op) z).symm
  have h5 := (congrArg (fun t ↦ ((homologyPresheafIso I (i + 1)).hom.app k).app (op W')
      (((homologyPresheaf J (i + 1)).map (s.π.app k)).app (op W') t)) h4.symm).trans
    ((congrArg (fun t ↦ ((homologyPresheafIso I (i + 1)).hom.app k).app (op W') t)
      (NatTrans.naturality_apply
        ((homologyPresheaf J (i + 1)).map (s.π.app k)) (g' ≫ g).op zV)).trans
      ((NatTrans.naturality_apply
        ((homologyPresheafIso I (i + 1)).hom.app k) (g' ≫ g).op _).trans h3))
  refine h5.trans (Eq.symm ?_)
  exact (congrArg _ (map_zero
      (((homologyPresheaf J (i + 1)).map (s.π.app k)).app (op W')).hom)).trans
    (map_zero (((homologyPresheafIso I (i + 1)).hom.app k).app (op W')).hom)

include hs in
/-- The limit complex is exact in positive degrees. -/
private theorem exactAt_succ_limit {P : C → Prop} (hF : LocallyML F P) (i : ℕ) :
    s.pt.ExactAt (i + 1) := by
  rw [s.pt.exactAt_iff' i (i + 1) (i + 2) (by simp) (by simp),
    ShortComplex.exact_iff_imageSieve_mem]
  intro U x hx
  let Kp := ((sheafToPresheaf J AddCommGrpCat.{v}).mapHomologicalComplex _).obj s.pt
  obtain ⟨z, hz⟩ := Kp.exists_iCycles_app_eq (i := i + 1) (i + 2) (by simp) (U := op U) x hx
  obtain ⟨S, hS, h⟩ := exists_cover_map_eq_zero hs hF i ((Kp.homologyπ (i + 1)).app (op U) z)
  refine J.superset_covering (fun W f hf ↦ ?_) hS
  have h1 : (Kp.homologyπ (i + 1)).app (op W) ((Kp.cycles (i + 1)).map f.op z) = 0 :=
    (NatTrans.naturality_apply (Kp.homologyπ (i + 1)) f.op z).trans (h f hf)
  have hex : (ShortComplex.mk (Kp.toCycles i (i + 1)) (Kp.homologyπ (i + 1)) (by simp)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (Kp.homologyIsCokernel i (i + 1) (by simp))
  obtain ⟨t, ht⟩ := ((ShortComplex.ab_exact_iff_function_exact _).1
    (hex.map ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op W))) _).1 h1
  refine ⟨t, ?_⟩
  have h2 := congrArg ((Kp.iCycles (i + 1)).app (op W)) ht
  exact (Kp.iCycles_app_toCycles_app i (i + 1) t).symm.trans
    (h2.trans ((NatTrans.naturality_apply (Kp.iCycles (i + 1)) f.op z).trans
      (congrArg _ hz)))

variable {c : Cone F} (hc : IsLimit c)

/-- The limit of the complexes is a limit in each degree. -/
private noncomputable def isLimitEval (n : ℕ) :
    IsLimit ((HomologicalComplex.eval _ _ n).mapCone s) :=
  isLimitOfPreserves _ hs

/-- The augmentation of the limit complex. -/
private noncomputable def limitι : c.pt ⟶ s.pt.X 0 :=
  (isLimitEval hs 0).lift (Cone.mk c.pt (c.π ≫ I.ι₀))

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- The augmentation is compatible with the projections. -/
private theorem limitι_π (k : ℕᵒᵖ) : limitι hs ≫ (s.π.app k).f 0 = c.π.app k ≫ I.ι₀.app k :=
  (isLimitEval hs 0).fac _ k

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
include hc in
/-- The augmentation of the limit is a monomorphism. -/
private theorem mono_limitι : Mono (limitι (c := c) hs) := by
  refine ⟨fun a b h ↦ hc.hom_ext fun k ↦ ?_⟩
  have := mono_ι₀_app I k
  refine (cancel_mono (I.ι₀.app k)).1 ?_
  have e {T : Sheaf J AddCommGrpCat.{v}} (q : T ⟶ c.pt) :
      (q ≫ c.π.app k) ≫ I.ι₀.app k = (q ≫ limitι hs) ≫ (s.π.app k).f 0 :=
    (Category.assoc _ _ _).trans
      ((congrArg (q ≫ ·) (limitι_π hs k).symm).trans (Category.assoc _ _ _).symm)
  exact (e a).trans ((congrArg (· ≫ (s.π.app k).f 0) h).trans (e b).symm)

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- The augmentation of the limit composes to zero with the differential. -/
private theorem limitι_d : limitι (c := c) hs ≫ s.pt.d 0 1 = 0 := by
  refine (isLimitEval hs 1).hom_ext fun k ↦ ?_
  have h := (s.π.app k).comm 0 1
  refine (Category.assoc _ _ _).trans ((congrArg _ h.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (I.cocomplex.asFunctor.obj k).d 0 1) (limitι_π hs k)).trans
      ((Category.assoc _ _ _).trans ((congrArg (c.π.app k ≫ ·) (ι₀_app_comp_d I k)).trans
        (comp_zero.trans zero_comp.symm))))

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
include hc in
/-- The limit complex is exact at its first term. -/
private theorem exact_limitι :
    (ShortComplex.mk (limitι (c := c) hs) (s.pt.d 0 1) (limitι_d hs)).Exact := by
  have := mono_limitι hs hc
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {A} g hg ↦ ?_)
  have hk (k : ℕᵒᵖ) : (g ≫ (s.π.app k).f 0) ≫ (I.cocomplex.asFunctor.obj k).d 0 1 = 0 :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) ((s.π.app k).comm 0 1)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (s.π.app k).f 1) hg).trans zero_comp)))
  have hm := mono_ι₀_app I
  let l (k : ℕᵒᵖ) : A ⟶ F.obj k := (exact_ι₀_app I k).lift (g ≫ (s.π.app k).f 0) (hk k)
  have hl (k : ℕᵒᵖ) : l k ≫ I.ι₀.app k = g ≫ (s.π.app k).f 0 := (exact_ι₀_app I k).lift_f _ _
  have hnat {k m : ℕᵒᵖ} (f : k ⟶ m) : l m = l k ≫ F.map f := by
    have := mono_ι₀_app I m
    refine (cancel_mono (I.ι₀.app m)).1 ?_
    have hw : (s.π.app k).f 0 ≫ (I.cocomplex.X 0).map f = (s.π.app m).f 0 :=
      congrArg (fun q ↦ q.f 0) (s.w f)
    exact (hl m).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (l k ≫ ·) (I.ι₀.naturality f)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (I.cocomplex.X 0).map f) (hl k)).trans
          ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) hw)))))))
  let a : Cone F := Cone.mk A
    { app := l
      naturality := fun _ _ f ↦ (Category.id_comp _).trans (hnat f) }
  refine ⟨hc.lift a, (isLimitEval hs 0).hom_ext fun k ↦ ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg _ (limitι_π hs k)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ I.ι₀.app k) (hc.fac a k)).trans (hl k))

include hs in
/-- The terms of the limit complex have no higher cohomology. -/
private theorem subsingleton_H'_limit (V : C) (j n : ℕ) : Subsingleton ((s.pt.X j).H' (n + 1) V) :=
  have : Injective (s.pt.X j) :=
    Injective.of_iso ((limit.isLimit (I.cocomplex.X j)).conePointUniqueUpToIso (isLimitEval hs j))
      (lim.injective_obj_of_injective (I.injective j))
  subsingleton_H'_succ_of_injective _ V n

include hs hc in
/-- The homology presheaves of the limit complex are the cohomology presheaves of the limit sheaf,
compatibly with the projections. -/
private theorem exists_iso_cohomologyPresheaf {P : C → Prop} (hF : LocallyML F P) (n : ℕ) :
    ∃ e : (homologyPresheaf J n).obj s.pt ≅ c.pt.cohomologyPresheaf n, ∀ k,
      e.hom ≫ (cohomologyPresheafFunctor J n).map (c.π.app k) =
        (homologyPresheaf J n).map (s.π.app k) ≫ (homologyPresheafIso I n).hom.app k :=
  have := mono_limitι hs hc
  ⟨H'.homologyIsoCohomologyPresheaf (limitι hs) (limitι_d hs) (exact_limitι hs hc)
      (exactAt_succ_limit hs hF) (fun V j n ↦ subsingleton_H'_limit hs V j n) n, fun k ↦
      (homologyPresheafIsoTerm_naturality I n (limitι hs)
      (limitι_d hs) (exact_limitι hs hc) (exactAt_succ_limit hs hF)
      (fun V j n ↦ subsingleton_H'_limit hs V j n) k (c.π.app k)
      (s.π.app k) (limitι_π hs k)).symm⟩

include hc in
/-- Let `F` be an inverse sequence of abelian sheaves with limit `c`, and `P` a class of objects
such that every object is covered by objects of `P`. Suppose that the cohomology groups over each
object of `P` are Mittag-Leffler in all degrees, and that a compatible family of classes of positive
degree over an object of `P` vanishes on a covering. Then the cohomology of the limit over every
object `V` maps onto the limit of the cohomology groups. -/
theorem surjective_sectionOfCone_cohomologyPresheaf {P : C → Prop}
    (hcover : ∀ U, Sieve.generate (fun V (_ : V ⟶ U) ↦ P V) ∈ J U)
    (hML : ∀ V, P V → ∀ i, (F ⋙ cohomologyPresheafFunctor J i ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget AddCommGrpCat).IsMittagLeffler)
    (hzero : ∀ V, P V → ∀ i, ∀ y ∈ (F ⋙ cohomologyPresheafFunctor J (i + 1) ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙ CategoryTheory.forget AddCommGrpCat).sections,
      ∃ S ∈ J V, ∀ ⦃W⦄ (f : W ⟶ V), S f → ∀ k,
        ((F.obj k).cohomologyPresheaf (i + 1)).map f.op (y k) = 0)
    (n : ℕ) (V : C) : Function.Surjective (Types.sectionOfCone ((cohomologyPresheafFunctor J n ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
        CategoryTheory.forget AddCommGrpCat).mapCone c)) := by
  have : EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{v}) :=
    IsGrothendieckAbelian.enoughInjectives.{v}
  let I := injectiveResolution F
  let hs := limit.isLimit I.cocomplex.asFunctor
  obtain ⟨e, he⟩ := exists_iso_cohomologyPresheaf hs hc ⟨hcover, hML, hzero⟩ n
  let ev := (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙ CategoryTheory.forget AddCommGrpCat
  exact (Types.surjective_sectionOfCone_iff (c := (homologyPresheaf J n ⋙ ev).mapCone _)
    (d := (cohomologyPresheafFunctor J n ⋙ ev).mapCone c)
    (Functor.isoWhiskerRight (homologyPresheafIso I n) ev) (ev.mapIso e) fun k ↦
      (ev.map_comp _ _).symm.trans ((congrArg ev.map (he k)).trans (ev.map_comp _ _))).1
    (surjective_homologyPresheaf hs V n)

include hc in
/-- Under the hypotheses of `surjective_sectionOfCone_cohomologyPresheaf`, the cohomology of the
limit over `V` in degree `n` maps injectively to the limit of the cohomology groups, if the
cohomology groups over `V` in degree `n - 1` are Mittag-Leffler (no condition for `n = 0`). -/
theorem injective_sectionOfCone_cohomologyPresheaf {P : C → Prop}
    (hcover : ∀ U, Sieve.generate (fun V (_ : V ⟶ U) ↦ P V) ∈ J U)
    (hML : ∀ V, P V → ∀ i, (F ⋙ cohomologyPresheafFunctor J i ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget AddCommGrpCat).IsMittagLeffler)
    (hzero : ∀ V, P V → ∀ i, ∀ y ∈ (F ⋙ cohomologyPresheafFunctor J (i + 1) ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙ CategoryTheory.forget AddCommGrpCat).sections,
      ∃ S ∈ J V, ∀ ⦃W⦄ (f : W ⟶ V), S f → ∀ k,
        ((F.obj k).cohomologyPresheaf (i + 1)).map f.op (y k) = 0)
    (n : ℕ) (V : C)
    (h : ∀ i, i + 1 = n → (F ⋙ cohomologyPresheafFunctor J i ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget AddCommGrpCat).IsMittagLeffler) :
    Function.Injective (Types.sectionOfCone ((cohomologyPresheafFunctor J n ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
        CategoryTheory.forget AddCommGrpCat).mapCone c)) := by
  have : EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{v}) :=
    IsGrothendieckAbelian.enoughInjectives.{v}
  let I := injectiveResolution F
  let hs := limit.isLimit I.cocomplex.asFunctor
  obtain ⟨e, he⟩ := exists_iso_cohomologyPresheaf hs hc ⟨hcover, hML, hzero⟩ n
  let ev := (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙ CategoryTheory.forget AddCommGrpCat
  exact (Types.injective_sectionOfCone_iff (c := (homologyPresheaf J n ⋙ ev).mapCone _)
    (d := (cohomologyPresheafFunctor J n ⋙ ev).mapCone c)
    (Functor.isoWhiskerRight (homologyPresheafIso I n) ev) (ev.mapIso e) fun k ↦
      (ev.map_comp _ _).symm.trans ((congrArg ev.map (he k)).trans (ev.map_comp _ _))).1
    (injective_homologyPresheaf hs V n h)

end CategoryTheory.Sheaf

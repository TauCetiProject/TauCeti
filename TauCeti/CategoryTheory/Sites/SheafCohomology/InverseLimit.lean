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
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.Homology
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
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

* `CategoryTheory.Limits.IsLimit.surjective_sectionOfCone_cohomologyPresheaf`:
  `Hⁿ(V, c.pt)` maps onto the limit of the groups `Hⁿ(V, F.obj k)`, for every object `V`.
* `CategoryTheory.Limits.IsLimit.injective_sectionOfCone_cohomologyPresheaf`:
  This map is injective, if the groups `Hⁿ⁻¹(V, F.obj k)` are Mittag-Leffler.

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

/-- The homology presheaf specialized to the complexes used in the resolution. -/
-- The evaluation of each differential needs the underlying composite to reduce.
private noncomputable abbrev resolutionH (J : GrothendieckTopology C) :=
  homologyPresheafFunctor AddCommGrpCat.{v} (.up ℕ) J

variable (I : InjectiveResolution F)

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- The augmentation at `k` is monic with target the degree zero term of the evaluated complex. -/
private theorem mono_augmentation_app (k : ℕᵒᵖ) :
    Mono (Y := (I.cocomplex.asFunctor.obj k).X 0) (I.ι₀.app k) :=
  -- Evaluation of the complex in degree zero gives `(I.cocomplex.X 0).obj k` by definition.
  -- The comparison needs the target written using `asFunctor` for instance search.
  inferInstanceAs (Mono (I.ι₀.app k))

/-- The terms of the resolution of `F.obj k` have no higher cohomology. -/
private theorem subsingleton_H'_term (k : ℕᵒᵖ) (V : C) (j n : ℕ) :
    Subsingleton (((I.cocomplex.asFunctor.obj k).X j).H' (n + 1) V) :=
  have := Abelian.hasFiniteBiproducts (C := Sheaf J AddCommGrpCat.{v})
  have : Injective ((I.cocomplex.asFunctor.obj k).X j) :=
    (I.cocomplex.X j).injective_obj_of_injective_diagram k
  Abelian.Ext.subsingleton_of_injective _ _ n

/-- The homology presheaf of the resolution of `F.obj k` is its cohomology presheaf. -/
private noncomputable def homologyPresheafIsoTerm (n : ℕ) (k : ℕᵒᵖ) :
    (resolutionH J n).obj (I.cocomplex.asFunctor.obj k) ≅ (F.obj k).cohomologyPresheaf n :=
  have := mono_augmentation_app I k
  H'.homologyIsoCohomologyPresheaf (K := I.cocomplex.asFunctor.obj k) (I.ι₀.app k)
    (CochainComplex.map_augmentation_comp_d ((evaluation _ _).obj k) I.ι₀_comp_d)
    (CochainComplex.map_augmentation_exact ((evaluation _ _).obj k) I.exact_ι₀)
    (CochainComplex.map_exactAt_succ ((evaluation _ _).obj k) I.cocomplex_exactAt_succ)
    (fun V j n ↦ subsingleton_H'_term I k V j n) n

/-- `homologyPresheafIsoTerm` is natural for maps from another acyclic resolution. -/
private theorem homologyPresheafIsoTerm_naturality (n : ℕ) {G : Sheaf J AddCommGrpCat.{v}}
    {K : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℕ} (ι : G ⟶ K.X 0) [Mono ι]
    (h0 : ι ≫ K.d 0 1 = 0) (h1 : (ShortComplex.mk ι (K.d 0 1) h0).Exact)
    (h2 : ∀ j, K.ExactAt (j + 1)) (h3 : ∀ V j k, Subsingleton ((K.X j).H' (k + 1) V))
    (l : ℕᵒᵖ) (φ : G ⟶ F.obj l) (ψ : K ⟶ I.cocomplex.asFunctor.obj l)
    (h : ι ≫ ψ.f 0 = φ ≫ I.ι₀.app l) :
    (resolutionH J n).map ψ ≫ (homologyPresheafIsoTerm I n l).hom =
      (H'.homologyIsoCohomologyPresheaf ι h0 h1 h2 h3 n).hom ≫
        (cohomologyPresheafFunctor J n).map φ :=
  have := mono_augmentation_app I l
  H'.homologyMap_comp_homologyIsoCohomologyPresheaf_hom (K' := I.cocomplex.asFunctor.obj l)
    ι h0 h1 h2 h3 n (I.ι₀.app l) _ _ _ _ (φ := φ) (ψ := ψ) h

/-- `homologyPresheafIsoTerm` as an isomorphism of inverse systems. -/
private noncomputable def homologyPresheafIso (n : ℕ) :
    I.cocomplex.asFunctor ⋙ resolutionH J n ≅ F ⋙ cohomologyPresheafFunctor J n :=
  NatIso.ofComponents (fun k ↦ homologyPresheafIsoTerm I n k) fun {k l} f ↦
    have := mono_augmentation_app I k
    homologyPresheafIsoTerm_naturality I n (K := I.cocomplex.asFunctor.obj k) (I.ι₀.app k)
      _ _ _ _ l (F.map f)
      (I.cocomplex.asFunctor.map f) (I.ι₀.naturality f).symm

variable {I} {s : Cone I.cocomplex.asFunctor} (hs : IsLimit s)

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
variable (I) in
/-- The transition maps of the complexes of sections are surjective. -/
private theorem surjective_sections_map (V : C) (i : ℕ) {k l : ℕᵒᵖ} (f : k ⟶ l) :
    Function.Surjective
    (((I.cocomplex.asFunctor ⋙ ((sheafSections J AddCommGrpCat.{v}).obj
      (op V)).mapHomologicalComplex (.up ℕ)).map f).f i) := by
  have := Abelian.hasFiniteBiproducts (C := Sheaf J AddCommGrpCat.{v})
  have (a b : ℕᵒᵖ) : HasCoproductsOfShape (a ⟶ b) (Sheaf J AddCommGrpCat.{v}) :=
    hasColimitsOfShape_discrete _ _
  have : IsSplitEpi ((I.cocomplex.X i).map f) :=
    Functor.isSplitEpi_map_of_injective _ _
  apply (AddCommGrpCat.epi_iff_surjective _).1
  -- The composite first evaluates the complex at `f`, then takes sections degreewise.
  -- Its component at `i` is definitionally the sections map of `(I.cocomplex.X i).map f`.
  exact inferInstanceAs (Epi (((sheafSections J AddCommGrpCat.{v}).obj (op V)).map
    ((I.cocomplex.X i).map f)))

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
include hs in
/-- The homology presheaf of the limit complex maps onto the limit of the homology presheaves. -/
private theorem surjective_homologyPresheaf (V : C) (n : ℕ) :
    Function.Surjective (Types.sectionOfCone
    ((resolutionH J n ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget _).mapCone s)) :=
  (Types.surjective_sectionOfCone_mapCone_iff
    (Functor.isoWhiskerRight
      (sectionsHomologyIso AddCommGrpCat.{v} (.up ℕ) V n) (CategoryTheory.forget _)) s).1
    (IsLimit.surjective_sectionOfCone_homology
      (isLimitOfPreserves (((sheafSections J AddCommGrpCat.{v}).obj (op V)).mapHomologicalComplex
        (.up ℕ)) hs) (fun i ↦
        Functor.isMittagLeffler_of_surjective _ (fun _ _ f ↦ surjective_sections_map I V i f)) n)

include hs in
/-- The map of `surjective_homologyPresheaf` is injective, if the cohomology one degree
lower is Mittag-Leffler. -/
private theorem injective_homologyPresheaf (V : C) (n : ℕ)
    (h : ∀ i, i + 1 = n → (F ⋙ cohomologyPresheafFunctor J i ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget AddCommGrpCat).IsMittagLeffler) :
    Function.Injective (Types.sectionOfCone
    ((resolutionH J n ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget _).mapCone s)) :=
  (Types.injective_sectionOfCone_mapCone_iff
    (Functor.isoWhiskerRight
      (sectionsHomologyIso AddCommGrpCat.{v} (.up ℕ) V n) (CategoryTheory.forget _)) s).1
    (IsLimit.injective_sectionOfCone_homology
      (isLimitOfPreserves (((sheafSections J AddCommGrpCat.{v}).obj (op V)).mapHomologicalComplex
        (.up ℕ)) hs) (fun i ↦
        Functor.isMittagLeffler_of_surjective _ (fun _ _ f ↦ surjective_sections_map I V i f)) n
      fun i hi ↦ (h i hi).of_iso
        ((Functor.isoWhiskerRight (homologyPresheafIso I i)
          ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙ CategoryTheory.forget _)).symm ≪≫
          Functor.isoWhiskerLeft I.cocomplex.asFunctor
          (Functor.isoWhiskerRight
            (sectionsHomologyIso AddCommGrpCat.{v} (.up ℕ) V i) (CategoryTheory.forget _)).symm))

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
    (z : ((resolutionH J (i + 1)).obj s.pt).obj (op U)) :
    ∃ S ∈ J U, ∀ ⦃W⦄ (f : W ⟶ U), S f → ((resolutionH J (i + 1)).obj s.pt).map f.op z = 0 := by
  let S : Sieve U :=
    { arrows := fun W f ↦ ((resolutionH J (i + 1)).obj s.pt).map f.op z = 0
      downward_closed := fun {W W'} f hf g ↦ by
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hf, map_zero] }
  refine ⟨S, ?_, fun _ _ h ↦ h⟩
  -- Keep the two successive covers together since the second restriction uses the first family.
  -- restrict `z` to an object `V` of the class `P`; its images in the cohomology of the sheaves
  -- `F.obj k` are a compatible family, which vanishes on a covering sieve `R'` of `V`
  refine J.transitive (hF.cover U) _ fun V₀ f₀ hf₀ ↦ ?_
  obtain ⟨V, a, f, hV, rfl⟩ := hf₀
  rw [Sieve.pullback_comp]
  refine J.pullback_stable a ?_
  let zV := ((resolutionH J (i + 1)).obj s.pt).map f.op z
  let d := (Cone.postcompose (homologyPresheafIso I (i + 1)).hom).obj
    ((resolutionH J (i + 1)).mapCone s)
  let y := Types.sectionOfCone (((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
    CategoryTheory.forget AddCommGrpCat).mapCone d) zV
  obtain ⟨R', hR', h0⟩ := hF.zero V hV i y.val y.property
  -- on an object `W'` of `P` over `R'`, the class is zero, because the comparison map is injective
  refine J.transitive hR' _ fun W g hg ↦ ?_
  refine J.superset_covering (fun W₀ g₀ hg₀ ↦ ?_) (hF.cover W)
  obtain ⟨W', a, g', hW', rfl⟩ := hg₀
  refine Sieve.downward_closed _ ?_ a
  have hzero : ((resolutionH J (i + 1)).obj s.pt).map (g' ≫ g).op zV = 0 := by
    refine injective_homologyPresheaf hs W' (i + 1) (fun j _ ↦ hF.ml W' hW' j)
      (Subtype.ext (funext fun k ↦ ?_))
    have hinj : Function.Injective (((homologyPresheafIso I (i + 1)).hom.app k).app (op W')) :=
      ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1
    refine hinj ?_
    have hπ (x : ((resolutionH J (i + 1)).obj s.pt).obj (op W')) :
        ((homologyPresheafIso I (i + 1)).hom.app k).app (op W')
          ((Types.sectionOfCone ((resolutionH J (i + 1) ⋙
            (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op W') ⋙
            CategoryTheory.forget AddCommGrpCat).mapCone s) x).val k) =
        (d.π.app k).app (op W') x := by
      -- The section projects via `Functor.mapCone`. The projection of `Cone.postcompose`
      -- is this map followed by the comparison at `k`, evaluated at `op W'`.
      rfl
    have h3 : ((F.obj k).cohomologyPresheaf (i + 1)).map (g' ≫ g).op
        ((d.π.app k).app (op V) zV) = 0 :=
      h0 (g' ≫ g) (R'.downward_closed hg g') k
    rw [hπ, hπ]
    have hnat : (d.π.app k).app (op W')
        (((resolutionH J (i + 1)).obj s.pt).map (g' ≫ g).op zV) =
        ((F.obj k).cohomologyPresheaf (i + 1)).map (g' ≫ g).op
          ((d.π.app k).app (op V) zV) :=
      NatTrans.naturality_apply (d.π.app k) (g' ≫ g).op zV
    rw [hnat, h3, map_zero]
  have h4 : ((resolutionH J (i + 1)).obj s.pt).map (g' ≫ g).op zV =
      ((resolutionH J (i + 1)).obj s.pt).map ((g' ≫ g) ≫ f).op z :=
    (ConcreteCategory.congr_hom
      (((resolutionH J (i + 1)).obj s.pt).map_comp f.op (g' ≫ g).op) z).symm
  -- Membership in the pullback of `S` means that restriction along `(g' ≫ g) ≫ f` vanishes.
  exact h4.symm.trans hzero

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
  obtain ⟨t, ht⟩ := ((ShortComplex.exact_iff_forall_function_exact _).1 hex (op W) _).1 h1
  have ht' : (Kp.d i (i + 1)).app (op W) t = (Kp.X (i + 1)).map f.op x := by
    rw [← Kp.iCycles_app_toCycles_app, ht]
    exact (NatTrans.naturality_apply (Kp.iCycles (i + 1)) f.op z).trans (congrArg _ hz)
  -- The presheaf complex `Kp` has the underlying differential of the sheaf complex `s.pt`.
  exact ⟨t, ht'⟩

variable {c : Cone F} (hc : IsLimit c)

include hc in
/-- Under `LocallyML F P`, the homology presheaf of the degreewise limit of the resolution
is isomorphic to the cohomology presheaf of `c.pt`, compatibly with the projections. -/
private theorem exists_iso_cohomologyPresheaf (I : InjectiveResolution F)
    {P : C → Prop} (hF : LocallyML F P) (n : ℕ) :
    let s := HomologicalComplex.coneOfHasLimitEval I.cocomplex.asFunctor
    ∃ e : (resolutionH J n).obj s.pt ≅ c.pt.cohomologyPresheaf n, ∀ k,
      e.hom ≫ (cohomologyPresheafFunctor J n).map (c.π.app k) =
        (resolutionH J n).map (s.π.app k) ≫ (homologyPresheafIso I n).hom.app k := by
  -- Use the degreewise limit cone so its augmentation is the image under `lim`.
  let s := HomologicalComplex.coneOfHasLimitEval I.cocomplex.asFunctor
  let hs := HomologicalComplex.isLimitConeOfHasLimitEval I.cocomplex.asFunctor
  have h0 : lim.map I.ι₀ ≫ s.pt.d 0 1 = 0 := CochainComplex.map_augmentation_comp_d lim I.ι₀_comp_d
  have h1 : (ShortComplex.mk (lim.map I.ι₀) (s.pt.d 0 1) h0).Exact :=
    I.exact_ι₀.map_of_mono_of_preservesKernel lim inferInstance inferInstance
  have h2 := exactAt_succ_limit hs hF
  have h3 (V : C) (j r : ℕ) : Subsingleton ((s.pt.X j).H' (r + 1) V) :=
    have : Injective (s.pt.X j) := lim.injective_obj_of_injective (I.injective j)
    Abelian.Ext.subsingleton_of_injective _ _ r
  -- The point of `coneOfHasLimitEval` in degree zero is `limit (I.cocomplex.X 0)`.
  -- Retype the monomorphism with target `s.pt.X 0` for the comparison with cohomology.
  have : Mono (X := limit F) (Y := s.pt.X 0) (lim.map I.ι₀) :=
    inferInstanceAs (Mono (lim.map I.ι₀))
  let e := (limit.isLimit F).conePointUniqueUpToIso hc
  have he (k : ℕᵒᵖ) : e.hom ≫ c.π.app k = limit.π F k :=
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit F) hc k
  refine ⟨H'.homologyIsoCohomologyPresheaf (K := s.pt) (lim.map I.ι₀) h0 h1 h2 h3 n ≪≫
    (cohomologyPresheafFunctor J n).mapIso e, fun k ↦ ?_⟩
  rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp,
    he]
  exact (homologyPresheafIsoTerm_naturality I n (K := s.pt) (lim.map I.ι₀)
    h0 h1 h2 h3 k (limit.π F k) (s.π.app k) (limMap_π I.ι₀ k)).symm

include hc in
/-- Under `LocallyML F P`, the map from `Hⁿ(V, c.pt)` to the limit of the groups
`Hⁿ(V, F.obj k)` is surjective. It is injective if the groups in degree `i` are
Mittag-Leffler whenever `i + 1 = n`. -/
private theorem sectionOfCone_cohomologyPresheaf {P : C → Prop} (hF : LocallyML F P)
    (n : ℕ) (V : C) :
    Function.Surjective (Types.sectionOfCone ((cohomologyPresheafFunctor J n ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
        CategoryTheory.forget AddCommGrpCat).mapCone c)) ∧
    ((∀ i, i + 1 = n → (F ⋙ cohomologyPresheafFunctor J i ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget AddCommGrpCat).IsMittagLeffler) →
      Function.Injective (Types.sectionOfCone ((cohomologyPresheafFunctor J n ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
        CategoryTheory.forget AddCommGrpCat).mapCone c))) := by
  have : EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{v}) :=
    IsGrothendieckAbelian.enoughInjectives.{v}
  let I := injectiveResolution F
  let hs := HomologicalComplex.isLimitConeOfHasLimitEval I.cocomplex.asFunctor
  obtain ⟨e, he⟩ := exists_iso_cohomologyPresheaf hc I hF n
  let ev := (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙ CategoryTheory.forget AddCommGrpCat
  let a := (resolutionH J n ⋙ ev).mapCone
    (HomologicalComplex.coneOfHasLimitEval I.cocomplex.asFunctor)
  let b := (cohomologyPresheafFunctor J n ⋙ ev).mapCone c
  let u := Functor.isoWhiskerRight (homologyPresheafIso I n) ev
  let t := ev.mapIso e
  have comm (k : ℕᵒᵖ) : t.hom ≫ b.π.app k = a.π.app k ≫ u.hom.app k :=
    (ev.map_comp _ _).symm.trans ((congrArg ev.map (he k)).trans (ev.map_comp _ _))
  exact ⟨(Types.surjective_sectionOfCone_iff (c := a) (d := b) u t comm).1
      (surjective_homologyPresheaf hs V n),
    fun h ↦ (Types.injective_sectionOfCone_iff (c := a) (d := b) u t comm).1
      (injective_homologyPresheaf hs V n h)⟩

include hc in
/-- Let `F` be an inverse sequence of abelian sheaves with limit `c`, and `P` a class of objects
such that every object is covered by objects of `P`. Suppose that the cohomology groups over each
object of `P` are Mittag-Leffler in all degrees, and that a compatible family of classes of positive
degree over an object of `P` vanishes on a covering. Then the cohomology of the limit over every
object `V` maps onto the limit of the cohomology groups. -/
theorem _root_.CategoryTheory.Limits.IsLimit.surjective_sectionOfCone_cohomologyPresheaf
    {P : C → Prop}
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
        CategoryTheory.forget AddCommGrpCat).mapCone c)) :=
  (sectionOfCone_cohomologyPresheaf hc (P := P) ⟨hcover, hML, hzero⟩ n V).1

include hc in
/-- Under the hypotheses of `surjective_sectionOfCone_cohomologyPresheaf`, the cohomology of the
limit over `V` in degree `n` maps injectively to the limit of the cohomology groups, if the
cohomology groups over `V` in degree `n - 1` are Mittag-Leffler (no condition for `n = 0`). -/
theorem _root_.CategoryTheory.Limits.IsLimit.injective_sectionOfCone_cohomologyPresheaf
    {P : C → Prop}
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
        CategoryTheory.forget AddCommGrpCat).mapCone c)) :=
  (sectionOfCone_cohomologyPresheaf hc (P := P) ⟨hcover, hML, hzero⟩ n V).2 h

end CategoryTheory.Sheaf

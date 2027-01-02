/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski
public import TauCeti.Topology.Sheaves.IterateColimit

import Mathlib.Algebra.Category.Ring.FilteredColimits
import TauCeti.CategoryTheory.Functor.OfSequence
import TauCeti.CategoryTheory.Sites.Limits

/-!
# Iterate colimits of sheaves of rings on a scheme

Let `F` be a sheaf of commutative rings on (the underlying space of) a scheme `X` and `φ : F ⟶ F`
an endomorphism. This file constructs the sequential colimit `colim (F →φ F →φ ⋯)` in the
category of sheaves, `TopCat.Sheaf.iterateColimit F φ`, and computes its sections over affine
opens: over an affine open `U` they are the iterate colimit `colim (F(U) →φ F(U) →φ ⋯)` of the
sections of `F` (`TopCat.Sheaf.iterateColimitAffineIso`).

The colimit is not computed sectionwise over all opens. It is built on Mathlib's small affine
Zariski site `X.AffineZariskiSite`, whose covers are, up to refinement, finite covers of an affine
open by basic opens. Over such covers the presheaf `U ↦ colim (F(U) →φ F(U) →φ ⋯)` satisfies the
sheaf condition (`TopCat.Presheaf.iterateColimit_eq_of_locally_eq` and
`TopCat.Presheaf.exists_iterateColimit_gluing`), so its restriction to the affine opens is a sheaf
on the site (`TopCat.Sheaf.isSheaf_affineZariskiSite_iterateColimit`), which extends uniquely to a
sheaf on `X` by the comparison lemma `AlgebraicGeometry.Scheme.AffineZariskiSite.sheafEquiv`. On
the site this sheaf is the colimit of the restricted sequence, so on `X` it is the colimit of
`F →φ F →φ ⋯` (`TopCat.Sheaf.isColimitIterateColimitCocone`). Forgetting multiplication commutes
with sheafification and with sequential colimits, so the underlying sheaf of abelian groups is the
colimit of the underlying sequence of sheaves of abelian groups
(`TopCat.Sheaf.isColimitOfSheafComposeIterateColimitCocone`). The map from `F` is an isomorphism
when `φ` is (`TopCat.Sheaf.isIso_toIterateColimit_zero`).

For the Witt vector Frobenius of the sheaf `WO_X` of Witt vectors of a scheme of characteristic
`p`, this is the sheaf `W(𝒪_X)[1/F]` of Frobenius-inverted Witt vectors.

## Main definitions

* `TopCat.Sheaf.iterateColimit F φ`: the sheaf `colim (F →φ F →φ ⋯)`.
* `TopCat.Sheaf.toIterateColimit F φ n`: the map from the `n`-th stage.
* `TopCat.Sheaf.iterateColimitCocone F φ`: the cocone formed by these maps.
* `TopCat.Sheaf.iterateColimitAffineIso F φ`: on affine opens, the sections of
  `F.iterateColimit φ` are the iterate colimits of the sections of `F`.

## Main results

* `TopCat.Sheaf.isSheaf_affineZariskiSite_iterateColimit`: on the small affine Zariski site, the
  presheaf of sectionwise iterate colimits is a sheaf.
* `TopCat.Sheaf.isColimitIterateColimitCocone`: `F.iterateColimit φ` is the colimit of
  `F →φ F →φ ⋯` in the category of sheaves.
* `TopCat.Sheaf.isColimitOfSheafComposeIterateColimitCocone`: the same in the category of sheaves of
  abelian groups, forgetting multiplication.
* `TopCat.Sheaf.toIterateColimit_app_iterateColimitAffineIso`: over an affine open, the map from
  the `n`-th stage is `x ↦ mk n x`.
* `TopCat.Sheaf.isIso_toIterateColimit_zero`: if `φ` is an isomorphism, so is
  `F ⟶ F.iterateColimit φ`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §11.5, Notation 11.42.
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open Scheme.AffineZariskiSite

universe u

namespace TopCat.Sheaf

variable {X : Scheme.{u}} (F : TopCat.Sheaf CommRingCat.{u} X) (φ : F ⟶ F)

section Site

variable {F φ} in
/-- In the presheaf of iterate colimits, restricting along `A ≤ C` is restricting along `B ≤ C`
and then along `A ≤ B`. -/
private theorem map_map {A B C : X.Opens} (i : A ⟶ B) (j : B ⟶ C) (k : A ⟶ C)
    (s : ToType ((Functor.iterateColimit F.obj φ.hom).obj (op C))) :
    (Functor.iterateColimit F.obj φ.hom).map k.op s =
      (Functor.iterateColimit F.obj φ.hom).map i.op
        ((Functor.iterateColimit F.obj φ.hom).map j.op s) := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Subsingleton.elim (i ≫ j) k]

/-- A section of the presheaf of iterate colimits over an affine open `U` that restricts to the
members of a compatible family over finitely many basic opens `D(f)` of `U` covering `U`
restricts to every member of the family: restricted to `V ∩ D(f)`, both are the member of the
family over `V ∩ D(f)`. -/
private theorem isAmalgamation_of_basicOpen {U : X.AffineZariskiSite} {S : Sieve U}
    (x : Presieve.FamilyOfElements
      (((toOpensFunctor X).op ⋙ Functor.iterateColimit F.obj φ.hom) ⋙
        CategoryTheory.forget CommRingCat) S.arrows) (hx : x.Compatible)
    {t : Finset Γ(X, U.toOpens)} (hmem : ∀ f : t, S.arrows (homOfLE (U.basicOpen_le f.val)))
    (hcover : U.toOpens ≤ ⨆ f : t, X.basicOpen f.val)
    (s : ToType ((Functor.iterateColimit F.obj φ.hom).obj (op U.toOpens)))
    (hs : ∀ f : t, (Functor.iterateColimit F.obj φ.hom).map
      (homOfLE (X.basicOpen_le f.val)).op s = x (homOfLE (U.basicOpen_le f.val)) (hmem f)) :
    x.IsAmalgamation s := by
  intro V i hi
  let res := X.presheaf.map (homOfLE (toOpens_mono i.le)).op
  have hVf (f : t) : (V.basicOpen (res f.val)).toOpens = V.toOpens ⊓ X.basicOpen f.val :=
    Scheme.basicOpen_res _ _ _
  refine TopCat.Presheaf.iterateColimit_eq_of_locally_eq F.property
    (U := fun f : t ↦ (V.basicOpen (res f.val)).toOpens)
    (fun f ↦ homOfLE (toOpens_mono (V.basicOpen_le _))) (fun y hy ↦ ?_) _ _ fun f ↦ ?_
  · obtain ⟨f, hf⟩ := Opens.mem_iSup.1 (hcover (toOpens_mono i.le hy))
    exact Opens.mem_iSup.2 ⟨f, by rw [hVf]; exact ⟨hy, hf⟩⟩
  have hle : V.basicOpen (res f.val) ≤ U.basicOpen f.val :=
    (le_basicOpen_iff ((V.basicOpen_le _).trans i.le)).2 ((hVf f).le.trans inf_le_right)
  have h : (Functor.iterateColimit F.obj φ.hom).map (homOfLE (toOpens_mono hle)).op
      (x (homOfLE (U.basicOpen_le f.val)) (hmem f)) =
      (Functor.iterateColimit F.obj φ.hom).map
        (homOfLE (toOpens_mono (V.basicOpen_le _))).op (x i hi) :=
    hx (homOfLE hle) (homOfLE (V.basicOpen_le _)) (hmem f) hi (Subsingleton.elim _ _)
  refine Eq.trans ?_ h
  have hWU : (V.basicOpen (res f.val)).toOpens ≤ U.toOpens :=
    toOpens_mono ((V.basicOpen_le _).trans i.le)
  have hVU : V.toOpens ≤ U.toOpens := toOpens_mono i.le
  calc (Functor.iterateColimit F.obj φ.hom).map
        (homOfLE (toOpens_mono (V.basicOpen_le _))).op
        ((Functor.iterateColimit F.obj φ.hom).map (homOfLE hVU).op s)
      = (Functor.iterateColimit F.obj φ.hom).map (homOfLE hWU).op s :=
        (map_map _ _ _ s).symm
    _ = (Functor.iterateColimit F.obj φ.hom).map (homOfLE (toOpens_mono hle)).op
        ((Functor.iterateColimit F.obj φ.hom).map (homOfLE (X.basicOpen_le f.val)).op s) :=
        map_map _ _ _ s
    _ = _ := by rw [hs f]

/-- **The iterate colimit is a sheaf on affine opens.** On the small affine Zariski site of `X`,
the presheaf `U ↦ colim (F(U) →φ F(U) →φ ⋯)` of sectionwise iterate colimits is a sheaf. -/
theorem isSheaf_affineZariskiSite_iterateColimit :
    CategoryTheory.Presheaf.IsSheaf (grothendieckTopology X)
      ((toOpensFunctor X).op ⋙ Functor.iterateColimit F.obj φ.hom) := by
  -- A cover of an affine open `U` is refined by finitely many basic opens `D(f)`, whose pairwise
  -- intersections `D(f g)` are again basic opens, and over finite covers the iterate colimit
  -- presheaf of a sheaf satisfies the sheaf condition.
  rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget (s := CategoryTheory.forget CommRingCat),
    isSheaf_iff_isSheaf_of_type]
  intro U S hS
  rw [mem_grothendieckTopology_iff_sectionsOfPresieve, Ideal.span_eq_top_iff_finite] at hS
  obtain ⟨t, hts, ht⟩ := hS
  have hmem (f : t) : S.arrows (homOfLE (U.basicOpen_le f.val)) := hts f.property
  -- The basic opens `D(f)`, `f ∈ t`, cover `U`.
  have hcover : U.toOpens ≤ ⨆ f : t, X.basicOpen f.val :=
    U.property.self_le_iSup_basicOpen_iff.2 ht
  let iUV (f : t) : X.basicOpen f.val ⟶ U.toOpens := homOfLE (X.basicOpen_le f.val)
  rw [← Presieve.isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
  refine ⟨fun x a b ha hb ↦ ?_, fun x hx ↦ ?_⟩
  · -- Two amalgamations agree on every `D(f)`, `f ∈ t`.
    exact TopCat.Presheaf.iterateColimit_eq_of_locally_eq F.property iUV hcover a b fun f ↦
      (ha _ (hmem f)).trans (hb _ (hmem f)).symm
  -- The members of the family over the `D(f)` agree on the overlaps `D(f) ∩ D(g) = D(f g)`, so
  -- they glue to a section over `U`.
  let z (f : t) : ToType ((Functor.iterateColimit F.obj φ.hom).obj (op (X.basicOpen f.val))) :=
    x (homOfLE (U.basicOpen_le f.val)) (hmem f)
  obtain ⟨s, hs⟩ := TopCat.Presheaf.exists_iterateColimit_gluing F.property iUV hcover z
    fun f g ↦ by
      have hfg : (U.basicOpen (f.val * g.val)).toOpens = X.basicOpen f.val ⊓ X.basicOpen g.val :=
        Scheme.basicOpen_mul _ _ _
      have h := hx ((le_basicOpen_iff (U.basicOpen_le _)).2 (hfg.le.trans inf_le_left)).hom
        ((le_basicOpen_iff (U.basicOpen_le _)).2 (hfg.le.trans inf_le_right)).hom
        (hmem f) (hmem g) (Subsingleton.elim _ _)
      rw [map_map (homOfLE hfg.ge) (homOfLE (hfg.le.trans inf_le_left)),
        map_map (homOfLE hfg.ge) (homOfLE (hfg.le.trans inf_le_right))]
      exact congrArg _ h
  exact ⟨s, isAmalgamation_of_basicOpen F φ x hx hmem hcover s hs⟩

/-- The restriction of `F` to the small affine Zariski site. -/
private abbrev siteFunctor : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u} :=
  (toOpensFunctor X).op ⋙ F.obj

/-- The restriction of `φ` to the small affine Zariski site. -/
private abbrev siteEndo : siteFunctor F ⟶ siteFunctor F :=
  Functor.whiskerLeft (toOpensFunctor X).op φ.hom

/-- The sheaf on the small affine Zariski site of sectionwise iterate colimits. -/
private def iterateColimitSite : CategoryTheory.Sheaf (grothendieckTopology X) CommRingCat.{u} :=
  ⟨(siteFunctor F).iterateColimit (siteEndo F φ), F.isSheaf_affineZariskiSite_iterateColimit φ⟩

/-- On the small affine Zariski site, the map from the `n`-th stage to the sheaf of sectionwise
iterate colimits. -/
private def siteMap (n : ℕ) :
    (sheafEquiv (X := X)).inverse.obj F ⟶ iterateColimitSite F φ :=
  ObjectProperty.homMk ((siteFunctor F).toIterateColimit (siteEndo F φ) n)

-- The stage map `Functor.toIterateColimit_app` is `mk` along `(siteEndo F φ).app (op U)`, which
-- is `φ.hom.app (op U.toOpens)` by `Functor.whiskerLeft_app`; but the point `x` lies in the
-- sections of `sheafEquiv.inverse.obj F`, which are only definitionally those of
-- `siteFunctor F`, so `rw` cannot rewrite this occurrence and the last step is `rfl`.
/-- Over an affine open `U`, the map `siteMap F φ n` sends `x` to its class `mk n x` in the iterate
colimit of `F(U)` along `φ`. -/
private theorem siteMap_app (n : ℕ) (U : X.AffineZariskiSite) :
    ⇑((siteMap F φ n).hom.app (op U)) =
      RingHom.IterateColimit.mk (φ.hom.app (op U.toOpens)).hom n :=
  funext fun x ↦ (Functor.toIterateColimit_app _ _ n _ x).trans rfl

private theorem inverse_map_comp_siteMap_succ (n : ℕ) :
    (sheafEquiv (X := X)).inverse.map φ ≫ siteMap F φ (n + 1) = siteMap F φ n := by
  ext1
  exact Functor.comp_toIterateColimit_succ _ _ n

/-- On the small affine Zariski site, the cocone over `F →φ F →φ ⋯` formed by the sheaf of
sectionwise iterate colimits. -/
private def siteCocone :
    Cocone (Functor.ofSequence fun _ : ℕ ↦ (sheafEquiv (X := X)).inverse.map φ) where
  pt := iterateColimitSite F φ
  ι := NatTrans.ofSequence (fun n ↦ siteMap F φ n) fun n ↦ by
    simpa using inverse_map_comp_siteMap_succ F φ n

/-- On the small affine Zariski site, the sheaf of sectionwise iterate colimits is the colimit of
`F →φ F →φ ⋯`, since the presheaf of sectionwise iterate colimits is the colimit in presheaves. -/
private def isColimitSiteCocone : IsColimit (siteCocone F φ) where
  desc c := ObjectProperty.homMk (Functor.iterateColimitDesc (P := siteFunctor F)
    (φ := siteEndo F φ) (fun n ↦ (c.ι.app n).hom) fun n ↦ by
      have := c.w (homOfLE (Nat.le_add_right n 1))
      rw [Functor.ofSequence_map_homOfLE_succ] at this
      exact congr(($this).hom))
  fac c n := by
    ext1
    exact Functor.toIterateColimit_comp_iterateColimitDesc (P := siteFunctor F) _ _ n
  uniq c m hm := by
    ext1
    exact Functor.iterateColimit_hom_ext (P := siteFunctor F) fun n ↦
      congr(($(hm n)).hom).trans
        (Functor.toIterateColimit_comp_iterateColimitDesc (P := siteFunctor F) (φ := siteEndo F φ)
          (Q := c.pt.obj) (fun n ↦ (c.ι.app n).hom) _ n).symm

end Site

/-- The **iterate colimit** of an endomorphism `φ` of a sheaf of commutative rings `F` on a
scheme: the sheaf `colim (F →φ F →φ ⋯)`, the colimit of the sequence in the category of sheaves
(`TopCat.Sheaf.isColimitIterateColimitCocone`). Over an affine open `U` its sections are the
iterate colimit `colim (F(U) →φ F(U) →φ ⋯)` (`TopCat.Sheaf.iterateColimitAffineIso`). -/
def iterateColimit : TopCat.Sheaf CommRingCat.{u} X :=
  (sheafEquiv (X := X)).functor.obj (iterateColimitSite F φ)

/-- **Sections over affine opens.** Over the affine opens of `X`, the sheaf `F.iterateColimit φ`
is the presheaf of sectionwise iterate colimits `U ↦ colim (F(U) →φ F(U) →φ ⋯)`, naturally with
respect to inclusions of basic opens. -/
def iterateColimitAffineIso :
    (toOpensFunctor X).op ⋙ (F.iterateColimit φ).obj ≅
      (toOpensFunctor X).op ⋙ Functor.iterateColimit F.obj φ.hom :=
  (sheafToPresheaf _ _).mapIso ((sheafEquiv (X := X)).unitIso.app (iterateColimitSite F φ)).symm

/-- The map from the `n`-th stage of the sequence `F →φ F →φ ⋯` to its colimit. -/
def toIterateColimit (n : ℕ) : F ⟶ F.iterateColimit φ :=
  (sheafEquiv (X := X)).counitInv.app F ≫ (sheafEquiv (X := X)).functor.map (siteMap F φ n)

/-- Restricted to the affine opens, the map from the `n`-th stage is the stage map of the
sectionwise iterate colimits. -/
private theorem inverse_map_toIterateColimit (n : ℕ) :
    (sheafEquiv (X := X)).inverse.map (F.toIterateColimit φ n) ≫
      ((sheafEquiv (X := X)).unitIso.app (iterateColimitSite F φ)).inv = siteMap F φ n := by
  unfold toIterateColimit iterateColimit
  simp

/-- **The stage maps over affine opens.** Over an affine open `U`, the map from the `n`-th stage
to `F.iterateColimit φ`, followed by the identification of its sections with the iterate colimit
of `F(U)`, sends `x` to the class `mk n x` of `x` in the `n`-th stage. -/
-- Only the unassociated form is `@[simp]`: in the `_assoc` form the domain of the trailing
-- morphism is not in simp normal form (`Functor.op_obj`), so the `simpNF` linter rejects it.
@[simp, reassoc]
theorem toIterateColimit_app_iterateColimitAffineIso (n : ℕ) (U : X.AffineZariskiSite) :
    (F.toIterateColimit φ n).hom.app (op U.toOpens) ≫ (F.iterateColimitAffineIso φ).hom.app (op U) =
      (Functor.toIterateColimit F.obj φ.hom n).app (op U.toOpens) := by
  have h := congr(($(inverse_map_toIterateColimit F φ n)).hom.app (op U))
  -- `h.trans` uses that the left side is definitionally `h`'s left side
  -- `(sheafEquiv.inverse.map _ ≫ unitIso.inv).hom.app (op U)`: `iterateColimitAffineIso` is the
  -- image of `unitIso.symm` under `sheafToPresheaf`, and `sheafEquiv.inverse` acts on morphisms
  -- by whiskering with `(toOpensFunctor X).op`, so the composite unfolds componentwise.
  refine h.trans ?_
  ext x
  exact (congrFun (siteMap_app F φ n U) x).trans
    (Functor.toIterateColimit_app F.obj φ.hom n (op U.toOpens) x).symm

/-- The stage maps are compatible with `φ`: `φ` followed by the `(n + 1)`-st stage map is the
`n`-th stage map. -/
@[reassoc (attr := simp)]
theorem comp_toIterateColimit_succ (n : ℕ) :
    φ ≫ F.toIterateColimit φ (n + 1) = F.toIterateColimit φ n := by
  have h := (sheafEquiv (X := X)).counitInv.naturality φ
  dsimp only [Functor.id_map, Functor.comp_map] at h
  unfold toIterateColimit iterateColimit
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, inverse_map_comp_siteMap_succ]

-- The body is exposed: even to state that `ι.app n` is the stage map `F.toIterateColimit φ n`,
-- the vertex must unfold to `F.iterateColimit φ`, and the `@[simps]` lemmas are proved by `rfl`.
/-- The cocone over `F →φ F →φ ⋯` with vertex `F.iterateColimit φ`, formed by the maps from the
stages. -/
@[expose, simps]
def iterateColimitCocone : Cocone (Functor.ofSequence fun _ : ℕ ↦ φ) where
  pt := F.iterateColimit φ
  ι := NatTrans.ofSequence (fun n ↦ F.toIterateColimit φ n) fun n ↦ by simp

/-- The isomorphism between the sequence `F →φ F →φ ⋯` and the image of its restriction to the
small affine Zariski site under the comparison equivalence. -/
private def ofSequenceIso : Functor.ofSequence (fun _ : ℕ ↦ φ) ≅
    Functor.ofSequence (fun _ : ℕ ↦ (sheafEquiv (X := X)).inverse.map φ) ⋙
      (sheafEquiv (X := X)).functor :=
  letI α : Functor.ofSequence (fun _ : ℕ ↦ φ) ⟶
      Functor.ofSequence (fun _ : ℕ ↦ (sheafEquiv (X := X)).inverse.map φ) ⋙
        (sheafEquiv (X := X)).functor :=
    NatTrans.ofSequence (fun _ ↦ (sheafEquiv (X := X)).counitInv.app F) fun _ ↦ by simp
  haveI (n : ℕ) : IsIso (α.app n) := ((sheafEquiv (X := X)).counitIso.app F).isIso_inv
  haveI : IsIso α := NatIso.isIso_of_isIso_app _
  asIso α

/-- **`F.iterateColimit φ` is the colimit of `F →φ F →φ ⋯`** in the category of sheaves of
commutative rings on `X`. -/
def isColimitIterateColimitCocone : IsColimit (F.iterateColimitCocone φ) :=
  IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv (ofSequenceIso F φ) _).symm
    (isColimitOfPreserves (sheafEquiv (X := X)).functor (isColimitSiteCocone F φ)))
    (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _)

/-- **Forgetting multiplication, `F.iterateColimit φ` is the colimit of `F →φ F →φ ⋯` in sheaves
of abelian groups.** Let `ψ` be the image of `φ` in the endomorphisms of the sheaf of abelian groups
underlying `F`. A cocone over `F →ψ F →ψ ⋯` whose vertex is identified with the sheaf of abelian
groups underlying `F.iterateColimit φ`, compatibly with the stage maps
`TopCat.Sheaf.toIterateColimit F φ n`, is a colimit cocone. -/
def isColimitOfSheafComposeIterateColimitCocone
    {ψ : (sheafCompose _
        (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).obj F ⟶
      (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).obj F}
    (hψ : (sheafCompose _
      (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).map φ = ψ)
    {c : Cocone (Functor.ofSequence fun _ : ℕ ↦ ψ)}
    (e : (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).obj
      (F.iterateColimit φ) ≅ c.pt)
    (he : ∀ n, (sheafCompose _
      (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).map
        (F.toIterateColimit φ n) ≫ e.hom = c.ι.app n) :
    IsColimit c := by
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)
  have := GrothendieckTopology.instPreservesSheafification (Opens.grothendieckTopology X)
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)
  have := Functor.preservesColimitsOfShape_sheafCompose_of_preservesSheafification
    (J := Opens.grothendieckTopology X)
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat) ℕ
  exact Functor.isColimitOfPreservesOfSequence _ (F.isColimitIterateColimitCocone φ)
    (fun _ ↦ hψ) e fun n ↦ by rw [iterateColimitCocone_ι, NatTrans.ofSequence_app]; exact he n

/-- **An invertible endomorphism needs no colimit.** If `φ` is an isomorphism, then so is the map
`F ⟶ F.iterateColimit φ` from the zeroth stage. -/
theorem isIso_toIterateColimit_zero [IsIso φ] : IsIso (F.toIterateColimit φ 0) := by
  have (U : X.AffineZariskiSite) : IsIso ((siteMap F φ 0).hom.app (op U)) := by
    have : IsIso φ.hom := (sheafToPresheaf _ _).map_isIso φ
    rw [ConcreteCategory.isIso_iff_bijective, siteMap_app, RingHom.IterateColimit.mk_zero]
    exact RingHom.IterateColimit.of_bijective_iff.2
      ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance)
  have : IsIso ((sheafToPresheaf _ _).map (siteMap F φ 0)) :=
    (NatIso.isIso_of_isIso_app (siteMap F φ 0).hom :)
  have : IsIso (siteMap F φ 0) := isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  have : IsIso ((sheafEquiv (X := X)).counitInv.app F) :=
    ((sheafEquiv (X := X)).counitIso.app F).isIso_inv
  unfold toIterateColimit iterateColimit
  exact IsIso.comp_isIso
end TopCat.Sheaf

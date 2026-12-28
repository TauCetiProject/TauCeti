/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Functions on opens, and open covers, of a limit of schemes

Let `F : I ⥤ Scheme` be a cofiltered diagram with affine transition morphisms and limit cone `c`,
and let `A` be a quasi-compact open of a stage `i₀`. Mathlib's `AlgebraicGeometry.opensDiagram`
is the diagram of the preimages of `A` in the stages over `i₀`, and
`AlgebraicGeometry.opensCone` is its limit cone, whose point is the preimage of `A` in the limit.
Applied to it, Mathlib's `AlgebraicGeometry.exists_appTop_π_eq_of_isLimit` says that every
function on the preimage of `A` in the limit comes from some stage, when the stages are
quasi-separated, and `AlgebraicGeometry.exists_appTop_map_eq_zero_of_isLimit` says that a function
at a stage which vanishes on the limit vanishes at some later stage. This file proves both
statements for finitely many opens at once, at one common stage. Applied to the same diagram,
Mathlib's `AlgebraicGeometry.Scheme.exists_isAffine_of_isLimit` says that a quasi-compact open of
a stage whose preimage in the limit is affine has affine preimage at some later stage, and
Mathlib's `AlgebraicGeometry.Scheme.exists_isQuasiAffine_of_isLimit` gives the same for
quasi-affine preimages.

The stages over `i₀` are also a diagram of schemes over `F i₀`, `F.sliceDiagram i₀`, with the same
limit. Its index category is written as the opposite of a filtered category, which is the shape in
which descent over a fixed base is stated.

Finally, opens of various stages over a quasi-compact `i₀` whose preimages cover the limit already
cover some stage: finitely many of them suffice, they have preimages in one common stage, and
Mathlib's `AlgebraicGeometry.exists_map_eq_top` applies to the union of these.

## Main definitions

* `TauCeti.AlgebraicGeometry.opensConeResLE`: the limit projection to a stage over `i₀`,
  restricted to the preimages of `A`, the map `(opensCone F c i₀ A).π.app j`.
* `TauCeti.AlgebraicGeometry.opensDiagramResLE`: a transition map over `i₀`, restricted to the
  preimages of `A`, the map `(opensDiagram F i₀ A).map g`.
* `CategoryTheory.Functor.sliceDiagram` and `CategoryTheory.Limits.Cone.sliceCone`: the stages
  over `i₀` as schemes over `F i₀`, and the cone on them given by a cone of `F`.
* `CategoryTheory.Limits.IsLimit.mapConeForgetSliceCone`: if the cone of `F` is a limit, then so is
  the image in schemes of the cone on the stages over `i₀`.

## Main results

* `TauCeti.AlgebraicGeometry.exists_map_of_isOpenCover` and
  `TauCeti.AlgebraicGeometry.exists_map_of_forall_isAffineOpen`: a property of schemes over a stage
  which is local on the source holds at a later stage if it does so over a finite open cover, and
  for a property of the limit this reduces to the preimages of affine opens.
* `CategoryTheory.Limits.IsLimit.exists_forall_appTop_resLE_eq`: finitely many functions on the
  preimages in the limit of quasi-compact opens of a stage come from one common stage.
* `CategoryTheory.Limits.IsLimit.exists_forall_appTop_resLE_eq_and_iSup_basicOpen_eq_top`:
  if moreover the basic opens of finitely many functions on the preimage in the limit of a
  quasi-compact open cover it, then so do those of the functions at the common stage.
* `CategoryTheory.Limits.IsLimit.exists_forall_appTop_map_resLE_eq_zero`: finitely many functions
  on preimages of quasi-compact opens at a stage which vanish on the limit vanish at one common
  later stage.
* `CategoryTheory.Limits.IsLimit.exists_forall_appTop_map_resLE_eq_one`: the same for functions
  which are `1` on the limit.
* `CategoryTheory.Limits.IsLimit.exists_forall_mem_map_preimage`: opens of stages over a
  quasi-compact stage whose preimages cover the limit have preimages covering some stage.
* `CategoryTheory.Limits.IsLimit.exists_isAffineOpen_map_preimage`: a quasi-compact open of a
  stage with affine preimage in the limit has affine preimage at some later stage.
* `CategoryTheory.Limits.IsLimit.exists_isQuasiAffine_map_preimage`: the same with quasi-affine
  in place of affine.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {I : Type u} [Category.{u} I] {F : I ⥤ Scheme.{u}} {c : Cone F} {i₀ : I}

/-! The maps of Mathlib's `AlgebraicGeometry.opensCone` and `AlgebraicGeometry.opensDiagram`,
written with the preimages as their source and target: `rw` does not rewrite inside terms whose
types agree only up to unfolding `opensDiagram`, such as `Γ((opensDiagram F i₀ A).obj j, ⊤)` and
`Γ(F.map j.hom ⁻¹ᵁ A, ⊤)`. -/

/-- The limit projection to the stage `j` over `i₀`, restricted to the preimages of the open `A`
of `i₀`: the map `(opensCone F c i₀ A).π.app j`. -/
noncomputable abbrev opensConeResLE (j : Over i₀) (A : (F.obj i₀).Opens) :
    (c.π.app i₀ ⁻¹ᵁ A : Scheme) ⟶ (F.map j.hom ⁻¹ᵁ A : Scheme) :=
  (c.π.app j.left).resLE _ _ (by rw [← Scheme.Hom.comp_preimage, c.w])

/-- The transition map along `g : j' ⟶ j` over `i₀`, restricted to the preimages of the open `A`
of `i₀`: the map `(opensDiagram F i₀ A).map g`. -/
noncomputable abbrev opensDiagramResLE {j j' : Over i₀} (g : j' ⟶ j) (A : (F.obj i₀).Opens) :
    (F.map j'.hom ⁻¹ᵁ A : Scheme) ⟶ (F.map j.hom ⁻¹ᵁ A : Scheme) :=
  (F.map g.left).resLE _ _ (by rw [← Scheme.Hom.comp_preimage, ← F.map_comp, Over.w g])

/-- Restricting from `B` to a smaller open `A` commutes with the restricted transition maps. -/
lemma appTop_homOfLE_appTop_opensDiagramResLE {A B : (F.obj i₀).Opens} (hAB : A ≤ B)
    {j j' : Over i₀} (g : j' ⟶ j) (x : Γ((F.map j.hom ⁻¹ᵁ B : Scheme), ⊤)) :
    ((F.obj j'.left).homOfLE (Scheme.Hom.preimage_mono _ hAB)).appTop
        ((opensDiagramResLE g B).appTop x) =
      (opensDiagramResLE g A).appTop
        (((F.obj j.left).homOfLE (Scheme.Hom.preimage_mono _ hAB)).appTop x) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, Scheme.Hom.resLE_map, Scheme.Hom.map_resLE]

/-- Restricting from `B` to a smaller open `A` commutes with the restricted limit projections. -/
lemma appTop_opensConeResLE_appTop_homOfLE {A B : (F.obj i₀).Opens} (hAB : A ≤ B) (j : Over i₀)
    (x : Γ((F.map j.hom ⁻¹ᵁ B : Scheme), ⊤)) :
    (opensConeResLE (c := c) j A).appTop
        (((F.obj j.left).homOfLE (Scheme.Hom.preimage_mono _ hAB)).appTop x) =
      (c.pt.homOfLE (Scheme.Hom.preimage_mono _ hAB)).appTop ((opensConeResLE j B).appTop x) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, Scheme.Hom.resLE_map, Scheme.Hom.map_resLE]

/-- The restricted limit projections are compatible with the restricted transition maps. -/
lemma appTop_opensConeResLE_appTop_opensDiagramResLE {j j' : Over i₀} (g : j' ⟶ j)
    (A : (F.obj i₀).Opens) (x : Γ((F.map j.hom ⁻¹ᵁ A : Scheme), ⊤)) :
    (opensConeResLE (c := c) j' A).appTop ((opensDiagramResLE g A).appTop x) =
      (opensConeResLE j A).appTop x := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  -- The composite is a composite in the cone `opensCone F c i₀ A`.
  exact congrArg (fun φ ↦ φ.appTop x) ((opensCone F c i₀ A).w g)

/-- The preimage of `A` in the limit maps to the stage `i₀` through its preimage in any stage over
`i₀`. -/
@[reassoc]
lemma opensCone_π_app_ι_map (A : (F.obj i₀).Opens) (j : Over i₀) :
    (opensCone F c i₀ A).π.app j ≫ (F.map j.hom ⁻¹ᵁ A).ι ≫ F.map j.hom =
      (c.π.app i₀ ⁻¹ᵁ A).ι ≫ c.π.app i₀ :=
  -- The leg of `opensCone` at `j` is the restriction `opensConeResLE j A` by definition.
  (Scheme.Hom.resLE_comp_ι_assoc _ _ _).trans (congrArg (_ ≫ ·) (c.w j.hom))

/-- The preimage of `A` in a stage over `i₀` maps to `i₀` through its preimage in any earlier stage
over `i₀`. -/
@[reassoc]
lemma opensDiagram_map_ι_map (A : (F.obj i₀).Opens) {j j' : Over i₀} (g : j' ⟶ j) :
    (opensDiagram F i₀ A).map g ≫ (F.map j.hom ⁻¹ᵁ A).ι ≫ F.map j.hom =
      (F.map j'.hom ⁻¹ᵁ A).ι ≫ F.map j'.hom :=
  -- The transition map of `opensDiagram` along `g` is `opensDiagramResLE g A` by definition.
  (Scheme.Hom.resLE_comp_ι_assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((F.map_comp _ _).symm.trans (congrArg F.map (Over.w g))))

/-- If the transition morphisms are quasi-compact, for instance affine, then the preimages of a
quasi-compact open of a stage in the later stages are quasi-compact. -/
lemma compactSpace_opensDiagram_obj [∀ {i j} (f : i ⟶ j), QuasiCompact (F.map f)]
    {A : (F.obj i₀).Opens} (hA : IsCompact (A : Set (F.obj i₀))) (j : Over i₀) :
    CompactSpace ((opensDiagram F i₀ A).obj j) :=
  isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage _ A.isOpen hA)

/-- The preimages of an open in quasi-separated stages are quasi-separated. -/
lemma quasiSeparatedSpace_opensDiagram_obj (A : (F.obj i₀).Opens) (j : Over i₀)
    [QuasiSeparatedSpace (F.obj j.left)] :
    QuasiSeparatedSpace ((opensDiagram F i₀ A).obj j) :=
  (isQuasiSeparated_iff_quasiSeparatedSpace _ (F.map _ ⁻¹ᵁ A).isOpen).mp
    (.of_quasiSeparatedSpace _)

end TauCeti.AlgebraicGeometry

/-! ### The stages over `i₀` as schemes over `F i₀`

`CategoryTheory.Functor.sliceDiagram` and `CategoryTheory.Limits.Cone.sliceCone` are abbreviations,
so `simp` unfolds them and proves the lemmas on their components below by itself; the lemmas are for
`rw` and are not tagged `simp`. -/

namespace CategoryTheory.Functor

variable {I : Type u} [Category.{u} I]

/-- The stages over `i₀`, as an inverse system of schemes over `F.obj i₀` indexed by the opposite of
a filtered category when `I` is cofiltered. -/
abbrev sliceDiagram (F : I ⥤ Scheme.{u}) (i₀ : I) : (Over i₀)ᵒᵖᵒᵖ ⥤ Over (F.obj i₀) :=
  (opOpEquivalence (Over i₀)).functor ⋙ Over.post F

variable {F : I ⥤ Scheme.{u}} {i₀ : I}

/-- The structure morphism of a stage over `i₀` is the transition morphism of `F`. -/
lemma sliceDiagram_obj_hom (j : (Over i₀)ᵒᵖᵒᵖ) :
    ((F.sliceDiagram i₀).obj j).hom = F.map j.unop.unop.hom := rfl

/-- If the transition morphisms of `F` are affine, then the stages over `i₀` are affine over
`F.obj i₀`. -/
instance isAffineHom_sliceDiagram_obj_hom [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)]
    (j : (Over i₀)ᵒᵖᵒᵖ) : IsAffineHom ((F.sliceDiagram i₀).obj j).hom := by
  rw [sliceDiagram_obj_hom]
  infer_instance

end CategoryTheory.Functor

namespace CategoryTheory.Limits

variable {I : Type u} [Category.{u} I] {F : I ⥤ Scheme.{u}} {c : Cone F}

/-- The cone of `F.sliceDiagram i₀` given by a cone of `F`. -/
abbrev Cone.sliceCone (c : Cone F) (i₀ : I) : Cone (F.sliceDiagram i₀) :=
  ((Over.conePost F i₀).obj c).whisker (opOpEquivalence (Over i₀)).functor

/-- The structure morphism of the point of `c.sliceCone i₀` is the projection of `c` to `i₀`. -/
lemma Cone.sliceCone_pt_hom {i₀ : I} : (c.sliceCone i₀).pt.hom = c.π.app i₀ := rfl

/-- The projections of `c.sliceCone i₀` are those of `c`. -/
lemma Cone.sliceCone_π_app_left {i₀ : I} (j : (Over i₀)ᵒᵖᵒᵖ) :
    ((c.sliceCone i₀).π.app j).left = c.π.app j.unop.unop.left := rfl

/-- The point of a limit cone of `F` is also the limit of the schemes underlying the stages over
`i₀`: the image of `c.sliceCone i₀` under the forgetful functor to schemes is a limit cone. -/
noncomputable def IsLimit.mapConeForgetSliceCone [IsCofiltered I] (hc : IsLimit c) (i₀ : I) :
    IsLimit ((Over.forget (F.obj i₀)).mapCone (c.sliceCone i₀)) :=
  have : IsConnected (Over i₀) := IsCofiltered.isConnected _
  ((isLimitOfPreserves (Over.forget _) (Over.isLimitConePost i₀ hc)).whiskerEquivalence
    (opOpEquivalence (Over i₀))).ofIsoLimit (Functor.mapConeWhisker _).symm

end CategoryTheory.Limits

namespace TauCeti.AlgebraicGeometry

variable {I : Type u} [Category.{u} I] {F : I ⥤ Scheme.{u}} {c : Cone F} {i₀ : I}

section Local

open TopologicalSpace

variable [IsCofiltered I] (P : ∀ ⦃Z : Scheme.{u}⦄, (Z ⟶ F.obj i₀) → Prop)
  (hcomp : ∀ ⦃Z W : Scheme.{u}⦄ (h : W ⟶ Z) (g : Z ⟶ F.obj i₀), P g → P (h ≫ g))
  (hloc : ∀ ⦃Z : Scheme.{u}⦄ (g : Z ⟶ F.obj i₀), (∀ z, ∃ U : Z.Opens, z ∈ U ∧ P (U.ι ≫ g)) → P g)

include hcomp hloc

/-- **Local properties hold at a stage if they do so over a finite open cover.** Let `P` be a
property of schemes over the stage `i₀` which is stable under precomposition and local on the
source. If for each member `V a` of a finite open cover of `i₀` the preimage of `V a` in some stage
over `i₀` satisfies `P`, then some stage over `i₀` satisfies `P`. -/
theorem exists_map_of_isOpenCover {σ : Type*} [Finite σ] {V : σ → (F.obj i₀).Opens}
    (hV : IsOpenCover V)
    (h : ∀ a, ∃ (j : I) (f : j ⟶ i₀), P ((F.map f ⁻¹ᵁ V a).ι ≫ F.map f)) :
    ∃ (j : I) (f : j ⟶ i₀), P (F.map f) := by
  choose j f hf using h
  obtain ⟨l, t, g, hg⟩ := IsCofiltered.wideCospan f
  refine ⟨l, t, hloc _ fun z ↦ ?_⟩
  obtain ⟨a, ha⟩ := hV.exists_mem (F.map t z)
  -- The preimage of `V a` in the stage `l` maps to its preimage in the stage `j a`.
  exact ⟨F.map t ⁻¹ᵁ V a, ha, opensDiagram_map_ι_map (V a) (Over.homMk (g a) (hg a) :
    Over.mk t ⟶ Over.mk (f a)) ▸ hcomp _ _ (hf a)⟩

/-- **Descent of local properties from a limit reduces to affine stages.** Let `P` be a property of
schemes over a quasi-compact stage `i₀` which is stable under precomposition and local on the
source, and which the limit satisfies. To show that some stage over `i₀` satisfies `P`, it is enough
to find, for each affine open `V` of `i₀` over whose preimage in the limit `P` holds, a stage over
`i₀` in which `P` holds over the preimage of `V`. -/
theorem exists_map_of_forall_isAffineOpen [CompactSpace (F.obj i₀)] (hc : P (c.π.app i₀))
    (h : ∀ V : (F.obj i₀).Opens, IsAffineOpen V →
      P ((c.π.app i₀ ⁻¹ᵁ V).ι ≫ c.π.app i₀) →
      ∃ (j : I) (f : j ⟶ i₀), P ((F.map f ⁻¹ᵁ V).ι ≫ F.map f)) :
    ∃ (j : I) (f : j ⟶ i₀), P (F.map f) := by
  obtain ⟨s, hs, hcover⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens
    (U := (⊤ : (F.obj i₀).Opens))).mp isCompact_univ
  have := hs.to_subtype
  exact exists_map_of_isOpenCover P hcomp hloc (V := fun U : s ↦ U.val.val)
    (IsOpenCover.mk (by rw [iSup_subtype]; exact hcover.symm)) fun a ↦
      h a.val.val a.val.property (hcomp _ _ hc)

end Local

end TauCeti.AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

open TauCeti.AlgebraicGeometry

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {F : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] {c : Cone F} {i₀ : I}

/-- **Finitely many functions on preimages of opens in a limit come from one stage.** For a
cofiltered diagram `F` of quasi-separated schemes with affine transition morphisms and a limit cone
`c`, finitely many functions on the preimages in the limit of quasi-compact opens `A x` of a stage
`i₀` are the pullbacks of functions on the preimages of the `A x` in one common stage `j` over
`i₀`, along the restrictions `opensConeResLE j (A x)` of the projection `c.π.app j.left`. -/
theorem exists_forall_appTop_resLE_eq [∀ i, QuasiSeparatedSpace (F.obj i)] (hc : IsLimit c)
    {κ : Type*} [Finite κ] {A : κ → (F.obj i₀).Opens}
    (hA : ∀ x, IsCompact (A x : Set (F.obj i₀))) (v : ∀ x, Γ((c.π.app i₀ ⁻¹ᵁ A x : Scheme), ⊤)) :
    ∃ (j : Over i₀) (y : ∀ x, Γ((F.map j.hom ⁻¹ᵁ A x : Scheme), ⊤)),
      ∀ x, (opensConeResLE j (A x)).appTop (y x) = v x := by
  have key (x : κ) : ∃ (j : Over i₀) (y : Γ((opensDiagram F i₀ (A x)).obj j, ⊤)),
      ((opensCone F c i₀ (A x)).π.app j).appTop y = v x := by
    have := compactSpace_opensDiagram_obj (hA x)
    have := quasiSeparatedSpace_opensDiagram_obj (F := F) (A x)
    obtain ⟨j, y, hy⟩ := exists_appTop_π_eq_of_isLimit _ _ (isLimitOpensCone F c hc i₀ (A x)) (v x)
    exact ⟨j, y, hy.symm⟩
  choose j y hy using key
  obtain ⟨j₁, -, g, -⟩ :=
    IsCofiltered.wideCospan fun x ↦ (Over.homMk (j x).hom : j x ⟶ Over.mk (𝟙 i₀))
  refine ⟨j₁, fun x ↦ ((opensDiagram F i₀ (A x)).map (g x)).appTop (y x), fun x ↦ ?_⟩
  -- The restricted projection is the limit cone of `opensDiagram F i₀ (A x)`.
  change ((opensCone F c i₀ (A x)).π.app j₁).appTop
    (((opensDiagram F i₀ (A x)).map (g x)).appTop (y x)) = v x
  rw [← hy x, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, (opensCone F c i₀ (A x)).w]

/-- **Covering families of functions on a limit come from one stage.** For a cofiltered diagram
`F` of quasi-separated schemes with affine transition morphisms and a limit cone `c`, finitely many
functions on the preimage in the limit of a quasi-compact open `A` of a stage `i₀`, whose basic
opens cover that preimage, are the pullbacks of functions on the preimage of `A` in one stage `j`
over `i₀` whose basic opens cover the preimage of `A` there. -/
theorem exists_forall_appTop_resLE_eq_and_iSup_basicOpen_eq_top
    [∀ i, QuasiSeparatedSpace (F.obj i)] (hc : IsLimit c) {κ : Type*} [Finite κ]
    {A : (F.obj i₀).Opens} (hA : IsCompact (A : Set (F.obj i₀)))
    (v : κ → Γ((c.π.app i₀ ⁻¹ᵁ A : Scheme), ⊤))
    (hv : ⨆ x, (c.π.app i₀ ⁻¹ᵁ A : Scheme).basicOpen (v x) = ⊤) :
    ∃ (j : Over i₀) (y : κ → Γ((F.map j.hom ⁻¹ᵁ A : Scheme), ⊤)),
      (∀ x, (opensConeResLE j A).appTop (y x) = v x) ∧
        ⨆ x, (F.map j.hom ⁻¹ᵁ A : Scheme).basicOpen (y x) = ⊤ := by
  have := compactSpace_opensDiagram_obj (F := F) hA
  obtain ⟨j, y, hy⟩ := hc.exists_forall_appTop_resLE_eq (A := fun _ ↦ A) (fun _ ↦ hA) v
  -- The basic opens of the `y x` cover the preimage of `A` at some later stage. The maps of
  -- `opensCone F c i₀ A` and `opensDiagram F i₀ A` are `opensConeResLE` and `opensDiagramResLE`.
  have h₁ : opensConeResLE (c := c) j A ⁻¹ᵁ
      (⨆ x, (F.map j.hom ⁻¹ᵁ A : Scheme).basicOpen (y x)) = ⊤ := by
    simp only [Scheme.Hom.preimage_iSup, Scheme.preimage_basicOpen_top, hy, hv]
  obtain ⟨k, g, hg⟩ := exists_map_eq_top _ _ (isLimitOpensCone F c hc i₀ A) _ h₁
  have h₂ : opensDiagramResLE g A ⁻¹ᵁ (⨆ x, (F.map j.hom ⁻¹ᵁ A : Scheme).basicOpen (y x)) = ⊤ :=
    hg
  refine ⟨k, fun x ↦ (opensDiagramResLE g A).appTop (y x), fun x ↦ ?_, ?_⟩
  · rw [appTop_opensConeResLE_appTop_opensDiagramResLE, hy]
  · simpa only [Scheme.Hom.preimage_iSup, Scheme.preimage_basicOpen_top] using h₂

/-- **Finitely many functions vanishing on a limit vanish at one stage.** For a cofiltered diagram
`F` of schemes with affine transition morphisms and a limit cone `c`, finitely many functions on
the preimages at a stage `j` over `i₀` of quasi-compact opens `A x` of `i₀`, whose pullbacks to
the limit vanish, have vanishing pullbacks to one common later stage `K`, along the restrictions
`opensDiagramResLE g (A x)` of the transition map `F.map g.left`. -/
theorem exists_forall_appTop_map_resLE_eq_zero (hc : IsLimit c) {κ : Type*} [Finite κ]
    {A : κ → (F.obj i₀).Opens} (hA : ∀ x, IsCompact (A x : Set (F.obj i₀))) {j : Over i₀}
    (z : ∀ x, Γ((F.map j.hom ⁻¹ᵁ A x : Scheme), ⊤))
    (hz : ∀ x, (opensConeResLE (c := c) j (A x)).appTop (z x) = 0) :
    ∃ (K : Over i₀) (g : K ⟶ j), ∀ x, (opensDiagramResLE g (A x)).appTop (z x) = 0 := by
  -- The same functions, as functions on the objects of `opensDiagram F i₀ (A x)`.
  let z' (x : κ) : Γ((opensDiagram F i₀ (A x)).obj j, ⊤) := z x
  have key (x : κ) : ∃ (K : Over i₀) (g : K ⟶ j),
      ((opensDiagram F i₀ (A x)).map g).appTop (z' x) = 0 := by
    have := compactSpace_opensDiagram_obj (hA x) j
    exact exists_appTop_map_eq_zero_of_isLimit _ _ (isLimitOpensCone F c hc i₀ (A x)) (z x) (hz x)
  choose K g hg using key
  obtain ⟨K', g', g'', hg''⟩ := IsCofiltered.wideCospan g
  refine ⟨K', g', fun x ↦ ?_⟩
  rw [← hg'' x]
  -- The restricted transition maps are the maps of `opensDiagram F i₀ (A x)`.
  change ((opensDiagram F i₀ (A x)).map (g'' x ≫ g x)).appTop (z' x) = 0
  rw [Functor.map_comp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hg x, map_zero]

/-- **Finitely many functions equal to `1` on a limit are `1` at one stage.** For a cofiltered
diagram `F` of schemes with affine transition morphisms and a limit cone `c`, finitely many
functions on the preimages at a stage `j` over `i₀` of quasi-compact opens `A x` of `i₀`, whose
pullbacks to the limit are `1`, have pullbacks equal to `1` at one common later stage `K`. -/
theorem exists_forall_appTop_map_resLE_eq_one (hc : IsLimit c) {κ : Type*} [Finite κ]
    {A : κ → (F.obj i₀).Opens} (hA : ∀ x, IsCompact (A x : Set (F.obj i₀))) {j : Over i₀}
    (z : ∀ x, Γ((F.map j.hom ⁻¹ᵁ A x : Scheme), ⊤))
    (hz : ∀ x, (opensConeResLE (c := c) j (A x)).appTop (z x) = 1) :
    ∃ (K : Over i₀) (g : K ⟶ j), ∀ x, (opensDiagramResLE g (A x)).appTop (z x) = 1 := by
  obtain ⟨K, g, hg⟩ := hc.exists_forall_appTop_map_resLE_eq_zero hA (fun x ↦ z x - 1)
    fun x ↦ by rw [map_sub, map_one, hz, sub_self]
  exact ⟨K, g, fun x ↦ by simpa only [map_sub, map_one, sub_eq_zero] using hg x⟩

/-- **Opens of finite stages covering a limit cover a finite stage.** Let `F` be a cofiltered
diagram of schemes with affine transition morphisms, `c` a limit cone and `i₀` a quasi-compact
stage. If opens `V x` of stages `k x` over `i₀` have preimages covering the limit, then there is a
stage `j` over `i₀` each of whose points is mapped into some `V x` by the transition map along a
morphism `j ⟶ k x` over `i₀`. -/
theorem exists_forall_mem_map_preimage [CompactSpace (F.obj i₀)] (hc : IsLimit c) {κ : Type*}
    {k : κ → I} (h : ∀ x, k x ⟶ i₀) (V : ∀ x, (F.obj (k x)).Opens)
    (hV : ⨆ x, c.π.app (k x) ⁻¹ᵁ V x = ⊤) :
    ∃ (j : I) (f : j ⟶ i₀), ∀ z : F.obj j, ∃ (x : κ) (g : j ⟶ k x),
      g ≫ h x = f ∧ z ∈ F.map g ⁻¹ᵁ V x := by
  have : IsAffineHom (c.π.app i₀) := isAffineHom_π_app F c hc i₀
  have : CompactSpace c.pt := QuasiCompact.compactSpace_of_compactSpace (c.π.app i₀)
  -- Finitely many of the preimages cover the limit; pass to a common stage `l` over all of them.
  obtain ⟨σ, hσ⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ ((c.π.app (k x) ⁻¹ᵁ V x : c.pt.Opens) : Set c.pt)) (fun x ↦ (_ : c.pt.Opens).isOpen)
    (by rw [← TopologicalSpace.Opens.coe_iSup, hV, TopologicalSpace.Opens.coe_top])
  obtain ⟨l, fl, g, hg⟩ := IsCofiltered.wideCospan fun x : σ ↦ h x
  -- The preimages in `l` cover a later stage, among those over `l`, which are quasi-compact.
  have : CompactSpace (F.obj l) := QuasiCompact.compactSpace_of_compactSpace (F.map fl)
  have hl : c.π.app l ⁻¹ᵁ (⨆ x : σ, F.map (g x) ⁻¹ᵁ V x) = ⊤ := top_unique fun z _ ↦ by
    obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.mp (hσ (Set.mem_univ z))
    simp only [Scheme.Hom.preimage_iSup, ← Scheme.Hom.comp_preimage, c.w]
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hz⟩
  have hc' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget l) c).symm hc
  have (j : Over l) : CompactSpace ((Over.forget l ⋙ F).obj j) :=
    QuasiCompact.compactSpace_of_compactSpace (F.map j.hom)
  have {j j' : Over l} (f : j ⟶ j') : IsAffineHom ((Over.forget l ⋙ F).map f) :=
    inferInstanceAs (IsAffineHom (F.map f.left))
  obtain ⟨m, f, hm⟩ := exists_map_eq_top _ _ hc' (i := Over.mk (𝟙 l)) _ hl
  -- The transition map of the restricted diagram along `f` is `F.map f.left`.
  replace hm : F.map f.left ⁻¹ᵁ (⨆ x : σ, F.map (g x) ⁻¹ᵁ V x) = ⊤ := hm
  refine ⟨m.left, f.left ≫ fl, fun z ↦ ?_⟩
  have hz : z ∈ F.map f.left ⁻¹ᵁ (⨆ x : σ, F.map (g x) ⁻¹ᵁ V x) := hm ▸ trivial
  simp only [Scheme.Hom.preimage_iSup, ← Scheme.Hom.comp_preimage, ← F.map_comp] at hz
  obtain ⟨x, hz⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  exact ⟨x, f.left ≫ g x, by rw [Category.assoc, hg], hz⟩

/-- **Affine preimages in a limit are affine at a finite stage.** For a cofiltered diagram `F` of
quasi-separated schemes with affine transition morphisms and a limit cone `c`, a quasi-compact open
`A` of a stage `i₀` whose preimage in the limit is affine has affine preimage in some stage
`F j`, along `F.map f` for some `f : j ⟶ i₀`. -/
theorem exists_isAffineOpen_map_preimage [∀ i, QuasiSeparatedSpace (F.obj i)] (hc : IsLimit c)
    {A : (F.obj i₀).Opens} (hA : IsCompact (A : Set (F.obj i₀)))
    (hA' : IsAffineOpen (c.π.app i₀ ⁻¹ᵁ A)) :
    ∃ (j : I) (f : j ⟶ i₀), IsAffineOpen (F.map f ⁻¹ᵁ A) := by
  have := compactSpace_opensDiagram_obj (F := F) hA
  have := quasiSeparatedSpace_opensDiagram_obj (F := F) A
  -- The cone point is the open subscheme `c.π.app i₀ ⁻¹ᵁ A`; its affineness is
  -- definitionally `IsAffineOpen` of that open.
  have : IsAffine (opensCone F c i₀ A).pt := hA'
  obtain ⟨j, hj⟩ := Scheme.exists_isAffine_of_isLimit _ _ (isLimitOpensCone F c hc i₀ A)
  -- Likewise, the diagram object at `j` is the open subscheme `F.map j.hom ⁻¹ᵁ A`.
  exact ⟨j.left, j.hom, hj⟩

/-- **Quasi-affine preimages in a limit are quasi-affine at a finite stage.** For a cofiltered
diagram `F` of quasi-separated schemes with affine transition morphisms and a limit cone `c`, a
quasi-compact open `A` of a stage `i₀` whose preimage in the limit is quasi-affine has
quasi-affine preimage in some stage `F j`, along `F.map f` for some `f : j ⟶ i₀`.
Stacks, Lemma 32.4.12 (01Z5). -/
theorem exists_isQuasiAffine_map_preimage [∀ i, QuasiSeparatedSpace (F.obj i)] (hc : IsLimit c)
    {A : (F.obj i₀).Opens} (hA : IsCompact (A : Set (F.obj i₀)))
    (hA' : (c.π.app i₀ ⁻¹ᵁ A).toScheme.IsQuasiAffine) :
    ∃ (j : I) (f : j ⟶ i₀), (F.map f ⁻¹ᵁ A).toScheme.IsQuasiAffine := by
  have := compactSpace_opensDiagram_obj (F := F) hA
  have := quasiSeparatedSpace_opensDiagram_obj (F := F) A
  -- The cone point and the diagram objects are the open subschemes `c.π.app i₀ ⁻¹ᵁ A` and
  -- `F.map j.hom ⁻¹ᵁ A`.
  have : (opensCone F c i₀ A).pt.IsQuasiAffine := hA'
  obtain ⟨j, hj⟩ := Scheme.exists_isQuasiAffine_of_isLimit _ _ (isLimitOpensCone F c hc i₀ A)
  exact ⟨j.left, j.hom, hj⟩

end CategoryTheory.Limits.IsLimit

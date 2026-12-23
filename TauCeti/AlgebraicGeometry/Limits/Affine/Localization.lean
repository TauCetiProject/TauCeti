/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.Algebra.Category.CommAlgCat.Localization
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# The spectrum of a localization as a limit of principal opens

For a submonoid `M` of a commutative ring `R` and a localization `S` of `R` at `M`, the ring `S`
is the filtered colimit of the principal localizations `R[1/∏ s]` over the finite sets `s` of
elements of `M` (`Submonoid.localizationAwayRingCoconeIsColimit`). Applying `Spec`, the scheme
`Spec S` is the cofiltered limit of the principal opens `Spec R[1/∏ s]` of `Spec R`, whose
transition maps are open immersions (`Submonoid.localizationAwaySpecConeIsLimit`). For
`M = p.primeCompl` this presents `Spec Rₚ` as the limit of the principal open neighbourhoods of
`p`, which is the starting point for spreading out from a local scheme (Stacks, Lemma 32.20.3
(0BQ5)).

For a point `x` of an affine open `U` of a scheme `X`, this specializes to a presentation of
`Spec 𝒪_{X,x}` as the limit of the principal open neighbourhoods of `x` in `U`
(`AlgebraicGeometry.IsAffineOpen.specStalkConeIsLimit`), with stage maps to `X` that are open
immersions containing `x` in their image and compatible with
`AlgebraicGeometry.Scheme.fromSpecStalk`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace Submonoid

variable {R : Type u} [CommRing R] (M : Submonoid R)

/-- The spectra of the principal localizations `R[1/∏ s]`, for finite sets `s` of elements of
`M`, with the maps induced by inverting more elements. -/
abbrev localizationAwaySpecDiagram : (Finset M)ᵒᵖ ⥤ Scheme.{u} :=
  (M.localizationAwayDiagram ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).op ⋙ Scheme.Spec

/-- The members of `Submonoid.localizationAwaySpecDiagram` are the spectra of the principal
localizations. -/
@[simp]
lemma localizationAwaySpecDiagram_obj (s : (Finset M)ᵒᵖ) :
    M.localizationAwaySpecDiagram.obj s = Spec (.of (M.localizationAwayDiagram.obj s.unop)) :=
  rfl

/-- The members of `Submonoid.localizationAwaySpecDiagram` are affine. -/
instance (s : (Finset M)ᵒᵖ) : IsAffine ((M.localizationAwaySpecDiagram).obj s) := by
  rw [localizationAwaySpecDiagram_obj]
  infer_instance

/-- The transition maps of `Submonoid.localizationAwaySpecDiagram` commute with the open
immersions into `Spec R`. -/
@[reassoc]
lemma localizationAwaySpecDiagram_map_comp_algebraMap {s s' : (Finset M)ᵒᵖ}
    (f : s ⟶ s') :
    (M.localizationAwaySpecDiagram).map f ≫
        Spec.algebraMap R (M.localizationAwayDiagram.obj s'.unop) =
      Spec.algebraMap R (M.localizationAwayDiagram.obj s.unop) := by
  simpa only [localizationAwaySpecDiagram, Functor.comp_map, Functor.op_map, Scheme.Spec_map,
    Quiver.Hom.unop_op, CommAlgCat.forget₂_commRingCat_map, Spec.algebraMap] using
    Spec.map_algHom_comp_map_algebraMap (M.localizationAwayDiagram.map f.unop).hom

/-- The maps `Spec R[1/∏ s] ⟶ Spec R` are open immersions. -/
instance (s : Finset M) :
    IsOpenImmersion (Spec.algebraMap R (M.localizationAwayDiagram.obj s)) := by
  rw [localizationAwayDiagram_obj]
  infer_instance

/-- The transition maps of `Submonoid.localizationAwaySpecDiagram` are open immersions. -/
instance {s s' : (Finset M)ᵒᵖ} (f : s ⟶ s') :
    IsOpenImmersion ((M.localizationAwaySpecDiagram).map f) :=
  have : IsOpenImmersion ((M.localizationAwaySpecDiagram).map f ≫
      Spec.algebraMap R (M.localizationAwayDiagram.obj s'.unop)) := by
    rw [localizationAwaySpecDiagram_map_comp_algebraMap]
    infer_instance
  .of_comp _ (Spec.algebraMap R (M.localizationAwayDiagram.obj s'.unop))

/-- The transition maps of `Submonoid.localizationAwaySpecDiagram` are affine. -/
instance {s s' : (Finset M)ᵒᵖ} (f : s ⟶ s') :
    IsAffineHom ((M.localizationAwaySpecDiagram).map f) :=
  isAffineHom_of_isAffine _

variable (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S]

/-- The cone over `Submonoid.localizationAwaySpecDiagram` with point `Spec S`, given by the maps
`Spec S ⟶ Spec R[1/∏ s]`. -/
abbrev localizationAwaySpecCone : Cone M.localizationAwaySpecDiagram :=
  Scheme.Spec.mapCone (M.localizationAwayRingCocone S).op

/-- The point of `Submonoid.localizationAwaySpecCone` is `Spec S`. -/
lemma localizationAwaySpecCone_pt : (M.localizationAwaySpecCone S).pt = Spec (.of S) :=
  rfl

/-- The legs of `Submonoid.localizationAwaySpecCone` are `Spec` of the legs of
`Submonoid.localizationAwayRingCocone`. -/
lemma localizationAwaySpecCone_π_app (s : (Finset M)ᵒᵖ) :
    (M.localizationAwaySpecCone S).π.app s =
      Spec.map ((M.localizationAwayRingCocone S).ι.app s.unop) :=
  rfl

/-- The spectrum of a localization is the cofiltered limit of the spectra of the principal
localizations, as `Spec` turns the filtered colimit `M⁻¹R = colim R[1/∏ s]` into a limit. -/
def localizationAwaySpecConeIsLimit : IsLimit (M.localizationAwaySpecCone S) :=
  isLimitOfPreserves Scheme.Spec (M.localizationAwayRingCoconeIsColimit S).op

/-- Composing a leg of `Submonoid.localizationAwaySpecCone` with the structure map of its
stage to `Spec R` gives `Spec.algebraMap R S`. -/
@[reassoc]
lemma localizationAwaySpecCone_π_app_comp_algebraMap (s : (Finset M)ᵒᵖ) :
    (M.localizationAwaySpecCone S).π.app s ≫
        Spec.algebraMap R (M.localizationAwayDiagram.obj s.unop) = Spec.algebraMap R S := by
  dsimp only [localizationAwaySpecCone_π_app, Spec.algebraMap]
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  ext1
  dsimp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  exact M.localizationAwayRingCocone_ι_app_comp_algebraMap S s.unop

/-- A property `P` of a leg of `Submonoid.localizationAwaySpecCone` holds for a map
`Spec S ⟶ Spec R[1/f]` over `Spec R`, for some `f ∈ M`. Here `P` is stated for all `R`-algebras `C`
and maps `Spec S ⟶ Spec C`, so it can include data over the member of the diagram. -/
theorem exists_localizationAway_of_stage
    (P : ∀ C : CommAlgCat.{u} R, (Spec (.of S) ⟶ Spec (.of C)) → Prop) (s : (Finset M)ᵒᵖ)
    (h : P (M.localizationAwayDiagram.obj s.unop) ((M.localizationAwaySpecCone S).π.app s)) :
    ∃ (f : M) (k : Spec (.of S) ⟶ Spec (.of (Localization.Away (f : R)))),
      k ≫ Spec.algebraMap R (Localization.Away (f : R)) = Spec.algebraMap R S ∧
        P (.of R (Localization.Away (f : R))) k := by
  have hs : ∃ k : Spec (.of S) ⟶ Spec (.of (M.localizationAwayDiagram.obj s.unop)),
      k ≫ Spec.algebraMap R (M.localizationAwayDiagram.obj s.unop) = Spec.algebraMap R S ∧
        P (M.localizationAwayDiagram.obj s.unop) k :=
    ⟨_, M.localizationAwaySpecCone_π_app_comp_algebraMap S s, h⟩
  rw [M.localizationAwayDiagram_obj] at hs
  exact ⟨⟨∏ x ∈ s.unop, (x : R), M.prod_mem fun x _ ↦ x.property⟩, hs⟩

end Submonoid

namespace AlgebraicGeometry.IsAffineOpen

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)

/-- The principal open neighbourhoods `Spec Γ(X, U)[1/∏ s]` of a point `x` of an affine open `U`,
for finite sets `s` of sections not vanishing at `x`. Their limit is `Spec 𝒪_{X,x}`
(`AlgebraicGeometry.IsAffineOpen.specStalkConeIsLimit`). -/
abbrev specStalkDiagram : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ ⥤ Scheme.{u} :=
  (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl.localizationAwaySpecDiagram

/-- The cone over `AlgebraicGeometry.IsAffineOpen.specStalkDiagram` with point `Spec 𝒪_{X,x}`. -/
abbrev specStalkCone : Cone (hU.specStalkDiagram hx) :=
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl.localizationAwaySpecCone (X.presheaf.stalk x)

/-- `Spec 𝒪_{X,x}` is the cofiltered limit of the principal open neighbourhoods of `x` in an
affine open `U` (Stacks, Lemma 32.20.3, 0BQ5, for the presentation). -/
def specStalkConeIsLimit : IsLimit (hU.specStalkCone hx) :=
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl.localizationAwaySpecConeIsLimit
    (X.presheaf.stalk x)

/-- The open immersion of a principal open neighbourhood of `x` in `U` into `X`. -/
def specStalkDiagramι (t : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ) :
    (hU.specStalkDiagram hx).obj t ⟶ X :=
  Spec.algebraMap Γ(X, U)
    ((hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl.localizationAwayDiagram.obj t.unop) ≫ hU.fromSpec

/-- The stage map `AlgebraicGeometry.IsAffineOpen.specStalkDiagramι` is the inclusion of a
principal open of `Spec Γ(X, U)` followed by `AlgebraicGeometry.IsAffineOpen.fromSpec`. -/
lemma specStalkDiagramι_def (t : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ) :
    hU.specStalkDiagramι hx t =
      Spec.algebraMap Γ(X, U)
        ((hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl.localizationAwayDiagram.obj t.unop) ≫
        hU.fromSpec := by
  rw [specStalkDiagramι]

/-- The stage maps `AlgebraicGeometry.IsAffineOpen.specStalkDiagramι` are open immersions. -/
instance (t : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ) :
    IsOpenImmersion (hU.specStalkDiagramι hx t) := by
  rw [specStalkDiagramι_def]
  infer_instance

/-- Every principal open neighbourhood of `x` in `AlgebraicGeometry.IsAffineOpen.specStalkDiagram`
lies in `U`. -/
lemma opensRange_specStalkDiagramι_le
    (t : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ) :
    (hU.specStalkDiagramι hx t).opensRange ≤ U := by
  rintro _ ⟨y, rfl⟩
  rw [specStalkDiagramι_def, Scheme.Hom.comp_apply]
  exact hU.range_fromSpec.subset ⟨_, rfl⟩

/-- The transition maps of `AlgebraicGeometry.IsAffineOpen.specStalkDiagram` commute with the
open immersions into `X`. -/
@[reassoc]
lemma specStalkDiagram_map_specStalkDiagramι
    {t t' : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ} (a : t ⟶ t') :
    (hU.specStalkDiagram hx).map a ≫ hU.specStalkDiagramι hx t' = hU.specStalkDiagramι hx t := by
  simp only [specStalkDiagramι_def, specStalkDiagram, Submonoid.localizationAwaySpecDiagram,
    Functor.comp_map, Submonoid.localizationAwaySpecDiagram_map_comp_algebraMap_assoc]

/-- The legs of `AlgebraicGeometry.IsAffineOpen.specStalkCone`, followed by the open immersions
into `X`, are `AlgebraicGeometry.Scheme.fromSpecStalk`. -/
@[reassoc]
lemma specStalkCone_π_app_specStalkDiagramι
    (t : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ) :
    (hU.specStalkCone hx).π.app t ≫ hU.specStalkDiagramι hx t = X.fromSpecStalk x := by
  rw [specStalkDiagramι_def, Submonoid.localizationAwaySpecCone_π_app_comp_algebraMap_assoc]
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk,
    ← CommRingCat.ofHom_hom (X.presheaf.germ U x hx),
    ← X.presheaf.stalk_open_algebraMap (U := U) ⟨x, hx⟩]

/-- Every principal open neighbourhood of `x` in `AlgebraicGeometry.IsAffineOpen.specStalkDiagram`
contains `x`. -/
lemma mem_opensRange_specStalkDiagramι
    (t : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ) :
    x ∈ (hU.specStalkDiagramι hx t).opensRange := by
  have h : ((hU.specStalkCone hx).π.app t ≫ hU.specStalkDiagramι hx t)
      (IsLocalRing.closedPoint (X.presheaf.stalk x)) = x := by
    rw [specStalkCone_π_app_specStalkDiagramι]
    exact Scheme.fromSpecStalk_closedPoint
  exact Scheme.Hom.mem_opensRange.mpr ⟨_, (Scheme.Hom.comp_apply _ _ _).symm.trans h⟩

end AlgebraicGeometry.IsAffineOpen

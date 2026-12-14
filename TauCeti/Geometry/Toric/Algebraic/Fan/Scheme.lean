/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import TauCeti.AlgebraicGeometry.Scheme.LocallyDirected
public import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
public import TauCeti.Geometry.Toric.Algebraic.Fan.Category.Basic

/-!
# The toric scheme of a finite fan

The affine toric schemes of the cones of a fan form a diagram indexed by the cones ordered by
inclusion: an inclusion `τ ≤ σ` of cones of a fan is a face inclusion, and it acts by the face
morphism from the affine toric scheme of `τ` to that of `σ`. Every face morphism is an open
immersion. Moreover, the images of the charts of two faces `τ` and `υ` of a cone `σ` meet exactly
in the image of the chart of `τ ⊓ υ`, which is again a cone of the fan, so the diagram is locally
directed in the sense of `CategoryTheory.Functor.IsLocallyDirected`.

Integral supporting characters identify every face morphism with localization at a single
monomial, including for singular cones. Thus the algebraic construction requires no regularity
hypothesis. The empty fan is allowed as well.

Mathlib glues such a diagram of open immersions along the overlaps of its members
(`AlgebraicGeometry.Scheme.IsLocallyDirected`), and identifies the result with the colimit of the
diagram. This colimit is the toric scheme of the fan. Each affine toric chart is an open
subscheme of it, the charts cover it, and two points of the charts of `σ` and `τ` are identified
exactly when they come from a common point of the chart of `σ ⊓ τ`.

A morphism of fans sends the chart of each cone into the chart of its least target cone. These
affine chart maps agree with the face localizations, so they descend through the colimit to a
morphism of the associated toric schemes.

## Main declarations

* `TauCeti.Toric.Fan.affineToricDiagram`: the diagram of affine toric charts of a fan.
* `TauCeti.Toric.Fan.isLocallyDirected_affineToricDiagram`: the chart diagram of every fan is
  locally directed.
* `TauCeti.Toric.Fan.algebraicRealization`: the toric scheme of a finite fan, the colimit of its
  diagram of affine toric charts.
* `TauCeti.Toric.Fan.affineToricChartι`: the open immersion of an affine toric chart into the
  toric scheme.
* `TauCeti.Toric.Fan.exists_affineToricChartι_apply_eq`: the affine toric charts cover the toric
  scheme.
* `TauCeti.Toric.Fan.isIso_affineToricChartι_of_forall_le`: when every cone of the fan is a face
  of one cone, the chart of that cone is the whole toric scheme; in particular for the fan of the
  faces of a single cone, `TauCeti.Toric.Fan.isIso_affineToricChartι_ofCone`.
* `TauCeti.Toric.Fan.affineToricOpenCover`: the cone-indexed affine open cover of the toric
  scheme.
* `TauCeti.Toric.Fan.affineToricChartι_eq_affineToricChartι_iff`: points of two
  charts are identified exactly along the chart of the intersection of the two cones.
* `TauCeti.Toric.FanHom.affineToricChartMap`: the affine chart map attached to a fan morphism.
* `TauCeti.Toric.FanHom.algebraicMap`: the morphism of toric schemes induced by a morphism of
  finite fans, obtained by descending the compatible chart maps.
* `TauCeti.Toric.FanCat.algebraicRealization`: the toric scheme functor on bundled fans. The
  identity and composition laws `TauCeti.Toric.FanHom.algebraicMap_id` and
  `TauCeti.Toric.FanHom.algebraicMap_comp` are derived from it.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§1.4 and 2.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§3.1 and 3.3.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Multiplicative

namespace TauCeti.Toric.Fan

universe u v

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (Φ : Fan i)

/-! ### The diagram of affine toric charts -/

/-- The diagram of affine toric charts of a fan, indexed by its cones ordered by inclusion. An
inclusion `τ ≤ σ` acts by the face morphism from the chart of `τ` to the chart of `σ`. -/
@[expose] noncomputable def affineToricDiagram : Φ.cones ⥤ Scheme where
  obj σ := Φ.affineToricChart σ
  map {τ σ} f := faceAffineToricSchemeMap Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property
      (leOfHom f))
  map_id _ := faceAffineToricSchemeMap_id _
  map_comp _ _ := (faceAffineToricSchemeMap_comp ..).symm

/-- The diagram of affine toric charts sends a cone to its affine toric chart. -/
@[simp]
theorem affineToricDiagram_obj (σ : Φ.cones) :
    Φ.affineToricDiagram.obj σ = Φ.affineToricChart σ :=
  (rfl)

/-- The diagram of affine toric charts sends an inclusion of cones to the face morphism. -/
@[simp]
theorem affineToricDiagram_map {τ σ : Φ.cones} (f : τ ⟶ σ) :
    Φ.affineToricDiagram.map f =
      faceAffineToricSchemeMap Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property (leOfHom f)) :=
  (rfl)

variable {Φ}

/-- Every morphism of the diagram of affine toric charts is an open immersion. -/
theorem isOpenImmersion_affineToricDiagram_map {τ σ : Φ.cones} (f : τ ⟶ σ) :
    IsOpenImmersion (Φ.affineToricDiagram.map f) := by
  rw [affineToricDiagram_map]
  exact (Φ.isToricCone σ.property).rational.isOpenImmersion_faceAffineToricSchemeMap _ _

/-- The diagram of affine toric charts of a fan is locally directed: if points of the
charts of two faces `τ` and `υ` of a cone `σ` have the same image in the chart of `σ`, they come
from a common point of the chart of `τ ⊓ υ`. -/
theorem isLocallyDirected_affineToricDiagram :
    (Φ.affineToricDiagram ⋙ Scheme.forget).IsLocallyDirected :=
  haveI := fun {τ σ : Φ.cones} (f : τ ⟶ σ) ↦ isOpenImmersion_affineToricDiagram_map f
  Scheme.IsLocallyDirected.isLocallyDirected_of_range_inter_subset _ fun {τ υ σ} fτ fυ ↦
    ((Φ.isToricCone σ.property).rational.range_faceAffineToricSchemeMap_inf Φ.lattice
      (Φ.isFaceOf_of_le σ.property τ.property (leOfHom fτ))
      (Φ.isFaceOf_of_le σ.property υ.property (leOfHom fυ))).ge

/-! ### The toric scheme of a finite fan -/

variable (Φ)

/-- The toric scheme of a finite fan: the colimit of its diagram of affine toric charts, which
glues the charts along the open immersions of their faces. No regularity is required. -/
noncomputable def algebraicRealization : Scheme :=
  haveI := fun {τ σ : Φ.cones} (f : τ ⟶ σ) ↦
    isOpenImmersion_affineToricDiagram_map f
  haveI := isLocallyDirected_affineToricDiagram (Φ := Φ)
  colimit Φ.affineToricDiagram

-- The implementation boundary identifying the named realization with its chosen colimit.
private theorem algebraicRealization_eq_colimit :
    Φ.algebraicRealization =
      (haveI := fun {τ σ : Φ.cones} (f : τ ⟶ σ) ↦
        isOpenImmersion_affineToricDiagram_map f
      haveI := isLocallyDirected_affineToricDiagram (Φ := Φ)
      colimit Φ.affineToricDiagram) :=
  (rfl)

/-- The inclusion of the affine toric chart of a cone into the toric scheme of a finite fan. -/
noncomputable def affineToricChartι (σ : Φ.cones) :
    Φ.affineToricChart σ ⟶ Φ.algebraicRealization :=
  haveI := fun {τ σ : Φ.cones} (f : τ ⟶ σ) ↦
    isOpenImmersion_affineToricDiagram_map f
  haveI := isLocallyDirected_affineToricDiagram (Φ := Φ)
  colimit.ι Φ.affineToricDiagram σ

/-- The colimit cocone from the affine toric charts to the toric scheme of a finite fan. -/
-- Keep the named point for the dependent colimit API while reusing Mathlib's cocone.
-- Extend along the explicit point comparison using the standard cocone API.
@[expose] noncomputable def affineToricCocone : Cocone Φ.affineToricDiagram := (by
  haveI := fun {τ σ : Φ.cones} (f : τ ⟶ σ) ↦
    isOpenImmersion_affineToricDiagram_map f
  haveI := isLocallyDirected_affineToricDiagram (Φ := Φ)
  exact (colimit.cocone Φ.affineToricDiagram).extend (X := Φ.algebraicRealization)
    (eqToHom (by exact (algebraicRealization_eq_colimit Φ).symm)))

/-- The point of the affine toric cocone is the toric scheme. -/
@[simp]
theorem affineToricCocone_pt :
    Φ.affineToricCocone.pt = Φ.algebraicRealization :=
  (rfl)

/-- The legs of the affine toric cocone are the affine chart inclusions. -/
@[simp]
theorem affineToricCocone_ι_app (σ : Φ.cones) :
    Φ.affineToricCocone.ι.app σ = Φ.affineToricChartι σ := (by
  simp [affineToricCocone, affineToricChartι, algebraicRealization])

/-- The affine toric cocone is a colimit cocone. -/
noncomputable def isColimitAffineToricCocone : IsColimit Φ.affineToricCocone := (by
  haveI := fun {τ σ : Φ.cones} (f : τ ⟶ σ) ↦
    isOpenImmersion_affineToricDiagram_map f
  haveI := isLocallyDirected_affineToricDiagram (Φ := Φ)
  exact (colimit.isColimit Φ.affineToricDiagram).extendIso
    (eqToHom (algebraicRealization_eq_colimit Φ).symm))

/-- Morphisms from a fan's algebraic realization are determined by their affine chart maps. -/
@[ext]
theorem algebraicRealization_hom_ext {X : Scheme}
    {g h : Φ.algebraicRealization ⟶ X}
    (H : ∀ σ, Φ.affineToricChartι σ ≫ g = Φ.affineToricChartι σ ≫ h) : g = h := by
  apply Φ.isColimitAffineToricCocone.hom_ext
  intro σ
  rw [Fan.affineToricCocone_ι_app]
  exact H σ

variable {Φ}

/-- Each affine toric chart is an open subscheme of the toric scheme of a finite fan. -/
instance isOpenImmersion_affineToricChartι (σ : Φ.cones) :
    IsOpenImmersion (Φ.affineToricChartι σ) :=
  haveI := fun {τ σ : Φ.cones} (f : τ ⟶ σ) ↦
    isOpenImmersion_affineToricDiagram_map f
  haveI := isLocallyDirected_affineToricDiagram (Φ := Φ)
  inferInstanceAs (IsOpenImmersion (colimit.ι Φ.affineToricDiagram σ))

/-- The inclusion of the chart of a face factors through the face morphism into the chart of the
ambient cone. -/
@[reassoc (attr := simp)]
theorem faceAffineToricSchemeMap_comp_affineToricChartι {τ σ : Φ.cones}
    (h : τ.val.IsFaceOf σ.val) :
    faceAffineToricSchemeMap Φ.lattice h ≫ Φ.affineToricChartι σ =
      Φ.affineToricChartι τ :=
  haveI := fun {τ σ : Φ.cones} (f : τ ⟶ σ) ↦
    isOpenImmersion_affineToricDiagram_map f
  haveI := isLocallyDirected_affineToricDiagram (Φ := Φ)
  colimit.w Φ.affineToricDiagram (homOfLE h.le)

end TauCeti.Toric.Fan

namespace TauCeti.Toric.Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (Φ : Fan i)

/-- The left overlap map followed by its chart inclusion is the inclusion of the overlap chart. -/
@[reassoc]
theorem affineToricOverlapLeft_comp_affineToricChartι (σ τ : Φ.cones) :
    Φ.affineToricOverlapLeft σ τ ≫ Φ.affineToricChartι σ =
      Φ.affineToricChartι (σ ⊓ τ) := by
  simpa only [affineToricOverlapLeft_def] using
    faceAffineToricSchemeMap_comp_affineToricChartι
      (τ := σ ⊓ τ) (σ := σ)
      (Φ.inf_isFaceOf_left σ.property τ.property)

/-- The right overlap map followed by its chart inclusion is the inclusion of the overlap chart. -/
@[reassoc]
theorem affineToricOverlapRight_comp_affineToricChartι (σ τ : Φ.cones) :
    Φ.affineToricOverlapRight σ τ ≫ Φ.affineToricChartι τ =
      Φ.affineToricChartι (σ ⊓ τ) := by
  simpa only [affineToricOverlapRight_def] using
    faceAffineToricSchemeMap_comp_affineToricChartι
      (τ := σ ⊓ τ) (σ := τ)
      (Φ.inf_isFaceOf_right σ.property τ.property)

/-- The two inclusions of a pairwise overlap into the toric scheme agree. -/
theorem affineToricOverlap_comp_affineToricChartι (σ τ : Φ.cones) :
    Φ.affineToricOverlapLeft σ τ ≫ Φ.affineToricChartι σ =
      Φ.affineToricOverlapRight σ τ ≫ Φ.affineToricChartι τ := by
  rw [affineToricOverlapLeft_comp_affineToricChartι,
    affineToricOverlapRight_comp_affineToricChartι]

/-- Every point of the toric scheme of a finite fan lies in one of its affine toric charts. -/
theorem exists_affineToricChartι_apply_eq (x : Φ.algebraicRealization) :
    ∃ (σ : Φ.cones) (y : Φ.affineToricChart σ), Φ.affineToricChartι σ y = x :=
  haveI := fun {τ σ : Φ.cones} (f : τ ⟶ σ) ↦
    isOpenImmersion_affineToricDiagram_map f
  haveI := isLocallyDirected_affineToricDiagram (Φ := Φ)
  Scheme.IsLocallyDirected.ι_jointly_surjective Φ.affineToricDiagram x

/-- Points of the affine toric charts of two cones `σ` and `τ` of a finite fan have the same
image in the toric scheme exactly when they come from a common point of the chart of `σ ⊓ τ`. -/
theorem affineToricChartι_eq_affineToricChartι_iff
    {σ τ : Φ.cones} (x : Φ.affineToricChart σ) (y : Φ.affineToricChart τ) :
    Φ.affineToricChartι σ x = Φ.affineToricChartι τ y ↔
      ∃ z : Φ.affineToricOverlap σ τ,
        Φ.affineToricOverlapLeft σ τ z = x ∧ Φ.affineToricOverlapRight σ τ z = y := by
  have := fun {τ σ : Φ.cones} (f : τ ⟶ σ) ↦ isOpenImmersion_affineToricDiagram_map f
  have := isLocallyDirected_affineToricDiagram (Φ := Φ)
  -- The overlap maps are the diagram maps of the inclusions of `σ ⊓ τ`.
  rw [affineToricOverlapLeft_def, affineToricOverlapRight_def]
  exact Scheme.IsLocallyDirected.ι_eq_ι_iff_inf Φ.affineToricDiagram

/-- The intersection of two affine cone opens is the affine open of the intersection cone. -/
@[simp]
theorem range_affineToricChartι_inter_range_affineToricChartι (σ τ : Φ.cones) :
    Set.range (Φ.affineToricChartι σ) ∩ Set.range (Φ.affineToricChartι τ) =
      Set.range (Φ.affineToricChartι (σ ⊓ τ)) := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
    obtain ⟨w, hw, _⟩ := (Φ.affineToricChartι_eq_affineToricChartι_iff y z).mp hz.symm
    refine ⟨w, ?_⟩
    rw [← Φ.affineToricOverlapLeft_comp_affineToricChartι σ τ, Scheme.Hom.comp_apply, hw]
  · rintro ⟨w, rfl⟩
    constructor
    · exact ⟨Φ.affineToricOverlapLeft σ τ w, by
        rw [← Scheme.Hom.comp_apply, Φ.affineToricOverlapLeft_comp_affineToricChartι]⟩
    · exact ⟨Φ.affineToricOverlapRight σ τ w, by
        rw [← Scheme.Hom.comp_apply, Φ.affineToricOverlapRight_comp_affineToricChartι]⟩

/-- If every cone of a fan is a face of `σ`, the chart of `σ` covers the whole toric scheme. -/
theorem affineToricChartι_surjective_of_forall_le {σ : Φ.cones} (h : ∀ τ : Φ.cones, τ ≤ σ) :
    Function.Surjective (Φ.affineToricChartι σ) := by
  intro x
  obtain ⟨τ, y, rfl⟩ := Φ.exists_affineToricChartι_apply_eq x
  exact ⟨faceAffineToricSchemeMap Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property (h τ)) y, by
    rw [← Scheme.Hom.comp_apply, faceAffineToricSchemeMap_comp_affineToricChartι]⟩

/-- If every cone of a fan is a face of `σ`, the toric scheme of the fan is the affine toric
scheme of `σ`: the chart inclusion of `σ` is an isomorphism. -/
theorem isIso_affineToricChartι_of_forall_le {σ : Φ.cones} (h : ∀ τ : Φ.cones, τ ≤ σ) :
    IsIso (Φ.affineToricChartι σ) :=
  have : Surjective (Φ.affineToricChartι σ) := ⟨Φ.affineToricChartι_surjective_of_forall_le h⟩
  (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, inferInstance⟩

/-- The toric scheme of the fan of the faces of a toric cone `σ` is the affine toric scheme of
`σ`: the chart inclusion of `σ` is an isomorphism. -/
instance isIso_affineToricChartι_ofCone {σ : PointedCone ℝ V} (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) :
    IsIso ((ofCone hi hσ).affineToricChartι ⟨σ, (mem_ofCone_cones hi hσ).2 (.refl σ)⟩) :=
  isIso_affineToricChartι_of_forall_le _ fun τ ↦ ((mem_ofCone_cones hi hσ).1 τ.property).le

/-- The canonical affine open cover of the scheme of a finite fan, indexed by its cones. -/
-- Expose the cover so that its index type is the cone type in importing modules.
@[expose]
noncomputable def affineToricOpenCover : Φ.algebraicRealization.OpenCover :=
  Scheme.Cover.mkOfCovers Φ.cones Φ.affineToricChart Φ.affineToricChartι
    Φ.exists_affineToricChartι_apply_eq

@[simp]
theorem affineToricOpenCover_X (σ : Φ.cones) :
    Φ.affineToricOpenCover.X σ = Φ.affineToricChart σ := (rfl)

@[simp]
theorem affineToricOpenCover_f (σ : Φ.cones) :
    Φ.affineToricOpenCover.f σ = Φ.affineToricChartι σ := (rfl)

/-- The cones of a fan index its affine toric open cover, ordered by inclusion. -/
instance : Category Φ.affineToricOpenCover.I₀ := inferInstanceAs (Category Φ.cones)

/-- The affine toric open cover is locally directed: its transition maps are the face morphisms,
and the overlap of the charts of `σ` and `τ` is covered by the chart of `σ ⊓ τ`. -/
noncomputable instance : Φ.affineToricOpenCover.LocallyDirected where
  trans f := Φ.affineToricDiagram.map f
  trans_id σ := Φ.affineToricDiagram.map_id σ
  trans_comp f g := Φ.affineToricDiagram.map_comp f g
  w {τ σ} f :=
    faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Φ) (τ := τ) (σ := σ)
      (Φ.isFaceOf_of_le σ.property τ.property (leOfHom f))
  directed x := by
    have := fun {τ σ : Φ.cones} (f : τ ⟶ σ) ↦ isOpenImmersion_affineToricDiagram_map f
    have := isLocallyDirected_affineToricDiagram (Φ := Φ)
    -- The chart inclusions are by definition the colimit inclusions of the chart diagram.
    exact Scheme.IsLocallyDirected.exists_pullback_lift_eq Φ.affineToricDiagram x
  property_trans f := isOpenImmersion_affineToricDiagram_map f

/-- The transition maps of the affine toric open cover are the face morphisms. -/
@[simp]
theorem affineToricOpenCover_trans {τ σ : Φ.cones} (f : τ ⟶ σ) :
    Φ.affineToricOpenCover.trans f =
      faceAffineToricSchemeMap Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property (leOfHom f)) :=
  (rfl)

end TauCeti.Toric.Fan

/-! ### Morphisms of toric schemes -/

namespace TauCeti.Toric.FanHom

variable {N N' : Type u} {V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V'] {i : N →+ V}
  {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'}

/-- The affine morphism from a source chart to the chart of the least target cone containing its
image. -/
noncomputable def affineToricChartMap (f : FanHom Φ Ψ) (σ : Φ.cones) :
    Φ.affineToricChart σ ⟶
      Ψ.affineToricChart ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩ :=
  affineToricSchemeMap (σ := σ.val) (τ := f.leastCone σ.property)
    Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice
    -- Pin the source and target cone coercions at this polymorphic MapsTo argument.
    (show Set.MapsTo f.realMap (σ.val : Set V) (f.leastCone σ.property : Set V') from
      fun x hx ↦ f.map_le_leastCone σ.property ⟨x, hx, rfl⟩)

/-- The affine chart map is induced by the fan morphism's lattice and real maps. -/
theorem affineToricChartMap_def (f : FanHom Φ Ψ) (σ : Φ.cones) :
    f.affineToricChartMap σ =
      affineToricSchemeMap (σ := σ.val) (τ := f.leastCone σ.property)
        Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice
        (show Set.MapsTo f.realMap (σ.val : Set V) (f.leastCone σ.property : Set V') from
          fun x hx ↦ f.map_le_leastCone σ.property ⟨x, hx, rfl⟩) := by
  rfl

/-- The affine chart maps induced by a fan morphism commute with face inclusions. -/
@[reassoc (attr := simp)]
theorem faceAffineToricSchemeMap_comp_affineToricChartMap (f : FanHom Φ Ψ)
    {τ σ : Φ.cones} (h : τ.val.IsFaceOf σ.val) :
    faceAffineToricSchemeMap Φ.lattice h ≫ f.affineToricChartMap σ =
      f.affineToricChartMap τ ≫ faceAffineToricSchemeMap Ψ.lattice
        (f.leastCone_isFaceOf (τ := τ.val) (σ := σ.val) σ.property h) := by
  rw [affineToricChartMap_def, affineToricChartMap_def]
  rw [faceAffineToricSchemeMap_eq_affineToricSchemeMap,
    faceAffineToricSchemeMap_eq_affineToricSchemeMap]
  rw [affineToricSchemeMap_comp, affineToricSchemeMap_comp]
  simp

/-- The compatible cocone from the affine charts of the source fan to the algebraic realization
of the target fan. -/
private noncomputable def algebraicMapCocone (f : FanHom Φ Ψ) :
    Cocone Φ.affineToricDiagram where
  pt := Ψ.algebraicRealization
  ι :=
    { app := fun σ ↦ f.affineToricChartMap σ ≫
        Ψ.affineToricChartι ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩
      naturality := by
        intro τ σ h
        dsimp [Fan.affineToricDiagram]
        simp only [Category.comp_id]
        rw [faceAffineToricSchemeMap_comp_affineToricChartMap_assoc]
        have hface := Fan.faceAffineToricSchemeMap_comp_affineToricChartι
          (τ := ⟨f.leastCone τ.property, f.leastCone_mem τ.property⟩)
          (σ := ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩)
          (f.leastCone_isFaceOf (τ := τ.val) (σ := σ.val) σ.property
            (Φ.isFaceOf_of_le σ.property τ.property (leOfHom h)))
        simpa only [Category.assoc] using
          congrArg (fun g ↦ f.affineToricChartMap τ ≫ g) hface }

/-- A fan morphism induces a morphism of the algebraic realizations of its finite fans. -/
noncomputable def algebraicMap (f : FanHom Φ Ψ) :
    Φ.algebraicRealization ⟶ Ψ.algebraicRealization :=
  Φ.isColimitAffineToricCocone.desc f.algebraicMapCocone

/-- On every affine chart, the global algebraic map is the affine toric map into the least target
chart, followed by that chart's inclusion. -/
@[reassoc (attr := simp)]
theorem affineToricChartι_comp_algebraicMap (f : FanHom Φ Ψ) (σ : Φ.cones) :
    Φ.affineToricChartι σ ≫ f.algebraicMap =
      f.affineToricChartMap σ ≫
        Ψ.affineToricChartι ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩ := (by
  rw [← Fan.affineToricCocone_ι_app]
  exact Φ.isColimitAffineToricCocone.fac f.algebraicMapCocone σ)

/-- If the cone `τ` of the target fan contains the image of `σ`, then on the chart of `σ` the
global algebraic map is the affine toric map into the chart of `τ`, followed by that chart's
inclusion. -/
theorem affineToricChartι_comp_algebraicMap_of_mapsTo (f : FanHom Φ Ψ) (σ : Φ.cones)
    (τ : Ψ.cones) (hmaps : Set.MapsTo f.realMap (σ.val : Set V) (τ.val : Set V')) :
    Φ.affineToricChartι σ ≫ f.algebraicMap =
      affineToricSchemeMap Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hmaps ≫
        Ψ.affineToricChartι τ := by
  have hface : (f.leastCone σ.property).IsFaceOf τ.val :=
    Ψ.isFaceOf_of_le τ.property (f.leastCone_mem σ.property)
      (f.leastCone_le σ.property τ.property fun x ⟨y, hy, hyx⟩ ↦ hyx ▸ hmaps hy)
  rw [affineToricChartι_comp_algebraicMap,
    ← Fan.faceAffineToricSchemeMap_comp_affineToricChartι
      (τ := ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩)
      (σ := τ) hface,
    ← Category.assoc, affineToricChartMap_def, faceAffineToricSchemeMap_eq_affineToricSchemeMap,
    affineToricSchemeMap_comp]
  rfl

end FanHom

namespace FanCat

open FanHom in
/-- The toric scheme functor: a bundled fan goes to its toric scheme and a fan morphism to the
induced morphism of toric schemes. -/
@[expose, simps]
noncomputable def algebraicRealization : FanCat.{u, v} ⥤ Scheme.{u} where
  obj X := X.fan.algebraicRealization
  map f := f.hom.algebraicMap
  map_id X := by
    rw [hom_id]
    apply Fan.algebraicRealization_hom_ext X.fan
    intro σ
    rw [affineToricChartι_comp_algebraicMap]
    have hσleast : σ.val.IsFaceOf ((FanHom.id X.fan).leastCone σ.property) :=
      X.fan.isFaceOf_of_le ((FanHom.id X.fan).leastCone_mem σ.property) σ.property
        (by simpa only [FanHom.id_realMap, PointedCone.map_id] using
          (FanHom.id X.fan).map_le_leastCone σ.property)
    have hmap : (FanHom.id X.fan).affineToricChartMap σ =
        faceAffineToricSchemeMap X.fan.lattice hσleast := by
      rw [affineToricChartMap_def, faceAffineToricSchemeMap_eq_affineToricSchemeMap]
      simp only [FanHom.id_latticeMap, FanHom.id_realMap]
    rw [hmap, Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := X.fan)
      (τ := σ)
      (σ := ⟨(FanHom.id X.fan).leastCone σ.property, (FanHom.id X.fan).leastCone_mem σ.property⟩)
      hσleast]
    simp
  map_comp {X Y Z} f g := by
    rw [hom_comp]
    generalize f.hom = f, g.hom = g
    apply Fan.algebraicRealization_hom_ext X.fan
    intro σ
    let τ : Y.fan.cones := ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩
    let υ : Z.fan.cones := ⟨g.leastCone τ.property, g.leastCone_mem τ.property⟩
    let κ : Z.fan.cones :=
      ⟨(g.comp f).leastCone σ.property, (g.comp f).leastCone_mem σ.property⟩
    have hκ_le_υ : κ.val ≤ υ.val := by
      apply (g.comp f).leastCone_le σ.property (g.leastCone_mem τ.property)
      rw [FanHom.comp_realMap, ← PointedCone.map_map]
      exact (Submodule.map_mono (f.map_le_leastCone σ.property)).trans
        (g.map_le_leastCone τ.property)
    have hκυ : κ.val.IsFaceOf υ.val := Z.fan.isFaceOf_of_le υ.property κ.property hκ_le_υ
    have hchart :
        (g.comp f).affineToricChartMap σ ≫ faceAffineToricSchemeMap Z.fan.lattice hκυ =
          f.affineToricChartMap σ ≫ g.affineToricChartMap τ := by
      rw [affineToricChartMap_def, affineToricChartMap_def, affineToricChartMap_def,
        faceAffineToricSchemeMap_eq_affineToricSchemeMap]
      rw [affineToricSchemeMap_comp, affineToricSchemeMap_comp]
      simp [FanHom.comp_latticeMap, FanHom.comp_realMap]
    rw [affineToricChartι_comp_algebraicMap]
    rw [affineToricChartι_comp_algebraicMap_assoc]
    rw [affineToricChartι_comp_algebraicMap]
    rw [← Fan.faceAffineToricSchemeMap_comp_affineToricChartι hκυ]
    rw [← Category.assoc, hchart]
    simp only [τ, υ, Category.assoc]

end FanCat

namespace FanHom

variable {N N' N'' : Type u} {V V' V'' : Type v} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup N''] [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V''] [Module ℝ V]
  [Module ℝ V'] [Module ℝ V''] {i : N →+ V} {i' : N' →+ V'} {i'' : N'' →+ V''}
  {Φ : Fan i} {Ψ : Fan i'} {Ω : Fan i''}

/-- The algebraic map induced by the identity fan morphism is the identity: the toric scheme
functor preserves identities. -/
@[simp]
theorem algebraicMap_id (Φ : Fan i) :
    (FanHom.id Φ).algebraicMap = 𝟙 Φ.algebraicRealization := by
  have h := FanCat.algebraicRealization.map_id (FanCat.of Φ)
  rwa [FanCat.algebraicRealization_map, FanCat.hom_id] at h

/-- The algebraic map induced by a composite fan morphism is the composite of the induced maps:
the toric scheme functor preserves composition. -/
@[simp]
theorem algebraicMap_comp (g : FanHom Ψ Ω) (f : FanHom Φ Ψ) :
    (g.comp f).algebraicMap = f.algebraicMap ≫ g.algebraicMap := by
  have h := FanCat.algebraicRealization.map_comp (FanCat.ofHom (X := .of Φ) (Y := .of Ψ) f)
    (FanCat.ofHom (Y := .of Ω) g)
  rwa [FanCat.algebraicRealization_map, FanCat.algebraicRealization_map,
    FanCat.algebraicRealization_map, FanCat.hom_comp, FanCat.hom_ofHom, FanCat.hom_ofHom] at h

end FanHom

end Toric

end TauCeti

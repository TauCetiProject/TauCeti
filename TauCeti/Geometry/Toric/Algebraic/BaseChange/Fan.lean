/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Toric.Algebraic.Fan.Ray

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import TauCeti.AlgebraicGeometry.Scheme.LocallyDirected
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.AffineChart
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness

/-!
# Toric schemes of finite fans over an arbitrary commutative ring

For a finite fan `Φ` and a commutative ring `R`, the affine charts `Spec R[P_σ]` of the cones
of `Φ` form a diagram indexed by the cones ordered by inclusion, whose maps are the face chart
morphisms. These are open immersions, singular cones included, and the diagram is locally
directed: the charts of two faces of a cone meet in the chart of their intersection. Mathlib glues
such a diagram to its colimit, the toric scheme `X_{Φ,R}` of the fan over `R`. Each affine chart
is an open subscheme, the charts cover `X_{Φ,R}`, and morphisms out of `X_{Φ,R}` are exactly the
families of morphisms out of the charts compatible with the face maps. The zero-cone chart is
dense when it exists. The structure morphism is of finite type, and the scheme is Noetherian
when `R` is Noetherian.

For an `R`-algebra `S`, changing coefficients in the charts glues to a morphism
`X_{Φ,S} ⟶ X_{Φ,R}`, compatible with identities and composites of coefficient changes. The square
formed with `Spec S ⟶ Spec R` is cartesian, so `X_{Φ,S}` is the base change of `X_{Φ,R}` along
every ring homomorphism: no flatness, reducedness or noetherian hypothesis is needed, and
nilpotent coefficients are kept. The chart of a cone over `S` is the inverse image of its chart
over `R`. The proof exhibits `X_{Φ,S}` as glued relative to the chart cover of `X_{Φ,R}`
(Mathlib's `AlgebraicGeometry.Scheme.Cover.RelativeGluingData`), and checks the cartesian
square chart by chart, where it is the base change of an affine semigroup scheme.

If the fan is complete, a Laurent polynomial that lies in every cone chart ring has zero
coefficients at all nonzero exponents (`coeff_eq_zero_of_forall_cone_mem_range`).

## Main declarations

* `TauCeti.Toric.Fan.finiteFanScheme`: the toric scheme of a finite fan over `R`.
* `TauCeti.Toric.Fan.affineChartι`: the open immersion of the affine chart of a cone, which is
  dominant (`TauCeti.Toric.Fan.isDominant_affineChartι`).
* `TauCeti.Toric.Fan.isColimitAffineChartCocone`: the toric scheme is the colimit of the charts.
* `TauCeti.Toric.Fan.finiteFanSchemeDesc`: gluing compatible morphisms out of the charts.
* `TauCeti.Toric.Fan.affineChartOpenCover`: the locally directed affine open cover by the charts.
* `TauCeti.Toric.Fan.isPullback_faceAffineChartMap_inf_affineChartι`: the chart of the common face
  is the fibre product of the two charts over the toric scheme.
* `TauCeti.Toric.Fan.finiteFanSchemeToSpec`: the structure morphism to `Spec R`, which makes
  `X_{Φ,R}` a scheme over `Spec R` (`TauCeti.Toric.Fan.finiteFanSchemeOver`).
* `TauCeti.Toric.Fan.idealSheaf_ext_of_comap_affineChartι`: ideal sheaves agree if their
  restrictions to the charts agree.
* `TauCeti.Toric.Fan.isOver_affineChartι`: the chart inclusions lie over `Spec R`.
* `TauCeti.Toric.Fan.finiteFanSchemeMap`: the coefficient change morphism `X_{Φ,S} ⟶ X_{Φ,R}`.
* `TauCeti.Toric.Fan.isPullback_finiteFanSchemeMap`: `X_{Φ,S}` is the base change of `X_{Φ,R}`
  along `Spec S ⟶ Spec R`.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§1.4 and 2.4.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, 6.1.1–6.1.2.
* The Stacks Project, Tag 01LH, for relative gluing.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric

namespace Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (Φ : Fan i)

/-! ### The diagram of affine charts -/

/-- The diagram of affine charts of a fan over `R`, indexed by its cones ordered by inclusion. An
inclusion `τ ≤ σ` acts by the face chart morphism from the chart of `τ` to the chart of `σ`. -/
@[expose] noncomputable def affineChartDiagram : Φ.cones ⥤ Scheme.{u} where
  obj σ := affineChart R Φ.lattice σ
  map {τ σ} f := faceAffineChartMap R Φ.lattice
    (Φ.isFaceOf_of_le σ.property τ.property (leOfHom f))
  map_id _ := faceAffineChartMap_id ..
  map_comp _ _ := (faceAffineChartMap_comp ..).symm

/-- The diagram of affine charts sends a cone to its affine chart. -/
@[simp]
theorem affineChartDiagram_obj (σ : Φ.cones) :
    (Φ.affineChartDiagram R).obj σ = affineChart R Φ.lattice σ :=
  (rfl)

/-- The diagram of affine charts sends an inclusion of cones to the face chart morphism. -/
@[simp]
theorem affineChartDiagram_map {τ σ : Φ.cones} (f : τ ⟶ σ) :
    (Φ.affineChartDiagram R).map f =
      faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property (leOfHom f)) :=
  (rfl)

variable {Φ}

/-- The restriction `R[P_σ] → R[P_τ]` of chart rings along an inclusion of cones `τ ≤ σ`, as a
morphism of commutative rings. It is the ring map underlying `TauCeti.Toric.faceAffineChartRingMap`
(`TauCeti.Toric.faceAffineChartRingMap_toRingHom`). -/
noncomputable abbrev chartRestrictRingHom {σ τ : Φ.cones} (h : τ ≤ σ) :
    CommRingCat.of (affineChartRing R Φ.lattice σ.val) ⟶
      CommRingCat.of (affineChartRing R Φ.lattice τ.val) :=
  CommRingCat.ofHom
    (AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion (dualSemigroup_anti Φ.lattice h)))

/-- The face map on chart functions is evaluation of the chart restriction ring homomorphism. -/
theorem faceAffineChartRingMap_apply {σ δ : Φ.cones} (h : δ ≤ σ)
    (x : affineChartRing R Φ.lattice σ.val) :
    faceAffineChartRingMap R Φ.lattice (Φ.isFaceOf_of_le σ.property δ.property h) x =
      (chartRestrictRingHom R h).hom x :=
  DFunLike.congr_fun (faceAffineChartRingMap_toRingHom R Φ.lattice
    (Φ.isFaceOf_of_le σ.property δ.property h)) x

/-- The face chart morphism of `τ ≤ σ` is the spectrum of the restriction of chart rings. -/
theorem spec_map_chartRestrictRingHom {σ τ : Φ.cones} (f : τ ⟶ σ) :
    Spec.map (chartRestrictRingHom R (leOfHom f)) = (Φ.affineChartDiagram R).map f := by
  rw [affineChartDiagram_map, faceAffineChartMap_def, faceAffineChartRingMap_toRingHom]

/-- Every morphism of the diagram of affine charts is an open immersion. -/
instance isOpenImmersion_affineChartDiagram_map {τ σ : Φ.cones} (f : τ ⟶ σ) :
    IsOpenImmersion ((Φ.affineChartDiagram R).map f) := by
  rw [affineChartDiagram_map]
  exact (Φ.isToricCone σ.property).rational.isOpenImmersion_faceAffineChartMap R _ _

/-- The spectrum map of a face restriction is an open immersion. -/
instance isOpenImmersion_specMap_chartRestrictRingHom {τ σ : Φ.cones} (h : τ ≤ σ) :
    IsOpenImmersion (Spec.map (chartRestrictRingHom R h)) := by
  rw [spec_map_chartRestrictRingHom R (homOfLE h)]
  exact isOpenImmersion_affineChartDiagram_map R (homOfLE h)

/-- The diagram of affine charts of a fan is locally directed: if points of the charts of two
faces `τ` and `υ` of a cone `σ` have the same image in the chart of `σ`, they come from a common
point of the chart of `τ ⊓ υ`. -/
instance isLocallyDirected_affineChartDiagram :
    (Φ.affineChartDiagram R ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.IsLocallyDirected.isLocallyDirected_of_range_inter_subset _ fun {τ υ σ} fτ fυ ↦
    ((Φ.isToricCone σ.property).rational.range_faceAffineChartMap_inf R Φ.lattice
      (Φ.isFaceOf_of_le σ.property τ.property (leOfHom fτ))
      (Φ.isFaceOf_of_le σ.property υ.property (leOfHom fυ))).ge

/-! ### The toric scheme of a finite fan -/

variable (Φ)

/-- The toric scheme `X_{Φ,R}` of a finite fan `Φ` over a commutative ring `R`: the colimit of its
diagram of affine charts, which glues the charts `Spec R[P_σ]` along the open immersions of their
faces. No regularity of the cones and no hypothesis on `R` is required. -/
-- Expose the colimit so that sheaves of modules glued along the chart diagram
-- (`TauCeti.ModulesGlueData`) live on the toric scheme in importing modules.
@[expose] noncomputable def finiteFanScheme : Scheme.{u} :=
  colimit (Φ.affineChartDiagram R)

/-- The inclusion of the affine chart of a cone into the toric scheme of a finite fan. -/
-- Expose the colimit inclusion for the gluing of sheaves of modules along the chart diagram.
@[expose] noncomputable def affineChartι (σ : Φ.cones) :
    affineChart R Φ.lattice σ ⟶ Φ.finiteFanScheme R :=
  colimit.ι (Φ.affineChartDiagram R) σ

/-- Glue morphisms out of the affine charts of a fan that are compatible with the face maps to a
morphism out of its toric scheme. -/
noncomputable def finiteFanSchemeDesc {X : Scheme.{u}}
    (g : ∀ σ : Φ.cones, affineChart R Φ.lattice σ ⟶ X)
    (hg : ∀ {τ σ : Φ.cones} (h : τ ≤ σ),
      faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property h) ≫ g σ = g τ) :
    Φ.finiteFanScheme R ⟶ X :=
  colimit.desc (Φ.affineChartDiagram R)
    { pt := X
      ι := { app := g
             naturality := fun _ _ f ↦ (hg (leOfHom f)).trans (Category.comp_id _).symm } }

/-- The glued morphism restricts to the given morphism on each affine chart. -/
@[reassoc (attr := simp)]
theorem affineChartι_finiteFanSchemeDesc {X : Scheme.{u}}
    (g : ∀ σ : Φ.cones, affineChart R Φ.lattice σ ⟶ X)
    (hg : ∀ {τ σ : Φ.cones} (h : τ ≤ σ),
      faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property h) ≫ g σ = g τ)
    (σ : Φ.cones) :
    Φ.affineChartι R σ ≫ Φ.finiteFanSchemeDesc R g hg = g σ :=
  colimit.ι_desc _ σ

/-- Morphisms out of the toric scheme of a fan are determined by their restrictions to the affine
charts. -/
@[ext]
theorem finiteFanScheme_hom_ext {X : Scheme.{u}} {g h : Φ.finiteFanScheme R ⟶ X}
    (H : ∀ σ, Φ.affineChartι R σ ≫ g = Φ.affineChartι R σ ≫ h) : g = h :=
  colimit.hom_ext H

variable {Φ}

/-- Each affine chart is an open subscheme of the toric scheme of a finite fan. -/
instance isOpenImmersion_affineChartι (σ : Φ.cones) : IsOpenImmersion (Φ.affineChartι R σ) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (Φ.affineChartDiagram R) σ))

/-- The inclusion of the chart of a face factors through the face chart morphism into the chart
of the ambient cone. -/
@[reassoc (attr := simp)]
theorem faceAffineChartMap_comp_affineChartι {τ σ : Φ.cones} (h : τ.val.IsFaceOf σ.val) :
    faceAffineChartMap R Φ.lattice h ≫ Φ.affineChartι R σ = Φ.affineChartι R τ :=
  colimit.w (Φ.affineChartDiagram R) (homOfLE h.le)

/-- The spectrum map of a face restriction commutes with the chart inclusions. -/
@[reassoc (attr := simp)]
theorem specMap_chartRestrictRingHom_comp_affineChartι {τ σ : Φ.cones} (h : τ ≤ σ) :
    Spec.map (chartRestrictRingHom R h) ≫ Φ.affineChartι R σ = Φ.affineChartι R τ := by
  rw [spec_map_chartRestrictRingHom R (homOfLE h)]
  exact colimit.w (Φ.affineChartDiagram R) (homOfLE h)

variable (Φ)

/-- The colimit cocone from the affine charts of a fan to its toric scheme. -/
-- Expose the cocone so that its point and legs reduce to the named scheme and chart inclusions.
@[expose] noncomputable def affineChartCocone : Cocone (Φ.affineChartDiagram R) where
  pt := Φ.finiteFanScheme R
  ι := { app := Φ.affineChartι R
         naturality := fun _ _ _ ↦ (faceAffineChartMap_comp_affineChartι R _).trans
           (Category.comp_id _).symm }

/-- The point of the chart cocone is the toric scheme. -/
@[simp]
theorem affineChartCocone_pt : (Φ.affineChartCocone R).pt = Φ.finiteFanScheme R := (rfl)

/-- The legs of the chart cocone are the chart inclusions. -/
@[simp]
theorem affineChartCocone_ι_app (σ : Φ.cones) :
    (Φ.affineChartCocone R).ι.app σ = Φ.affineChartι R σ := (rfl)

/-- The toric scheme of a fan is the colimit of its affine charts. -/
noncomputable def isColimitAffineChartCocone : IsColimit (Φ.affineChartCocone R) :=
  colimit.isColimit (Φ.affineChartDiagram R)

variable {Φ}

/-- Every point of the toric scheme of a finite fan lies in one of its affine charts. -/
theorem exists_affineChartι_apply_eq (x : Φ.finiteFanScheme R) :
    ∃ (σ : Φ.cones) (y : affineChart R Φ.lattice σ), Φ.affineChartι R σ y = x :=
  Scheme.IsLocallyDirected.ι_jointly_surjective (Φ.affineChartDiagram R) x

/-- Points of the affine charts of two cones `σ` and `τ` have the same image in the toric scheme
exactly when they come from a common point of the chart of `σ ⊓ τ`. -/
theorem affineChartι_apply_eq_affineChartι_apply_iff {σ τ : Φ.cones}
    (x : affineChart R Φ.lattice σ) (y : affineChart R Φ.lattice τ) :
    Φ.affineChartι R σ x = Φ.affineChartι R τ y ↔
      ∃ z : affineChart R Φ.lattice (σ.val ⊓ τ.val),
        faceAffineChartMap R Φ.lattice (Φ.inf_isFaceOf_left σ.property τ.property) z = x ∧
          faceAffineChartMap R Φ.lattice (Φ.inf_isFaceOf_right σ.property τ.property) z = y :=
  Scheme.IsLocallyDirected.ι_eq_ι_iff_inf (Φ.affineChartDiagram R)

variable (Φ)

/-- The zero-cone chart, the split torus over `R`, has dense image in the toric scheme. -/
theorem denseRange_affineChartι_bot (h₀ : (⊥ : PointedCone ℝ V) ∈ Φ.cones) :
    DenseRange (Φ.affineChartι R ⟨⊥, h₀⟩) := by
  intro x
  obtain ⟨σ, y, rfl⟩ := Φ.exists_affineChartι_apply_eq R x
  let hface := (Φ.isToricCone σ.property).salient.bot_isFaceOf
  have hdense := denseRange_faceAffineChartMap R Φ.lattice hface y
  have hy := mem_closure_image (Φ.affineChartι R σ).continuous.continuousAt hdense
  have hcomp : ⇑(Φ.affineChartι R σ) ∘ ⇑(faceAffineChartMap R Φ.lattice hface) =
      ⇑(Φ.affineChartι R ⟨⊥, h₀⟩) := by
    funext z
    simpa only [Scheme.Hom.comp_apply, Function.comp_apply] using
      congrArg (fun f : affineChart R Φ.lattice ⊥ ⟶ Φ.finiteFanScheme R ↦ f z)
        (Φ.faceAffineChartMap_comp_affineChartι R (τ := ⟨⊥, h₀⟩) (σ := σ) hface)
  rwa [← Set.range_comp, hcomp] at hy

/-- Every affine chart of a finite fan is a dominant open subscheme of the toric scheme, since it
contains the dense zero-cone chart. -/
instance isDominant_affineChartι (σ : Φ.cones) : IsDominant (Φ.affineChartι R σ) := by
  have h₀ : (⊥ : PointedCone ℝ V) ∈ Φ.cones := Φ.bot_mem σ.property
  have hface := (Φ.isToricCone σ.property).salient.bot_isFaceOf
  have : IsDominant (faceAffineChartMap R Φ.lattice hface ≫ Φ.affineChartι R σ) := by
    rw [Φ.faceAffineChartMap_comp_affineChartι R (τ := ⟨⊥, h₀⟩) (σ := σ) hface]
    exact ⟨Φ.denseRange_affineChartι_bot R h₀⟩
  exact IsDominant.of_comp (faceAffineChartMap R Φ.lattice hface) _

/-- The canonical affine open cover of the toric scheme of a finite fan, indexed by its cones. -/
-- Expose the cover so that its index type is the cone type in importing modules.
@[expose]
noncomputable def affineChartOpenCover : (Φ.finiteFanScheme R).OpenCover :=
  Scheme.Cover.mkOfCovers Φ.cones (fun σ ↦ affineChart R Φ.lattice σ) (Φ.affineChartι R)
    (Φ.exists_affineChartι_apply_eq R)

/-- The members of the chart cover are the affine charts. -/
@[simp]
theorem affineChartOpenCover_X (σ : Φ.cones) :
    (Φ.affineChartOpenCover R).X σ = affineChart R Φ.lattice σ := (rfl)

/-- The maps of the chart cover are the chart inclusions. -/
@[simp]
theorem affineChartOpenCover_f (σ : Φ.cones) :
    (Φ.affineChartOpenCover R).f σ = Φ.affineChartι R σ := (rfl)

/-- Ideal sheaves on the toric scheme agree if they agree on all affine cone charts. -/
theorem idealSheaf_ext_of_comap_affineChartι {I J : (Φ.finiteFanScheme R).IdealSheafData}
    (h : ∀ σ, I.comap (Φ.affineChartι R σ) = J.comap (Φ.affineChartι R σ)) : I = J := by
  refine Scheme.IdealSheafData.ext_of_comap_openCover (Φ.affineChartOpenCover R) fun σ ↦ ?_
  rw [Φ.affineChartOpenCover_f R σ]
  exact h σ

/-- The toric scheme of a finite fan is quasi-compact. -/
instance compactSpace_finiteFanScheme : CompactSpace (Φ.finiteFanScheme R) := by
  let 𝒰 := Φ.affineChartOpenCover R
  have : Finite 𝒰.I₀ := inferInstanceAs (Finite Φ.cones)
  have : ∀ σ : 𝒰.I₀, CompactSpace (𝒰.X σ) := fun (σ : Φ.cones) ↦ by
    rw [affineChartOpenCover_X]
    infer_instance
  exact 𝒰.compactSpace

/-- The cones of a fan index its affine chart open cover, ordered by inclusion. -/
instance : Category (Φ.affineChartOpenCover R).I₀ := inferInstanceAs (Category Φ.cones)

/-- The index category of the chart cover is a preorder, hence thin. -/
instance : Quiver.IsThin (Φ.affineChartOpenCover R).I₀ := inferInstanceAs (Quiver.IsThin Φ.cones)

/-- A fan has finitely many cones, so its chart cover has a small index type. -/
instance : Small.{u} (Φ.affineChartOpenCover R).I₀ := inferInstanceAs (Small.{u} Φ.cones)

/-- The affine chart open cover is locally directed: its transition maps are the face chart
morphisms, and the overlap of the charts of `σ` and `τ` is covered by the chart of `σ ⊓ τ`. -/
noncomputable instance : (Φ.affineChartOpenCover R).LocallyDirected where
  trans f := (Φ.affineChartDiagram R).map f
  trans_id σ := (Φ.affineChartDiagram R).map_id σ
  trans_comp f g := (Φ.affineChartDiagram R).map_comp f g
  w {τ σ} f := faceAffineChartMap_comp_affineChartι R (τ := τ) (σ := σ) _
  directed x := by
    -- The chart inclusions are by definition the colimit inclusions of the chart diagram.
    exact Scheme.IsLocallyDirected.exists_pullback_lift_eq (Φ.affineChartDiagram R) x
  property_trans f := isOpenImmersion_affineChartDiagram_map R f

/-- The transition maps of the affine chart open cover are the face chart morphisms. -/
@[simp]
theorem affineChartOpenCover_trans {τ σ : Φ.cones} (f : τ ⟶ σ) :
    (Φ.affineChartOpenCover R).trans f =
      faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property (leOfHom f)) :=
  (rfl)

/-! ### The structure morphism -/

-- The structure morphisms of the charts are compatible with the face chart morphisms.
private theorem faceAffineChartMap_comp_specAlgebraMap_of_le {τ σ : Φ.cones} (h : τ ≤ σ) :
    faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property h) ≫
      Spec.algebraMap R (affineChartRing R Φ.lattice σ) =
        Spec.algebraMap R (affineChartRing R Φ.lattice τ) :=
  faceAffineChartMap_comp_specAlgebraMap ..

/-- The structure morphism from the toric scheme of a fan over `R` to `Spec R`. -/
noncomputable def finiteFanSchemeToSpec : Φ.finiteFanScheme R ⟶ Spec (.of R) :=
  Φ.finiteFanSchemeDesc R (fun σ ↦ Spec.algebraMap R (affineChartRing R Φ.lattice σ))
    (Φ.faceAffineChartMap_comp_specAlgebraMap_of_le R)

/-- On each affine chart, the structure morphism is the structure morphism of `Spec R[P_σ]`. -/
@[reassoc (attr := simp)]
theorem affineChartι_finiteFanSchemeToSpec (σ : Φ.cones) :
    Φ.affineChartι R σ ≫ Φ.finiteFanSchemeToSpec R =
      Spec.algebraMap R (affineChartRing R Φ.lattice σ) :=
  Φ.affineChartι_finiteFanSchemeDesc R _ (Φ.faceAffineChartMap_comp_specAlgebraMap_of_le R) σ

/-- The structure morphism makes the toric scheme of a fan over `R` a scheme over `Spec R`. -/
noncomputable instance finiteFanSchemeOver : (Φ.finiteFanScheme R).Over (Spec (.of R)) where
  hom := Φ.finiteFanSchemeToSpec R

/-- The structure morphism over `Spec R` of the toric scheme is `finiteFanSchemeToSpec`. -/
@[simp]
theorem finiteFanScheme_over : Φ.finiteFanScheme R ↘ Spec (.of R) = Φ.finiteFanSchemeToSpec R :=
  (rfl)

/-- The inclusions of the affine charts of a fan into its toric scheme are morphisms over
`Spec R`. -/
instance isOver_affineChartι (σ : Φ.cones) : (Φ.affineChartι R σ).IsOver (Spec (.of R)) where
  comp_over := Φ.affineChartι_finiteFanSchemeToSpec R σ

/-- The structure morphism of a finite fan scheme is locally of finite type. -/
instance locallyOfFiniteType_finiteFanSchemeToSpec :
    LocallyOfFiniteType (Φ.finiteFanSchemeToSpec R) := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  have hchart (σ : Φ.cones) :
      LocallyOfFiniteType (Φ.affineChartι R σ ≫ Φ.finiteFanSchemeToSpec R) := by
    rw [affineChartι_finiteFanSchemeToSpec]
    have := (Φ.isToricCone σ.property).fg_dualSemigroup Φ.lattice
    exact LocallyOfFiniteType.Spec_algebraMap_iff.mpr inferInstance
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
    (Φ.affineChartOpenCover R)).mpr fun (σ : Φ.cones) ↦ ?_
  rw [affineChartOpenCover_f]
  exact hchart σ

/-- A finite fan scheme over a Noetherian coefficient ring is Noetherian. -/
instance isNoetherian_finiteFanScheme [IsNoetherianRing R] :
    IsNoetherian (Φ.finiteFanScheme R) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (Φ.finiteFanSchemeToSpec R)
  toCompactSpace := inferInstance

/-! ### Change of coefficients -/

variable (S : Type u) [CommRing S] [Algebra R S]

-- Changing coefficients in the charts is compatible with the face chart morphisms.
private theorem faceAffineChartMap_comp_specAlgebraMap_comp_affineChartι_of_le {τ σ : Φ.cones}
    (h : τ ≤ σ) :
    faceAffineChartMap S Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property h) ≫
      Spec.algebraMap (affineChartRing R Φ.lattice σ) (affineChartRing S Φ.lattice σ) ≫
        Φ.affineChartι R σ =
      Spec.algebraMap (affineChartRing R Φ.lattice τ) (affineChartRing S Φ.lattice τ) ≫
        Φ.affineChartι R τ := by
  rw [faceAffineChartMap_comp_specAlgebraMap_affineChartRing_assoc,
    faceAffineChartMap_comp_affineChartι]

/-- The morphism `X_{Φ,S} ⟶ X_{Φ,R}` of toric schemes induced by an `R`-algebra `S`: on each
affine chart it changes coefficients from `R` to `S`. -/
noncomputable def finiteFanSchemeMap : Φ.finiteFanScheme S ⟶ Φ.finiteFanScheme R :=
  Φ.finiteFanSchemeDesc S
    (fun σ ↦ Spec.algebraMap (affineChartRing R Φ.lattice σ) (affineChartRing S Φ.lattice σ) ≫
      Φ.affineChartι R σ)
    (Φ.faceAffineChartMap_comp_specAlgebraMap_comp_affineChartι_of_le R S)

/-- On each affine chart, the coefficient change morphism is the coefficient change of the chart
followed by the inclusion of the chart. -/
@[reassoc (attr := simp)]
theorem affineChartι_finiteFanSchemeMap (σ : Φ.cones) :
    Φ.affineChartι S σ ≫ Φ.finiteFanSchemeMap R S =
      Spec.algebraMap (affineChartRing R Φ.lattice σ) (affineChartRing S Φ.lattice σ) ≫
        Φ.affineChartι R σ :=
  Φ.affineChartι_finiteFanSchemeDesc S _
    (Φ.faceAffineChartMap_comp_specAlgebraMap_comp_affineChartι_of_le R S) σ

/-- The coefficient change morphism lies over `Spec S ⟶ Spec R`. -/
@[reassoc]
theorem finiteFanSchemeMap_comp_finiteFanSchemeToSpec :
    Φ.finiteFanSchemeMap R S ≫ Φ.finiteFanSchemeToSpec R =
      Φ.finiteFanSchemeToSpec S ≫ Spec.algebraMap R S := by
  ext σ : 1
  rw [affineChartι_finiteFanSchemeMap_assoc, affineChartι_finiteFanSchemeToSpec,
    affineChartι_finiteFanSchemeToSpec_assoc]
  exact (AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S
    (dualSemigroup Φ.lattice σ.val)).w

/-- Changing coefficients along the identity of `R` is the identity morphism. -/
@[simp]
theorem finiteFanSchemeMap_self : Φ.finiteFanSchemeMap R R = 𝟙 (Φ.finiteFanScheme R) := by
  ext σ : 1
  rw [affineChartι_finiteFanSchemeMap, Category.comp_id]
  -- The algebra structure of `R[P_σ]` over itself used here is coefficient change along `𝟙 R`.
  convert Category.id_comp (Φ.affineChartι R σ)
  rw [Spec.algebraMap, ← Spec.map_id]
  congr 1
  ext : 1
  apply AddMonoidAlgebra.ringHom_ext <;> simp

/-- Changing coefficients along `R → S → T` is the composite of the two coefficient changes. -/
@[reassoc (attr := simp)]
theorem finiteFanSchemeMap_comp_finiteFanSchemeMap (T : Type u) [CommRing T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] :
    Φ.finiteFanSchemeMap S T ≫ Φ.finiteFanSchemeMap R S = Φ.finiteFanSchemeMap R T := by
  ext σ : 1
  simp only [affineChartι_finiteFanSchemeMap_assoc, affineChartι_finiteFanSchemeMap]
  rw [← Category.assoc, Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 3
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp [← IsScalarTower.algebraMap_apply]
  · intro m
    simp

/-- The toric scheme over `S` is glued relative to the affine chart cover of the toric scheme
over `R`: its charts map to the charts over `R` by coefficient change, and these maps form
cartesian squares with the face chart morphisms. -/
private noncomputable def relativeGluingData :
    (Φ.affineChartOpenCover R).RelativeGluingData where
  functor := Φ.affineChartDiagram S
  natTrans :=
    { app := fun (σ : Φ.cones) ↦
        Spec.algebraMap (affineChartRing R Φ.lattice σ) (affineChartRing S Φ.lattice σ)
      naturality := fun (τ σ : Φ.cones) f ↦
        faceAffineChartMap_comp_specAlgebraMap_affineChartRing R Φ.lattice S
          (Φ.isFaceOf_of_le σ.property τ.property (leOfHom f)) }
  equifibered := fun (τ σ : Φ.cones) f ↦
    isPullback_faceAffineChartMap R Φ.lattice S (Φ.isFaceOf_of_le σ.property τ.property (leOfHom f))

private theorem finiteFanSchemeMap_eq_toBase :
    Φ.finiteFanSchemeMap R S = (Φ.relativeGluingData R S).toBase := by
  ext σ : 1
  rw [affineChartι_finiteFanSchemeMap]
  exact ((Φ.relativeGluingData R S).ι_toBase σ).symm

/-- The chart of a cone over `S` is the inverse image of its chart over `R` under the coefficient
change morphism. -/
theorem isPullback_affineChartι_finiteFanSchemeMap (σ : Φ.cones) :
    IsPullback (Spec.algebraMap (affineChartRing R Φ.lattice σ) (affineChartRing S Φ.lattice σ))
      (Φ.affineChartι S σ) (Φ.affineChartι R σ) (Φ.finiteFanSchemeMap R S) := by
  rw [finiteFanSchemeMap_eq_toBase]
  exact (Φ.relativeGluingData R S).isPullback_natTrans_ι_toBase σ

/-- The toric scheme of a fan over an `R`-algebra `S` is the base change of its toric scheme over
`R`: the square formed by coefficient change and the structure morphisms is cartesian. -/
theorem isPullback_finiteFanSchemeMap :
    IsPullback (Φ.finiteFanSchemeMap R S) (Φ.finiteFanSchemeToSpec S)
      (Φ.finiteFanSchemeToSpec R) (Spec.algebraMap R S) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Φ.affineChartOpenCover R)
    fun (σ : Φ.cones) ↦ ?_
  -- Restate the chart square with the cover's own leg, so that it matches the pulled-back cover.
  have hσ : IsPullback (Φ.affineChartι S σ)
      (Spec.algebraMap (affineChartRing R Φ.lattice σ) (affineChartRing S Φ.lattice σ))
      (Φ.finiteFanSchemeMap R S) ((Φ.affineChartOpenCover R).f σ) :=
    (Φ.isPullback_affineChartι_finiteFanSchemeMap R S σ).flip
  refine IsPullback.of_iso
    (AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S (dualSemigroup Φ.lattice σ.val))
    hσ.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  -- The legs of the pulled-back cover are the pullback projections, and identity isomorphisms
  -- have identity homs; the four squares are unit laws and the defining chart equations.
  · exact (Category.comp_id _).trans hσ.isoPullback_hom_snd.symm
  · exact (Φ.affineChartι_finiteFanSchemeToSpec S σ).symm.trans
      (hσ.isoPullback_hom_fst_assoc _).symm
  · exact (Category.comp_id _).trans ((Φ.affineChartι_finiteFanSchemeToSpec R σ).symm.trans
      (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm


/-- The two face maps from the intersection chart agree in the fan scheme. -/
theorem faceAffineChartMap_inf_comp_affineChartι (Φ : Fan i) (R : Type u) [CommRing R]
    (σ τ : Φ.cones) :
    faceAffineChartMap R Φ.lattice (Φ.inf_isFaceOf_left σ.property τ.property) ≫
        Φ.affineChartι R σ =
      faceAffineChartMap R Φ.lattice (Φ.inf_isFaceOf_right σ.property τ.property) ≫
        Φ.affineChartι R τ :=
    (Φ.faceAffineChartMap_comp_affineChartι R (τ := ⟨σ.val ⊓ τ.val,
      Φ.inf_mem σ.property τ.property⟩) (σ := σ) (Φ.inf_isFaceOf_left σ.property τ.property)).trans
      (Φ.faceAffineChartMap_comp_affineChartι R (τ := ⟨σ.val ⊓ τ.val,
        Φ.inf_mem σ.property τ.property⟩) (σ := τ)
          (Φ.inf_isFaceOf_right σ.property τ.property)).symm

/-- The chart of the common face `σ ⊓ τ` is the pullback of the chart inclusions of `σ` and `τ`. -/
theorem isPullback_faceAffineChartMap_inf_affineChartι (Φ : Fan i) (R : Type u) [CommRing R]
    (σ τ : Φ.cones) :
    IsPullback
      (faceAffineChartMap R Φ.lattice (Φ.inf_isFaceOf_left σ.property τ.property))
      (faceAffineChartMap R Φ.lattice (Φ.inf_isFaceOf_right σ.property τ.property))
      (Φ.affineChartι R σ) (Φ.affineChartι R τ) := by
  let hL := Φ.inf_isFaceOf_left σ.property τ.property
  let hR := Φ.inf_isFaceOf_right σ.property τ.property
  let f := faceAffineChartMap R Φ.lattice hL
  let g := faceAffineChartMap R Φ.lattice hR
  have : IsOpenImmersion g :=
    (Φ.isToricCone τ.property).rational.isOpenImmersion_faceAffineChartMap R Φ.lattice hR
  have hw := Φ.faceAffineChartMap_inf_comp_affineChartι R σ τ
  exact IsOpenImmersion.isPullback _ _ _ _ hw.symm (le_antisymm
    (by
      rintro y ⟨x, hxy⟩
      obtain ⟨z, _, hzy⟩ := (Φ.affineChartι_apply_eq_affineChartι_apply_iff R _ _).mp hxy
      exact ⟨z, hzy⟩)
    (by
      rintro _ ⟨z, rfl⟩
      exact ⟨f z, by rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]⟩))

/-- Identify the chart overlap using any specified cone equal to the intersection. -/
theorem isPullback_faceAffineChartMap_of_eq_inf {Φ : Fan i} (R : Type u) [CommRing R]
    (σ τ : Φ.cones) {ρ : PointedCone ℝ V}
    (hσ : ρ.IsFaceOf σ.val) (hτ : ρ.IsFaceOf τ.val) (h : ρ = σ.val ⊓ τ.val) :
    IsPullback (faceAffineChartMap R Φ.lattice hσ) (faceAffineChartMap R Φ.lattice hτ)
      (Φ.affineChartι R σ) (Φ.affineChartι R τ) := by
  subst ρ
  exact Φ.isPullback_faceAffineChartMap_inf_affineChartι R σ τ

/-- The affine chart of `σ ⊓ τ` maps isomorphically to the pullback of the chart inclusions of `σ`
and `τ` into `Φ.finiteFanScheme R`. -/
theorem isIso_pullbackLift_faceAffineChartMap (Φ : Fan i) (R : Type u) [CommRing R]
    (σ τ : Φ.cones) :
    IsIso (pullback.lift
      (faceAffineChartMap R Φ.lattice (Φ.inf_isFaceOf_left σ.property τ.property))
      (faceAffineChartMap R Φ.lattice (Φ.inf_isFaceOf_right σ.property τ.property))
      (Φ.faceAffineChartMap_inf_comp_affineChartι R σ τ)) :=
  (Φ.isPullback_faceAffineChartMap_inf_affineChartι R σ τ).isIso_pullbackLift

end Fan

open _root_.AddMonoidAlgebra

variable {R : Type*} [CommSemiring R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}
/-- A Laurent polynomial extending to every chart of a complete fan is constant. -/
theorem coeff_eq_zero_of_forall_cone_mem_range {Φ : Fan i} (hcomp : Φ.IsComplete)
    {c : AddMonoidAlgebra R (N →+ ℤ)}
    (hc : ∀ σ (_ : σ ∈ Φ.cones), c ∈ Set.range (chartToTorus R Φ.lattice σ))
    {m : N →+ ℤ} (hm : m ≠ 0) : c.coeff m = 0 := by
  by_contra hne
  refine hm (hcomp.eq_zero_of_forall_ray_nonneg fun ρ ↦ ?_)
  have hmem : m ∈ dualSemigroup Φ.lattice ρ.toCone.val := by
    have hr := (mem_range_chartToTorus_iff R Φ.lattice ρ.toCone.val).mp
      (hc _ ρ.toCone.property)
    exact AddMonoidAlgebra.mem_supported.mp hr (Finsupp.mem_support_iff.mpr hne)
  exact (Φ.mem_dualSemigroup_iff_forall_ray_le ρ.toCone m).1 hmem ρ le_rfl

end TauCeti.Toric

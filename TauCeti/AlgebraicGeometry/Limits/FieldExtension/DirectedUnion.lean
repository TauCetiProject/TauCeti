/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.Algebra.Category.Ring.DirectedUnion
public import TauCeti.AlgebraicGeometry.Limits.Descent
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.FieldTheory.IntermediateField.Inclusion

/-!
# Field extensions as directed unions of intermediate fields

Let `L / K` be a field extension, algebraic or not, and let `E i` be a directed family of
intermediate fields exhausting `L`. Then `L` is the filtered colimit of the fields `E i`
(`TauCeti.CommRingCat.isColimitSubalgebraCocone`), so `Spec L` is the cofiltered limit, with
affine transition maps, of the spectra `Spec (E i)`
(`AlgebraicGeometry.isLimitIntermediateFieldSpecCone`). The general descent theorems for such
limits, `CategoryTheory.Limits.IsLimit.exists_isPullback_of_finitePresentation` for schemes and
`CategoryTheory.Limits.IsLimit.exists_pullbackMap_comp_eq` for morphisms, therefore apply. In
particular a quasi-compact scheme locally of finite type over `L` is the base change of a
finitely presented scheme over some `E i`
(`AlgebraicGeometry.Scheme.Hom.exists_isPullback_of_iSup_eq_top`). For an algebraic extension the
finite intermediate fields form such a family; that case is
`AlgebraicGeometry.Scheme.Hom.exists_isPullback_finiteSubextension`.

The main example is the family of all intermediate fields finitely generated over `K`. So a
quasi-compact scheme locally of finite type over `L` is defined over a subfield of `L` finitely
generated over `K` (`AlgebraicGeometry.Scheme.Hom.exists_fg_isPullback`). Finitely many such
schemes are defined over one finitely generated intermediate field `E`, and then over every
intermediate field containing `E` (`AlgebraicGeometry.exists_fg_forall_le_isPullback`), for
instance over the relative algebraic closure of `E` in `L`. With `K = ℚ` and `L`
algebraically closed of characteristic zero, this defines finitely many schemes of finite type
over `L` over the algebraic closure in `L` of a finitely generated extension of `ℚ`, which is
again algebraically closed.

## Main declarations

* `AlgebraicGeometry.intermediateFieldSpecCone`: the cone of `Spec L` over the spectra of a
  monotone family of intermediate fields.
* `AlgebraicGeometry.isLimitIntermediateFieldSpecCone`: for a directed family exhausting `L`, this
  cone is a limit.
* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_of_iSup_eq_top`: a quasi-compact scheme locally
  of finite type over `L` is defined over a member of such a family.
* `AlgebraicGeometry.Scheme.Hom.exists_fg_isPullback`: it is defined over an intermediate field
  finitely generated over `K`.
* `CategoryTheory.IsPullback.exists_isPullback_of_le`: a model over an intermediate field gives
  one over every larger intermediate field.
* `AlgebraicGeometry.exists_fg_forall_le_isPullback`: finitely many such schemes are
  defined over one finitely generated intermediate field and over every larger one.

## References

* The Stacks Project, Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)).
-/

public section

open CategoryTheory Limits Opposite TauCeti.CommRingCat

namespace AlgebraicGeometry

universe u

variable {K : Type*} {L : Type u} [Field K] [Field L] [Algebra K L] {ι : Type u} [Preorder ι]
  (E : ι →o IntermediateField K L)

/-- The spectra of a monotone family `E` of intermediate fields of `L / K`, as a diagram indexed
by `ιᵒᵖ` whose transition maps are induced by the inclusions. It is `Spec` of the diagram
`TauCeti.CommRingCat.subalgebraDiagram` of the underlying subalgebras. -/
@[expose]
noncomputable def intermediateFieldSpecDiagram : ιᵒᵖ ⥤ Scheme.{u} :=
  (subalgebraDiagram ⟨fun i ↦ (E i).toSubalgebra, fun _ _ h ↦ E.monotone h⟩).op ⋙
    Scheme.Spec

/-- The member of the diagram at `i` is the spectrum of `E i`. -/
@[simp]
theorem intermediateFieldSpecDiagram_obj (i : ιᵒᵖ) :
    (intermediateFieldSpecDiagram E).obj i = Spec (.of (E i.unop)) := (rfl)

/-- The transition maps of the diagram are induced by the inclusions of intermediate fields. -/
@[simp]
theorem intermediateFieldSpecDiagram_map {i j : ιᵒᵖ} (t : i ⟶ j) :
    (intermediateFieldSpecDiagram E).map t =
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (E.monotone t.unop.le)).toRingHom) :=
  (rfl)

/-- The members of the diagram are affine, so its transition maps are affine morphisms. -/
instance (i : ιᵒᵖ) : IsAffine ((intermediateFieldSpecDiagram E).obj i) :=
  inferInstanceAs (IsAffine (Spec _))

/-- The cone of `Spec L` over the spectra of a monotone family `E` of intermediate fields of
`L / K`, whose projections are induced by the inclusions. -/
@[expose]
noncomputable def intermediateFieldSpecCone : Cone (intermediateFieldSpecDiagram E) :=
  Scheme.Spec.mapCone
    (subalgebraCocone ⟨fun i ↦ (E i).toSubalgebra, fun _ _ h ↦ E.monotone h⟩).op

/-- The cone point is the spectrum of the ambient field. -/
@[simp]
theorem intermediateFieldSpecCone_pt : (intermediateFieldSpecCone E).pt = Spec (.of L) := (rfl)

/-- The cone projection to the member at `i` is induced by the inclusion `E i → L`. -/
@[simp]
theorem intermediateFieldSpecCone_π_app (i : ιᵒᵖ) :
    (intermediateFieldSpecCone E).π.app i = Spec.algebraMap (E i.unop) L := (rfl)

/-- The spectrum of a field extension `L / K` is the cofiltered limit of the spectra of a directed
family of intermediate fields exhausting `L`. -/
noncomputable def isLimitIntermediateFieldSpecCone [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (hE : ⨆ i, E i = ⊤) : IsLimit (intermediateFieldSpecCone E) :=
  isLimitOfPreserves Scheme.Spec <| (isColimitSubalgebraCocone _ <| by
    -- Unfold the bundled family to `i ↦ (E i).toSubalgebra`, the form of the Mathlib lemma.
    -- Neither `simp only [OrderHom.coe_mk]` (whose result is ill-typed at instance transparency)
    -- nor a direct `Eq.trans` with that lemma (which times out in unification) can do this.
    change ⨆ i, (E i).toSubalgebra = ⊤
    rw [← IntermediateField.toSubalgebra_iSup_of_directed E.monotone.directed_le, hE,
      IntermediateField.top_toSubalgebra]).op

/-- A quasi-compact scheme locally of finite type over a field extension `L / K` is the base change
of a finitely presented scheme over a member of any directed family of intermediate fields
exhausting `L`. -/
theorem Scheme.Hom.exists_isPullback_of_iSup_eq_top [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (hE : ⨆ i, E i = ⊤) {X : Scheme.{u}} (f : X ⟶ Spec (.of L)) [LocallyOfFiniteType f]
    [QuasiCompact f] :
    ∃ (i : ι) (Y : Scheme.{u}) (g : Y ⟶ Spec (.of (E i)))
      (_ : LocallyOfFinitePresentation g) (_ : QuasiCompact g) (_ : QuasiSeparated g)
      (a : X ⟶ Y), IsPullback a f g (Spec.algebraMap (E i) L) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : QuasiSeparated f := QuasiSeparated.of_quasiSeparatedSpace f
  -- Read `f` as a scheme over the cone point, which is `Spec L` by definition.
  let f' : X ⟶ (intermediateFieldSpecCone E).pt := f
  let : LocallyOfFinitePresentation f' := ‹LocallyOfFinitePresentation f›
  let : QuasiCompact f' := ‹QuasiCompact f›
  let : QuasiSeparated f' := ‹QuasiSeparated f›
  obtain ⟨i, _, Y, g, hfp, hqc, hqs, a, h⟩ :=
    (isLimitIntermediateFieldSpecCone E hE).exists_isPullback_of_finitePresentation
      (op (Classical.arbitrary ι)) f'
  exact ⟨i.unop, Y, g, hfp, hqc, hqs, a, h⟩

variable {E}

/-- For intermediate fields `E₁ ≤ E₂` of `L / K`, the morphism `Spec L ⟶ Spec E₂` followed by
`Spec E₂ ⟶ Spec E₁` is `Spec L ⟶ Spec E₁`. -/
@[reassoc]
theorem Spec.algebraMap_comp_map_inclusion {E₁ E₂ : IntermediateField K L} (h : E₁ ≤ E₂) :
    Spec.algebraMap E₂ L ≫
        Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom) =
      Spec.algebraMap E₁ L := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- For intermediate fields `E₁ ≤ E₂ ≤ E₃` of `L / K`, the morphism `Spec E₃ ⟶ Spec E₂` followed by
`Spec E₂ ⟶ Spec E₁` is `Spec E₃ ⟶ Spec E₁`. -/
@[reassoc]
theorem Spec.map_inclusion_comp_map_inclusion {E₁ E₂ E₃ : IntermediateField K L} (h₁ : E₁ ≤ E₂)
    (h₂ : E₂ ≤ E₃) :
    Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₂).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₁).toRingHom) =
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (h₁.trans h₂)).toRingHom) := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
    ← AlgHom.comp_toRingHom, IntermediateField.inclusion_comp_inclusion]

/-- A model over an intermediate field `E₁` of `L / K` of a scheme over `L` gives a model
over every intermediate field `E₂` containing `E₁`, by base change along `Spec E₂ ⟶ Spec E₁`. -/
theorem _root_.CategoryTheory.IsPullback.exists_isPullback_of_le
    {E₁ E₂ : IntermediateField K L} {X Y : Scheme.{u}} {f : X ⟶ Spec (.of L)}
    {g : Y ⟶ Spec (.of E₁)} {a : X ⟶ Y}
    [LocallyOfFinitePresentation g] [QuasiCompact g]
    (sq : IsPullback a f g (Spec.algebraMap E₁ L)) (h : E₁ ≤ E₂) :
    ∃ (Y' : Scheme.{u}) (g' : Y' ⟶ Spec (.of E₂))
      (_ : LocallyOfFinitePresentation g') (_ : QuasiCompact g') (_ : QuasiSeparated g')
      (a' : X ⟶ Y'), IsPullback a' f g' (Spec.algebraMap E₂ L) := by
  -- `g` is of finite type over a field with quasi-compact source, hence quasi-separated.
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have : QuasiSeparated g := QuasiSeparated.of_quasiSeparatedSpace g
  let ι := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)
  -- Base change `g` along `ι`; the given square is the composite of the two squares.
  rw [← Spec.algebraMap_comp_map_inclusion h] at sq
  exact ⟨pullback g ι, pullback.snd g ι, inferInstance, inferInstance, inferInstance, _,
    sq.of_right' (IsPullback.of_hasPullback g ι)⟩

/-- A quasi-compact scheme locally of finite type over a field extension `L / K` is the base change
of a finitely presented scheme over an intermediate field finitely generated over `K`. -/
theorem Scheme.Hom.exists_fg_isPullback {X : Scheme.{u}} (f : X ⟶ Spec (.of L))
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (E : IntermediateField K L) (_ : E.FG) (Y : Scheme.{u}) (g : Y ⟶ Spec (.of E))
      (_ : LocallyOfFinitePresentation g) (_ : QuasiCompact g) (_ : QuasiSeparated g)
      (a : X ⟶ Y), IsPullback a f g (Spec.algebraMap E L) := by
  -- The intermediate fields generated by the finite subsets of `L` exhaust `L`.
  let E : Finset L →o IntermediateField K L :=
    ⟨fun s ↦ IntermediateField.adjoin K (s : Set L),
      fun _ _ h ↦ IntermediateField.adjoin.mono K _ _ (Finset.coe_subset.mpr h)⟩
  have hE : ⨆ s, E s = ⊤ := eq_top_iff.mpr fun x _ ↦
    le_iSup E {x} (IntermediateField.subset_adjoin K _ (by simp))
  obtain ⟨s, Y, g, hfp, hqc, hqs, a, h⟩ := Scheme.Hom.exists_isPullback_of_iSup_eq_top E hE f
  exact ⟨E s, IntermediateField.fg_adjoin_finset s, Y, g, hfp, hqc, hqs, a, h⟩

/-- Finitely many quasi-compact schemes locally of finite type over a field extension `L / K` are
base changes of finitely presented schemes over one intermediate field `E` finitely generated over
`K`, and over every intermediate field containing `E`. -/
theorem exists_fg_forall_le_isPullback {κ : Type*} [Finite κ] {X : κ → Scheme.{u}}
    (f : ∀ j, X j ⟶ Spec (.of L)) [∀ j, LocallyOfFiniteType (f j)] [∀ j, QuasiCompact (f j)] :
    ∃ E : IntermediateField K L, E.FG ∧ ∀ E' : IntermediateField K L, E ≤ E' → ∀ j,
      ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of E'))
        (_ : LocallyOfFinitePresentation g) (_ : QuasiCompact g) (_ : QuasiSeparated g)
        (a : X j ⟶ Y), IsPullback a (f j) g (Spec.algebraMap E' L) := by
  choose E hE Y g hfp hqc _ a sq using
    fun j ↦ Scheme.Hom.exists_fg_isPullback (K := K) (f j)
  exact ⟨⨆ j, E j, IntermediateField.fg_iSup hE, fun E' hE' j ↦
    (sq j).exists_isPullback_of_le ((le_iSup E j).trans hE')⟩

end AlgebraicGeometry

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Composition
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Covering
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Separated
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.RingTheory.Etale.Coordinates.Basic
import TauCeti.CategoryTheory.Yoneda
import TauCeti.RingTheory.FinitePresentation.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Localization.AwayProdX.Etale

/-!
# Étale charts, atlases and charting subfunctors

Let `F` be a presheaf on the algebraic affine site `(CommAlgCat k)ᵒᵖ` of a ring `k`, so that `F`
assigns a set `F(A)` to every commutative `k`-algebra `A`. This file gives `F` coordinates in the
sense of smooth schemes, through charts étale over affine space.

* `TauCeti.FunctorOfPoints.EtaleChart F d`: an *étale chart of dimension `d`* of `F` is a
  `k`-algebra `R` with elements `x₁, …, x_d` such that `k[X₁, …, X_d] → R`, `Xᵢ ↦ xᵢ`, is étale,
  together with a point `y ∈ F(R)` whose map `h_R ⟶ F`, `φ ↦ F(φ)(y)`, is an open immersion
  (`TauCeti.FunctorOfPoints.IsOpenImmersion`): it is injective on the maps `R ⟶ A` for every `A`,
  and its image, the *locus* of the chart, is an open subfunctor. On commutative `k`-algebras the
  locus is corepresented by `R` (`TauCeti.FunctorOfPoints.EtaleChart.locusCorepresentableBy`).
* `TauCeti.FunctorOfPoints.HasAtlas F d`: `F` has an *atlas of dimension `d`* if it is separated
  (`CategoryTheory.Functor.IsSeparated`, on commutative `k`-algebras) and the loci of finitely many
  étale charts of dimension `d` contain every point of `F` with values in a field. The union of
  these loci is then Zariski-locally everything
  (`TauCeti.FunctorOfPoints.HasAtlas.exists_isZariskiLocallyTop`).
* `TauCeti.FunctorOfPoints.IsChartingSubfunctor V`: a subfunctor `V` of `F` is *charting* if it is
  Zariski-locally everything and the free abelian functor `ℤ[V]` on commutative `k`-algebras lies
  in every closed class of functors to abelian groups
  (`CategoryTheory.ObjectProperty.IsClosedClass`) that contains `ℤ[h_R]` for the algebra `R` of
  every étale chart of `F` whose coordinates are units, that is, of every chart étale over a
  torus.

The notions are modelled on the functor of points of a quasi-compact scheme smooth of relative
dimension `d` over `k`, whose affine opens étale over affine space give charts; that example is
not treated in this file.

## Main results

* `TauCeti.FunctorOfPoints.EtaleChart.away`: the restriction of a chart to the basic open subset
  of its algebra where an element `r` is a unit, a chart on `R[1/r]`; its locus consists of the
  points coming from maps that send `r` to a unit. Its map from `h_(R[1/r])` is the composite of
  open immersions `h_(R[1/r]) ⟶ h_R ⟶ F` (`TauCeti.FunctorOfPoints.IsOpenImmersion.comp`).
  Restricting to the locus where all coordinates are units gives a chart étale over a torus
  (`TauCeti.FunctorOfPoints.EtaleChart.awayProd`).
* `TauCeti.FunctorOfPoints.EtaleChart.finitePresentation_R`: the algebra of a chart is finitely
  presented over `k`.
* `TauCeti.FunctorOfPoints.EtaleChart.addConst`: the chart with the same algebra, point and locus
  whose coordinates are shifted by constants of `k`, which keeps them étale
  (`RingHom.Etale.aeval_add_algebraMap`).
* `TauCeti.FunctorOfPoints.EtaleChart.ofEtale`: for an algebra `R` étale over affine space, the
  chart of `h_R` on `R` itself, whose locus is everything; and
  `TauCeti.FunctorOfPoints.EtaleChart.ofEtaleAway`: for `r ∈ R`, a localization `R[1/r]` étale
  over affine space gives a chart of `h_R` whose locus is the principal open `D(r)`.
* `TauCeti.FunctorOfPoints.hasAtlas_yoneda_obj_of_span_eq_top`: `h_R` has an atlas of dimension
  `d` once elements generating the unit ideal of `R` have localizations étale over affine space of
  dimension `d`; for instance affine space itself
  (`TauCeti.FunctorOfPoints.hasAtlas_yoneda_obj_mvPolynomial`).
* `TauCeti.FunctorOfPoints.EtaleChart.isChartingSubfunctor_locus`: the locus of a chart étale over
  a torus is charting if it is Zariski-locally everything; hence `h_R` is charting in itself for an
  algebra `R` étale over a torus, for instance the torus
  (`TauCeti.FunctorOfPoints.isChartingSubfunctor_top_yoneda_obj_away_prod_X`).
* `TauCeti.FunctorOfPoints.EtaleChart.map`: a chart pushed forward along an open immersion;
  and `TauCeti.FunctorOfPoints.EtaleChart.isChartingSubfunctor_top`: a presheaf with a chart étale
  over a torus whose locus is everything is charting in itself.
* `TauCeti.FunctorOfPoints.EtaleChart.codRestrict`: a chart whose point lies in a subfunctor `V`,
  as a chart of `V` (`TauCeti.FunctorOfPoints.EtaleChart.mem_locus_codRestrict_obj_iff`).
* `TauCeti.FunctorOfPoints.EtaleChart.hom_ext_of_comp_eq`: two maps out of the algebra of a chart
  agree once they agree on the coordinates and after a map with nilpotent kernel.
* `TauCeti.FunctorOfPoints.EtaleChart.exists_map_pt_eq_of_surjective`: along a surjection with
  nilpotent kernel, a point over `F(ζ)` of the point of a chart is `F(χ)` of it for a lift `χ`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique IV*, Quatrième partie,
  Publ. Math. IHÉS 32, 1967, Corollaire 17.11.4 (a smooth morphism is étale over affine space
  locally on the source).
* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/General/Geometry/EtaleCharts.lean` (declarations `New.Variety.EtaleChart`,
  `New.Variety.HasAtlas`, `New.Variety.IsCharting`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  The definitions are adapted from these declarations.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat

variable {k : Type u} [CommRing k]

/-- An *étale chart of dimension `d`* of a presheaf `F` on the affine site of `k`: a `k`-algebra
`R` with elements `x₁, …, x_d` such that `k[X₁, …, X_d] → R`, `Xᵢ ↦ xᵢ`, is étale, and a point
`y ∈ F(R)` whose map `h_R ⟶ F`, `φ ↦ F(φ)(y)`, is an open immersion: it is injective on the maps
`R ⟶ A` for every `A`, and its image, the *locus* of the chart, is an open subfunctor of `F`. -/
structure EtaleChart (F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u) (d : ℕ) where
  /-- The `k`-algebra of the chart. -/
  R : CommAlgCat.{u} k
  /-- The coordinates of the chart. -/
  coord : Fin d → R
  /-- The coordinates make `R` étale over the polynomial ring in `d` variables. -/
  etale_aeval : (MvPolynomial.aeval (R := k) coord).toRingHom.Etale
  /-- The point of `F` with values in `R`. -/
  pt : F.obj (op (op R))
  /-- The map `h_R ⟶ F` given by the point is an open immersion. -/
  isOpenImmersion : IsOpenImmersion (yonedaEquiv.symm pt)

namespace EtaleChart

variable {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ} (c : EtaleChart F d)

/-- The *locus* of an étale chart: the open subfunctor of `F` of the points `F(φ)(y)` that come
from the point `y` of the chart, the range of its map `h_R ⟶ F`. -/
def locus : Subfunctor F :=
  Subfunctor.range (yonedaEquiv.symm c.pt)

/-- The locus of a chart is the range of its map `h_R ⟶ F`. -/
lemma locus_eq_range : c.locus = Subfunctor.range (yonedaEquiv.symm c.pt) :=
  (rfl)

/-- A point lies in the locus of a chart exactly when it comes from the point of the chart. -/
@[simp]
lemma mem_locus_obj_iff {A : CommAlgCat.{u} k} {x : F.obj (op (op A))} :
    x ∈ c.locus.obj (op (op A)) ↔ ∃ φ : c.R ⟶ A, F.map φ.op.op c.pt = x := by
  simp only [locus_eq_range, Subfunctor.range_obj, Set.mem_range, yonedaEquiv_symm_app_apply]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.unop, hf⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ.op, hφ⟩⟩

/-- The point of a chart lies in its locus. -/
lemma pt_mem_locus : c.pt ∈ c.locus.obj (op (op c.R)) :=
  c.mem_locus_obj_iff.2 ⟨𝟙 c.R, by simp⟩

/-- The locus of a chart is an open subfunctor. -/
lemma isOpenSubfunctor_locus : IsOpenSubfunctor c.locus :=
  c.locus_eq_range ▸ c.isOpenImmersion.isOpenSubfunctor_range

/-- Distinct maps out of the algebra of a chart carry its point to distinct points. -/
lemma map_injective {A : CommAlgCat.{u} k} :
    Function.Injective fun φ : c.R ⟶ A ↦ F.map φ.op.op c.pt := fun _ _ h ↦
  Quiver.Hom.op_inj (c.isOpenImmersion.injective (op (op A)) h)

/-- Two maps out of the algebra of a chart that agree after a map `π` with nilpotent kernel, and
agree on the coordinates, are equal. -/
lemma hom_ext_of_comp_eq {C D : CommAlgCat.{u} k} (π : C ⟶ D)
    (hπ : IsNilpotent (RingHom.ker (π.hom : C →+* D))) {α β : c.R ⟶ C}
    (h_comp : α ≫ π = β ≫ π) (h_coord : ∀ i, α.hom (c.coord i) = β.hom (c.coord i)) :
    α = β :=
  CommAlgCat.hom_ext (c.etale_aeval.formallyUnramified.algHom_ext_aeval (π := π.hom) hπ
    (CommAlgCat.hom_ext_iff.1 h_comp) h_coord)

/-- Let `π : A ⟶ B` be onto with kernel in the nilradical. A point `z` of `F(A)` whose image in
`F(B)` is `F(ζ)` of the point of the chart is `F(χ)` of that point, for a lift `χ` of `ζ`. -/
lemma exists_map_pt_eq_of_surjective {A B : CommAlgCat.{u} k} (π : A ⟶ B)
    (hπ : Function.Surjective π.hom) (hker : RingHom.ker (π.hom : A →+* B) ≤ nilradical A)
    {ζ : c.R ⟶ B} {z : F.obj (op (op A))} (hz : F.map π.op.op z = F.map ζ.op.op c.pt) :
    ∃ χ : c.R ⟶ A, F.map χ.op.op c.pt = z ∧ χ ≫ π = ζ := by
  -- `z` lies in the open locus of the chart, since its image does
  obtain ⟨χ, hχ⟩ := c.mem_locus_obj_iff.1
    (c.isOpenSubfunctor_locus.mem_of_map_mem π hπ hker (hz ▸ c.mem_locus_obj_iff.2 ⟨ζ, rfl⟩))
  refine ⟨χ, hχ, c.map_injective ?_⟩
  dsimp only
  rw [op_comp, op_comp, Functor.map_comp_apply, hχ, hz]

/-- The maps `R ⟶ A` out of the algebra of an étale chart correspond bijectively to the points of
its locus with values in `A`, through `φ ↦ F(φ)(y)`. Stated on its own so that the equivalence of
`TauCeti.FunctorOfPoints.EtaleChart.locusCorepresentableBy` is `Equiv.ofBijective` of a named
proof: `rw` and `simp` do not apply `Equiv.ofBijective_apply` when the bijectivity proof is an
anonymous constructor, a term whose type is `Function.Bijective` only after unfolding it. -/
private lemma bijective_mk_map_pt (A : CommAlgCat.{u} k) :
    Function.Bijective fun φ : c.R ⟶ A ↦
      (⟨F.map φ.op.op c.pt, (Subfunctor.mem_whiskerLeft_obj_iff _ _ _).2
        (c.mem_locus_obj_iff.2 ⟨φ, rfl⟩)⟩ : (c.locus.whiskerLeft (opOp _)).toFunctor.obj A) :=
  ⟨fun _ _ h ↦ c.map_injective (congrArg Subtype.val h), fun x ↦
    have ⟨φ, hφ⟩ :=
      c.mem_locus_obj_iff.1 ((Subfunctor.mem_whiskerLeft_obj_iff _ _ _).1 x.property)
    ⟨φ, Subtype.ext hφ⟩⟩

/-- The locus of an étale chart, on commutative `k`-algebras, is corepresented by the algebra of
the chart: a map `φ : R ⟶ A` corresponds to the point `F(φ)(y)`. -/
noncomputable def locusCorepresentableBy :
    (c.locus.whiskerLeft (opOp _)).toFunctor.CorepresentableBy c.R where
  homEquiv := Equiv.ofBijective _ (c.bijective_mk_map_pt _)
  homEquiv_comp g f := Subtype.ext <| by
    simp only [Subfunctor.toFunctor_map_val, Equiv.ofBijective_apply, Functor.comp_map, opOp_map,
      op_comp, Functor.map_comp_apply]

/-- The point of the locus corresponding to `φ : R ⟶ A` is `F(φ)(y)`. Not a `simp` lemma: its
left-hand side is not in simp normal form, since `simp` rewrites the type of the point through
`CategoryTheory.Subfunctor.toFunctor_obj`. -/
lemma coe_locusCorepresentableBy_homEquiv {A : CommAlgCat.{u} k} (φ : c.R ⟶ A) :
    (c.locusCorepresentableBy.homEquiv φ).val = F.map φ.op.op c.pt :=
  (rfl)

/-- The map `R ⟶ A` corresponding to a point `x` of the locus carries the point of the chart to
`x`. -/
lemma map_locusCorepresentableBy_homEquiv_symm {A : CommAlgCat.{u} k}
    (x : (c.locus.whiskerLeft (opOp _)).toFunctor.obj A) :
    F.map (c.locusCorepresentableBy.homEquiv.symm x).op.op c.pt = x.val := by
  rw [← coe_locusCorepresentableBy_homEquiv, Equiv.apply_symm_apply]

/-- The algebra of an étale chart is finitely presented over `k`. -/
lemma finitePresentation_R : Algebra.FinitePresentation k c.R :=
  RingHom.FinitePresentation.finitePresentation_of_aeval c.etale_aeval.finitePresentation

/-- The images of the coordinates of an étale chart under an étale map `g : R ⟶ R'` make `R'`
étale over the polynomial ring. -/
lemma etale_aeval_map {R' : CommAlgCat.{u} k} (g : c.R ⟶ R') (hg : g.hom.toRingHom.Etale) :
    (MvPolynomial.aeval (R := k) fun i ↦ g (c.coord i)).toRingHom.Etale := by
  rw [← MvPolynomial.comp_aeval c.coord g.hom]
  exact RingHom.Etale.stableUnderComposition _ _ c.etale_aeval hg

/-! #### Restricting a chart to a basic open subset -/

/-- The coordinates of an étale chart, read in a localization `R[1/r]` of its algebra, make it
étale over the polynomial ring. -/
lemma etale_aeval_away (r : c.R) : (MvPolynomial.aeval (R := k)
    fun i ↦ algebraMap c.R (Localization.Away r) (c.coord i)).toRingHom.Etale :=
  c.etale_aeval_map (R' := .of k (Localization.Away r))
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k c.R _))
    (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (A := Localization.Away r) r))

/-- The points of `F` that come from the image of `y ∈ F(R)` in `F(R[1/r])` are those that come
from `y` along maps `R ⟶ A` sending `r` to a unit. -/
private lemma exists_map_away_iff {R : CommAlgCat.{u} k} (y : F.obj (op (op R))) (r : R)
    {A : CommAlgCat.{u} k} {x : F.obj (op (op A))} :
    (∃ ψ : CommAlgCat.of k (Localization.Away r) ⟶ A,
      F.map ψ.op.op (F.map (principalLocalizationMap R r).op.op y) = x) ↔
      ∃ φ : R ⟶ A, IsUnit (φ r) ∧ F.map φ.op.op y = x := by
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨principalLocalizationMap R r ≫ ψ, isUnit_principalLocalizationMap_comp_apply r ψ, ?_⟩
    rw [op_comp, op_comp, Functor.map_comp_apply]
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨awayLift r φ hφ, ?_⟩
    rw [← Functor.map_comp_apply, ← op_comp, ← op_comp, principalLocalizationMap_awayLift]

/-- The restriction of an étale chart `(R, x, y)` to the basic open subset where `r ∈ R` is a
unit: for coordinates `z` making the localization `R[1/r]` étale over the polynomial ring in `d`
variables (for instance the images of `x`, `TauCeti.FunctorOfPoints.EtaleChart.etale_aeval_away`),
the chart on `R[1/r]` given by `z` and the image of `y`. Its map from `h_(R[1/r])` is the composite
of the open immersions `h_(R[1/r]) ⟶ h_R ⟶ F`. -/
@[expose] noncomputable def away (r : c.R) (z : Fin d → Localization.Away r)
    (hz : (MvPolynomial.aeval (R := k) z).toRingHom.Etale) : EtaleChart F d where
  R := CommAlgCat.of k (Localization.Away r)
  coord := z
  etale_aeval := hz
  pt := F.map (principalLocalizationMap c.R r).op.op c.pt
  isOpenImmersion := by
    rw [← yonedaEquiv_symm_naturality_left]
    exact (isOpenImmersion_yoneda_map_principalLocalizationMap c.R r).comp c.isOpenImmersion

section away

variable (r : c.R) (z : Fin d → Localization.Away r)
  (hz : (MvPolynomial.aeval (R := k) z).toRingHom.Etale)

/-- The algebra of the restriction of a chart to `D(r)` is `R[1/r]`. -/
@[simp]
lemma away_R : (c.away r z hz).R = CommAlgCat.of k (Localization.Away r) :=
  rfl

/-- The coordinates of the restriction of a chart to `D(r)` are the given ones. -/
@[simp]
lemma away_coord : (c.away r z hz).coord = z :=
  rfl

/-- The point of the restriction of a chart to `D(r)` is the image of the point of the chart. -/
@[simp]
lemma away_pt : (c.away r z hz).pt = F.map (principalLocalizationMap c.R r).op.op c.pt :=
  rfl

/-- A point lies in the locus of the restriction of a chart to `D(r)` exactly when it comes from
a map `φ : R ⟶ A` out of the algebra of the chart that sends `r` to a unit. -/
lemma mem_locus_away_obj_iff {A : CommAlgCat.{u} k} {x : F.obj (op (op A))} :
    x ∈ (c.away r z hz).locus.obj (op (op A)) ↔
      ∃ φ : c.R ⟶ A, IsUnit (φ r) ∧ F.map φ.op.op c.pt = x := by
  exact (c.away r z hz).mem_locus_obj_iff.trans (exists_map_away_iff c.pt r)

/-- The locus of the restriction of a chart to a basic open is contained in that of the chart. -/
lemma locus_away_le : (c.away r z hz).locus ≤ c.locus := by
  rintro ⟨⟨A⟩⟩ x hx
  obtain ⟨φ, -, hφ⟩ := (c.mem_locus_away_obj_iff r z hz).1 hx
  exact c.mem_locus_obj_iff.2 ⟨φ, hφ⟩

end away

/-- The restriction of an étale chart to the locus where all its coordinates are units, with the
images of the coordinates: a chart étale over a torus
(`TauCeti.FunctorOfPoints.EtaleChart.isUnit_awayProd_coord`). -/
@[expose] noncomputable def awayProd : EtaleChart F d :=
  c.away (∏ i, c.coord i) (fun i ↦ algebraMap c.R _ (c.coord i)) (c.etale_aeval_away _)

/-- The algebra of `c.awayProd` is `R[1/(x₁ ⋯ x_d)]`. -/
@[simp]
lemma awayProd_R : c.awayProd.R = CommAlgCat.of k (Localization.Away (∏ i, c.coord i)) :=
  rfl

/-- The coordinates of `c.awayProd` are the images of those of `c` in `R[1/(x₁ ⋯ x_d)]`. -/
@[simp]
lemma awayProd_coord (i : Fin d) :
    c.awayProd.coord i = (algebraMap c.R (Localization.Away (∏ j, c.coord j)) (c.coord i) :) :=
  rfl

/-- The point of `c.awayProd` is the image of the point of `c` in `F(R[1/(x₁ ⋯ x_d)])`. -/
@[simp]
lemma awayProd_pt : c.awayProd.pt =
    F.map (principalLocalizationMap c.R (∏ i, c.coord i)).op.op c.pt :=
  rfl

/-- The coordinates of `c.awayProd` are units. -/
lemma isUnit_awayProd_coord (i : Fin d) : IsUnit (c.awayProd.coord i) := by
  rw [awayProd_coord]
  exact IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (∏ j, c.coord j)) _
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-- A point lies in the locus of `c.awayProd` exactly when it comes from a map out of the algebra
of the chart that sends every coordinate to a unit. -/
lemma mem_locus_awayProd_obj_iff {A : CommAlgCat.{u} k} {x : F.obj (op (op A))} :
    x ∈ c.awayProd.locus.obj (op (op A)) ↔
      ∃ φ : c.R ⟶ A, (∀ i, IsUnit (φ (c.coord i))) ∧ F.map φ.op.op c.pt = x := by
  rw [awayProd, mem_locus_away_obj_iff]
  simp [map_prod]

/-! #### Shifting the coordinates of a chart -/

/-- The chart with the coordinates of `c` shifted by constants `sᵢ ∈ k`, and the same algebra and
point; its locus is that of `c` (`TauCeti.FunctorOfPoints.EtaleChart.locus_addConst`). -/
@[expose] def addConst (s : Fin d → k) : EtaleChart F d where
  R := c.R
  coord i := c.coord i + algebraMap k c.R (s i)
  etale_aeval := c.etale_aeval.aeval_add_algebraMap s
  pt := c.pt
  isOpenImmersion := c.isOpenImmersion

/-- Shifting the coordinates keeps the algebra of a chart. -/
@[simp]
lemma addConst_R (s : Fin d → k) : (c.addConst s).R = c.R := rfl

/-- The coordinates of `c.addConst s` are those of `c` shifted by `s`. -/
@[simp]
lemma addConst_coord (s : Fin d → k) (i : Fin d) :
    (c.addConst s).coord i = c.coord i + algebraMap k c.R (s i) :=
  rfl

/-- Shifting the coordinates keeps the point of a chart. -/
@[simp]
lemma addConst_pt (s : Fin d → k) : (c.addConst s).pt = c.pt := rfl

/-- Shifting the coordinates keeps the locus of a chart. -/
@[simp]
lemma locus_addConst (s : Fin d → k) : (c.addConst s).locus = c.locus := (rfl)

/-! #### The tensor product of the algebras of two charts -/

section tensor

open scoped TensorProduct

variable {G : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {n : ℕ} (a : EtaleChart F d) (b : EtaleChart G n)

/-- The first inclusion `R_a ⟶ R_a ⊗[k] R_b` of the algebras of two charts. -/
abbrev tensorInl : a.R ⟶ CommAlgCat.of k (a.R ⊗[k] b.R) :=
  (CommAlgCat.binaryCofan a.R b.R).inl

/-- The second inclusion `R_b ⟶ R_a ⊗[k] R_b` of the algebras of two charts. -/
abbrev tensorInr : b.R ⟶ CommAlgCat.of k (a.R ⊗[k] b.R) :=
  (CommAlgCat.binaryCofan a.R b.R).inr

end tensor

end EtaleChart

/-- A presheaf `F` on the affine site of `k` has an *atlas of dimension `d`* if it is separated on
commutative `k`-algebras and finitely many étale charts of dimension `d` have loci that together
contain every point of `F` with values in a field. -/
structure HasAtlas (F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u) (d : ℕ) : Prop where
  /-- `F` is separated. -/
  isSeparated : (opOp (CommAlgCat.{u} k) ⋙ F).IsSeparated (forget₂ (CommAlgCat.{u} k) CommRingCat)
  /-- Finitely many charts contain all points with values in fields. -/
  exists_finite_charts : ∃ S : Set (EtaleChart F d), S.Finite ∧
    ∀ K : CommAlgCat.{u} k, IsField K → ∀ x : F.obj (op (op K)),
      ∃ c ∈ S, x ∈ c.locus.obj (op (op K))

/-- The loci of the charts of an atlas have a union that is Zariski-locally everything on
commutative `k`-algebras: they are open and contain all points with values in fields. -/
theorem HasAtlas.exists_isZariskiLocallyTop {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (h : HasAtlas F d) : ∃ S : Set (EtaleChart F d), S.Finite ∧
      ((⨆ c ∈ S, c.locus).whiskerLeft (opOp _)).IsZariskiLocallyTop
        (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}) := by
  obtain ⟨S, hS, hcov⟩ := h.exists_finite_charts
  refine ⟨S, hS, ?_⟩
  rw [iSup_subtype']
  refine isZariskiLocallyTop_iSup_of_isField (fun c ↦ c.val.isOpenSubfunctor_locus)
    fun K hK x ↦ ?_
  obtain ⟨c, hc, hx⟩ := hcov K hK x
  exact ⟨⟨c, hc⟩, hx⟩

/-- A subfunctor `V` of a presheaf `F` on the affine site of `k` is *charting* if, on commutative
`k`-algebras, it is Zariski-locally everything and `ℤ[V]` lies in every closed class of functors
from commutative `k`-algebras to abelian groups that contains `ℤ[H]`, for every functor `H`
corepresented by the algebra of an étale chart of `F` (of any dimension) whose coordinates are
units, that is, of a chart étale over a torus. -/
structure IsChartingSubfunctor {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} (V : Subfunctor F) :
    Prop where
  /-- `V` is Zariski-locally everything. -/
  isZariskiLocallyTop :
    (V.whiskerLeft (opOp _)).IsZariskiLocallyTop (forget₂ (CommAlgCat.{u} k) CommRingCat.{u})
  /-- `ℤ[V]` lies in every closed class containing the free functors on the charts étale over
  tori. -/
  prop_free : ∀ (P : ObjectProperty (CommAlgCat.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass],
    (∀ (n : ℕ) (c : EtaleChart F n), (∀ i, IsUnit (c.coord i)) →
      ∀ (H : CommAlgCat.{u} k ⥤ Type u), H.CorepresentableBy c.R →
        P (H ⋙ AddCommGrpCat.free)) →
    P ((V.whiskerLeft (opOp _)).toFunctor ⋙ AddCommGrpCat.free)

/-- The locus of an étale chart whose coordinates are units is charting as soon as it is
Zariski-locally everything: `ℤ` of the locus is `ℤ[h_R]` for the algebra `R` of the chart. -/
theorem EtaleChart.isChartingSubfunctor_locus {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (hc : ∀ i, IsUnit (c.coord i))
    (h : (c.locus.whiskerLeft (opOp _)).IsZariskiLocallyTop
      (forget₂ (CommAlgCat.{u} k) CommRingCat.{u})) :
    IsChartingSubfunctor c.locus :=
  ⟨h, fun _ _ hP ↦ hP d c hc _ c.locusCorepresentableBy⟩

/-- A presheaf with an étale chart whose coordinates are units and whose locus is everything is
charting in itself. -/
theorem EtaleChart.isChartingSubfunctor_top {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (hc : ∀ i, IsUnit (c.coord i)) (h : c.locus = ⊤) :
    IsChartingSubfunctor (⊤ : Subfunctor F) := by
  have := c.isChartingSubfunctor_locus hc (by
    rw [h]
    exact Subfunctor.isZariskiLocallyTop_top.mono fun _ _ _ ↦
      (Subfunctor.mem_whiskerLeft_obj_iff _ _ _).2 (Set.mem_univ _))
  rwa [h] at this

/-- An étale chart pushed forward along an open immersion `p : F ⟶ G`: the same algebra and
coordinates, with the point moved along `p`. -/
@[expose] noncomputable def EtaleChart.map {F G : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (p : F ⟶ G) (hp : IsOpenImmersion p) : EtaleChart G d where
  R := c.R
  coord := c.coord
  etale_aeval := c.etale_aeval
  pt := p.app _ c.pt
  isOpenImmersion := by
    rw [← yonedaEquiv_symm_naturality_right]
    exact c.isOpenImmersion.comp hp

/-- Pushing a chart forward keeps its algebra. -/
@[simp]
lemma EtaleChart.map_R {F G : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (p : F ⟶ G) (hp : IsOpenImmersion p) : (c.map p hp).R = c.R :=
  rfl

/-- Pushing a chart forward keeps its coordinates. -/
@[simp]
lemma EtaleChart.map_coord {F G : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (p : F ⟶ G) (hp : IsOpenImmersion p) : (c.map p hp).coord = c.coord :=
  rfl

/-- Pushing a chart forward moves its point along the open immersion. -/
@[simp]
lemma EtaleChart.map_pt {F G : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (p : F ⟶ G) (hp : IsOpenImmersion p) :
    (c.map p hp).pt = p.app _ c.pt :=
  rfl

/-- The locus of a chart pushed forward along `p` is the image of its locus under `p`. -/
@[simp]
lemma EtaleChart.locus_map {F G : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (p : F ⟶ G) (hp : IsOpenImmersion p) :
    (c.map p hp).locus = c.locus.image p := by
  rw [locus_eq_range, locus_eq_range, ← Subfunctor.range_comp,
    yonedaEquiv_symm_naturality_right]
  rfl

/-- A chart whose locus is everything still covers everything when pushed forward along a
surjective open immersion, for instance an isomorphism. -/
lemma EtaleChart.locus_map_eq_top {F G : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (p : F ⟶ G) (hp : IsOpenImmersion p) [Epi p] (h : c.locus = ⊤) :
    (c.map p hp).locus = ⊤ := by
  simp [h, Subfunctor.image_top, Subfunctor.range_eq_top]

/-- An étale chart of `F` whose point lies in a subfunctor `V` is an étale chart of `V`, with the
same algebra and coordinates. -/
@[expose] def EtaleChart.codRestrict {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (V : Subfunctor F) (hc : c.pt ∈ V.obj (op (op c.R))) :
    EtaleChart V.toFunctor d where
  R := c.R
  coord := c.coord
  etale_aeval := c.etale_aeval
  pt := ⟨c.pt, hc⟩
  isOpenImmersion := IsOpenImmersion.of_comp (p := V.ι) <| by
    rw [yonedaEquiv_symm_naturality_right]
    exact c.isOpenImmersion

/-- Restricting the codomain of a chart keeps its algebra. -/
@[simp]
lemma EtaleChart.codRestrict_R {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (V : Subfunctor F) (hc : c.pt ∈ V.obj (op (op c.R))) :
    (c.codRestrict V hc).R = c.R :=
  rfl

/-- Restricting the codomain of a chart keeps its coordinates. -/
@[simp]
lemma EtaleChart.codRestrict_coord {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (V : Subfunctor F) (hc : c.pt ∈ V.obj (op (op c.R))) :
    (c.codRestrict V hc).coord = c.coord :=
  rfl

/-- Restricting the codomain of a chart keeps its point, now seen in `V`. -/
@[simp]
lemma EtaleChart.codRestrict_pt_val {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (V : Subfunctor F) (hc : c.pt ∈ V.obj (op (op c.R))) :
    (c.codRestrict V hc).pt.val = c.pt :=
  rfl

/-- A point of `V` lies in the locus of the chart `c.codRestrict V hc` of `V` exactly when it lies
in the locus of `c`. -/
lemma EtaleChart.mem_locus_codRestrict_obj_iff {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
    (c : EtaleChart F d) (V : Subfunctor F) (hc : c.pt ∈ V.obj (op (op c.R)))
    {A : CommAlgCat.{u} k} {x : V.toFunctor.obj (op (op A))} :
    x ∈ (c.codRestrict V hc).locus.obj (op (op A)) ↔ x.val ∈ c.locus.obj (op (op A)) := by
  rw [EtaleChart.mem_locus_obj_iff, EtaleChart.mem_locus_obj_iff]
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, congrArg Subtype.val hφ⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ, Subtype.ext hφ⟩⟩

/-- An atlas transfers along an isomorphism of presheaves: separatedness passes to `G` through the
monomorphism `G ⟶ F`, and the charts are pushed forward along `F ≅ G`. -/
theorem HasAtlas.of_iso {F G : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ} (h : HasAtlas F d)
    (e : F ≅ G) : HasAtlas G d where
  isSeparated := h.isSeparated.of_mono (Functor.whiskerLeft (opOp _) e.inv)
  exists_finite_charts := by
    obtain ⟨S, hS, hcov⟩ := h.exists_finite_charts
    refine ⟨(fun c ↦ c.map e.hom (.of_isIso _)) '' S, hS.image _, fun K hK x ↦ ?_⟩
    obtain ⟨c, hc, hx⟩ := hcov K hK (e.inv.app _ x)
    refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
    rw [EtaleChart.locus_map]
    exact ⟨_, hx, by simp⟩

/-! ### Charts of affine schemes -/

section Yoneda

variable (R : CommAlgCat.{u} k) {d : ℕ}

/-- The functor of points `h_R` of an affine scheme is separated on commutative `k`-algebras. -/
theorem isSeparated_opOp_comp_yoneda_obj :
    (opOp (CommAlgCat.{u} k) ⋙ yoneda.obj (op R)).IsSeparated
      (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}) :=
  (Functor.CorepresentableBy.opOpCompYonedaObj R).isSeparated

/-- For coordinates `x` making `R` étale over the polynomial ring in `d` variables, the étale chart
of `h_R` on `R` itself, given by `x` and the identity of `R`. Its locus is all of `h_R`. -/
@[expose] noncomputable def EtaleChart.ofEtale (x : Fin d → R)
    (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) : EtaleChart (yoneda.obj (op R)) d where
  R := R
  coord := x
  etale_aeval := hx
  pt := 𝟙 (op R)
  isOpenImmersion := by
    rw [yonedaEquiv_symm_eq_yoneda_map, yoneda.map_id]
    exact IsOpenImmersion.id

section ofEtale

variable (x : Fin d → R) (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Etale)

/-- The algebra of the chart of `h_R` on `R` is `R`. -/
@[simp]
lemma EtaleChart.ofEtale_R : (EtaleChart.ofEtale R x hx).R = R :=
  rfl

/-- The coordinates of the chart of `h_R` on `R` are the given ones. -/
@[simp]
lemma EtaleChart.ofEtale_coord : (EtaleChart.ofEtale R x hx).coord = x :=
  rfl

/-- The point of the chart of `h_R` on `R` is the identity of `R`. -/
@[simp]
lemma EtaleChart.ofEtale_pt : (EtaleChart.ofEtale R x hx).pt = 𝟙 (op R) :=
  rfl

/-- The chart of `h_R` on `R` covers all of `h_R`. -/
@[simp]
lemma EtaleChart.locus_ofEtale : (EtaleChart.ofEtale R x hx).locus = ⊤ :=
  top_le_iff.1 <| Subfunctor.le_iff_forall_op_mem.2 fun _ φ _ ↦
    (EtaleChart.mem_locus_obj_iff _).2 ⟨φ, Category.comp_id φ.op⟩

end ofEtale

/-- For `r ∈ R` and coordinates `y` making the localization `R[1/r]` étale over the polynomial ring
in `d` variables, the étale chart of `h_R` on `R[1/r]` given by `y` and the localization map
`R ⟶ R[1/r]`. Its locus is the principal open `D(r)`. -/
@[expose] noncomputable def EtaleChart.ofEtaleAway (r : R) (y : Fin d → Localization.Away r)
    (hy : (MvPolynomial.aeval (R := k) y).toRingHom.Etale) :
    EtaleChart (yoneda.obj (op R)) d where
  R := CommAlgCat.of k (Localization.Away r)
  coord := y
  etale_aeval := hy
  pt := (principalLocalizationMap R r).op
  isOpenImmersion := by
    rw [yonedaEquiv_symm_eq_yoneda_map]
    exact isOpenImmersion_yoneda_map_principalLocalizationMap R r

section ofEtaleAway

variable (r : R) (y : Fin d → Localization.Away r)
  (hy : (MvPolynomial.aeval (R := k) y).toRingHom.Etale)

/-- The algebra of the chart of `h_R` on `R[1/r]` is `R[1/r]`. -/
@[simp]
lemma EtaleChart.ofEtaleAway_R :
    (EtaleChart.ofEtaleAway R r y hy).R = CommAlgCat.of k (Localization.Away r) :=
  rfl

/-- The coordinates of the chart of `h_R` on `R[1/r]` are the given ones. -/
@[simp]
lemma EtaleChart.ofEtaleAway_coord : (EtaleChart.ofEtaleAway R r y hy).coord = y :=
  rfl

/-- The point of the chart of `h_R` on `R[1/r]` is the localization map `R ⟶ R[1/r]`. -/
@[simp]
lemma EtaleChart.ofEtaleAway_pt :
    (EtaleChart.ofEtaleAway R r y hy).pt = (principalLocalizationMap R r).op :=
  rfl

/-- The locus of the chart of `h_R` on `R[1/r]` is the principal open `D(r)`. -/
@[simp]
lemma EtaleChart.locus_ofEtaleAway :
    (EtaleChart.ofEtaleAway R r y hy).locus = openSubfunctor R (Ideal.span {r}) := by
  rw [openSubfunctor_span_singleton_eq_range, ← yonedaEquiv_symm_eq_yoneda_map]
  exact EtaleChart.locus_eq_range _

end ofEtaleAway

/-- The functor of points `h_R` of an algebra `R` étale over the polynomial ring in `d` variables
has an atlas of dimension `d`, formed by the chart on `R` itself. -/
theorem hasAtlas_yoneda_obj (x : Fin d → R)
    (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) : HasAtlas (yoneda.obj (op R)) d where
  isSeparated := isSeparated_opOp_comp_yoneda_obj R
  exists_finite_charts := ⟨{EtaleChart.ofEtale R x hx}, Set.finite_singleton _, fun K _ z ↦
    ⟨_, rfl, by simp⟩⟩

/-- The functor of points `h_R` has an atlas of dimension `d` if elements of `R` that generate the
unit ideal have localizations étale over the polynomial ring in `d` variables: finitely many of
them generate the unit ideal, and a point with values in a field sends one of those to a unit. -/
theorem hasAtlas_yoneda_obj_of_span_eq_top {s : Set R} (hspan : Ideal.span s = ⊤)
    (y : ∀ r : s, Fin d → Localization.Away (r : R))
    (hy : ∀ r, (MvPolynomial.aeval (R := k) (y r)).toRingHom.Etale) :
    HasAtlas (yoneda.obj (op R)) d where
  isSeparated := isSeparated_opOp_comp_yoneda_obj R
  exists_finite_charts := by
    -- finitely many elements of `s` already generate the unit ideal
    obtain ⟨t, hts, ht⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hspan)
    let incl (r : (t : Set R)) : s := ⟨r, hts r.property⟩
    refine ⟨Set.range fun r : (t : Set R) ↦ EtaleChart.ofEtaleAway R _ (y (incl r)) (hy (incl r)),
      Set.finite_range _, fun K hK z ↦ ?_⟩
    obtain ⟨r, hr⟩ : ∃ r : (t : Set R), IsUnit (z.unop.hom r) := by
      by_contra! H
      have h₀ : (1 : R) ∈ RingHom.ker (z.unop.hom : R →+* K) := by
        refine Ideal.span_le.2 (fun r hr ↦ ?_) ht
        by_contra h
        obtain ⟨b, hb⟩ := hK.mul_inv_cancel h
        exact H ⟨r, hr⟩ (IsUnit.of_mul_eq_one b hb)
      have := hK.nontrivial
      simp at h₀
    refine ⟨_, ⟨r, rfl⟩, ?_⟩
    rw [EtaleChart.locus_ofEtaleAway]
    exact (mem_openSubfunctor_span_singleton_iff z.unop).2 hr

/-- The functor of points `h_R` of an algebra `R` étale over the polynomial ring in `d` variables
through coordinates that are units of `R` (étale over a torus) is charting in itself. -/
theorem isChartingSubfunctor_top_yoneda_obj (x : Fin d → R)
    (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) (hu : ∀ i, IsUnit (x i)) :
    IsChartingSubfunctor (⊤ : Subfunctor (yoneda.obj (op R))) :=
  (EtaleChart.ofEtale R x hx).isChartingSubfunctor_top hu (EtaleChart.locus_ofEtale R x hx)

end Yoneda

/-! ### Affine space and the torus -/

/-- The functor of points of the polynomial ring in `d` variables, affine `d`-space, has an atlas
of dimension `d`. -/
theorem hasAtlas_yoneda_obj_mvPolynomial (d : ℕ) :
    HasAtlas (yoneda.obj (op (CommAlgCat.of k (MvPolynomial (Fin d) k)))) d :=
  hasAtlas_yoneda_obj _ MvPolynomial.X (by
    rw [MvPolynomial.aeval_X_left]
    exact RingHom.Etale.of_bijective Function.bijective_id)

/-- The functor of points of the ring of Laurent polynomials `k[X₁, …, X_d][1/(X₁ ⋯ X_d)]`, the
torus of dimension `d`, is charting in itself. -/
theorem isChartingSubfunctor_top_yoneda_obj_away_prod_X (d : ℕ) :
    IsChartingSubfunctor (⊤ : Subfunctor (yoneda.obj (op (CommAlgCat.of k
      (Localization.Away (∏ i, MvPolynomial.X i : MvPolynomial (Fin d) k)))))) :=
  isChartingSubfunctor_top_yoneda_obj _ _ (MvPolynomial.etale_aeval_algebraMap_X_away_prod_X k d)
    (MvPolynomial.isUnit_algebraMap_X_away_prod_X k d)

end TauCeti.FunctorOfPoints

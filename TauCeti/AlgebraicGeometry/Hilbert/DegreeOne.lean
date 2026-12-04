/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Hilbert.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Graph
import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-!
# Degree-one Hilbert families

A degree-one Hilbert family over a test scheme projects isomorphically to the test
scheme. Its closed immersion is the graph of a unique point of the ambient scheme
over the base. For a separated morphism this identifies the degree-one Hilbert functor
with the functor of points, with universal family given by the diagonal.

## References

* [The Stacks Project, Hilbert scheme of points](https://stacks.math.columbia.edu/tag/0B9A).
-/

public section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- A finite locally free closed family has degree one exactly when its projection is an
isomorphism. -/
theorem isFiniteLocallyFreeOfDegree_one_iff {X S : Scheme.{u}} {I : X.IdealSheafData}
    {f : X ⟶ S} : I.IsFiniteLocallyFreeOfDegree f 1 ↔ IsIso (I.subschemeι ≫ f) := by
  constructor
  · intro h
    have := h.isFinite
    have := h.flat
    have := h.locallyOfFinitePresentation
    exact (Scheme.Hom.isIso_iff_finrank_eq _).mpr (isFiniteLocallyFreeOfDegree_iff.mp h).2.2
  · intro h
    exact isFiniteLocallyFreeOfDegree_iff.mpr
      ⟨inferInstance, inferInstance, (Scheme.Hom.isIso_iff_finrank_eq _).mp h⟩

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.Hilbert

open _root_.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A degree-one ideal is the graph ideal of a unique point over the base. -/
theorem existsUnique_ker_graphSection_eq_of_degree_one {T : Over S}
    {I : (pullback T.hom f).IdealSheafData}
    (hI : I.IsFiniteLocallyFreeOfDegree (pullback.fst T.hom f) 1) :
    ∃! x : T ⟶ Over.mk f, (graphSection x).ker = I := by
  have := Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_one_iff.mp hI
  let s := I.sectionOfIsIso (pullback.fst T.hom f)
  have hs : s ≫ pullback.fst T.hom f = 𝟙 _ := I.sectionOfIsIso_comp _
  let x : T ⟶ Over.mk f := Over.homMk (s ≫ pullback.snd T.hom f)
    (by simp [← pullback.condition, reassoc_of% hs])
  have hx : graphSection x = s := by
    apply pullback.hom_ext <;> simp [x, hs]
  have hker : (graphSection x).ker = I := by
    rw [hx]
    exact I.ker_sectionOfIsIso _
  refine ⟨x, hker, fun y hy ↦ Over.OverMorphism.ext ?_⟩
  have hy' := (I.eq_sectionOfIsIso_iff (pullback.fst T.hom f) (graphSection_fst y)).mpr hy
  rw [← graphSection_snd y, ← graphSection_snd x, hy'.trans hx.symm]

variable [IsSeparated f]

/-- A point over the base determines the Hilbert family given by its graph. -/
noncomputable def graphDegreeOne : yoneda.obj (Over.mk f) ⟶ hilbertFunctor f 1 where
  app T := TypeCat.ofHom fun x ↦ ⟨(graphSection x).ker,
    (mem_hilbertSubfunctor_obj_iff f 1).mpr <|
      Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_one_iff.mpr
      (((graphSection x).ker.isIso_subschemeι_comp_iff).mpr
        ⟨graphSection x, graphSection_fst x, rfl⟩)⟩
  naturality _ _ a := by
    ext x : 3
    exact Subtype.ext (ker_graphSection_comp a.unop x)

/-- The ideal of the degree-one family attached to a point is its graph ideal. -/
@[simp↓]
theorem graphDegreeOne_app_val {T : Over S} (x : T ⟶ Over.mk f) :
    Subtype.val (α := (pullback T.hom f).IdealSheafData)
      ((graphDegreeOne f).app (op T) x) = (graphSection x).ker := by
  simp [graphDegreeOne]

/-- The graph map identifies the degree-one Hilbert functor with the functor of points. -/
instance : IsIso (graphDegreeOne f) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro T
  rw [isIso_iff_bijective]
  refine ⟨fun x y h ↦ ker_graphSection_inj.mp (congrArg Subtype.val h), fun I ↦ ?_⟩
  obtain ⟨x, hx, _⟩ := existsUnique_ker_graphSection_eq_of_degree_one f
    ((mem_hilbertSubfunctor_obj_iff f 1).mp I.property)
  exact ⟨x, Subtype.ext hx⟩

/-- The ambient scheme represents its degree-one Hilbert functor. -/
instance instIsRepresentableDegreeOne : (hilbertFunctor f 1).IsRepresentable :=
  .mk' (asIso (graphDegreeOne f))

/-- The universal degree-one family is the diagonal in the fibre product. -/
theorem graphDegreeOne_app_id_val :
    Subtype.val (α := (pullback f f).IdealSheafData)
      ((graphDegreeOne f).app (op (Over.mk f)) (𝟙 (Over.mk f))) = (pullback.diagonal f).ker := by
  rw [graphDegreeOne_app_val]
  congr 1
  apply pullback.hom_ext
  · simpa using graphSection_fst (𝟙 (Over.mk f))
  · simpa using graphSection_snd (𝟙 (Over.mk f))

end TauCeti.AlgebraicGeometry.Hilbert

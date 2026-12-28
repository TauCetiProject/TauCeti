/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Examples
public import TauCeti.Geometry.Manifold.Groupoid.Prod
public import TauCeti.Topology.CategoryTheory.Functor.Continuous
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Smooth functors and smooth natural transformations of Lie groupoids

A functor `F : C ⥤ D` between categories whose objects and total arrows carry manifold structures
is `C^n` (`CategoryTheory.Functor.IsContMDiff`) when it is `C^n` on objects and on total arrows,
the map `F.toPrefunctor.mapTotal : Quiver.Total C → Quiver.Total D`. This is the smooth
counterpart of `CategoryTheory.Functor.IsTopologicallyContinuous`, and a `C^n` functor is
continuous in that sense; its object map is a bundled `C^n` map
(`CategoryTheory.Functor.IsContMDiff.objContMDiffMap`). A natural transformation `α : F ⟶ G` is
`C^n` when its components `α.totalApp : C → Quiver.Total D` depend `C^n` on the object. Smooth
functors and natural transformations are the morphisms and 2-morphisms of Lie groupoids, and the
morphisms that the Lie functor differentiates to morphisms of Lie algebroids.

## Main results

* `CategoryTheory.Functor.isContMDiff_id`, `CategoryTheory.Functor.IsContMDiff.comp`: identities
  and composites of `C^n` functors are `C^n`.
* `CategoryTheory.Functor.isContMDiff_fst`, `CategoryTheory.Functor.isContMDiff_snd`,
  `CategoryTheory.Functor.isContMDiff_iff_proj`, `CategoryTheory.Functor.IsContMDiff.prod'`,
  `CategoryTheory.Functor.IsContMDiff.prod`: the functors of products of manifold categories.
* `TauCeti.contMDiff_id_totalApp`, `TauCeti.contMDiff_comp_totalApp`,
  `TauCeti.contMDiff_inv_totalApp`, `TauCeti.contMDiff_whiskerLeft_totalApp`,
  `TauCeti.contMDiff_whiskerRight_totalApp`, `TauCeti.contMDiff_hcomp_totalApp`: identities,
  vertical composites, inverses, whiskerings and horizontal composites of `C^n` natural
  transformations are `C^n`; for transformations into Lie groupoids, this holds for `n ≤ ∞`.
* `CategoryTheory.Functor.isContMDiff_iff_contMDiff_mapTotal_of_contMDiff_unit_source`,
  `CategoryTheory.Functor.isContMDiff_iff_contMDiff_mapTotal`: when the source category has `C^n`
  units and the target category a `C^n` source map, as between Lie groupoids for `n ≤ ∞`, a
  functor is `C^n` as soon as it is `C^n` on total arrows, since the object map is recovered from
  the arrow map through the units and the source map.
* `CategoryTheory.Functor.isContMDiff_iff_of_natTrans`: for `n ≤ ∞`, two functors into a Lie
  groupoid related by a `C^n` natural transformation are `C^n` together, since each is the
  conjugate of the other by the components. The source category only needs `C^n` source and
  target maps.
* `CategoryTheory.Functor.mfderiv_obj_comp_mfderiv_left`,
  `CategoryTheory.Functor.mfderiv_obj_comp_mfderiv_right`: the chain rule along the source and
  target maps at an arrow `a`, when the source (resp. target) map of the source category is a
  local diffeomorphism at `a` and that of the target category is differentiable at `K.map a`.
  Only differentiability on total arrows is assumed of the functor.

For the examples of `TauCeti.Geometry.Manifold.Groupoid.Examples`, smoothness of a functor is
smoothness of the underlying map: a functor between unit groupoids or between pair groupoids is
`C^n` exactly when it is `C^n` on objects (`TauCeti.UnitGroupoid.isContMDiff_iff`,
`TauCeti.PairGroupoid.isContMDiff_iff`), and the functor `SingleObj.mapHom f` of a monoid
homomorphism `f` is `C^n` exactly when `f` is (`TauCeti.OneObjectGroupoid.isContMDiff_mapHom_iff`).
A natural transformation between functors into a pair groupoid is `C^n` exactly when both functors
are `C^n` on objects (`TauCeti.PairGroupoid.contMDiff_totalApp_iff`).

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.2.
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Stud. Adv.
  Math. 91, Cambridge University Press (2003), Section 5.1.
-/

public section

open CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace CategoryTheory.Functor

section Charted

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H E' H' F G F' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G] {I' : ModelWithCorners 𝕜 F G}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [TopologicalSpace G']
  {J' : ModelWithCorners 𝕜 F' G'}
  {C D : Type*} [Category C] [Category D]
  [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [TopologicalSpace D] [ChartedSpace G D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace G' (Quiver.Total D)]
  {n : ℕ∞ω}

variable (I I' J J' n) in
/-- A functor between categories whose objects (modelled on `I` and `I'`) and total arrows
(modelled on `J` and `J'`) are manifolds is `C^n` when it is `C^n` on objects and on total arrows.
Smoothness on total arrows controls arrows whose endpoints vary. -/
structure IsContMDiff (K : C ⥤ D) : Prop where
  /-- The object map is `C^n`. -/
  contMDiff_obj : ContMDiff I I' n K.obj
  /-- The map of total arrows is `C^n`. -/
  contMDiff_mapTotal : ContMDiff J J' n K.toPrefunctor.mapTotal

/-- The identity functor is `C^n`. -/
@[simp]
theorem isContMDiff_id : (𝟭 C).IsContMDiff I I J J n :=
  ⟨contMDiff_id, contMDiff_id⟩

/-- A `C^n` functor is `C^m` for `m ≤ n`. -/
theorem IsContMDiff.of_le {m : ℕ∞ω} {K : C ⥤ D} (hK : K.IsContMDiff I I' J J' n) (h : m ≤ n) :
    K.IsContMDiff I I' J J' m :=
  ⟨hK.contMDiff_obj.of_le h, hK.contMDiff_mapTotal.of_le h⟩

/-- A `C^n` functor is continuous on objects and on total arrows. -/
theorem IsContMDiff.isTopologicallyContinuous {K : C ⥤ D} (hK : K.IsContMDiff I I' J J' n) :
    K.IsTopologicallyContinuous :=
  ⟨hK.contMDiff_obj.continuous, hK.contMDiff_mapTotal.continuous⟩

/-- The object map of a `C^n` functor, as a bundled `C^n` map. Its coercion is `K.obj` by
definition, so the pullback of a bundle `V` along it has fibre `V (K.obj x)` over `x`. -/
@[expose]
def IsContMDiff.objContMDiffMap {K : C ⥤ D} (hK : K.IsContMDiff I I' J J' n) :
    C^n⟮I, C; I', D⟯ :=
  ⟨K.obj, hK.contMDiff_obj⟩

/-- The bundled object map of a `C^n` functor is its object map. -/
@[simp]
theorem IsContMDiff.coe_objContMDiffMap {K : C ⥤ D} (hK : K.IsContMDiff I I' J J' n) :
    ⇑hK.objContMDiffMap = K.obj :=
  (rfl)

/-- The derivative of the object map of a functor `K`, composed with the derivative of the source
at an arrow `a`, is the derivative of the source at `K.map a` composed with the derivative of the
map `K` induces on total arrows, when the source of the source category is a `C^n` local
diffeomorphism at `a` (`n ≠ 0`), the source of the target category is differentiable at `K.map a`,
and `K` is differentiable on total arrows at `a`. Both sides are the derivative of
`K.obj ∘ s = s ∘ K.mapTotal`; no differentiability of `K.obj` is assumed. -/
theorem mfderiv_obj_comp_mfderiv_left {K : C ⥤ D} {x y : C} (a : x ⟶ y) (hn : n ≠ 0)
    (hs : IsLocalDiffeomorphAt J I n (Quiver.Total.left : Quiver.Total C → C) ⟨x, y, a⟩)
    (hs' : MDifferentiableAt J' I' (Quiver.Total.left : Quiver.Total D → D)
      (⟨K.obj x, K.obj y, K.map a⟩ : Quiver.Total D))
    (hKa : MDifferentiableAt J J' K.toPrefunctor.mapTotal (⟨x, y, a⟩ : Quiver.Total C)) :
    (mfderiv I I' K.obj x).comp (mfderiv J I Quiver.Total.left (⟨x, y, a⟩ : Quiver.Total C)) =
      (mfderiv J' I' Quiver.Total.left (⟨K.obj x, K.obj y, K.map a⟩ : Quiver.Total D)).comp
        (mfderiv J J' K.toPrefunctor.mapTotal (⟨x, y, a⟩ : Quiver.Total C)) :=
  -- The chain rule along the local diffeomorphism `s` holds whether or not `K.obj` is
  -- differentiable.
  (hs.mfderiv_comp hn K.obj).symm.trans (mfderiv_comp (⟨x, y, a⟩ : Quiver.Total C) hs' hKa)

/-- The derivative of the object map of a functor `K`, composed with the derivative of the target
at an arrow `a`, is the derivative of the target at `K.map a` composed with the derivative of the
map `K` induces on total arrows, when the target of the source category is a `C^n` local
diffeomorphism at `a` (`n ≠ 0`), the target of the target category is differentiable at `K.map a`,
and `K` is differentiable on total arrows at `a`. Both sides are the derivative of
`K.obj ∘ t = t ∘ K.mapTotal`; no differentiability of `K.obj` is assumed. -/
theorem mfderiv_obj_comp_mfderiv_right {K : C ⥤ D} {x y : C} (a : x ⟶ y) (hn : n ≠ 0)
    (ht : IsLocalDiffeomorphAt J I n (Quiver.Total.right : Quiver.Total C → C) ⟨x, y, a⟩)
    (ht' : MDifferentiableAt J' I' (Quiver.Total.right : Quiver.Total D → D)
      (⟨K.obj x, K.obj y, K.map a⟩ : Quiver.Total D))
    (hKa : MDifferentiableAt J J' K.toPrefunctor.mapTotal (⟨x, y, a⟩ : Quiver.Total C)) :
    (mfderiv I I' K.obj y).comp (mfderiv J I Quiver.Total.right (⟨x, y, a⟩ : Quiver.Total C)) =
      (mfderiv J' I' Quiver.Total.right (⟨K.obj x, K.obj y, K.map a⟩ : Quiver.Total D)).comp
        (mfderiv J J' K.toPrefunctor.mapTotal (⟨x, y, a⟩ : Quiver.Total C)) :=
  -- As for the source, the chain rule along the local diffeomorphism `t`.
  (ht.mfderiv_comp hn K.obj).symm.trans (mfderiv_comp (⟨x, y, a⟩ : Quiver.Total C) ht' hKa)

variable {E'' H'' F'' G'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''} [NormedAddCommGroup F'']
  [NormedSpace 𝕜 F''] [TopologicalSpace G''] {J'' : ModelWithCorners 𝕜 F'' G''} {B : Type*}
  [Category B] [TopologicalSpace B] [ChartedSpace H'' B] [TopologicalSpace (Quiver.Total B)]
  [ChartedSpace G'' (Quiver.Total B)]

/-- A composite of `C^n` functors is `C^n`. -/
theorem IsContMDiff.comp {K : C ⥤ D} {L : D ⥤ B} (hK : K.IsContMDiff I I' J J' n)
    (hL : L.IsContMDiff I' I'' J' J'' n) : (K ⋙ L).IsContMDiff I I'' J J'' n :=
  ⟨hL.contMDiff_obj.comp hK.contMDiff_obj, hL.contMDiff_mapTotal.comp hK.contMDiff_mapTotal⟩

/-! ### Products -/

/-- The first projection of a product of manifold categories is `C^n`. -/
@[simp]
theorem isContMDiff_fst :
    (CategoryTheory.Prod.fst C D).IsContMDiff (I.prod I') I (J.prod J') J n :=
  -- The image of a total arrow of `C × D` under the first projection is its first component, by
  -- definition of `Prefunctor.mapTotal`, so this is the first half of the smoothness of `id`.
  ⟨contMDiff_fst, (contMDiff_totalProd_iff.1 contMDiff_id).1⟩

/-- The second projection of a product of manifold categories is `C^n`. -/
@[simp]
theorem isContMDiff_snd :
    (CategoryTheory.Prod.snd C D).IsContMDiff (I.prod I') I' (J.prod J') J' n :=
  -- The image of a total arrow of `C × D` under the second projection is its second component, by
  -- definition of `Prefunctor.mapTotal`, so this is the second half of the smoothness of `id`.
  ⟨contMDiff_snd, (contMDiff_totalProd_iff.1 contMDiff_id).2⟩

/-- A functor into a product of manifold categories is `C^n` exactly when both of its components
are. -/
theorem isContMDiff_iff_proj (K : B ⥤ C × D) :
    K.IsContMDiff I'' (I.prod I') J'' (J.prod J') n ↔
      (K ⋙ CategoryTheory.Prod.fst C D).IsContMDiff I'' I J'' J n ∧
        (K ⋙ CategoryTheory.Prod.snd C D).IsContMDiff I'' I' J'' J' n := by
  refine ⟨fun hK ↦ ⟨hK.comp isContMDiff_fst, hK.comp isContMDiff_snd⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨h₁.contMDiff_obj.prodMk h₂.contMDiff_obj, ?_⟩⟩
  -- The components of the image of a total arrow in `C × D` are its images under the two
  -- projections, by definition of the composite prefunctors.
  exact contMDiff_totalProd_iff.2 ⟨h₁.contMDiff_mapTotal, h₂.contMDiff_mapTotal⟩

/-- Pairing `C^n` functors with a common source gives a `C^n` functor. -/
theorem IsContMDiff.prod' {K : B ⥤ C} {L : B ⥤ D} (hK : K.IsContMDiff I'' I J'' J n)
    (hL : L.IsContMDiff I'' I' J'' J' n) :
    (K.prod' L).IsContMDiff I'' (I.prod I') J'' (J.prod J') n :=
  (isContMDiff_iff_proj _).2 ⟨hK, hL⟩

/-- The product of two `C^n` functors is `C^n`. -/
theorem IsContMDiff.prod {E₃ H₃ F₃ G₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
    [TopologicalSpace H₃] {I₃ : ModelWithCorners 𝕜 E₃ H₃} [NormedAddCommGroup F₃]
    [NormedSpace 𝕜 F₃] [TopologicalSpace G₃] {J₃ : ModelWithCorners 𝕜 F₃ G₃} {A : Type*}
    [Category A] [TopologicalSpace A] [ChartedSpace H₃ A] [TopologicalSpace (Quiver.Total A)]
    [ChartedSpace G₃ (Quiver.Total A)] {K : B ⥤ C} {L : A ⥤ D}
    (hK : K.IsContMDiff I'' I J'' J n) (hL : L.IsContMDiff I₃ I' J₃ J' n) :
    (K.prod L).IsContMDiff (I''.prod I₃) (I.prod I') (J''.prod J₃) (J.prod J') n :=
  (isContMDiff_fst.comp hK).prod' (isContMDiff_snd.comp hL)

/-- With `C^n` units on the source category and a `C^n` source map on the target category, a
functor is `C^n` as soon as it is `C^n` on total arrows: the image of an object is the source of
the image of its unit. No invertibility of arrows is needed. -/
theorem isContMDiff_iff_contMDiff_mapTotal_of_contMDiff_unit_source (K : C ⥤ D)
    (hu : ContMDiff I J n fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C))
    (hs : ContMDiff J' I' n (Quiver.Total.left : Quiver.Total D → D)) :
    K.IsContMDiff I I' J J' n ↔ ContMDiff J J' n K.toPrefunctor.mapTotal :=
  ⟨fun hK ↦ hK.contMDiff_mapTotal, fun hK ↦
    ⟨(hs.comp (hK.comp hu)).congr fun x ↦ (K.toPrefunctor.mapTotal_left ⟨x, x, 𝟙 x⟩).symm, hK⟩⟩

end Charted

end CategoryTheory.Functor

/-! ### Natural transformations -/

namespace TauCeti

section Whisker

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H E' H' E'' H'' F G : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G] {J' : ModelWithCorners 𝕜 F G}
  {B C D : Type*} [Category B] [Category C] [Category D] [TopologicalSpace B] [ChartedSpace H B]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace G (Quiver.Total D)]
  {n : ℕ∞ω}

/-- Left whiskering a `C^n` natural transformation by a functor which is `C^n` on objects gives a
`C^n` natural transformation. -/
theorem contMDiff_whiskerLeft_totalApp [TopologicalSpace C] [ChartedSpace H'' C]
    {I' : ModelWithCorners 𝕜 E'' H''} {L : B ⥤ C} {K K' : C ⥤ D} {α : K ⟶ K'}
    (hL : ContMDiff I I' n L.obj) (hα : ContMDiff I' J' n α.totalApp) :
    ContMDiff I J' n (Functor.whiskerLeft L α).totalApp :=
  (hα.comp hL).congr fun x ↦ NatTrans.whiskerLeft_totalApp L α x

/-- Right whiskering a `C^n` natural transformation by a functor which is `C^n` on total arrows
gives a `C^n` natural transformation. -/
theorem contMDiff_whiskerRight_totalApp [TopologicalSpace (Quiver.Total C)]
    [ChartedSpace H'' (Quiver.Total C)] {J'' : ModelWithCorners 𝕜 E'' H''} {K K' : B ⥤ C}
    {α : K ⟶ K'} {L : C ⥤ D} (hα : ContMDiff I J'' n α.totalApp)
    (hL : ContMDiff J'' J' n L.toPrefunctor.mapTotal) :
    ContMDiff I J' n (Functor.whiskerRight α L).totalApp :=
  (hL.comp hα).congr fun x ↦ NatTrans.whiskerRight_totalApp α L x

end Whisker

variable {E H E' H' F G F' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {I' : ModelWithCorners ℝ F G}
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {n : ℕ∞ω}

section Vertical

variable [FiniteDimensional ℝ F] [I'.Boundaryless] [FiniteDimensional ℝ F'] [J'.Boundaryless]
  {D : Type*} [Category D] [IsGroupoid D]
  [TopologicalSpace D] [ChartedSpace G D] [IsManifold I' ∞ D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace G' (Quiver.Total D)]
  [IsManifold J' ∞ (Quiver.Total D)] [IsLieGroupoid I' J' D]
  {C : Type*} [Category C] [TopologicalSpace C] [ChartedSpace H C] {K L P : C ⥤ D}

include J' in
/-- For `n ≤ ∞`, the identity transformation of a functor into a Lie groupoid which is `C^n` on
objects is `C^n`: its components are the units at the images of objects. -/
theorem contMDiff_id_totalApp (hn : n ≤ ∞) (hK : ContMDiff I I' n K.obj) :
    ContMDiff I J' n (NatTrans.totalApp (𝟙 K)) :=
  (((IsLieGroupoid.contMDiff_unit (I := I') (J := J') (C := D)).of_le hn).comp hK).congr
    fun x ↦ NatTrans.id_totalApp K x

include I' in
/-- For `n ≤ ∞`, the vertical composite of two `C^n` natural transformations into a Lie groupoid is
`C^n`: its components are composites of the components. -/
theorem contMDiff_comp_totalApp (hn : n ≤ ∞) {α : K ⟶ L} {β : L ⟶ P}
    (hα : ContMDiff I J' n α.totalApp) (hβ : ContMDiff I J' n β.totalApp) :
    ContMDiff I J' n (α ≫ β).totalApp :=
  (ContMDiff.totalComp I' J' D hn hα hβ fun _ ↦ rfl).congr fun x ↦ NatTrans.comp_totalApp α β x

include I' in
/-- For `n ≤ ∞`, the inverse of a `C^n` natural isomorphism between functors into a Lie groupoid is
`C^n`: its components are the inverses of the components. -/
theorem contMDiff_inv_totalApp (hn : n ≤ ∞) {α : K ⟶ L} [IsIso α]
    (hα : ContMDiff I J' n α.totalApp) : ContMDiff I J' n (inv α).totalApp :=
  (((IsLieGroupoid.contMDiff_inverse (I := I') (J := J') (C := D)).of_le hn).comp hα).congr
    fun x ↦ NatTrans.inv_totalApp α x

end Vertical

section Horizontal

variable {E'' H'' F'' G'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless]
  [NormedAddCommGroup F''] [NormedSpace ℝ F''] [FiniteDimensional ℝ F''] [TopologicalSpace G'']
  {J'' : ModelWithCorners ℝ F'' G''} [J''.Boundaryless]
  {C : Type*} [Category C] [TopologicalSpace C] [ChartedSpace H C]
  {D : Type*} [Category D] [TopologicalSpace D] [ChartedSpace G D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace G' (Quiver.Total D)]
  {D' : Type*} [Category D'] [IsGroupoid D']
  [TopologicalSpace D'] [ChartedSpace H'' D'] [IsManifold I'' ∞ D']
  [TopologicalSpace (Quiver.Total D')] [ChartedSpace G'' (Quiver.Total D')]
  [IsManifold J'' ∞ (Quiver.Total D')] [IsLieGroupoid I'' J'' D']

include I'' in
/-- For `n ≤ ∞`, the horizontal composite `α ◫ β` of `C^n` natural transformations, with `β`
between functors into a Lie groupoid, is `C^n` when the source functor of `β` is `C^n` on total
arrows and the target functor of `α` is `C^n` on objects. -/
theorem contMDiff_hcomp_totalApp (hn : n ≤ ∞) {K K' : C ⥤ D} {L L' : D ⥤ D'} {α : K ⟶ K'}
    {β : L ⟶ L'} (hα : ContMDiff I J' n α.totalApp) (hβ : ContMDiff I' J'' n β.totalApp)
    (hL : ContMDiff J' J'' n L.toPrefunctor.mapTotal) (hK' : ContMDiff I I' n K'.obj) :
    ContMDiff I J'' n (α ◫ β).totalApp :=
  (ContMDiff.totalComp I'' J'' D' hn (hL.comp hα) (hβ.comp hK') fun _ ↦ rfl).congr
    fun x ↦ NatTrans.hcomp_totalApp α β x

end Horizontal

end TauCeti

/-! ### Functors of Lie groupoids -/

namespace CategoryTheory.Functor

variable {E H E' H' F G F' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {I' : ModelWithCorners ℝ F G} [I'.Boundaryless]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [TopologicalSpace G']
  {J' : ModelWithCorners ℝ F' G'} [J'.Boundaryless]
  {C : Type*} [Category C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  {D : Type*} [Category D] [IsGroupoid D]
  [TopologicalSpace D] [ChartedSpace G D] [IsManifold I' ∞ D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace G' (Quiver.Total D)]
  [IsManifold J' ∞ (Quiver.Total D)] [IsLieGroupoid I' J' D]
  {n : ℕ∞ω}

/-- For `n ≤ ∞`, a functor between Lie groupoids is `C^n` as soon as it is `C^n` on total arrows:
the image of an object is the source of the image of its unit. -/
theorem isContMDiff_iff_contMDiff_mapTotal [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ E'] [J.Boundaryless] [IsGroupoid C] [IsManifold I ∞ C]
    [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C] (hn : n ≤ ∞) (K : C ⥤ D) :
    K.IsContMDiff I I' J J' n ↔ ContMDiff J J' n K.toPrefunctor.mapTotal :=
  isContMDiff_iff_contMDiff_mapTotal_of_contMDiff_unit_source K
    ((IsLieGroupoid.contMDiff_unit (I := I) (J := J) (C := C)).of_le hn)
    ((IsLieGroupoid.contMDiff_source (I := I') (J := J') (C := D)).of_le hn)

/-- For `n ≤ ∞`, a functor into a Lie groupoid related to a `C^n` functor by a `C^n` natural
transformation `α` is `C^n`: the image of an object is the target of the component of `α` there,
and the image of an arrow `a` under the second functor is its image under the first, conjugated by
the components of `α` at the endpoints of `a`. The source category only needs `C^n` source and
target maps. -/
theorem IsContMDiff.of_natTrans (hn : n ≤ ∞)
    (hs : ContMDiff J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : ContMDiff J I n (Quiver.Total.right : Quiver.Total C → C)) {K L : C ⥤ D} (α : K ⟶ L)
    (hK : K.IsContMDiff I I' J J' n) (hα : ContMDiff I J' n α.totalApp) :
    L.IsContMDiff I I' J J' n := by
  have ht' := (IsLieGroupoid.contMDiff_target (I := I') (J := J') (C := D)).of_le hn
  have hi := (IsLieGroupoid.contMDiff_inverse (I := I') (J := J') (C := D)).of_le hn
  refine ⟨(ht'.comp hα).congr fun x ↦ (NatTrans.totalApp_right α x).symm, ?_⟩
  exact (ContMDiff.totalComp I' J' D hn (hi.comp (hα.comp hs))
    (ContMDiff.totalComp I' J' D hn hK.contMDiff_mapTotal (hα.comp ht) fun _ ↦ rfl)
    fun a ↦ (Quiver.Total.comp_left (K.toPrefunctor.mapTotal a) (α.totalApp a.right) rfl).symm
    ).congr fun a ↦ NatTrans.mapTotal_eq_comp_comp α a

/-- For `n ≤ ∞`, two functors into a Lie groupoid related by a `C^n` natural transformation are
`C^n` together. The source category only needs `C^n` source and target maps. -/
theorem isContMDiff_iff_of_natTrans (hn : n ≤ ∞)
    (hs : ContMDiff J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : ContMDiff J I n (Quiver.Total.right : Quiver.Total C → C)) {K L : C ⥤ D} (α : K ⟶ L)
    (hα : ContMDiff I J' n α.totalApp) :
    K.IsContMDiff I I' J J' n ↔ L.IsContMDiff I I' J J' n := by
  have : IsIso α := NatIso.isIso_of_isIso_app α
  exact ⟨fun hK ↦ hK.of_natTrans hn hs ht α hα, fun hL ↦ hL.of_natTrans hn hs ht
    (CategoryTheory.inv α) (contMDiff_inv_totalApp (I' := I') hn hα)⟩

end CategoryTheory.Functor

/-! ### Functors of unit, pair and one-object groupoids -/

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

/-- A functor between unit groupoids is `C^n` exactly when it is `C^n` on objects, since every
arrow is the unit at its source. -/
theorem UnitGroupoid.isContMDiff_iff (K : Discrete M ⥤ Discrete N) :
    K.IsContMDiff I I' I I' n ↔ ContMDiff I I' n K.obj := by
  refine ⟨fun hK ↦ hK.contMDiff_obj, fun hK ↦ ⟨hK, ?_⟩⟩
  rw [← (arrowDiffeomorph I' n N).contMDiff_diffeomorph_comp_iff le_rfl,
    ← (arrowDiffeomorph I n M).symm.contMDiff_comp_diffeomorph_iff le_rfl]
  refine (((objectDiffeomorph I' n N).contMDiff.comp hK).comp
    (objectDiffeomorph I n M).symm.contMDiff).congr fun x ↦ ?_
  simp

/-- A functor between pair groupoids is `C^n` exactly when it is `C^n` on objects, since the arrow
from `x` to `y` is the pair `(y, x)`. -/
theorem PairGroupoid.isContMDiff_iff (K : Codiscrete M ⥤ Codiscrete N) :
    K.IsContMDiff I I' (I.prod I) (I'.prod I') n ↔ ContMDiff I I' n K.obj := by
  refine ⟨fun hK ↦ hK.contMDiff_obj, fun hK ↦ ⟨hK, ?_⟩⟩
  have h := contMDiff_arrows_iff.1
    (contMDiff_id (I := I.prod I) (M := Quiver.Total (Codiscrete M)) (n := n))
  exact contMDiff_arrows_iff.2 ⟨(hK.comp h.1).congr (Prefunctor.mapTotal_left K.toPrefunctor),
    (hK.comp h.2).congr (Prefunctor.mapTotal_right K.toPrefunctor)⟩

/-- A natural transformation between functors into a pair groupoid is `C^n` exactly when both
functors are `C^n` on objects: its component at `x` is the unique arrow `K.obj x ⟶ L.obj x`. -/
theorem PairGroupoid.contMDiff_totalApp_iff {E'' H'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace 𝕜 E''] [TopologicalSpace H''] {J : ModelWithCorners 𝕜 E'' H''} {C : Type*}
    [Category C] [TopologicalSpace C] [ChartedSpace H'' C] {K L : C ⥤ Codiscrete N}
    (α : K ⟶ L) :
    ContMDiff J (I'.prod I') n α.totalApp ↔ ContMDiff J I' n K.obj ∧ ContMDiff J I' n L.obj :=
  contMDiff_arrows_iff.trans <| and_congr
    (contMDiff_congr (NatTrans.totalApp_left α)) (contMDiff_congr (NatTrans.totalApp_right α))

/-- The functor `SingleObj.mapHom f` between one-object groupoids of a monoid homomorphism `f` is
`C^n` exactly when `f` is `C^n`. -/
theorem OneObjectGroupoid.isContMDiff_mapHom_iff {G G' : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [TopologicalSpace G'] [ChartedSpace H' G'] [Monoid G] [Monoid G']
    (f : G →* G') :
    (SingleObj.mapHom G G' f).IsContMDiff 𝓘(𝕜, Unit) 𝓘(𝕜, Unit) I I' n ↔ ContMDiff I I' n f := by
  have h : ContMDiff I I' n (SingleObj.mapHom G G' f).toPrefunctor.mapTotal ↔
      ContMDiff I I' n f := by
    rw [← (arrowDiffeomorph I' n G').contMDiff_diffeomorph_comp_iff le_rfl,
      ← (arrowDiffeomorph I n G).symm.contMDiff_comp_diffeomorph_iff le_rfl]
    exact Iff.of_eq (congrArg _ (funext fun g ↦ by simp))
  exact ⟨fun hf ↦ h.1 hf.contMDiff_mapTotal, fun hf ↦ ⟨contMDiff_id, h.2 hf⟩⟩

end TauCeti

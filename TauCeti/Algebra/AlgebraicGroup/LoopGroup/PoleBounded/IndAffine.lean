/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.PoleBounded.Representable
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.CategoryTheory.Subfunctor.DirectedUnion

import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

/-!
# The ind-affine presentation of the loop group

Let `H` be a commutative Hopf algebra over a commutative ring `k`, and let `x : ι → H` be a finite
family generating `H` as a `k`-algebra. This file shows that the loop group `LG` of `G = Spec H`,
as a set-valued functor on all commutative `k`-algebras, nonreduced ones included, is the colimit
of an increasing sequence of affine schemes over `Spec k` along closed immersions:

  `LG = colim_N LG_(≤N)`, `LG_(≤N) = Spec (poleBoundedAlgebra k x N)`.

The leg `LG_(≤N) → LG` is the inclusion of the subfunctor `R ↦ poleBoundedLoops k x R N` of loops
which, together with their inverse, send each `x i` into `t^(-N) R⟦t⟧`.

The presentation does not depend on the generators. For two finite generating families `x` and `y`,
each piece for `x` maps by a closed immersion into a piece for `y`, compatibly with the maps to
`LG`, and conversely. Hence the colimits of the two diagrams are identified, and the identification
preserves the underlying loop.

The coordinate Hopf algebra `H` and the base ring `k` lie in one universe, which is also the
universe of the coefficient algebras: this is needed for the functor of points of a scheme. The
subfunctors of pole-bounded loops, and the presentation of `LG` as their union, are defined without
this restriction.

## Main definitions

* `TauCeti.HopfAlgebra.poleBoundedSubfunctor k x`: the increasing sequence of subfunctors
  `R ↦ poleBoundedLoops k x R N` of the loop group.
* `TauCeti.HopfAlgebra.poleBoundedScheme x hx : ℕ ⥤ Over (Spec k)`: the sequence of affine schemes
  `Spec (poleBoundedAlgebra k x N)`.
* `TauCeti.HopfAlgebra.poleBoundedSchemePoints x hx`: the functors of points of these schemes on
  commutative `k`-algebras.
* `TauCeti.HopfAlgebra.poleBoundedSchemeToLoop x hx N`: the map from the points of the scheme of
  level `N` to the loop group.
* `TauCeti.HopfAlgebra.poleBoundedCocone x hx`: the cocone with vertex the loop group formed by
  these maps.
* `TauCeti.HopfAlgebra.poleBoundedCoconeIsColimit x hx`: for a finite family it is a colimit.
* `CategoryTheory.Limits.IsColimit.poleBoundedColimitIso`: the isomorphism from any colimit of the
  presentation to the loop group.
* `CategoryTheory.Limits.IsColimit.poleBoundedColimitComparison`: the isomorphism of the colimits
  attached to two finite generating families.

## Main results

* `TauCeti.HopfAlgebra.isClosedImmersion_poleBoundedScheme_map_left`: the transition maps are
  closed immersions.
* `TauCeti.HopfAlgebra.range_poleBoundedSchemeToLoop`: the legs are the inclusions of the
  subfunctors of pole-bounded loops.
* `TauCeti.HopfAlgebra.exists_isClosedImmersion_comp_poleBoundedSchemeToLoop`: each leg for one
  generating family factors through a leg for another, finite one by a closed immersion.
* `CategoryTheory.Limits.IsColimit.poleBoundedColimitComparison_hom_comp_poleBoundedColimitIso_hom`
  and `CategoryTheory.Limits.IsColimit.poleBoundedColimitComparison_hom_app_inv_apply`: the
  comparison of the colimits preserves the underlying loop.
* `CategoryTheory.Limits.IsColimit.ι_app_comp_poleBoundedColimitComparison_hom`: the comparison is
  induced by the maps between the schemes of the two presentations.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Univ. Press (2007), §1.3.1.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry WithConv
open scoped LaurentSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

namespace HopfAlgebra

universe u v w

section Subfunctor

variable (k : Type u) [CommRing k] {H : Type v} [Semiring H] [_root_.HopfAlgebra k H]
  {ι : Type*} (x : ι → H)

/-- The subfunctors `LG_(≤N) : R ↦ poleBoundedLoops k x R N` of pole-bounded loops of the
underlying set-valued functor of the loop group, increasing in the level `N`. -/
@[expose] noncomputable def poleBoundedSubfunctor :
    ℕ →o Subfunctor (loopGroup.{u, v, w} k H ⋙ forget GrpCat) where
  toFun N :=
    { obj R := poleBoundedLoops k x R N
      map f g hg := mem_poleBoundedLoops_of_map f.hom (ofConv_loopGroup_map_apply f g) hg }
  monotone' _ _ h R := poleBoundedLoops_mono k x R h

/-- The value of the subfunctor `LG_(≤N)` at `R` is the set of pole-bounded loops of level `N`. -/
@[simp]
theorem poleBoundedSubfunctor_obj (N : ℕ) (R : CommAlgCat.{w} k) :
    (poleBoundedSubfunctor k x N).obj R = poleBoundedLoops k x R N :=
  (rfl)

/-- For a finite family, the loop group is the union of the subfunctors `LG_(≤N)`. -/
theorem iSup_poleBoundedSubfunctor [Finite ι] :
    ⨆ N, poleBoundedSubfunctor.{u, v, w} k x N = ⊤ :=
  Subfunctor.ext <| funext fun R ↦ by
    rw [Subfunctor.iSup_obj]
    exact iUnion_poleBoundedLoops x R

end Subfunctor

section Diagram

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {ι : Type w} (x : ι → H) (hx : Algebra.adjoin k (Set.range x) = ⊤)

/-- The inverse system of the algebras `poleBoundedAlgebra k x N` representing the pieces of the
loop group, with the surjections `poleBoundedTransition` as transition maps. -/
@[expose, simps]
noncomputable def poleBoundedAlgebraDiagram : ℕᵒᵖ ⥤ CommAlgCat.{max u w} k where
  obj N := CommAlgCat.of k (poleBoundedAlgebra k x N.unop)
  map f := CommAlgCat.ofHom (poleBoundedTransition x hx (leOfHom f.unop))
  map_id N := congrArg CommAlgCat.ofHom (poleBoundedTransition_refl x hx N.unop)
  map_comp f g := congrArg CommAlgCat.ofHom
    (poleBoundedTransition_comp_poleBoundedTransition x hx (leOfHom g.unop) (leOfHom f.unop)).symm

end Diagram

section Scheme

variable {k : Type (max u v)} [CommRing k] {H : Type (max u v)} [CommRing H]
  [_root_.HopfAlgebra k H] {ι : Type v} (x : ι → H) (hx : Algebra.adjoin k (Set.range x) = ⊤)

/-- The sequence of affine schemes `Spec (poleBoundedAlgebra k x N)` over `Spec k`, with the closed
immersions given by `poleBoundedTransition` as transition maps. When the generating family `x` is
finite, this is the **ind-affine presentation of the loop group**, by `poleBoundedCoconeIsColimit`.

The body is exposed because the statement of `poleBoundedScheme_map` needs it to typecheck. -/
@[expose] noncomputable def poleBoundedScheme : ℕ ⥤ Over (Spec (CommRingCat.of k)) :=
  (poleBoundedAlgebraDiagram x hx).rightOp ⋙ algSpec (CommRingCat.of k)

/-- The `N`-th scheme of the presentation is `Spec (poleBoundedAlgebra k x N)`. -/
theorem poleBoundedScheme_obj (N : ℕ) :
    (poleBoundedScheme x hx).obj N =
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (poleBoundedAlgebra k x N))) :=
  (rfl)

/-- The transition maps of the presentation are given by the algebra maps
`poleBoundedTransition`. -/
theorem poleBoundedScheme_map {N M : ℕ} (f : N ⟶ M) :
    (poleBoundedScheme x hx).map f = (algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (poleBoundedTransition x hx (leOfHom f))).op :=
  (rfl)

/-- **The transition maps of the presentation are closed immersions.** -/
instance isClosedImmersion_poleBoundedScheme_map_left {N M : ℕ} (f : N ⟶ M) :
    IsClosedImmersion ((poleBoundedScheme x hx).map f).left := by
  rw [poleBoundedScheme_map, algSpec_map_left_ofAlgHom]
  exact IsClosedImmersion.spec_of_surjective _ (poleBoundedTransition_surjective x hx (leOfHom f))

/-- The functors of points of the schemes `Spec (poleBoundedAlgebra k x N)`, on commutative
`k`-algebras `R`. -/
noncomputable abbrev poleBoundedSchemePoints :
    ℕ ⥤ CommAlgCat.{max u v} k ⥤ Type (max u v) :=
  poleBoundedScheme x hx ⋙ CommAlgCat.algebraPointsFunctor k

/-- **The schemes of the presentation represent the subfunctors `LG_(≤N)`**, compatibly with the
transition maps: a point `Spec R ⟶ Spec (poleBoundedAlgebra k x N)` over `Spec k` corresponds to the
loop that `poleBoundedEquiv` attaches to its algebra map. -/
noncomputable def poleBoundedSchemePointsIso :
    poleBoundedSchemePoints x hx ≅ (poleBoundedSubfunctor k x).subfunctorDiagram :=
  Functor.isoWhiskerLeft (poleBoundedAlgebraDiagram x hx).rightOp
      (Functor.isoWhiskerRight (CommAlgCat.pointsFunctorAlgSpecIso k)
        ((Functor.whiskeringLeft _ _ _).obj (opOp _))) ≪≫
    NatIso.ofComponents
      (fun N ↦ NatIso.ofComponents
        (fun R ↦ (Quiver.Hom.opEquiv.symm.trans <|
          (ConcreteCategory.homEquiv (C := CommAlgCat k)).trans
            (poleBoundedEquiv x hx R N)).toIso)
        fun {_ _} f ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext <|
          WithConv.ofConv_injective <| AlgHom.ext fun h ↦
            (poleBoundedEquiv_comp_apply x hx f.hom φ.unop.hom h).trans
              (ofConv_loopGroup_map_apply f _ h).symm)
      fun {_ _} f ↦ NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
        Subtype.ext (poleBoundedEquiv_comp_poleBoundedTransition x hx (leOfHom f) φ.unop.hom)

/-- The loop attached to a point `p : Spec R ⟶ Spec (poleBoundedAlgebra k x N)` over `Spec k` is
the loop that `poleBoundedEquiv` attaches to the algebra map of `p`. -/
theorem coe_poleBoundedSchemePointsIso_hom_app_app (N : ℕ) (R : CommAlgCat.{max u v} k)
    (p : ((poleBoundedSchemePoints x hx).obj N).obj R) :
    (((poleBoundedSchemePointsIso x hx).hom.app N).app R p).val =
      (poleBoundedEquiv x hx R N (TauCeti.AlgebraicGeometry.algSpecHomEquivAlgHom
        (R := CommRingCat.of k) (CommAlgCat.of k (poleBoundedAlgebra k x N)) R p)).val :=
  congrArg (fun q : op R ⟶ op (CommAlgCat.of k (poleBoundedAlgebra k x N)) ↦
      (poleBoundedEquiv x hx R N q.unop.hom).val)
    (CommAlgCat.pointsFunctorAlgSpecIso_hom_app_app_apply R
      (CommAlgCat.of k (poleBoundedAlgebra k x N)) p)

/-- The map from the points of the scheme `Spec (poleBoundedAlgebra k x N)` to the loop group: it
identifies them with the pole-bounded loops of level `N` and includes these into the loop group.
These maps are the legs of the cocone `poleBoundedCocone`, which is a colimit when the generating
family `x` is finite (`poleBoundedCoconeIsColimit`). -/
noncomputable def poleBoundedSchemeToLoop (N : ℕ) :
    (poleBoundedSchemePoints x hx).obj N ⟶ loopGroup k H ⋙ forget GrpCat :=
  (poleBoundedSchemePointsIso x hx).hom.app N ≫ (poleBoundedSubfunctor k x N).ι

/-- The loop attached to a point `p : Spec R ⟶ Spec (poleBoundedAlgebra k x N)` over `Spec k` is
the loop that `poleBoundedEquiv` attaches to the algebra map of `p`. -/
theorem poleBoundedSchemeToLoop_app_apply (N : ℕ) (R : CommAlgCat.{max u v} k)
    (p : ((poleBoundedSchemePoints x hx).obj N).obj R) :
    (poleBoundedSchemeToLoop x hx N).app R p =
      (poleBoundedEquiv x hx R N (TauCeti.AlgebraicGeometry.algSpecHomEquivAlgHom
        (R := CommRingCat.of k) (CommAlgCat.of k (poleBoundedAlgebra k x N)) R p)).val :=
  coe_poleBoundedSchemePointsIso_hom_app_app x hx N R p

/-- The cocone over the functors of points of the schemes `Spec (poleBoundedAlgebra k x N)` with
vertex the underlying set-valued functor of the loop group, and with legs
`poleBoundedSchemeToLoop`. For a finite family `x` it is a colimit (`poleBoundedCoconeIsColimit`).

The body is exposed because the statement of `poleBoundedCocone_ι_app` needs it to typecheck. -/
@[expose] noncomputable def poleBoundedCocone : Cocone (poleBoundedSchemePoints x hx) :=
  (Cocone.precompose (poleBoundedSchemePointsIso x hx).hom).obj
    (poleBoundedSubfunctor k x).subfunctorDiagramCocone

/-- The vertex of `poleBoundedCocone` is the loop group. -/
@[simp]
theorem poleBoundedCocone_pt :
    (poleBoundedCocone x hx).pt = loopGroup k H ⋙ forget GrpCat :=
  (rfl)

/-- The legs of `poleBoundedCocone` are the maps `poleBoundedSchemeToLoop`. -/
@[simp]
theorem poleBoundedCocone_ι_app (N : ℕ) :
    (poleBoundedCocone x hx).ι.app N = poleBoundedSchemeToLoop x hx N :=
  (rfl)

/-- **The loop group is ind-affine.** For a finite family `x` generating `H`, the loop group is the
colimit of the affine schemes `Spec (poleBoundedAlgebra k x N)`, as a set-valued functor on all
commutative `k`-algebras. -/
noncomputable def poleBoundedCoconeIsColimit [Finite ι] : IsColimit (poleBoundedCocone x hx) :=
  (IsColimit.precomposeHomEquiv (poleBoundedSchemePointsIso x hx) _).symm
    ((poleBoundedSubfunctor k x).isColimitSubfunctorDiagramCocone
      (iSup_poleBoundedSubfunctor k x))

-- From here on only the lemmas above are used. Unfolding `poleBoundedSchemePointsIso` in
-- unification exhausts the heartbeat limit.
attribute [local irreducible] poleBoundedSchemePointsIso

/-- Under the identification of the points of the scheme of level `N` with the pole-bounded loops of
level `N`, the map `poleBoundedSchemeToLoop` is the inclusion of the subfunctor `LG_(≤N)`. -/
@[reassoc (attr := simp)]
theorem poleBoundedSchemePointsIso_inv_app_comp_poleBoundedSchemeToLoop (N : ℕ) :
    (poleBoundedSchemePointsIso x hx).inv.app N ≫ poleBoundedSchemeToLoop x hx N =
      (poleBoundedSubfunctor k x N).ι :=
  (poleBoundedSchemePointsIso x hx).inv_hom_id_app_assoc N _

/-- The point of level `N` attached to a pole-bounded loop maps to that loop. This is not a `simp`
lemma, because `simp` unfolds `poleBoundedSchemePoints` and `loopGroup` first. -/
theorem poleBoundedSchemeToLoop_app_inv_apply (N : ℕ) (R : CommAlgCat.{max u v} k)
    (g : (poleBoundedSubfunctor k x N).toFunctor.obj R) :
    (poleBoundedSchemeToLoop x hx N).app R
      (((poleBoundedSchemePointsIso x hx).inv.app N).app R g) = g.val :=
  ConcreteCategory.congr_hom
    (congr_app (poleBoundedSchemePointsIso_inv_app_comp_poleBoundedSchemeToLoop x hx N) R) g

/-- The scheme `Spec (poleBoundedAlgebra k x N)` is a subfunctor of the loop group. -/
instance mono_poleBoundedSchemeToLoop (N : ℕ) : Mono (poleBoundedSchemeToLoop x hx N) := by
  -- Instance search does not find this at the universe level at which `loopGroup` takes values.
  have h {F : CommAlgCat.{max u v} k ⥤ Type (max u v)} (G : Subfunctor F) : Mono G.ι :=
    inferInstance
  exact mono_comp' inferInstance (h (poleBoundedSubfunctor k x N))

/-- **The legs of the presentation are the inclusions of the pole-bounded loops**: the image of the
points of `Spec (poleBoundedAlgebra k x N)` in the loop group is the subfunctor
`R ↦ poleBoundedLoops k x R N`. -/
@[simp]
theorem range_poleBoundedSchemeToLoop (N : ℕ) :
    Subfunctor.range (poleBoundedSchemeToLoop x hx N) = poleBoundedSubfunctor k x N :=
  (Subfunctor.range_comp ((poleBoundedSchemePointsIso x hx).hom.app N) _).trans <|
    (congrArg (Subfunctor.image · _) (Subfunctor.range_eq_top _)).trans <|
      (Subfunctor.image_top _).trans (Subfunctor.range_ι _)

/-- A morphism into the scheme `Spec (poleBoundedAlgebra k x N)` over `Spec k` is determined by the
family of loops it defines. -/
theorem poleBoundedScheme_hom_ext {Z : Over (Spec (CommRingCat.of k))} {N : ℕ}
    {f g : Z ⟶ (poleBoundedScheme x hx).obj N}
    (h : (CommAlgCat.algebraPointsFunctor k).map f ≫ poleBoundedSchemeToLoop x hx N =
      (CommAlgCat.algebraPointsFunctor k).map g ≫ poleBoundedSchemeToLoop x hx N) : f = g :=
  (CommAlgCat.algebraPointsFunctor k).map_injective ((cancel_mono _).1 h)

end Scheme

section Comparison

-- The index types `ι` and `κ` lie in independent universes `v` and `w`. The universe arguments
-- below are explicit because unification does not solve `max ?u v = max u v w` for `?u`.
variable {k : Type (max u v w)} [CommRing k] {H : Type (max u v w)} [CommRing H]
  [_root_.HopfAlgebra k H] {ι : Type v} (x : ι → H) (hx : Algebra.adjoin k (Set.range x) = ⊤)
  {κ : Type w} (y : κ → H) (hy : Algebra.adjoin k (Set.range y) = ⊤) {N M : ℕ}

/-- For generating families `x` and `y` of `H`, the morphism from the scheme of level `N` for `x`
to the scheme of level `M` for `y`, when the pole-bounded loops of level `N` for `x` are
pole-bounded of level `M` for `y`. -/
noncomputable def poleBoundedSchemeComparison
    (h : poleBoundedLoops k x (poleBoundedAlgebra k x N) N ⊆
      poleBoundedLoops k y (poleBoundedAlgebra k x N) M) :
    (poleBoundedScheme.{max u w, v} x hx).obj N ⟶ (poleBoundedScheme.{max u v, w} y hy).obj M :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (poleBoundedComparison x hx y hy h)).op

/-- The comparison morphism is `Spec` of the map `poleBoundedComparison` of representing
algebras. -/
theorem poleBoundedSchemeComparison_def
    (h : poleBoundedLoops k x (poleBoundedAlgebra k x N) N ⊆
      poleBoundedLoops k y (poleBoundedAlgebra k x N) M) :
    poleBoundedSchemeComparison.{u, v, w} x hx y hy h = (algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (poleBoundedComparison x hx y hy h)).op :=
  (rfl)

/-- The comparison morphisms preserve the underlying loop. This is not a `simp` lemma, because
`simp` unfolds `CommAlgCat.algebraPointsFunctor` first. -/
@[reassoc]
theorem map_poleBoundedSchemeComparison_comp_poleBoundedSchemeToLoop
    (h : poleBoundedLoops k x (poleBoundedAlgebra k x N) N ⊆
      poleBoundedLoops k y (poleBoundedAlgebra k x N) M) :
    (CommAlgCat.algebraPointsFunctor k).map (poleBoundedSchemeComparison.{u, v, w} x hx y hy h) ≫
        poleBoundedSchemeToLoop.{max u v, w} y hy M =
      poleBoundedSchemeToLoop.{max u w, v} x hx N :=
  NatTrans.ext <| funext fun R ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine (poleBoundedSchemeToLoop_app_apply.{max u v, w} y hy M R _).trans
      (Eq.trans ?_ (poleBoundedSchemeToLoop_app_apply.{max u w, v} x hx N R p).symm)
    refine Eq.trans (congrArg (fun φ ↦ (poleBoundedEquiv y hy R M φ).val) ?_)
      (poleBoundedEquiv_comp_poleBoundedComparison x hx hy h _)
    exact TauCeti.AlgebraicGeometry.algSpecHomEquivAlgHom_comp (R := CommRingCat.of k)
      (CommAlgCat.ofHom (poleBoundedComparison x hx y hy h)) p

/-- The comparison morphisms are closed immersions. -/
instance isClosedImmersion_poleBoundedSchemeComparison_left
    (h : poleBoundedLoops k x (poleBoundedAlgebra k x N) N ⊆
      poleBoundedLoops k y (poleBoundedAlgebra k x N) M) :
    IsClosedImmersion (poleBoundedSchemeComparison.{u, v, w} x hx y hy h).left := by
  have h' : IsClosedImmersion ((algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (poleBoundedComparison x hx y hy h)).op).left := by
    rw [algSpec_map_left_ofAlgHom]
    exact IsClosedImmersion.spec_of_surjective _ (poleBoundedComparison_surjective x hx hy h)
  rwa [poleBoundedSchemeComparison_def.{u, v, w}]

variable (N) in
/-- **Independence of the generators.** For generating families `x` and `y` of `H`, with `y` finite,
each scheme of the presentation for `x` maps by a closed immersion to a scheme of the presentation
for `y`, compatibly with the maps to the loop group. For finite `x` and `y` this applies in both
directions. -/
theorem exists_isClosedImmersion_comp_poleBoundedSchemeToLoop [Finite κ] :
    ∃ (M : ℕ) (f : (poleBoundedScheme.{max u w, v} x hx).obj N ⟶
        (poleBoundedScheme.{max u v, w} y hy).obj M),
      IsClosedImmersion f.left ∧
        (CommAlgCat.algebraPointsFunctor k).map f ≫ poleBoundedSchemeToLoop.{max u v, w} y hy M =
          poleBoundedSchemeToLoop.{max u w, v} x hx N := by
  obtain ⟨M, hM⟩ := exists_poleBoundedLoops_subset (k := k) (x := x) hx y N
  have h := hM (poleBoundedAlgebra k x N)
  exact ⟨M, poleBoundedSchemeComparison.{u, v, w} x hx y hy h,
    isClosedImmersion_poleBoundedSchemeComparison_left.{u, v, w} x hx y hy h,
    map_poleBoundedSchemeComparison_comp_poleBoundedSchemeToLoop.{u, v, w} x hx y hy h⟩

end Comparison

end HopfAlgebra

end TauCeti

namespace CategoryTheory.Limits.IsColimit

open TauCeti TauCeti.HopfAlgebra

universe u v w

section Iso

variable {k : Type (max u v)} [CommRing k] {H : Type (max u v)} [CommRing H] [HopfAlgebra k H]
  {ι : Type v} [Finite ι] {x : ι → H} {hx : Algebra.adjoin k (Set.range x) = ⊤}
  {c : Cocone (poleBoundedSchemePoints x hx)} (hc : IsColimit c)

/-- Every colimit of the presentation for a finite generating family `x` is the loop group. -/
noncomputable def poleBoundedColimitIso : c.pt ≅ loopGroup k H ⋙ forget GrpCat :=
  hc.coconePointUniqueUpToIso (poleBoundedCoconeIsColimit x hx)

/-- The isomorphism from a colimit of the presentation to the loop group sends the class of a point
of level `N` to its underlying loop. -/
@[reassoc (attr := simp)]
theorem ι_app_comp_poleBoundedColimitIso_hom (N : ℕ) :
    c.ι.app N ≫ (poleBoundedColimitIso hc).hom = poleBoundedSchemeToLoop x hx N :=
  hc.comp_coconePointUniqueUpToIso_hom (poleBoundedCoconeIsColimit x hx) N

/-- The isomorphism from the loop group to a colimit of the presentation sends the underlying loop
of a point of level `N` to the class of the point. -/
@[reassoc (attr := simp)]
theorem poleBoundedSchemeToLoop_comp_poleBoundedColimitIso_inv (N : ℕ) :
    poleBoundedSchemeToLoop x hx N ≫ (poleBoundedColimitIso hc).inv = c.ι.app N :=
  hc.comp_coconePointUniqueUpToIso_inv (poleBoundedCoconeIsColimit x hx) N

end Iso

section Comparison

-- As above, the universe arguments are explicit because unification does not find them.
variable {k : Type (max u v w)} [CommRing k] {H : Type (max u v w)} [CommRing H] [HopfAlgebra k H]
  {ι : Type v} [Finite ι] {x : ι → H} {hx : Algebra.adjoin k (Set.range x) = ⊤}
  {κ : Type w} [Finite κ] {y : κ → H} {hy : Algebra.adjoin k (Set.range y) = ⊤} {N M : ℕ}
  {c : Cocone (poleBoundedSchemePoints.{max u w, v} x hx)} (hc : IsColimit c)
  {d : Cocone (poleBoundedSchemePoints.{max u v, w} y hy)} (hd : IsColimit d)

/-- For finite generating families `x` and `y` of `H`, the isomorphism between colimits of the two
presentations, through the loop group. By `ι_app_comp_poleBoundedColimitComparison_hom` it is the
isomorphism induced by the maps between the schemes of the two presentations. -/
noncomputable def poleBoundedColimitComparison : c.pt ≅ d.pt :=
  poleBoundedColimitIso.{max u w, v} hc ≪≫ (poleBoundedColimitIso.{max u v, w} hd).symm

/-- **The comparison of the colimits preserves the underlying loop**: it commutes with the
isomorphisms from the two colimits to the loop group. -/
@[reassoc (attr := simp)]
theorem poleBoundedColimitComparison_hom_comp_poleBoundedColimitIso_hom :
    (poleBoundedColimitComparison hc hd).hom ≫ (poleBoundedColimitIso.{max u v, w} hd).hom =
      (poleBoundedColimitIso.{max u w, v} hc).hom := by
  simp [poleBoundedColimitComparison]

/-- The inverse of the comparison of the colimits is the comparison for the two families
exchanged. -/
@[simp]
theorem poleBoundedColimitComparison_symm :
    (poleBoundedColimitComparison hc hd).symm = poleBoundedColimitComparison hd hc := by
  ext1
  simp [poleBoundedColimitComparison]

/-- **The comparison of the colimits is induced by the maps between the schemes** of the two
presentations: a morphism from the scheme of level `N` for `x` to the scheme of level `M` for `y`
that preserves the underlying loop computes the comparison on the image of the former. -/
theorem ι_app_comp_poleBoundedColimitComparison_hom
    {f : (poleBoundedScheme.{max u w, v} x hx).obj N ⟶ (poleBoundedScheme.{max u v, w} y hy).obj M}
    (hf : (CommAlgCat.algebraPointsFunctor k).map f ≫ poleBoundedSchemeToLoop.{max u v, w} y hy M =
      poleBoundedSchemeToLoop.{max u w, v} x hx N) :
    c.ι.app N ≫ (poleBoundedColimitComparison hc hd).hom =
      (CommAlgCat.algebraPointsFunctor k).map f ≫ d.ι.app M := by
  rw [← cancel_mono (poleBoundedColimitIso.{max u v, w} hd).hom, Category.assoc, Category.assoc,
    poleBoundedColimitComparison_hom_comp_poleBoundedColimitIso_hom,
    ι_app_comp_poleBoundedColimitIso_hom]
  exact hf.symm.trans
    (congrArg (_ ≫ ·) (ι_app_comp_poleBoundedColimitIso_hom.{max u v, w} hd M).symm)

/-- The comparison of the colimits sends the class of a point of level `N` for `x` to the class of
any point of level `M` for `y` with the same underlying loop. -/
theorem poleBoundedColimitComparison_hom_app_apply {R : CommAlgCat.{max u v w} k}
    {p : ((poleBoundedSchemePoints.{max u w, v} x hx).obj N).obj R}
    {q : ((poleBoundedSchemePoints.{max u v, w} y hy).obj M).obj R}
    (h : (poleBoundedSchemeToLoop.{max u w, v} x hx N).app R p =
      (poleBoundedSchemeToLoop.{max u v, w} y hy M).app R q) :
    (poleBoundedColimitComparison hc hd).hom.app R ((c.ι.app N).app R p) =
      (d.ι.app M).app R q :=
  have hp := ConcreteCategory.congr_hom
    (congr_app (ι_app_comp_poleBoundedColimitIso_hom.{max u w, v} hc N) R) p
  have hq := ConcreteCategory.congr_hom
    (congr_app (poleBoundedSchemeToLoop_comp_poleBoundedColimitIso_inv.{max u v, w} hd M) R) q
  (congrArg ((poleBoundedColimitIso.{max u v, w} hd).inv.app R) (hp.trans h)).trans hq

/-- **The comparison of the colimits sends the class of a loop to the class of the same loop**: if
`g` is pole-bounded of level `N` for `x` and of level `M` for `y`, the class of `g` at level `N`
maps to the class of `g` at level `M`. -/
theorem poleBoundedColimitComparison_hom_app_inv_apply {R : CommAlgCat.{max u v w} k}
    {g : WithConv (H →ₐ[k] R⸨X⸩)} (hgx : g ∈ poleBoundedLoops k x R N)
    (hgy : g ∈ poleBoundedLoops k y R M) :
    (poleBoundedColimitComparison hc hd).hom.app R
        ((c.ι.app N).app R
          (((poleBoundedSchemePointsIso.{max u w, v} x hx).inv.app N).app R ⟨g, hgx⟩)) =
      (d.ι.app M).app R
        (((poleBoundedSchemePointsIso.{max u v, w} y hy).inv.app M).app R ⟨g, hgy⟩) :=
  poleBoundedColimitComparison_hom_app_apply hc hd <|
    (poleBoundedSchemeToLoop_app_inv_apply.{max u w, v} x hx N R ⟨g, hgx⟩).trans
      (poleBoundedSchemeToLoop_app_inv_apply.{max u v, w} y hy M R ⟨g, hgy⟩).symm

end Comparison

end CategoryTheory.Limits.IsColimit

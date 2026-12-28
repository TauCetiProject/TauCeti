/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Local
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Model
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real
public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates

import TauCeti.AlgebraicTopology.Singular.LocalHomology.Path
import TauCeti.Topology.Path.RealCoordinate

/-!
# Homological orientations of one-manifolds from orienting coordinates

On a one-dimensional manifold `M`, an orientation can be given topologically by local coordinates
(`TauCeti.IsOrientingCoordinates`): real functions `φ x`, continuous and injective on open
neighbourhoods `U x` of the points `x`, any two of which order `M` alike near every common point.
This is how the compactified spaces of Morse trajectories of index difference two are oriented in
the proof that the integral Morse boundary squares to zero. Fundamental classes and their
boundaries are instead built from homological orientations (`TauCeti.HomologicalOrientation`),
generators of the local homology groups `H₁(M, M ∖ {x}; ℤ)` compatible with transport. This file
turns the first kind of orientation into the second.

* **The local orientation of a coordinate.** If `g` is continuous and injective on an open set `W`
  of `M`, its restriction to `W` is an open embedding into `ℝ` by invariance of domain
  (`IsOpen.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn`). Pulling back the positive local
  orientation of `ℝ` at `g x` gives a local orientation of `M` at each `x ∈ W`
  (`TauCeti.localOrientationOfCoordinate`). It is minus the class of every path in `W` crossing
  `x` in the direction in which `g` increases
  (`TauCeti.coe_localOrientationOfCoordinate_eq_neg_pathPairHom`), the convention of
  `TauCeti.coe_realLocalOrientation_eq_neg_pathPairHom` for `ℝ` itself, and the
  class of every path crossing `x` in the direction in which `g` decreases
  (`TauCeti.coe_localOrientationOfCoordinate_eq_pathPairHom`). Reversing the coordinate reverses
  the local orientation (`TauCeti.localOrientationOfCoordinate_neg`).
* **It depends only on the order near `x`.** Two coordinates ordering `M` alike near `x` give the
  same local orientation at `x` (`TauCeti.localOrientationOfCoordinate_eq_of_eventually_lt_iff`):
  a short path crossing `x` upwards for one crosses it upwards for the other.
* **The orientation of orienting coordinates.** For orienting coordinates the local orientations
  of the coordinates `φ x` at the points `x` form a homological orientation
  (`TauCeti.IsOrientingCoordinates.homologicalOrientation`). On a compact arc in a chart around
  `x`, they are all restrictions of one class, minus the class of a path crossing the whole arc
  upwards for `φ x`, and such local consistency makes them an orientation
  (`TauCeti.HomologicalOrientation.ofLocalClass`).

## Main definitions

* `TauCeti.localOrientationOfCoordinate`: the local orientation of a one-manifold at a point
  selected by a local coordinate.
* `TauCeti.IsOrientingCoordinates.homologicalOrientation`: the homological orientation of a
  one-manifold given by orienting coordinates.
* `TauCeti.realHomologicalOrientation`: the positive orientation of `ℝ`, given by the identity
  coordinate.

## Main results

* `TauCeti.coe_localOrientationOfCoordinate_eq_neg_pathPairHom`,
  `TauCeti.coe_localOrientationOfCoordinate_eq_pathPairHom`: the local orientation of a
  coordinate is minus the class of a path crossing the point upwards, and the class of a path
  crossing it downwards.
* `TauCeti.localOrientationOfCoordinate_neg`: reversing a coordinate reverses its local
  orientation.
* `TauCeti.localOrientationOfCoordinate_eq_of_eventually_lt_iff`: coordinates ordering the
  manifold alike near a point select the same local orientation there.
* `TauCeti.IsOrientingCoordinates.homologicalOrientation_apply`,
  `TauCeti.IsOrientingCoordinates.homologicalOrientation_apply_eq_of_eventually_lt_iff`: the local
  orientation of the homological orientation of orienting coordinates at `x` is that of the
  coordinate `φ x`, or of any coordinate ordering the manifold like `φ x` near `x`.
* `TauCeti.IsOrientingCoordinates.homologicalOrientation_apply_of_mem`: it is also that of the
  coordinate `φ y` of every chart domain `U y` containing `x`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (local orientations).
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  Appendix (orientations of one-manifolds).
-/

public section

noncomputable section

open CategoryTheory Set Topology Module Metric unitInterval

namespace TauCeti

variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E M] (hE : finrank ℝ E = 1) {W : Set M} {g : M → ℝ}

include hE

/-- On a manifold modelled on a one-dimensional space, a real function continuous and injective on
an open set `W` restricts to an open embedding of `W` into `ℝ`, by invariance of domain. -/
private theorem isOpenEmbedding_domRestrict_of_finrank_eq_one (hW : IsOpen W)
    (hg : ContinuousOn g W) (hinj : InjOn g W) : IsOpenEmbedding (W.domRestrict g) :=
  hW.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := E) (F := ℝ) hg hinj
    (by rw [hE, finrank_self])

section LocalOrientation

variable [T1Space M]

/-- **The local orientation selected by a coordinate.** Let `M` be modelled on a one-dimensional
space and `g` a real function continuous and injective on an open set `W`. At a point `x` of `W`,
this is the local orientation of `M` corresponding, through the open embedding `g : W → ℝ`, to
the positive local orientation of `ℝ` at `g x`. It is minus the class of any path in `W` crossing
`x` in the direction in which `g` increases
(`TauCeti.coe_localOrientationOfCoordinate_eq_neg_pathPairHom`). -/
def localOrientationOfCoordinate (hW : IsOpen W) (hg : ContinuousOn g W) (hinj : InjOn g W)
    {x : M} (hx : x ∈ W) : LocalOrientation M x 1 :=
  hW.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hx⟩ 1
    (((isOpenEmbedding_domRestrict_of_finrank_eq_one hE hW hg hinj).localOrientationEquiv
      ⟨x, hx⟩ 1).symm (realLocalOrientation _))

/-- Through the open embeddings `W → M` and `g : W → ℝ`, the class of a path `γ` in `W` whose
endpoints are not sent to `g x` is read in `ℝ` as the class of the path `g ∘ γ`. -/
private lemma coe_cubeRelClass_pathPairHom_eq (hW : IsOpen W) (hg : ContinuousOn g W)
    (hinj : InjOn g W) {x : M} (hx : x ∈ W) (γ : C(I, M)) (hγ : ∀ t, γ t ∈ W)
    (h₀ : g (γ 0) ≠ g x) (h₁ : g (γ 1) ≠ g x) :
    (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of M) (B := {x}ᶜ) γ (fun h ↦ h₀ (congrArg g h))
          (fun h ↦ h₁ (congrArg g h))) _ 1).hom (ULift.up 1) =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          hW.isOpenEmbedding_subtypeVal ⟨x, hx⟩ 1).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          (isOpenEmbedding_domRestrict_of_finrank_eq_one hE hW hg hinj) ⟨x, hx⟩ 1).inv
          ((cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
            (pathPairHom (X := TopCat.of ℝ) (B := {g x}ᶜ)
              ⟨fun t ↦ g (γ t), hg.comp_continuous γ.continuous hγ⟩ h₀ h₁) _ 1).hom
            (ULift.up 1))) := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hj := isOpenEmbedding_domRestrict_of_finrank_eq_one hE hW hg hinj
  -- The path `γ` read in `W`.
  set γW : C(I, W) := ⟨fun t ↦ ⟨γ t, hγ t⟩, by fun_prop⟩
  have hW₀ : γW 0 ∈ ({⟨x, hx⟩}ᶜ : Set W) := fun h ↦ h₀ (congrArg (g ∘ Subtype.val) h)
  have hW₁ : γW 1 ∈ ({⟨x, hx⟩}ᶜ : Set W) := fun h ↦ h₁ (congrArg (g ∘ Subtype.val) h)
  -- The coordinate carries the class of `γ` in `W` to the class of `g ∘ γ`.
  have hg' : cubeRelClass R ≫ TopPair.singularHomologyMap
      (pathPairHom (X := TopCat.of W) γW hW₀ hW₁) R 1 ≫
        (localHomologyIsoOfIsOpenEmbedding R hj ⟨x, hx⟩ 1).hom =
      cubeRelClass R ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of ℝ) (B := {g x}ᶜ)
          ⟨fun t ↦ g (γ t), hg.comp_continuous γ.continuous hγ⟩ h₀ h₁) R 1 := by
    have hgγ : (⟨W.domRestrict g, hj.continuous⟩ : C(W, ℝ)).comp γW =
        ⟨fun t ↦ g (γ t), hg.comp_continuous γ.continuous hγ⟩ :=
      ContinuousMap.ext fun t ↦ domRestrict_apply g W (γW t)
    rw [localHomologyIsoOfIsOpenEmbedding_hom, singularHomologyMap_pathPairHom_localHomologyMap]
    simp only [hgγ]
    -- `rfl`: the two sides differ only in the deleted point, `W.domRestrict g ⟨x, hx⟩` on the left
    -- and `g x` on the right, which agree by `Set.domRestrict_apply`; the endpoint proofs depend
    -- on the point, so it cannot be rewritten in place.
    rfl
  -- The inclusion of `W` carries the class of `γ` in `W` to the class of `γ`.
  have hι : cubeRelClass R ≫ TopPair.singularHomologyMap
      (pathPairHom (X := TopCat.of W) γW hW₀ hW₁) R 1 ≫
        (localHomologyIsoOfIsOpenEmbedding R hW.isOpenEmbedding_subtypeVal ⟨x, hx⟩ 1).hom =
      cubeRelClass R ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of M) (B := {x}ᶜ) γ (fun h ↦ h₀ (congrArg g h))
          (fun h ↦ h₁ (congrArg g h))) R 1 := by
    have hιγ : (⟨Subtype.val, continuous_subtypeVal⟩ : C(W, M)).comp γW = γ :=
      ContinuousMap.ext fun _ ↦ rfl
    rw [localHomologyIsoOfIsOpenEmbedding_hom, singularHomologyMap_pathPairHom_localHomologyMap]
    simp only [hιγ]
  rw [← hg', ← hι]
  exact congrArg _ ((localHomologyIsoOfIsOpenEmbedding R hj ⟨x, hx⟩ 1).hom_inv_id_apply _).symm

/-- **The local orientation of a coordinate is minus the class of an upward crossing.** Let `g`
be continuous and injective on an open set `W` of a one-manifold, and `γ` a path in `W` with
`g (γ 0) < g x < g (γ 1)`. Then the local orientation selected by `g` at `x` is minus the class of
`γ` in `H₁(M, M ∖ {x}; ℤ)`. -/
theorem coe_localOrientationOfCoordinate_eq_neg_pathPairHom (hW : IsOpen W)
    (hg : ContinuousOn g W) (hinj : InjOn g W) {x : M} (hx : x ∈ W) (γ : C(I, M))
    (hγ : ∀ t, γ t ∈ W) (h₀ : g (γ 0) < g x) (h₁ : g x < g (γ 1)) :
    (localOrientationOfCoordinate hE hW hg hinj hx).val =
      -(cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of M) (B := {x}ᶜ) γ (fun h ↦ h₀.ne (congrArg g h))
          (fun h ↦ h₁.ne' (congrArg g h))) _ 1).hom (ULift.up 1) := by
  rw [coe_cubeRelClass_pathPairHom_eq hE hW hg hinj hx γ hγ h₀.ne h₁.ne',
    localOrientationOfCoordinate, IsOpenEmbedding.coe_localOrientationEquiv,
    IsOpenEmbedding.coe_localOrientationEquiv_symm]
  -- `erw`: the positive local orientation of `ℝ` is stated at `W.domRestrict g ⟨x, hx⟩`, which
  -- is `g x` only after unfolding `Set.domRestrict`.
  have hR := coe_realLocalOrientation_eq_neg_pathPairHom
    ⟨fun t ↦ g (γ t), hg.comp_continuous γ.continuous hγ⟩ h₀ h₁
  erw [hR]
  exact (congrArg _ (map_neg _ _)).trans (map_neg _ _)

/-- **The local orientation of a coordinate is the class of a downward crossing.** Let `g` be
continuous and injective on an open set `W` of a one-manifold, and `γ` a path in `W` with
`g (γ 1) < g x < g (γ 0)`. Then the local orientation selected by `g` at `x` is the class of `γ`
in `H₁(M, M ∖ {x}; ℤ)`. -/
theorem coe_localOrientationOfCoordinate_eq_pathPairHom (hW : IsOpen W)
    (hg : ContinuousOn g W) (hinj : InjOn g W) {x : M} (hx : x ∈ W) (γ : C(I, M))
    (hγ : ∀ t, γ t ∈ W) (h₀ : g x < g (γ 0)) (h₁ : g (γ 1) < g x) :
    (localOrientationOfCoordinate hE hW hg hinj hx).val =
      (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of M) (B := {x}ᶜ) γ (fun h ↦ h₀.ne' (congrArg g h))
          (fun h ↦ h₁.ne (congrArg g h))) _ 1).hom (ULift.up 1) := by
  rw [coe_cubeRelClass_pathPairHom_eq hE hW hg hinj hx γ hγ h₀.ne' h₁.ne,
    localOrientationOfCoordinate, IsOpenEmbedding.coe_localOrientationEquiv,
    IsOpenEmbedding.coe_localOrientationEquiv_symm]
  -- `erw`: as for an upward crossing.
  have hR := coe_realLocalOrientation_eq_pathPairHom
    ⟨fun t ↦ g (γ t), hg.comp_continuous γ.continuous hγ⟩ h₀ h₁
  erw [hR]

/-- **The local orientation of a coordinate depends only on the order it induces near the
point.** If `g` and `g'` are continuous and injective on open sets `W` and `W'` containing `x`,
and near `x` a point lies above `x` for `g` exactly when it does for `g'`, then `g` and `g'`
select the same local orientation at `x`. -/
theorem localOrientationOfCoordinate_eq_of_eventually_lt_iff (hW : IsOpen W)
    (hg : ContinuousOn g W) (hinj : InjOn g W) {W' : Set M} {g' : M → ℝ} (hW' : IsOpen W')
    (hg' : ContinuousOn g' W') (hinj' : InjOn g' W') {x : M} (hx : x ∈ W) (hx' : x ∈ W')
    (h : ∀ᶠ w in 𝓝 x, (g x < g w ↔ g' x < g' w)) :
    localOrientationOfCoordinate hE hW hg hinj hx =
      localOrientationOfCoordinate hE hW' hg' hinj' hx' := by
  -- A short path crossing `x` upwards for `g`, inside `W ∩ W'` and where the orders agree.
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 h
  set W₀ := W ∩ W' ∩ N
  have hW₀ : IsOpen W₀ := (hW.inter hW').inter hNo
  have hxW₀ : x ∈ W₀ := ⟨⟨hx, hx'⟩, hxN⟩
  obtain ⟨γ, hγ, hγx⟩ := (isOpenEmbedding_domRestrict_of_finrank_eq_one hE hW₀
    (hg.mono fun _ h ↦ h.1.1) (hinj.mono fun _ h ↦ h.1.1)).exists_path_forall_lt_and_lt
    isCompact_singleton isPreconnected_singleton (singleton_nonempty x)
    (singleton_subset_iff.2 hxW₀)
  obtain ⟨h₀, h₁⟩ := hγx x rfl
  have hne₀ : γ 0 ≠ x := fun h ↦ h₀.ne (congrArg g h)
  have h₀' : g' (γ 0) < g' x := by
    have hiff := hN (γ 0) (hγ 0).2
    refine lt_of_le_of_ne (not_lt.1 fun h' ↦ ?_) fun h' ↦ hne₀ (hinj' (hγ 0).1.2 hx' h')
    exact (lt_asymm h₀ (hiff.2 h'))
  have h₁' : g' x < g' (γ 1) := (hN (γ 1) (hγ 1).2).1 h₁
  apply Subtype.ext
  rw [coe_localOrientationOfCoordinate_eq_neg_pathPairHom hE hW hg hinj hx γ
      (fun t ↦ (hγ t).1.1) h₀ h₁,
    coe_localOrientationOfCoordinate_eq_neg_pathPairHom hE hW' hg' hinj' hx' γ
      (fun t ↦ (hγ t).1.2) h₀' h₁']

/-- **Reversing a coordinate reverses its local orientation.** -/
@[simp]
theorem localOrientationOfCoordinate_neg (hW : IsOpen W) (hg : ContinuousOn g W)
    (hinj : InjOn g W) {x : M} (hx : x ∈ W) :
    localOrientationOfCoordinate hE hW hg.neg (fun _ ha _ hb h ↦ hinj ha hb (neg_injective h)) hx =
      -localOrientationOfCoordinate hE hW hg hinj hx := by
  -- A path crossing `x` upwards for `g` crosses it downwards for `-g`.
  obtain ⟨γ, hγ, hγx⟩ := (isOpenEmbedding_domRestrict_of_finrank_eq_one hE hW hg
    hinj).exists_path_forall_lt_and_lt isCompact_singleton isPreconnected_singleton
    (singleton_nonempty x) (singleton_subset_iff.2 hx)
  obtain ⟨h₀, h₁⟩ := hγx x rfl
  apply Subtype.ext
  rw [LocalOrientation.coe_neg, coe_localOrientationOfCoordinate_eq_neg_pathPairHom hE hW hg hinj hx
      γ hγ h₀ h₁, neg_neg]
  exact coe_localOrientationOfCoordinate_eq_pathPairHom hE hW _ _ hx γ hγ (neg_lt_neg h₀)
    (neg_lt_neg h₁)

end LocalOrientation

section OrientingCoordinates

variable [T2Space M] [FiniteDimensional ℝ E] {U : M → Set M} {φ : M → M → ℝ}

/-- Every point `x` of a one-manifold with orienting coordinates has a neighbourhood along which
the local orientations of the coordinates are the restrictions of one class. On a compact arc `K'`
in a chart around `x`, inside `U x`, they are the restrictions of minus the class in
`H₁(M, M ∖ K')` of a path crossing the whole arc upwards for `φ x`. -/
private lemma exists_mem_nhds_localHomologyRestriction_eq (hφ : IsOrientingCoordinates U φ)
    (x : M) :
    ∃ K ∈ 𝓝 x, ∃ β : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) K 1,
      ∀ y (hy : y ∈ K), localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 hy) 1 β =
          (localOrientationOfCoordinate hE (hφ.isOpen y) (hφ.continuousOn y) (hφ.injOn y)
            (hφ.mem y)).val := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  set c := chartAt E x
  have hcxx : c.symm (c x) = x := c.left_inv (mem_chart_source E x)
  -- A closed ball `K` around `c x` in the chart target, whose image `K'` is an arc in `U x`.
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    (c.open_target.mem_nhds (c.map_source (mem_chart_source E x)))
    (c.continuousAt_symm (c.map_source (mem_chart_source E x))
      (by rw [hcxx]; exact (hφ.isOpen x).mem_nhds (hφ.mem x))))
  set K := closedBall (c x) r
  set K' := c.symm '' K
  have hKt : K ⊆ c.target := fun y hy ↦ (hrsub hy).1
  have hK'U : K' ⊆ U x := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hrsub hy).2
  -- A path crossing the whole arc `K'` upwards for `φ x`.
  obtain ⟨γ, hγU, hγK⟩ := (isOpenEmbedding_domRestrict_of_finrank_eq_one hE (hφ.isOpen x)
    (hφ.continuousOn x) (hφ.injOn x)).exists_path_forall_lt_and_lt
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hKt))
    ((convex_closedBall _ _).isPreconnected.image _ (c.continuousOn_symm.mono hKt))
    ⟨x, c x, mem_closedBall_self hr.le, hcxx⟩ hK'U
  have hγ₀ : γ 0 ∈ K'ᶜ := fun h ↦ lt_irrefl _ (hγK _ h).1
  have hγ₁ : γ 1 ∈ K'ᶜ := fun h ↦ lt_irrefl _ (hγK _ h).2
  -- Along `K'` the local orientations are the restrictions of minus the class of this path.
  have hres {e : M} (he : e ∈ K') :
      (localOrientationOfCoordinate hE (hφ.isOpen e) (hφ.continuousOn e) (hφ.injOn e)
        (hφ.mem e)).val =
      localHomologyRestriction R (singleton_subset_iff.2 he) 1
        (-(cubeRelClass R ≫ TopPair.singularHomologyMap
          (pathPairHom (X := TopCat.of M) γ hγ₀ hγ₁) R 1).hom (ULift.up 1)) := by
    rw [localOrientationOfCoordinate_eq_of_eventually_lt_iff hE (hφ.isOpen e) (hφ.continuousOn e)
      (hφ.injOn e) (hφ.isOpen x) (hφ.continuousOn x) (hφ.injOn x) (hφ.mem e) (hK'U he)
      (hφ.coherent e x e ⟨hφ.mem e, hK'U he⟩),
      coe_localOrientationOfCoordinate_eq_neg_pathPairHom hE (hφ.isOpen x) (hφ.continuousOn x)
        (hφ.injOn x) (hK'U he) γ hγU (hγK e he).1 (hγK e he).2, map_neg]
    congr 1
    rw [← ConcreteCategory.comp_apply, Category.assoc,
      singularHomologyMap_pathPairHom_localHomologyRestriction]
  refine ⟨K', ?_, _, fun e he ↦ (hres he).symm⟩
  rw [← hcxx]
  exact c.symm.image_mem_nhds (c.map_source (mem_chart_source E x)) (closedBall_mem_nhds _ hr)

/-- **The homological orientation of orienting coordinates.** On a Hausdorff manifold `M`
modelled on a one-dimensional space, orienting coordinates `(U, φ)`
(`TauCeti.IsOrientingCoordinates`) determine a homological orientation of `M`: its local
orientation at `x` is the one selected by the coordinate `φ x`
(`TauCeti.IsOrientingCoordinates.homologicalOrientation_apply`), minus the class of any path in
`U x` crossing `x` in the direction in which `φ x` increases
(`TauCeti.IsOrientingCoordinates.coe_homologicalOrientation_apply_eq_neg_pathPairHom`). -/
def IsOrientingCoordinates.homologicalOrientation (hφ : IsOrientingCoordinates U φ) :
    HomologicalOrientation M E 1 :=
  .ofLocalClass (fun x ↦ localOrientationOfCoordinate hE (hφ.isOpen x) (hφ.continuousOn x)
    (hφ.injOn x) (hφ.mem x)) (exists_mem_nhds_localHomologyRestriction_eq hE hφ)

/-- The local orientation at `x` of the homological orientation of orienting coordinates is the
one selected by the coordinate `φ x`. -/
@[simp]
theorem IsOrientingCoordinates.homologicalOrientation_apply (hφ : IsOrientingCoordinates U φ)
    (x : M) :
    hφ.homologicalOrientation hE x = localOrientationOfCoordinate hE (hφ.isOpen x)
      (hφ.continuousOn x) (hφ.injOn x) (hφ.mem x) :=
  HomologicalOrientation.ofLocalClass_apply _ _ x

/-- The local orientation at `x` of the homological orientation of orienting coordinates is the
one selected by every coordinate ordering `M` like `φ x` near `x`. -/
theorem IsOrientingCoordinates.homologicalOrientation_apply_eq_of_eventually_lt_iff
    (hφ : IsOrientingCoordinates U φ) (hW : IsOpen W) (hg : ContinuousOn g W) (hinj : InjOn g W)
    {x : M} (hx : x ∈ W) (h : ∀ᶠ w in 𝓝 x, (φ x x < φ x w ↔ g x < g w)) :
    hφ.homologicalOrientation hE x = localOrientationOfCoordinate hE hW hg hinj hx := by
  rw [homologicalOrientation_apply]
  exact localOrientationOfCoordinate_eq_of_eventually_lt_iff hE _ _ _ hW hg hinj _ hx h

/-- The local orientation at `x` of the homological orientation of orienting coordinates is the
one selected by the coordinate `φ y` of any chart domain `U y` containing `x`. -/
theorem IsOrientingCoordinates.homologicalOrientation_apply_of_mem
    (hφ : IsOrientingCoordinates U φ) {x y : M} (hx : x ∈ U y) :
    hφ.homologicalOrientation hE x = localOrientationOfCoordinate hE (hφ.isOpen y)
      (hφ.continuousOn y) (hφ.injOn y) hx :=
  hφ.homologicalOrientation_apply_eq_of_eventually_lt_iff hE _ _ _ hx
    (hφ.coherent x y x ⟨hφ.mem x, hx⟩)

/-- **The homological orientation of orienting coordinates, on paths.** Its local orientation at
`x` is minus the class in `H₁(M, M ∖ {x}; ℤ)` of any path `γ` in `U x` with
`φ x (γ 0) < φ x x < φ x (γ 1)`. -/
theorem IsOrientingCoordinates.coe_homologicalOrientation_apply_eq_neg_pathPairHom
    (hφ : IsOrientingCoordinates U φ) {x : M} (γ : C(I, M)) (hγ : ∀ t, γ t ∈ U x)
    (h₀ : φ x (γ 0) < φ x x) (h₁ : φ x x < φ x (γ 1)) :
    (hφ.homologicalOrientation hE x).val =
      -(cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of M) (B := {x}ᶜ) γ (fun h ↦ h₀.ne (congrArg (φ x) h))
          (fun h ↦ h₁.ne' (congrArg (φ x) h))) _ 1).hom (ULift.up 1) := by
  rw [homologicalOrientation_apply]
  exact coe_localOrientationOfCoordinate_eq_neg_pathPairHom hE _ _ _ _ γ hγ h₀ h₁

end OrientingCoordinates

section Real

omit [NormedAddCommGroup E] [NormedSpace ℝ E] hE in
/-- The identity coordinate on all of `ℝ` orients `ℝ`. -/
private lemma isOrientingCoordinates_univ_id :
    IsOrientingCoordinates (fun _ : ℝ ↦ univ) (fun _ ↦ id) where
  isOpen _ := isOpen_univ
  mem _ := mem_univ _
  continuousOn _ := continuousOn_id
  injOn _ := injOn_id _
  coherent _ _ _ _ := Filter.Eventually.of_forall fun _ ↦ Iff.rfl

omit hE in
/-- **The positive orientation of `ℝ`**, the homological orientation of the identity coordinate,
whose local orientation at `x` is `TauCeti.realLocalOrientation x`
(`TauCeti.realHomologicalOrientation_apply`). -/
def realHomologicalOrientation : HomologicalOrientation ℝ ℝ 1 :=
  IsOrientingCoordinates.homologicalOrientation (finrank_self ℝ) isOrientingCoordinates_univ_id

omit hE in
/-- The local orientations of the positive orientation of `ℝ`. -/
@[simp]
theorem realHomologicalOrientation_apply (x : ℝ) :
    realHomologicalOrientation x = realLocalOrientation x := by
  -- Both are minus the class of a path crossing `x` upwards.
  let γ : C(I, ℝ) := ⟨fun t ↦ x - 1 + 2 * t, by fun_prop⟩
  have h₀ : γ 0 < x := by simp [γ]
  have h₁ : x < γ 1 := by simp only [γ, ContinuousMap.coe_mk, Icc.coe_one]; linarith
  refine Subtype.ext ?_
  rw [realHomologicalOrientation,
    IsOrientingCoordinates.coe_homologicalOrientation_apply_eq_neg_pathPairHom _ _ γ
      (fun _ ↦ mem_univ _) h₀ h₁,
    coe_realLocalOrientation_eq_neg_pathPairHom γ h₀ h₁]

end Real

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Local
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real
public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates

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
  `TauCeti.coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom` for `ℝ` itself, and the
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
  upwards for `φ x`, so they are compatible with transport along the paths inside the arc.

## Main definitions

* `TauCeti.localOrientationOfCoordinate`: the local orientation of a one-manifold at a point
  selected by a local coordinate.
* `TauCeti.IsOrientingCoordinates.homologicalOrientation`: the homological orientation of a
  one-manifold given by orienting coordinates.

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

/-- The positive local orientation of `ℝ` at `t`, the one selected by the identity chart and the
orientation in which `1` is positive. -/
private abbrev realLocalOrientation (t : ℝ) : LocalOrientation ℝ t 1 :=
  (OpenPartialHomeomorph.refl ℝ).localOrientationOfOrientedChart
    (OpenPartialHomeomorph.mem_refl_source t) (Basis.singleton (Fin 1) ℝ).orientation (by simp)

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E M] (hE : finrank ℝ E = 1) {W : Set M} {g : M → ℝ}

include hE

omit [T2Space M] in
/-- On a manifold modelled on a one-dimensional space, a real function continuous and injective on
an open set `W` restricts to an open embedding of `W` into `ℝ`, by invariance of domain. -/
private theorem isOpenEmbedding_domRestrict_of_finrank_eq_one (hW : IsOpen W)
    (hg : ContinuousOn g W) (hinj : InjOn g W) : IsOpenEmbedding (W.domRestrict g) :=
  hW.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := E) (F := ℝ) hg hinj
    (by rw [hE, finrank_self])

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
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_def,
      ← TopPair.singularHomologyMap_comp, pathPairHom_comp_ofSubsetMap]
    rfl
  -- The inclusion of `W` carries the class of `γ` in `W` to the class of `γ`.
  have hι : cubeRelClass R ≫ TopPair.singularHomologyMap
      (pathPairHom (X := TopCat.of W) γW hW₀ hW₁) R 1 ≫
        (localHomologyIsoOfIsOpenEmbedding R hW.isOpenEmbedding_subtypeVal ⟨x, hx⟩ 1).hom =
      cubeRelClass R ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of M) (B := {x}ᶜ) γ (fun h ↦ h₀ (congrArg g h))
          (fun h ↦ h₁ (congrArg g h))) R 1 := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_def,
      ← TopPair.singularHomologyMap_comp, pathPairHom_comp_ofSubsetMap]
    rfl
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
  have hR := coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom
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
  have hR := coe_localOrientationOfOrientedChart_refl_eq_pathPairHom
    ⟨fun t ↦ g (γ t), hg.comp_continuous γ.continuous hγ⟩ h₀ h₁
  erw [hR]

omit [T2Space M] in
/-- A coordinate continuous and injective on an open set `W` whose image contains `[a, b]` is
crossed along `[a, b]` by a path in `W`, read linearly in the coordinate. -/
private lemma exists_path_apply_eq (hW : IsOpen W) (hg : ContinuousOn g W) (hinj : InjOn g W)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ g '' W) :
    ∃ γ : C(I, M), (∀ t, γ t ∈ W) ∧ ∀ t : I, g (γ t) = a + t * (b - a) := by
  have hj := isOpenEmbedding_domRestrict_of_finrank_eq_one hE hW hg hinj
  have hmem (t : I) : a + t * (b - a) ∈ range (W.domRestrict g) := by
    rw [range_domRestrict]
    refine hsub ⟨?_, ?_⟩ <;> nlinarith [t.property.1, t.property.2]
  let γW : C(I, W) := ⟨fun t ↦ hj.isEmbedding.toHomeomorph.symm ⟨_, hmem t⟩, by fun_prop⟩
  refine ⟨⟨fun t ↦ (γW t : M), by fun_prop⟩, fun t ↦ (γW t).property, fun t ↦ ?_⟩
  have h := congrArg Subtype.val
    (hj.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmem t⟩)
  rwa [IsEmbedding.toHomeomorph_apply_coe, domRestrict_apply] at h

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
  have himg : IsOpen (g '' W₀) :=
    hW₀.image_of_continuousOn_of_injOn (hg.mono fun _ h ↦ h.1.1) (hinj.mono fun _ h ↦ h.1.1)
      (by rw [hE, finrank_self] : finrank ℝ E = finrank ℝ ℝ)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 himg (g x) ⟨x, hxW₀, rfl⟩
  have hsub : Icc (g x - δ / 2) (g x + δ / 2) ⊆ g '' W₀ := fun y hy ↦ hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2])
  obtain ⟨γ, hγ, hγg⟩ := exists_path_apply_eq hE hW₀ (hg.mono fun _ h ↦ h.1.1)
    (hinj.mono fun _ h ↦ h.1.1) (by linarith) hsub
  have h₀ : g (γ 0) < g x := by rw [hγg]; simp; linarith
  have h₁ : g x < g (γ 1) := by rw [hγg]; simp; linarith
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
theorem localOrientationOfCoordinate_neg (hW : IsOpen W) (hg : ContinuousOn g W)
    (hinj : InjOn g W) {x : M} (hx : x ∈ W) :
    localOrientationOfCoordinate hE hW hg.neg (fun _ ha _ hb h ↦ hinj ha hb (neg_injective h)) hx =
      -localOrientationOfCoordinate hE hW hg hinj hx := by
  -- A path crossing `x` upwards for `g` crosses it downwards for `-g`.
  have himg : IsOpen (g '' W) := hW.image_of_continuousOn_of_injOn hg hinj
    (by rw [hE, finrank_self] : finrank ℝ E = finrank ℝ ℝ)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 himg (g x) ⟨x, hx, rfl⟩
  have hsub : Icc (g x - δ / 2) (g x + δ / 2) ⊆ g '' W := fun y hy ↦ hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2])
  obtain ⟨γ, hγ, hγg⟩ := exists_path_apply_eq hE hW hg hinj (by linarith) hsub
  have h₀ : g (γ 0) < g x := by rw [hγg]; simp; linarith
  have h₁ : g x < g (γ 1) := by rw [hγg]; simp; linarith
  apply Subtype.ext
  rw [LocalOrientation.coe_neg, coe_localOrientationOfCoordinate_eq_neg_pathPairHom hE hW hg hinj hx
      γ hγ h₀ h₁, neg_neg]
  exact coe_localOrientationOfCoordinate_eq_pathPairHom hE hW _ _ hx γ hγ (neg_lt_neg h₀)
    (neg_lt_neg h₁)

omit [T2Space M] in
/-- A coordinate continuous and injective on an open set `W` containing a nonempty compact
connected set `K` is crossed by a path in `W` running from below to above all of `K`. -/
private lemma exists_path_forall_lt_and_lt (hW : IsOpen W) (hg : ContinuousOn g W)
    (hinj : InjOn g W) {K : Set M} (hK : IsCompact K) (hKp : IsPreconnected K)
    (hKne : K.Nonempty) (hKW : K ⊆ W) :
    ∃ γ : C(I, M), (∀ t, γ t ∈ W) ∧ ∀ y ∈ K, g (γ 0) < g y ∧ g y < g (γ 1) := by
  have hgK : IsCompact (g '' K) := hK.image_of_continuousOn (hg.mono hKW)
  obtain ⟨a, ha, haL⟩ := hgK.exists_isLeast (hKne.image g)
  obtain ⟨b, hb, hbG⟩ := hgK.exists_isGreatest (hKne.image g)
  have hIcc : Icc a b ⊆ g '' W :=
    ((hKp.image g (hg.mono hKW)).Icc_subset ha hb).trans (image_mono hKW)
  have himg : IsOpen (g '' W) :=
    hW.image_of_continuousOn_of_injOn hg hinj (by rw [hE, finrank_self] : finrank ℝ E = finrank ℝ ℝ)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 himg a (hIcc ⟨le_rfl, haL hb⟩)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.1 himg b (hIcc ⟨haL hb, le_rfl⟩)
  obtain ⟨δ, hδ, hδ₁', hδ₂'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₁ ∧ δ < δ₂ :=
    ⟨min δ₁ δ₂ / 2, half_pos (lt_min hδ₁ hδ₂),
      by linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂],
      by linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂]⟩
  -- The thickened interval `[a - δ, b + δ]` still lies in `g '' W`.
  have hsub : Icc (a - δ) (b + δ) ⊆ g '' W := by
    rintro y ⟨hy₁, hy₂⟩
    rcases lt_or_ge y a with hya | hya
    · exact hball₁ (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    rcases le_or_gt y b with hyb | hyb
    · exact hIcc ⟨hya, hyb⟩
    · exact hball₂ (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨γ, hγ, hγg⟩ := exists_path_apply_eq hE hW hg hinj (by linarith [haL hb]) hsub
  refine ⟨γ, hγ, fun y hy ↦ ⟨?_, ?_⟩⟩
  · rw [hγg]
    simp only [Icc.coe_zero, zero_mul, add_zero]
    linarith [haL (mem_image_of_mem g hy)]
  · rw [hγg]
    simp only [Icc.coe_one, one_mul]
    linarith [hbG (mem_image_of_mem g hy)]

section OrientingCoordinates

variable [FiniteDimensional ℝ E] {U : M → Set M} {φ : M → M → ℝ}

/-- Every point `x` of a one-manifold with orienting coordinates has a neighbourhood along whose
paths transport carries the local orientation of the coordinate at the start to that of the
coordinate at the end. On a compact arc `K'` in a chart around `x`, inside `U x`, all these local
orientations are restrictions of one class of `H₁(M, M ∖ K')`: minus the class of a path crossing
the whole arc upwards for `φ x`. -/
private lemma exists_mem_nhds_localOrientationTransport (hφ : IsOrientingCoordinates U φ)
    (x : M) :
    ∃ N ∈ 𝓝 x, ∀ {a b : M} (γ : Path a b), (∀ t, γ t ∈ N) →
      localOrientationTransport M E 1
          (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)
          (localOrientationOfCoordinate hE (hφ.isOpen a) (hφ.continuousOn a) (hφ.injOn a)
            (hφ.mem a)) =
        localOrientationOfCoordinate hE (hφ.isOpen b) (hφ.continuousOn b) (hφ.injOn b)
          (hφ.mem b) := by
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
  obtain ⟨γ, hγU, hγK⟩ := exists_path_forall_lt_and_lt hE (hφ.isOpen x) (hφ.continuousOn x)
    (hφ.injOn x) ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hKt))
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
    have hcomp : pathPairHom (X := TopCat.of M) γ hγ₀ hγ₁ ≫
        TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (compl_subset_compl.2 (singleton_subset_iff.2 he)) =
        pathPairHom (X := TopCat.of M) (B := {e}ᶜ) γ
          (fun h ↦ (hγK e he).1.ne (congrArg (φ x) h))
          (fun h ↦ (hγK e he).2.ne' (congrArg (φ x) h)) :=
      pathPairHom_comp_ofSubsetMap _ _ _ _ _
    rw [localHomologyRestriction_def, ← ConcreteCategory.comp_apply, Category.assoc,
      ← TopPair.singularHomologyMap_comp, hcomp]
  refine ⟨c.symm '' ball (c x) r, ?_, fun {a b} γ' hγ' ↦ Subtype.ext ?_⟩
  · simpa [hcxx] using c.symm.image_mem_nhds (c.map_source (mem_chart_source E x))
      (ball_mem_nhds _ hr)
  have hγ'K : ∀ t, γ' t ∈ c.symm '' K := fun t ↦
    image_mono ball_subset_closedBall (hγ' t)
  rw [coe_localOrientationTransport, hres (γ'.source ▸ hγ'K 0), hres (γ'.target ▸ hγ'K 1),
    ← ConcreteCategory.comp_apply,
    localHomologyRestriction_comp_localHomologyTransport R c (convex_closedBall _ _)
      (isCompact_closedBall _ _) hKt γ' hγ'K 1]

/-- **The homological orientation of orienting coordinates.** On a Hausdorff manifold `M`
modelled on a one-dimensional space, orienting coordinates `(U, φ)`
(`TauCeti.IsOrientingCoordinates`) determine a homological orientation of `M`: its local
orientation at `x` is the one selected by the coordinate `φ x`
(`TauCeti.IsOrientingCoordinates.homologicalOrientation_apply`), minus the class of any path in
`U x` crossing `x` in the direction in which `φ x` increases
(`TauCeti.IsOrientingCoordinates.coe_homologicalOrientation_apply_eq_neg_pathPairHom`). -/
def IsOrientingCoordinates.homologicalOrientation (hφ : IsOrientingCoordinates U φ) :
    HomologicalOrientation M E 1 :=
  .ofLocal (fun x ↦ localOrientationOfCoordinate hE (hφ.isOpen x) (hφ.continuousOn x)
    (hφ.injOn x) (hφ.mem x)) (exists_mem_nhds_localOrientationTransport hE hφ)

/-- The local orientation at `x` of the homological orientation of orienting coordinates is the
one selected by the coordinate `φ x`. -/
@[simp]
theorem IsOrientingCoordinates.homologicalOrientation_apply (hφ : IsOrientingCoordinates U φ)
    (x : M) :
    hφ.homologicalOrientation hE x = localOrientationOfCoordinate hE (hφ.isOpen x)
      (hφ.continuousOn x) (hφ.injOn x) (hφ.mem x) :=
  HomologicalOrientation.ofLocal_apply _ _ x

/-- The local orientation at `x` of the homological orientation of orienting coordinates is the
one selected by every coordinate ordering `M` like `φ x` near `x`. -/
theorem IsOrientingCoordinates.homologicalOrientation_apply_eq_of_eventually_lt_iff
    (hφ : IsOrientingCoordinates U φ) (hW : IsOpen W) (hg : ContinuousOn g W) (hinj : InjOn g W)
    {x : M} (hx : x ∈ W) (h : ∀ᶠ w in 𝓝 x, (φ x x < φ x w ↔ g x < g w)) :
    hφ.homologicalOrientation hE x = localOrientationOfCoordinate hE hW hg hinj hx := by
  rw [homologicalOrientation_apply]
  exact localOrientationOfCoordinate_eq_of_eventually_lt_iff hE _ _ _ hW hg hinj _ hx h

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

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coordinate
public import TauCeti.Geometry.Manifold.Boundary.EndpointCoordinate

/-!
# The boundary orientation of a compact one-manifold oriented by coordinates

Let `X` be a compact Hausdorff space containing a one-manifold `M` as an open subset `ι(M)`, whose
complement `∂X` is collared and zero-dimensional, as for a compact one-manifold with boundary or a
compactified space of Morse trajectories of index difference two. An orientation of `M` gives the
boundary orientation of `∂X` (`TauCeti.HomologicalOrientation.boundary`), a sign at each point of
`∂X`, for which the fundamental class of `∂X` is the boundary of the relative fundamental class of
`(X, ∂X)`. This file computes these signs when the orientation of `M` is given by a coordinate
near a boundary point `z`: a real function `ψ`, continuous and injective on a neighbourhood `V` of
`z` in `X`, whose restriction to `M` selects the orientation of `M` near `z`
(`TauCeti.localOrientationOfCoordinate`).

* If `z` is a local minimum of `ψ`, so that the orientation points into `X` at `z`, the boundary
  orientation at `z` is the class of the point `z`:
  `TauCeti.HomologicalOrientation.coe_boundary_apply_eq_localHomologyPointClass_of_isLocalMin`.
* If `z` is a local maximum of `ψ`, so that the orientation points out of `X` at `z`, it is minus
  the class of the point `z`:
  `TauCeti.HomologicalOrientation.coe_boundary_apply_eq_neg_localHomologyPointClass_of_isLocalMax`.

For the unit interval oriented by its coordinate, for instance, the boundary orientation is `+1`
at `0` and `-1` at `1`.

For orienting coordinates `(U, φ)` of `X` (`TauCeti.IsOrientingCoordinates`), defined also at the
points of `∂X`, the coordinates pull back to orienting coordinates of `M`
(`TauCeti.IsOrientingCoordinates.comp_isOpenEmbedding`), and the boundary orientation of the
orientation they define is `+1` at the points of `∂X` where the orientation points in and `-1` at
those where it points out
(`TauCeti.IsOrientingCoordinates.coe_boundary_homologicalOrientation_apply_of_isLocalMin`,
`TauCeti.IsOrientingCoordinates.coe_boundary_homologicalOrientation_apply_of_isLocalMax`). This
turns the topological orientations of the compactified spaces of index-two trajectories, by which
the integral Morse boundary squares to zero, into the boundary orientations against which
integral fundamental chains relative to the boundary compare the product orientations of the
faces.

## Proof

Shrink a collar `c` of `∂X` until the collar above `z` lies in `V`. Along it `ψ` is continuous and
injective, hence strictly monotone, and it increases away from `z` exactly when `z` is a local
minimum. The boundary orientation at `z` is the collar suspension of the local orientation of `M` at
`c (z, 1 / 2)` (`TauCeti.HomologicalOrientation.coe_boundary_apply_eq_localHomologySuccIso`), which
is minus the class of the path running up the collar through that point
(`TauCeti.coe_localOrientationOfCoordinate_eq_neg_pathPairHom`). The collar suspension carries this
class to minus the class of `z`
(`TauCeti.IsCollar.cubeRelClass_pathPairHom_localHomologySuccIso_hom`). At a local maximum, reverse
both the orientation and the coordinate (`TauCeti.HomologicalOrientation.boundary_neg`,
`TauCeti.localOrientationOfCoordinate_neg`).

## Main results

* `TauCeti.HomologicalOrientation.coe_boundary_apply_eq_localHomologyPointClass_of_isLocalMin`,
  `TauCeti.HomologicalOrientation.coe_boundary_apply_eq_neg_localHomologyPointClass_of_isLocalMax`:
  the boundary orientation at a local minimum and at a local maximum of a coordinate.
* `TauCeti.IsOrientingCoordinates.coe_boundary_homologicalOrientation_apply_of_isLocalMin`,
  `TauCeti.IsOrientingCoordinates.coe_boundary_homologicalOrientation_apply_of_isLocalMax`: the
  boundary orientation of a compact one-manifold oriented by coordinates.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3: fundamental
  classes of compact manifolds with boundary.
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the boundary points of a compact oriented one-manifold and their signs).
-/

public section

noncomputable section

open CategoryTheory Set Topology Module Filter unitInterval

namespace TauCeti

/-- A collar of a subset `D` can be shrunk so that the collar above a given point `z` lies in a
prescribed open neighbourhood `V` of `z`. -/
private lemma exists_isCollar_forall_mem {X : Type*} [TopologicalSpace X] {D : Set X}
    {c₀ : D × Ico (0 : ℝ) 1 → X} (hc₀ : IsCollar (Subtype.val : D → X) c₀) {V : Set X}
    (hV : IsOpen V) {z : D} (hz : (z : X) ∈ V) :
    ∃ c : D × Ico (0 : ℝ) 1 → X, IsCollar (Subtype.val : D → X) c ∧ ∀ t, c (z, t) ∈ V := by
  obtain ⟨r, hr, hr₁, hrV⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ t : Ico (0 : ℝ) 1, (t : ℝ) < r → c₀ (z, t) ∈ V := by
    have hcont : Continuous fun t : Ico (0 : ℝ) 1 ↦ c₀ (z, t) :=
      hc₀.isOpenEmbedding.continuous.comp (by fun_prop)
    have h0 : c₀ (z, ⟨0, by norm_num⟩) ∈ V := by rw [hc₀.apply_zero]; exact hz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hcont.continuousAt.preimage_mem_nhds (hV.mem_nhds h0))
    refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun t ht ↦ hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
    exact ht.trans_le (min_le_left _ _)
  -- Scaling the depth by `r` keeps the collar above `z` below depth `r`.
  exact ⟨_, hc₀.scale r ⟨hr, hr₁⟩, fun t ↦ hrV _ ((mul_lt_iff_lt_one_right hr).2 t.property.2)⟩

/-- **A coordinate increases along the collar above a local minimum.** Let `c` be a collar of `D`
whose part above `z` lies in an open set `V` on which `ψ` is continuous and injective. If `z` is a
local minimum of `ψ`, then `ψ` strictly increases with the depth along the collar above `z`, up to
depth `3 / 4`. -/
private lemma lt_of_isLocalMin {X : Type*} [TopologicalSpace X] {D : Set X}
    {c : D × Ico (0 : ℝ) 1 → X} (hc : IsCollar (Subtype.val : D → X) c) {V : Set X}
    {ψ : X → ℝ} (hψ : ContinuousOn ψ V) (hψi : InjOn ψ V) {z : D} (hcV : ∀ t, c (z, t) ∈ V)
    (hmin : IsLocalMin ψ z) {a b : Ico (0 : ℝ) 1} (hb : (b : ℝ) ≤ 3 / 4) (hab : a < b) :
    ψ (c (z, a)) < ψ (c (z, b)) := by
  -- The collar above `z` up to depth `3 / 4`, as a path starting at `z`.
  set u : ℝ → X := IccExtend (by norm_num : (0 : ℝ) ≤ 3 / 4)
    fun s ↦ c (z, ⟨s, s.property.1, by linarith [s.property.2]⟩)
  have hu : Continuous u :=
    continuous_IccExtend_iff.2 (hc.isOpenEmbedding.continuous.comp (by fun_prop))
  have hu' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (3 / 4)) :
      u s = c (z, ⟨s, hs.1, by linarith [hs.2]⟩) :=
    IccExtend_of_mem _ _ hs
  have huV (s : ℝ) : u s ∈ V := hcV _
  have hu₀ : u 0 = z := (hu' 0 ⟨le_rfl, by norm_num⟩).trans (hc.apply_zero z)
  -- Along it `ψ` is continuous and injective, hence monotone, and it cannot decrease away from
  -- the local minimum `z`.
  have hHi : InjOn (ψ ∘ u) (Icc 0 (3 / 4)) := fun s hs t ht hst ↦ by
    have h := hψi (huV s) (huV t) hst
    rw [hu' s hs, hu' t ht] at h
    exact congrArg (fun q : D × Ico (0 : ℝ) 1 ↦ (q.2 : ℝ)) (hc.isOpenEmbedding.injective h)
  have hmono : StrictMonoOn (ψ ∘ u) (Icc 0 (3 / 4)) := by
    refine ((hψ.comp_continuous hu huV).continuousOn.strictMonoOn_of_injOn_Icc' (by norm_num)
      hHi).resolve_right fun hanti ↦ ?_
    obtain ⟨s, hsmin, hs⟩ := (((hu.tendsto 0).eventually (hu₀ ▸ hmin)).filter_mono
      nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 3 / 4 by norm_num))).exists
    have h := hanti ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
    simp only [Function.comp_apply, hu₀] at h hsmin
    linarith
  have hab' : (a : ℝ) < b := Subtype.coe_lt_coe.2 hab
  have h := hmono ⟨a.property.1, hab'.le.trans hb⟩ ⟨b.property.1, hb⟩ hab'
  rwa [Function.comp_apply, Function.comp_apply, hu' _ ⟨a.property.1, hab'.le.trans hb⟩,
    hu' _ ⟨b.property.1, hb⟩] at h

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  (hn : finrank ℝ E = 1) (hι : IsOpenEmbedding ι) (hιf : range ι = (range f)ᶜ)
  (hf : IsCollared f) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F ↥((range ι)ᶜ : Set X)] {V : Set X} {ψ : X → ℝ}

include hn

namespace HomologicalOrientation

/-- The boundary orientation at `z` read off a path `γ` of `M` whose image runs up the collar
above `z` through `c (z, 1 / 2) = ι x`, when the local orientation at `x` is minus the class of
`γ`: the collar suspension sends the class of the image path to minus the class of `z`. -/
private lemma coe_boundary_apply_eq_of_isCollar (o : HomologicalOrientation M E 1)
    {c : ↥((range ι)ᶜ : Set X) × Ico (0 : ℝ) 1 → X} (hc : IsCollar Subtype.val c)
    (z : ↥((range ι)ᶜ : Set X)) (τ : C(I, Ico (0 : ℝ) 1)) (hτ₀ : (τ 0 : ℝ) < 1 / 2)
    (hτ₁ : 1 / 2 < (τ 1 : ℝ)) {x : M} (hx : ι x = c (z, CollarModel.half)) (γ : C(I, M))
    (hιγ : ∀ t, ι (γ t) = c (z, τ t)) (hγ₀ : γ 0 ∈ ({x}ᶜ : Set M))
    (hγ₁ : γ 1 ∈ ({x}ᶜ : Set M))
    (ho : (o x).val = -(cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫
      TopPair.singularHomologyMap (pathPairHom (X := TopCat.of M) γ hγ₀ hγ₁) _ 1).hom
        (ULift.up 1)) :
    (o.boundary (F := F) hn hι hιf hf rfl z).val =
      (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set _) z).hom
        (ULift.up 1) := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  set P : C(I, X) := ⟨fun t ↦ c (z, τ t), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩
  have hP₀ : P 0 ∈ ({c (z, CollarModel.half)}ᶜ : Set X) := fun h ↦
    hτ₀.ne ((congrArg (fun q : ↥((range ι)ᶜ : Set X) × Ico (0 : ℝ) 1 ↦ (q.2 : ℝ))
      (hc.isOpenEmbedding.injective h)).trans CollarModel.coe_half)
  have hP₁ : P 1 ∈ ({c (z, CollarModel.half)}ᶜ : Set X) := fun h ↦
    hτ₁.ne' ((congrArg (fun q : ↥((range ι)ᶜ : Set X) × Ico (0 : ℝ) 1 ↦ (q.2 : ℝ))
      (hc.isOpenEmbedding.injective h)).trans CollarModel.coe_half)
  have hpre : ι ⁻¹' {c (z, CollarModel.half)} ⊆ {x} := by
    rintro y (hy : ι y = _)
    exact hι.injective (hy.trans hx.symm)
  -- `ι` carries the class of `γ` to the class of the path `P` up the collar.
  have hC : localHomologyMap R ⟨ι, hι.continuous⟩ hpre 1
      ((cubeRelClass R ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of M) γ hγ₀ hγ₁) R 1).hom (ULift.up 1)) =
      (cubeRelClass R ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of X) P hP₀ hP₁) R 1).hom (ULift.up 1) := by
    rw [localHomologyMap_def, ← ConcreteCategory.comp_apply, Category.assoc,
      ← TopPair.singularHomologyMap_comp, pathPairHom_comp_ofSubsetMap]
    have hγP : (ConcreteCategory.hom (TopCat.ofHom ⟨ι, hι.continuous⟩)).comp γ = P :=
      ContinuousMap.ext hιγ
    simp only [hγP]
  have hL := congrArg (fun φ ↦ φ.hom (ULift.up 1))
    (hc.cubeRelClass_pathPairHom_localHomologySuccIso_hom R z τ hτ₀ hτ₁)
  refine (o.coe_boundary_apply_eq_localHomologySuccIso hn hι hιf hf hc z hx).trans ?_
  calc (hc.localHomologySuccIso R z 0).hom (localHomologyMap R ⟨ι, hι.continuous⟩ hpre 1
          (o x).val)
      = -(hc.localHomologySuccIso R z 0).hom ((cubeRelClass R ≫ TopPair.singularHomologyMap
          (pathPairHom (X := TopCat.of X) P hP₀ hP₁) R 1).hom (ULift.up 1)) := by
        rw [ho, map_neg, hC, map_neg]
    _ = _ := by
        refine (congrArg Neg.neg hL).trans ?_
        simp only [ModuleCat.hom_neg, LinearMap.neg_apply, neg_neg]
        rfl

/-- **The boundary orientation at a local minimum of a coordinate.** Let `X` be a compact
Hausdorff space containing a one-manifold `M` as an open subset `ι(M)` with collared complement
`∂X`, let `ψ` be continuous and injective on an open set `V` of `X` containing `z ∈ ∂X`, and let
`o` be an orientation of `M` whose local orientations at the points of `ι ⁻¹' V` are those
selected by the coordinate `ψ ∘ ι`. If `z` is a local minimum of `ψ`, that is if the orientation
points into `X` at `z`, the boundary orientation at `z` is the class of the point `z` in
`H₀(∂X, ∂X ∖ {z}; ℤ)`. -/
theorem coe_boundary_apply_eq_localHomologyPointClass_of_isLocalMin
    (o : HomologicalOrientation M E 1) (hV : IsOpen V) (hψ : ContinuousOn ψ V)
    (hψi : InjOn ψ V) (ho : ∀ x (hx : x ∈ ι ⁻¹' V), o x = localOrientationOfCoordinate hn
      (hV.preimage hι.continuous) (hψ.comp hι.continuous.continuousOn (mapsTo_preimage _ _))
      (fun _ ha _ hb h ↦ hι.injective (hψi ha hb h)) hx)
    (z : ↥((range ι)ᶜ : Set X)) (hz : (z : X) ∈ V) (hmin : IsLocalMin ψ z) :
    (o.boundary (F := F) hn hι hιf hf rfl z).val =
      (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set _) z).hom
        (ULift.up 1) := by
  -- A collar of the boundary whose part above `z` lies in `V`.
  obtain ⟨c₀, hc₀⟩ := isCollared_iff.1
    ((by rw [hιf, compl_compl] : range f = (range ι)ᶜ) ▸ hf.subtypeVal_range)
  obtain ⟨c, hc, hcV⟩ := exists_isCollar_forall_mem hc₀ hV hz
  -- The path `t ↦ c (z, (1 + 2 t) / 4)` up the collar, through `c (z, 1 / 2)`.
  set τ : C(I, Ico (0 : ℝ) 1) := ⟨fun t ↦ ⟨(1 + 2 * t) / 4, by linarith [t.property.1],
    by linarith [t.property.2]⟩, by fun_prop⟩
  have hτ₀ : ((τ 0 : Ico (0 : ℝ) 1) : ℝ) < 1 / 2 := by simp [τ]; norm_num
  have hτ₁ : 1 / 2 < ((τ 1 : Ico (0 : ℝ) 1) : ℝ) := by simp [τ]; norm_num
  have hmem (t : Ico (0 : ℝ) 1) (ht : 0 < (t : ℝ)) : c (z, t) ∈ range ι := by
    by_contra h
    exact ht.ne' ((hc.apply_mem_range_iff (p := (z, t))).1 (by rwa [Subtype.range_coe]))
  obtain ⟨x, hx⟩ := hmem CollarModel.half (by norm_num [CollarModel.coe_half])
  -- The same path, read in `M`.
  have hτpos (t : I) : 0 < ((τ t : Ico (0 : ℝ) 1) : ℝ) := by
    simp only [τ, ContinuousMap.coe_mk]
    linarith [t.property.1]
  set γ : C(I, M) := ⟨fun t ↦ hι.isEmbedding.toHomeomorph.symm ⟨_, hmem _ (hτpos t)⟩,
    hι.isEmbedding.toHomeomorph.symm.continuous.comp
      ((hc.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _)⟩
  have hιγ (t : I) : ι (γ t) = c (z, τ t) := by
    have h := congrArg Subtype.val
      (hι.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmem _ (hτpos t)⟩)
    rwa [IsEmbedding.toHomeomorph_apply_coe] at h
  have hγV (t : I) : γ t ∈ ι ⁻¹' V := by
    rw [mem_preimage, hιγ]
    exact hcV _
  -- `ψ` increases along `γ` through `x`, so the local orientation at `x` is minus its class.
  have h₀ : (ψ ∘ ι) (γ 0) < (ψ ∘ ι) x := by
    rw [Function.comp_apply, Function.comp_apply, hιγ, hx]
    exact lt_of_isLocalMin hc hψ hψi hcV hmin (by norm_num [CollarModel.coe_half])
      (Subtype.coe_lt_coe.1 (hτ₀.trans_eq CollarModel.coe_half.symm))
  have h₁ : (ψ ∘ ι) x < (ψ ∘ ι) (γ 1) := by
    rw [Function.comp_apply, Function.comp_apply, hιγ, hx]
    exact lt_of_isLocalMin hc hψ hψi hcV hmin (by simp [τ]; norm_num)
      (Subtype.coe_lt_coe.1 (CollarModel.coe_half.trans_lt hτ₁))
  exact coe_boundary_apply_eq_of_isCollar hn hι hιf hf o hc z τ hτ₀ hτ₁ hx γ hιγ
    (fun h ↦ h₀.ne (congrArg (ψ ∘ ι) h)) (fun h ↦ h₁.ne' (congrArg (ψ ∘ ι) h))
    ((congrArg Subtype.val (ho x (by rw [mem_preimage, hx]; exact hcV _))).trans
      (coe_localOrientationOfCoordinate_eq_neg_pathPairHom hn _ _ _ _ γ hγV h₀ h₁))

/-- **The boundary orientation at a local maximum of a coordinate.** Let `X` be a compact
Hausdorff space containing a one-manifold `M` as an open subset `ι(M)` with collared complement
`∂X`, let `ψ` be continuous and injective on an open set `V` of `X` containing `z ∈ ∂X`, and let
`o` be an orientation of `M` whose local orientations at the points of `ι ⁻¹' V` are those
selected by the coordinate `ψ ∘ ι`. If `z` is a local maximum of `ψ`, that is if the orientation
points out of `X` at `z`, the boundary orientation at `z` is minus the class of the point `z` in
`H₀(∂X, ∂X ∖ {z}; ℤ)`. -/
theorem coe_boundary_apply_eq_neg_localHomologyPointClass_of_isLocalMax
    (o : HomologicalOrientation M E 1) (hV : IsOpen V) (hψ : ContinuousOn ψ V)
    (hψi : InjOn ψ V) (ho : ∀ x (hx : x ∈ ι ⁻¹' V), o x = localOrientationOfCoordinate hn
      (hV.preimage hι.continuous) (hψ.comp hι.continuous.continuousOn (mapsTo_preimage _ _))
      (fun _ ha _ hb h ↦ hι.injective (hψi ha hb h)) hx)
    (z : ↥((range ι)ᶜ : Set X)) (hz : (z : X) ∈ V) (hmax : IsLocalMax ψ z) :
    (o.boundary (F := F) hn hι hιf hf rfl z).val =
      -(localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set _) z).hom
        (ULift.up 1) := by
  -- Reverse both the orientation and the coordinate, which turns `z` into a local minimum.
  have h := coe_boundary_apply_eq_localHomologyPointClass_of_isLocalMin hn hι hιf hf (F := F)
    (-o) hV hψ.neg (fun _ ha _ hb h ↦ hψi ha hb (neg_injective h)) (fun x hx ↦ by
      rw [neg_apply, ho x hx]
      exact (localOrientationOfCoordinate_neg hn _ _ _ hx).symm) z hz hmax.neg
  rw [boundary_neg, neg_apply, LocalOrientation.coe_neg] at h
  exact neg_eq_iff_eq_neg.mp h

end HomologicalOrientation

namespace IsOrientingCoordinates

variable {U : X → Set X} {φ : X → X → ℝ}

omit [T2Space X] [CompactSpace X] in
/-- Orienting coordinates of `X`, pulled back to `M`, select near each point of `∂X` the local
orientations of the coordinate at that point. -/
private lemma homologicalOrientation_comp_apply (hφ : IsOrientingCoordinates U φ)
    (z : X) (x : M) (hx : x ∈ ι ⁻¹' U z) :
    (hφ.comp_isOpenEmbedding hι).homologicalOrientation hn x = localOrientationOfCoordinate hn
      ((hφ.isOpen z).preimage hι.continuous)
      ((hφ.continuousOn z).comp hι.continuous.continuousOn (mapsTo_preimage _ _))
      (fun _ ha _ hb h ↦ hι.injective (hφ.injOn z ha hb h)) hx :=
  (hφ.comp_isOpenEmbedding hι).homologicalOrientation_apply_eq_of_eventually_lt_iff hn _ _ _ hx
    (hι.continuous.continuousAt.eventually (hφ.coherent (ι x) z (ι x) ⟨hφ.mem (ι x), hx⟩))

/-- **The boundary orientation of a compact one-manifold oriented by coordinates, at an incoming
end.** Let `(U, φ)` orient `X` by coordinates, and orient `M` by their pullback along `ι`. At a
point `z` of `∂X` where the orientation points into `X`, a local minimum of `φ z`, the boundary
orientation is the class of the point `z`. -/
theorem coe_boundary_homologicalOrientation_apply_of_isLocalMin
    (hφ : IsOrientingCoordinates U φ) (z : ↥((range ι)ᶜ : Set X)) (hmin : IsLocalMin (φ z) z) :
    (((hφ.comp_isOpenEmbedding hι).homologicalOrientation hn).boundary (F := F) hn hι hιf hf rfl
        z).val =
      (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set _) z).hom
        (ULift.up 1) :=
  HomologicalOrientation.coe_boundary_apply_eq_localHomologyPointClass_of_isLocalMin hn hι hιf hf
    _ (hφ.isOpen z) (hφ.continuousOn z) (hφ.injOn z)
    (homologicalOrientation_comp_apply hn hι hφ z) z (hφ.mem z) hmin

/-- **The boundary orientation of a compact one-manifold oriented by coordinates, at an outgoing
end.** Let `(U, φ)` orient `X` by coordinates, and orient `M` by their pullback along `ι`. At a
point `z` of `∂X` where the orientation points out of `X`, a local maximum of `φ z`, the boundary
orientation is minus the class of the point `z`. -/
theorem coe_boundary_homologicalOrientation_apply_of_isLocalMax
    (hφ : IsOrientingCoordinates U φ) (z : ↥((range ι)ᶜ : Set X)) (hmax : IsLocalMax (φ z) z) :
    (((hφ.comp_isOpenEmbedding hι).homologicalOrientation hn).boundary (F := F) hn hι hιf hf rfl
        z).val =
      -(localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set _) z).hom
        (ULift.up 1) :=
  HomologicalOrientation.coe_boundary_apply_eq_neg_localHomologyPointClass_of_isLocalMax hn hι hιf
    hf _ (hφ.isOpen z) (hφ.continuousOn z) (hφ.injOn z)
    (homologicalOrientation_comp_apply hn hι hφ z) z (hφ.mem z) hmax

end IsOrientingCoordinates

end TauCeti

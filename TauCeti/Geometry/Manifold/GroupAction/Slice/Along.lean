/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.AssociatedProd
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Linear

import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Slices along a homomorphism

Let a Lie group `G` act on a manifold `P`, and let `θ : A → G` be an injective homomorphism of Lie
groups. A **slice along `θ`** is an equivariant map `s : S → P` from a manifold with an action of
`A`, such that `g • s y = s y'` only for `g = θ a` and `y' = a • y`, and such that
`(g, y) ↦ g • s y` is a submersion `G × S → P`. The slice is the fibre of a tube: `[g, y] ↦ g • s y`
is a bijection from the associated bundle `G ×_A S` onto the open subset `G • s(S)` of `P`. For
compact `A` this is expressed without the quotient `G ×_A S`: the map `(g, y) ↦ g • s y` is an orbit
submersion along the projection `G × A → G` (`TauCeti.IsSliceAlong.isOrbitSubmersion`).

The linear slices of the slice theorem (`TauCeti.IsLinearSlice`) are slices along the inclusion of
the stabilizer. Here `A` is a Lie group with a homomorphism to `G` and `S` a manifold, instead of a
subgroup and an open subset of a vector space, so that slices of actions of different groups can be
compared with each other through a common `A` and `S`.

## Main definitions

* `TauCeti.IsSliceAlong`: slices along a homomorphism.

## Main results

* `TauCeti.IsSliceAlong.isOrbitSubmersion`: the map `G × S → P` of a slice is an orbit submersion
  along `G × A → G`.
* `TauCeti.IsSliceAlong.injective`, `TauCeti.IsSliceAlong.contMDiff`,
  `TauCeti.IsSliceAlong.smul_eq_iff`, `TauCeti.IsSliceAlong.stabilizer_eq`: a slice is injective and
  smooth, and the elements moving a point of it into it come from `A`; in particular the stabilizer
  of `s y` is the image of that of `y`.
* `TauCeti.IsSliceAlong.map_nhds_eq`: an invariant function has the same germs of values on the
  slice as on `P`.
* `TauCeti.IsSliceAlong.comp_mulEquiv`: a slice along `θ` is a slice along `θ ∘ e` for an
  isomorphism `e : A' → A`.
* `TauCeti.IsLinearSlice.isSliceAlong`: a linear slice is a slice along the inclusion of the
  subgroup.
* `ProperSMul.exists_isSliceAlong_stabilizer`: at every point of a proper action there is a slice
  along the inclusion of the stabilizer, on a connected open subset of a representation.

## References

* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, Chapter 2
  (slices and tubes of proper actions).
* T. Diez and G. Rudolph, *Slice theorem and orbit type stratification in infinite dimensions*,
  Differential Geom. Appl. 65 (2019), 176–211, Section 2.2.
-/

public section

open Filter Function Manifold MulAction Set Topology
open scoped ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [Group A]
  {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
  [TopologicalSpace HS] {J : ModelWithCorners ℝ ES HS}
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [MulAction A S]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [MulAction G P]

variable (I IA J IP) in
/-- **Slices along a homomorphism.** Let `G` act on `P` and `A` on `S`. A map `s : S → P` is a slice
along the injective smooth homomorphism `θ : A → G` when it is equivariant along `θ`, only the
elements of `θ(A)` move a point of the slice into the slice, and `(g, y) ↦ g • s y` is a submersion
`G × S → P`. -/
structure IsSliceAlong (θ : A →* G) (s : S → P) : Prop where
  /-- The homomorphism is smooth. -/
  contMDiff_hom : ContMDiff IA I ∞ θ
  /-- The homomorphism is injective. -/
  injective_hom : Injective θ
  /-- The slice is equivariant. -/
  map_smul (a : A) (y : S) : s (a • y) = θ a • s y
  /-- Only the elements of `θ(A)` move a point of the slice into the slice, and they do so by the
  action of `A` on `S`. In particular `s` is injective. -/
  exists_of_smul_eq {g : G} {y y' : S} (h : g • s y = s y') : ∃ a, θ a = g ∧ a • y = y'
  /-- The map `(g, y) ↦ g • s y` is a submersion. -/
  isSubmersion : IsSubmersion (I.prod J) IP ∞ fun p : G × S ↦ p.1 • s p.2

namespace IsSliceAlong

variable {θ : A →* G} {s : S → P}

/-- An element `g` moves `s y` to `s y'` exactly when `g = θ a` and `y' = a • y` for some `a`. -/
theorem smul_eq_iff (hs : IsSliceAlong I IA J IP θ s) {g : G} {y y' : S} :
    g • s y = s y' ↔ ∃ a, θ a = g ∧ a • y = y' :=
  ⟨hs.exists_of_smul_eq, by
    rintro ⟨a, rfl, rfl⟩
    rw [hs.map_smul]⟩

/-- A slice is injective. -/
theorem injective (hs : IsSliceAlong I IA J IP θ s) : Injective s := fun y y' h ↦ by
  obtain ⟨a, ha, hay⟩ := hs.exists_of_smul_eq (g := 1) (y := y) (y' := y') (by rw [one_smul, h])
  rwa [hs.injective_hom (ha.trans (map_one θ).symm), one_smul] at hay

/-- The stabilizer of a point `s y` of the slice is the image under `θ` of the stabilizer of `y`. -/
theorem stabilizer_eq (hs : IsSliceAlong I IA J IP θ s) (y : S) :
    stabilizer G (s y) = (stabilizer A y).map θ := by
  ext g
  rw [mem_stabilizer_iff, hs.smul_eq_iff, Subgroup.mem_map]
  exact ⟨fun ⟨a, ha, hay⟩ ↦ ⟨a, hay, ha⟩, fun ⟨a, hay, ha⟩ ↦ ⟨a, ha, hay⟩⟩

/-- An element `a` of `A` fixes `y ∈ S` exactly when `θ a` fixes the point `s y` of the slice. -/
theorem apply_mem_stabilizer_iff (hs : IsSliceAlong I IA J IP θ s) {a : A} {y : S} :
    θ a ∈ stabilizer G (s y) ↔ a ∈ stabilizer A y := by
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hs.map_smul, hs.injective.eq_iff]

/-- A slice is smooth: it is the restriction of `(g, y) ↦ g • s y` to `g = 1`. -/
theorem contMDiff (hs : IsSliceAlong I IA J IP θ s) : ContMDiff J IP ∞ s := by
  have h := hs.isSubmersion.contMDiff.comp
    ((contMDiff_const (c := (1 : G))).prodMk contMDiff_id : ContMDiff J (I.prod J) ∞
      fun y : S ↦ ((1 : G), y))
  simpa only [comp_def, one_smul] using h

/-- **Invariant functions on a slice.** A function `f` on `P` which is invariant under `G` maps the
neighbourhoods of the point `s y` of a slice to the same sets, up to shrinking, as its restriction
to the slice maps the neighbourhoods of `y`: the points of `P` near `s y` are of the form `g • s y'`
with `y'` near `y`. -/
theorem map_nhds_eq [I.Boundaryless] [J.Boundaryless] (hs : IsSliceAlong I IA J IP θ s)
    {X : Type*} {f : P → X} (hf : ∀ (g : G) x, f (g • x) = f x) (y : S) :
    map f (𝓝 (s y)) = map (f ∘ s) (𝓝 y) := by
  have h := (hs.isSubmersion.isSubmersionAt (1, y)).map_nhds_eq
  rw [one_smul] at h
  have hfs : (f ∘ fun p : G × S ↦ p.1 • s p.2) = (f ∘ s) ∘ Prod.snd :=
    funext fun p ↦ hf p.1 (s p.2)
  rw [← h, Filter.map_map, hfs, ← Filter.map_map, map_snd_nhds]

/-- **Change of group along an isomorphism.** If `e : A' → A` is a smooth isomorphism of groups, a
slice along `θ : A → G` is a slice along `θ ∘ e`, for the action of `A'` through `e`. -/
theorem comp_mulEquiv {EA' HA' : Type*} [NormedAddCommGroup EA'] [NormedSpace ℝ EA']
    [TopologicalSpace HA'] {IA' : ModelWithCorners ℝ EA' HA'} {A' : Type*} [TopologicalSpace A']
    [ChartedSpace HA' A'] [Group A'] (hs : IsSliceAlong I IA J IP θ s) (e : A' ≃* A)
    (he : ContMDiff IA' IA ∞ e) :
    letI := MulAction.compHom S (e : A' →* A)
    IsSliceAlong I IA' J IP (θ.comp (e : A' →* A)) s :=
  letI := MulAction.compHom S (e : A' →* A)
  { contMDiff_hom := hs.contMDiff_hom.comp he
    injective_hom := hs.injective_hom.comp e.injective
    map_smul := fun a y ↦ hs.map_smul (e a) y
    exists_of_smul_eq := fun h ↦ by
      obtain ⟨a, ha, hay⟩ := hs.exists_of_smul_eq h
      obtain ⟨a, rfl⟩ := e.surjective a
      exact ⟨a, ha, hay⟩
    isSubmersion := hs.isSubmersion }

/-- **Tubes as orbit submersions.** For a slice `s : S → P` along `θ : A → G` with `A` compact, the
map `(g, y) ↦ g • s y` is an orbit submersion along the projection `G × A → G`, for the action
`(g, a) • (h, y) = (g h θ(a)⁻¹, a • y)` on `G × S`. -/
theorem isOrbitSubmersion [LieGroup I ∞ G] [CompactSpace A] [T2Space S]
    [ContinuousSMul A S] (hs : IsSliceAlong I IA J IP θ s) :
    IsOrbitSubmersion (I.prod IA) I (I.prod J) IP (MonoidHom.fst G A)
      fun q : AssociatedProd θ S ↦ q.fst • s q.snd where
  contMDiff_hom := contMDiff_fst
  surjective_hom := Prod.fst_surjective
  surjective_groupLieAlgebraMap := by
    rw [MonoidHom.groupLieAlgebraMap_fst]
    exact Prod.fst_surjective
  -- `AssociatedProd θ S` is `G × S` by definition, with the product manifold structure.
  isSubmersion := hs.isSubmersion
  map_smul p q := by
    simp [hs.map_smul, mul_smul]
  exists_smul_eq {q q'} h := by
    obtain ⟨a, ha, hay⟩ := hs.exists_of_smul_eq (g := q'.fst⁻¹ * q.fst) (y := q.snd) (y' := q'.snd)
      (by rw [mul_smul, h, inv_smul_smul])
    exact ⟨(1, a), MonoidHom.mem_ker.2 (by simp), AssociatedProd.ext (by simp [ha]) hay⟩
  eq_one_of_smul_eq {p} hp q h := by
    have h₁ : p.1 = 1 := by simpa using MonoidHom.mem_ker.1 hp
    have h₂ := congrArg AssociatedProd.fst h
    rw [AssociatedProd.fst_smul, h₁, one_mul, mul_eq_left, inv_eq_one] at h₂
    exact Prod.ext h₁ ((injective_iff_map_eq_one θ).1 hs.injective_hom _ h₂)
  properSMul_ker := by
    have : T2Space G := I.t2Space_of_lieGroup ∞
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    have := AssociatedProd.properSMul (S := S) hs.contMDiff_hom.continuous
    have : IsClosed ((MonoidHom.fst G A).ker : Set (G × A)) :=
      isClosed_singleton.preimage continuous_fst
    infer_instance

end IsSliceAlong

/-! ### Linear slices -/

section Linear

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Subgroup G}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction K V]

/-- **Linear slices are slices along the inclusion of the subgroup.** The slice `σ`, defined on the
open subset `W` of the representation `V` of `K`, is a slice along `K → G` for the action of `K` on
`W`. -/
theorem IsLinearSlice.isSliceAlong [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ EP] [LieGroup I ∞ G]
    [I.Boundaryless] [IsManifold IP ∞ P] [ContMDiffSMul I IP ∞ G P]
    {σ : V → P} {W : TopologicalSpace.Opens V}
    (h : IsLinearSlice I IP K σ W) (d : Lie.EmbeddedLieSubgroupData I K F) [MulAction K W]
    (hW : ∀ (k : K) (w : W), ((k • w : W) : V) = k • (w : V)) :
    letI := d.chartedSpace
    IsSliceAlong I 𝓘(ℝ, F) 𝓘(ℝ, V) IP K.subtype fun w : W ↦ σ w := by
  let _ := d.chartedSpace
  exact
  { contMDiff_hom := d.contMDiff_subtypeVal
    injective_hom := K.subtype_injective
    map_smul := fun k w ↦ by
      rw [hW]
      exact h.map_smul k w w.property
    exists_of_smul_eq := fun {g w w'} hg ↦ by
      have hgK := h.mem_of_smul_eq g w w.property w' w'.property hg
      refine ⟨⟨g, hgK⟩, rfl, Subtype.ext ?_⟩
      rw [hW]
      exact h.injOn (h.smul_mem _ w w.property) w'.property
        ((h.map_smul ⟨g, hgK⟩ w w.property).trans hg)
    isSubmersion := by
      have : ContMDiffSMul I IP 1 G P := .of_le (m := ∞) (by simp)
      have : LieGroup I 1 G := .of_le (n := ∞) (by simp)
      have hσ : ContMDiff 𝓘(ℝ, V) IP ∞ fun w : W ↦ σ w :=
        h.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun w ↦ w.property
      have hσw (w : W) : MDifferentiableAt 𝓘(ℝ, V) IP σ w :=
        (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds w.property)).mdifferentiableAt (by simp)
      refine ((contMDiff_fst.smul (hσ.comp
        contMDiff_snd)).isSubmersionOfComplement_of_surjective_mfderiv (by simp)
          fun p ↦ ?_).isSubmersion
      refine surjective_mfderiv_smul_slice_of_surjective_one (hσ.mdifferentiableAt (by simp))
        (fun v ↦ ?_) p.1
      -- The slices `σ` and `σ ∘ Subtype.val` have the same differentials at `p.2`.
      obtain ⟨⟨ξ, u⟩, rfl⟩ := h.surjective_mfderiv_smul p.2.property v
      refine ⟨(ξ, u), (mfderiv_smul_slice_apply (hσ.mdifferentiableAt (by simp)) ξ u).trans
        (.trans (congrArg (_ + ·) ?_) (mfderiv_smul_slice_apply (hσw p.2) ξ u).symm)⟩
      exact Manifold.mfderiv_comp_subtype_val_apply u }

/-- **The slice theorem, for slices along the inclusion of the stabilizer.** Let `G` act smoothly
and properly on `P`, and let the stabilizer `G_x` of `x ∈ P` have the Lie group structure given by
`d`. There are a smooth linear action of `G_x` on a subspace `V` of the model space of `P`, a
connected `G_x`-invariant open neighbourhood `W` of `0` in `V`, and a slice `s : W → P` along the
inclusion of `G_x` in `G` with `s 0 = x`. -/
theorem _root_.ProperSMul.exists_isSliceAlong_stabilizer [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ EP] [FiniteDimensional ℝ F] [LieGroup I ∞ G] [I.Boundaryless]
    [IP.Boundaryless] [IsManifold IP ∞ P] [ContMDiffSMul I IP ∞ G P] [ProperSMul G P] (x : P)
    (d : Lie.EmbeddedLieSubgroupData I (stabilizer G x) F) :
    letI := d.chartedSpace
    ∃ (V : Submodule ℝ EP) (_ : DistribMulAction (stabilizer G x) V)
      (_ : ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ (stabilizer G x) V) (W : TopologicalSpace.Opens V)
      (_ : MulAction (stabilizer G x) W) (_ : ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ (stabilizer G x) W)
      (s : W → P) (h0 : (0 : V) ∈ W),
      (∀ (k : stabilizer G x) (w : W), ((k • w : W) : V) = k • (w : V)) ∧
      IsConnected (W : Set V) ∧
      IsSliceAlong I 𝓘(ℝ, F) 𝓘(ℝ, V) IP (stabilizer G x).subtype s ∧ s ⟨0, h0⟩ = x := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hK : IsCompact (stabilizer G x : Set G) := ProperSMul.isCompact_stabilizer x
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.mp hK
  have := d.contMDiffSMul (I'' := IP) (M := P)
  -- A smooth equivariant slice `ι` at `x`, on an invariant complement `V` of the orbit directions.
  obtain ⟨V, _, _, hV, hVK⟩ :=
    exists_contMDiffSMul_isCompl_orbitTangent_of_isCompact_stabilizer (I' := IP) I hK (F := F)
  obtain ⟨ι, hι, hι0, hdι, hιK⟩ := exists_equivariant_contMDiff_mfderiv_eq (I' := IP) 𝓘(ℝ, F)
    (K := stabilizer G x) (p := x) (fun k ↦ k.property) V.subtypeL hVK
  have : ContinuousSMul (stabilizer G x) V :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, V)) ∞
  obtain ⟨W₀, hW₀⟩ := exists_isLinearSlice_of_finiteDimensional (I := I) (IM := IP)
    (K := stabilizer G x) (σ := ι) (.of_forall hι) (.of_forall fun v k ↦ hιK k v)
    (by rw [hι0]) (by rw [hdι]; exact V.subtype_injective)
    (by rw [hdι, hι0]; exact hV)
  obtain ⟨W, -, hWc, hW⟩ := hW₀.exists_isConnected
  let W' : TopologicalSpace.Opens V := ⟨W, hW.isOpen⟩
  -- The invariant open set `W` inherits the smooth action of `G_x`.
  obtain ⟨_, _, hWK⟩ := (IsSmoothEmbedding.of_opens (I := 𝓘(ℝ, V)) (n := ∞) W')
    |>.exists_mulAction_of_smul_mem_range (I := 𝓘(ℝ, F)) (G := stabilizer G x)
      fun k w ↦ ⟨⟨k • (w : V), hW.smul_mem k w w.property⟩, rfl⟩
  exact ⟨V, _, inferInstance, W', _, inferInstance, _, hW.zero_mem, hWK, hWc,
    IsLinearSlice.isSliceAlong (W := W') hW d hWK, hι0⟩

end Linear

end TauCeti

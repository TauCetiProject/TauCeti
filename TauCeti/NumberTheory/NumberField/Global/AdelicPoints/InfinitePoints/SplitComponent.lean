/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SplitCenter

/-!
# The split component as a subgroup of the infinite points

Let `G = Spec H` be an affine group of finite type over a number field `K`. The split component
`A_G(ℝ)^0` is defined in `TauCeti.AdelicPoints.splitComponent` as a subgroup of `G(𝔸_K)`. It is
supported at the infinite places, so it is the image of a subgroup of `G(K_∞)` under the embedding
`y ↦ (y, 1)`. This file gives that subgroup, `TauCeti.AdelicPoints.infiniteSplitComponent`. It is
the form of `A_G(ℝ)^0` which can be compared with an archimedean level `K_∞ ≤ G(K_∞)`.

## Main declarations

* `TauCeti.AdelicPoints.infiniteSplitComponent`: the subgroup `A_G(ℝ)^0` of `G(K_∞)`.
* `TauCeti.AdelicPoints.map_infiniteEmbed_infiniteSplitComponent`: its image in `G(𝔸_K)` is the
  split component.
* `TauCeti.AdelicPoints.infiniteSplitComponent_le_center`,
  `TauCeti.AdelicPoints.isConnected_infiniteSplitComponent` and
  `TauCeti.AdelicPoints.isClosed_infiniteSplitComponent`: it is central, connected and closed.
* `TauCeti.AdelicPoints.isClosedEmbedding_harishChandra_infiniteSplitComponent`: the Harish-Chandra
  map embeds it as a closed subgroup of `a_G`.
* `TauCeti.AdelicPoints.infiniteSplitComponentProj`: for `G` connected reductive, the continuous
  projection `G(K_∞) → A_G(ℝ)^0` with kernel `G(K_∞) ∩ G(𝔸_K)^1`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, pp. 15–16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Topology

universe u

namespace TauCeti.AdelicPoints

variable {K : Type u} [Field K] [NumberField K] (H : FiniteTypeCommHopfAlgCat.{u, u} K)

/-- The **split component** `A_G(ℝ)^0` as a subgroup of `G(K_∞)`: the infinite points `y` for which
the adelic point `(y, 1)` lies in `TauCeti.AdelicPoints.splitComponent`. -/
def infiniteSplitComponent : Subgroup (InfinitePoints K H) :=
  (splitComponent H).comap (infiniteEmbed (𝓞 K) K H)

/-- The split component of `G(K_∞)` is the preimage of the split component of `G(𝔸_K)`. -/
theorem infiniteSplitComponent_def :
    infiniteSplitComponent H = (splitComponent H).comap (infiniteEmbed (𝓞 K) K H) :=
  (rfl)

variable {H}

/-- An infinite point `y` lies in the split component of `G(K_∞)` exactly when `(y, 1)` lies in the
split component of `G(𝔸_K)`. -/
@[simp]
theorem mem_infiniteSplitComponent_iff {y : InfinitePoints K H} :
    y ∈ infiniteSplitComponent H ↔ infiniteEmbed (𝓞 K) K H y ∈ splitComponent H :=
  Iff.rfl

/-- A point `x` of the split component of `G(𝔸_K)` is `(x_∞, 1)`. -/
theorem infiniteEmbed_infiniteProjection_of_mem_splitComponent {x : AdelicPoints (𝓞 K) K H}
    (hx : x ∈ splitComponent H) :
    infiniteEmbed (𝓞 K) K H (infiniteProjection (𝓞 K) K H x) = x := by
  simpa [finiteProjection_eq_one_of_mem_splitComponent hx] using
    infiniteEmbed_mul_finiteEmbed_projection x

/-- The infinite component of a point of the split component of `G(𝔸_K)` lies in the split component
of `G(K_∞)`. -/
theorem infiniteProjection_mem_infiniteSplitComponent {x : AdelicPoints (𝓞 K) K H}
    (hx : x ∈ splitComponent H) :
    infiniteProjection (𝓞 K) K H x ∈ infiniteSplitComponent H := by
  rwa [mem_infiniteSplitComponent_iff, infiniteEmbed_infiniteProjection_of_mem_splitComponent hx]

variable (H) in
/-- The embedding `G(K_∞) → G(𝔸_K)` maps the split component of `G(K_∞)` onto that of `G(𝔸_K)`. -/
@[simp]
theorem map_infiniteEmbed_infiniteSplitComponent :
    (infiniteSplitComponent H).map (infiniteEmbed (𝓞 K) K H) = splitComponent H :=
  Subgroup.map_comap_eq_self fun _ hx ↦
    ⟨_, infiniteEmbed_infiniteProjection_of_mem_splitComponent hx⟩

variable (H) in
/-- The split component of `G(K_∞)` is the infinite part of that of `G(𝔸_K)`. -/
@[simp]
theorem map_infiniteProjection_splitComponent :
    (splitComponent H).map (infiniteProjection (𝓞 K) K H) = infiniteSplitComponent H := by
  refine le_antisymm
    (Subgroup.map_le_iff_le_comap.2 fun _ ↦ infiniteProjection_mem_infiniteSplitComponent) ?_
  exact fun y hy ↦ ⟨_, hy, infiniteProjection_infiniteEmbed y⟩

variable (H) in
/-- **The split component is central in `G(K_∞)`.** -/
theorem infiniteSplitComponent_le_center :
    infiniteSplitComponent H ≤ Subgroup.center (InfinitePoints K H) :=
  (Subgroup.comap_mono (splitComponent_le_center H)).trans
    (Subgroup.comap_center_le_center infiniteEmbed_injective)

variable (H) in
/-- The split component of `G(K_∞)` is normal, as it is central. -/
instance normal_infiniteSplitComponent : (infiniteSplitComponent H).Normal :=
  Subgroup.normal_of_le_center (infiniteSplitComponent_le_center H)

variable (H) in
/-- **The split component of `G(K_∞)` is connected.** -/
theorem isConnected_infiniteSplitComponent :
    IsConnected (infiniteSplitComponent H : Set (InfinitePoints K H)) := by
  rw [← map_infiniteProjection_splitComponent, Subgroup.coe_map]
  exact (isConnected_splitComponent H).image _ continuous_infiniteProjection.continuousOn

variable (H) in
/-- **The split component is closed in `G(K_∞)`.** -/
instance isClosed_infiniteSplitComponent :
    IsClosed (infiniteSplitComponent H : Set (InfinitePoints K H)) := by
  rw [infiniteSplitComponent_def, Subgroup.coe_comap]
  exact (isClosed_splitComponent H).preimage continuous_infiniteEmbed

variable (H) in
/-- **The Harish-Chandra map embeds the split component of `G(K_∞)` as a closed subgroup of
`a_G`**, for every affine group `G` of finite type over `K`. -/
theorem isClosedEmbedding_harishChandra_infiniteSplitComponent :
    IsClosedEmbedding fun a : infiniteSplitComponent H ↦
      harishChandra K H (infiniteEmbed (𝓞 K) K H a) := by
  have h : IsClosedEmbedding fun a : infiniteSplitComponent H ↦
      (⟨infiniteEmbed (𝓞 K) K H a, mem_infiniteSplitComponent_iff.1 a.property⟩ :
        splitComponent H) := by
    refine ⟨(isEmbedding_infiniteEmbed.comp .subtypeVal).codRestrict _ _, ?_⟩
    rw [Function.Surjective.range_eq fun x ↦
      ⟨⟨_, infiniteProjection_mem_infiniteSplitComponent x.property⟩,
        Subtype.ext (infiniteEmbed_infiniteProjection_of_mem_splitComponent x.property)⟩]
    exact isClosed_univ
  exact (isClosedEmbedding_harishChandra_splitComponent H).comp h

variable (H) in
/-- The split component of `G(K_∞)` meets `G(𝔸_K)^1` trivially. -/
theorem infiniteSplitComponent_inf_comap_normOne :
    infiniteSplitComponent H ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H) = ⊥ := by
  rw [infiniteSplitComponent_def, ← Subgroup.comap_inf, splitComponent_inf_normOne,
    MonoidHom.comap_bot,
    (MonoidHom.ker_eq_bot_iff _).2 infiniteEmbed_injective]

variable (H) in
/-- **A group without rational characters has trivial split component.** -/
theorem infiniteSplitComponent_eq_bot [Subsingleton (GroupLike K H)] :
    infiniteSplitComponent H = ⊥ := by
  simpa [normOne_eq_top] using infiniteSplitComponent_inf_comap_normOne H

/-! ### The projection to the split component -/

variable (hH : reductiveCommHopfAlgProperty K H)

/-- For a connected reductive group `G`, the **projection `G(K_∞) → A_G(ℝ)^0`** along
`G(K_∞) ∩ G(𝔸_K)^1`: the restriction of `TauCeti.AdelicPoints.splitComponentProj`. It sends `y` to
the element of the split component at which the Harish-Chandra map takes the value `H_G(y, 1)`. -/
def infiniteSplitComponentProj : InfinitePoints K H →ₜ* infiniteSplitComponent H where
  toMonoidHom := ((infiniteProjection (𝓞 K) K H).comp <| (splitComponent H).subtype.comp <|
      (splitComponentProj hH : AdelicPoints (𝓞 K) K H →* _).comp
        (infiniteEmbed (𝓞 K) K H)).codRestrict _
    fun y ↦ infiniteProjection_mem_infiniteSplitComponent
      (splitComponentProj hH (infiniteEmbed (𝓞 K) K H y)).property
  continuous_toFun := (continuous_infiniteProjection.comp <| continuous_subtypeVal.comp <|
    (splitComponentProj hH).continuous.comp continuous_infiniteEmbed).subtype_mk _

/-- The projection of `y` to the split component of `G(K_∞)` is the infinite component of the
projection of `(y, 1)` to the split component of `G(𝔸_K)`. -/
theorem coe_infiniteSplitComponentProj_apply (y : InfinitePoints K H) :
    (infiniteSplitComponentProj hH y : InfinitePoints K H) =
      infiniteProjection (𝓞 K) K H (splitComponentProj hH (infiniteEmbed (𝓞 K) K H y)) :=
  (rfl)

/-- As an adelic point, the projection of `y` to the split component of `G(K_∞)` is the projection
of `(y, 1)` to the split component of `G(𝔸_K)`. -/
@[simp]
theorem infiniteEmbed_infiniteSplitComponentProj (y : InfinitePoints K H) :
    infiniteEmbed (𝓞 K) K H (infiniteSplitComponentProj hH y) =
      splitComponentProj hH (infiniteEmbed (𝓞 K) K H y) := by
  rw [coe_infiniteSplitComponentProj_apply,
    infiniteEmbed_infiniteProjection_of_mem_splitComponent (Subtype.property _)]

/-- The projection to the split component is the identity on the split component. -/
@[simp]
theorem infiniteSplitComponentProj_coe (a : infiniteSplitComponent H) :
    infiniteSplitComponentProj hH a = a :=
  Subtype.ext <| infiniteEmbed_injective (R := 𝓞 K) <| by
    rw [infiniteEmbed_infiniteSplitComponentProj]
    exact congrArg Subtype.val (splitComponentProj_coe hH ⟨_, a.property⟩)

/-- The kernel of the projection to the split component is `G(K_∞) ∩ G(𝔸_K)^1`. -/
@[simp]
theorem infiniteSplitComponentProj_eq_one_iff {y : InfinitePoints K H} :
    infiniteSplitComponentProj hH y = 1 ↔ infiniteEmbed (𝓞 K) K H y ∈ normOne K H := by
  rw [← splitComponentProj_eq_one_iff hH,
    ← OneMemClass.coe_eq_one (x := splitComponentProj hH _),
    ← infiniteEmbed_infiniteSplitComponentProj, map_eq_one_iff _ infiniteEmbed_injective,
    OneMemClass.coe_eq_one]

/-- The kernel of the projection to the split component is `G(K_∞) ∩ G(𝔸_K)^1`. -/
@[simp]
theorem ker_infiniteSplitComponentProj :
    (infiniteSplitComponentProj hH : InfinitePoints K H →* infiniteSplitComponent H).ker =
      (normOne K H).comap (infiniteEmbed (𝓞 K) K H) :=
  Subgroup.ext fun _ ↦ infiniteSplitComponentProj_eq_one_iff hH

end TauCeti.AdelicPoints

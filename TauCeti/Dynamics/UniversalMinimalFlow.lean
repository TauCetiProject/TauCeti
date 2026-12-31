/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Minimal
public import TauCeti.GroupTheory.ExtremelyAmenable.Basic
import Mathlib.Topology.ExtendFrom

/-!
# Universal minimal flows

A *flow* of a topological group `G` is a continuous action of `G` on a nonempty compact Hausdorff
space, and a flow is *minimal* when all its orbits are dense. A *universal minimal flow* is a
minimal flow that maps onto every minimal flow by a continuous equivariant map.

The main result is a way to find one. Let `x₀` be a point with dense orbit in a space `X`, let `S`
be a subgroup of `G`, and let `y₀` be a point of a flow `Y` that is fixed by `S`. We ask when
`g • x₀ ↦ g • y₀` extends to a continuous map `X → Y`. This holds if two elements `g`, `h` of `G`
for which `g • x₀` and `h • x₀` are close to a common point of `X` satisfy `h ∈ V g S`, for a
prescribed neighbourhood `V` of `1`. If `S` is the stabilizer of `x₀`, this condition implies that
the inverse `g • x₀ ↦ g S` of the orbit map, from the orbit with the topology induced by `X` to
`G ⧸ S`, is continuous. If `S` is extremely amenable, every flow has a point fixed by `S`, so `X`
maps to every flow.

## Main definitions

* `TauCeti.IsUniversalMinimalFlow G X`: `X` is a universal minimal flow of `G`.

## Main results

* `TauCeti.IsUniversalMinimalFlow.of_forall_exists_continuous`: a minimal flow with a continuous
  equivariant map to every minimal flow is universal; such maps are automatically surjective.
* `TauCeti.IsUniversalMinimalFlow.of_continuousMulEquiv`: universal minimal flows are carried along
  isomorphisms of topological groups together with equivariant homeomorphisms.
* `TauCeti.exists_continuous_mulActionHom_of_forall_smul_eq`: the extension of the orbit map of a
  point fixed by a subgroup.
* `TauCeti.ExtremelyAmenable.exists_continuous_mulActionHom`: for an extremely amenable subgroup,
  the extension gives a continuous equivariant map to every flow.

## References

* A. S. Kechris, V. G. Pestov and S. Todorčević, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), §1 and Theorem 7.5.
-/

public section

open Filter Function MulAction Topology

universe u v

namespace TauCeti

/-- `X` is a **universal minimal flow** of the topological group `G`: the action on `X` is
continuous and minimal, `X` is nonempty, compact and Hausdorff, and `X` maps onto every other such
space in its universe by a continuous equivariant map. -/
structure IsUniversalMinimalFlow (G : Type u) (X : Type v) [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] : Prop where
  /-- A universal minimal flow is compact. -/
  compactSpace : CompactSpace X
  /-- A universal minimal flow is Hausdorff. -/
  t2Space : T2Space X
  /-- A universal minimal flow is nonempty. -/
  nonempty : Nonempty X
  /-- The action on a universal minimal flow is jointly continuous. -/
  continuousSMul : ContinuousSMul G X
  /-- The action on a universal minimal flow is minimal. -/
  isMinimal : IsMinimal G X
  /-- A universal minimal flow maps onto every minimal flow. -/
  exists_continuous_surjective (Y : Type v) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [Nonempty Y] [MulAction G Y] [ContinuousSMul G Y] [IsMinimal G Y] :
    ∃ π : X →[G] Y, Continuous π ∧ Surjective π

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A minimal flow is universal as soon as it has a continuous equivariant map to every minimal
flow, which need not be assumed surjective. -/
theorem IsUniversalMinimalFlow.of_forall_exists_continuous {X : Type v} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousSMul G X] [IsMinimal G X]
    (h : ∀ (Y : Type v) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
      [MulAction G Y] [ContinuousSMul G Y] [IsMinimal G Y], ∃ π : X →[G] Y, Continuous π) :
    IsUniversalMinimalFlow G X where
  compactSpace := inferInstance
  t2Space := inferInstance
  nonempty := inferInstance
  continuousSMul := inferInstance
  isMinimal := inferInstance
  exists_continuous_surjective Y _ _ _ _ _ _ _ := by
    obtain ⟨π, hπ⟩ := h Y
    -- the range of `π` is nonempty, closed and invariant
    refine ⟨π, hπ, Set.range_eq_univ.1 ((eq_empty_or_univ_of_smul_invariant_closed G
      (isCompact_range hπ).isClosed fun g => ?_).resolve_left (Set.range_nonempty π).ne_empty)⟩
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨g • x, map_smul π g x⟩

/-- **Universal minimal flows are invariant under isomorphism.** Let `φ : G ≃ₜ* G'` be an
isomorphism of topological groups and `ψ : X ≃ₜ X'` a homeomorphism with `ψ (g • x) = φ g • ψ x`.
If `X` is a universal minimal flow of `G`, then `X'` is a universal minimal flow of `G'`. -/
theorem IsUniversalMinimalFlow.of_continuousMulEquiv {G' : Type*} [Group G'] [TopologicalSpace G']
    {X X' : Type v} [TopologicalSpace X] [MulAction G X] [TopologicalSpace X'] [MulAction G' X']
    (hX : IsUniversalMinimalFlow G X) (φ : G ≃ₜ* G') (ψ : X ≃ₜ X')
    (hψ : ∀ g x, ψ (g • x) = φ g • ψ x) : IsUniversalMinimalFlow G' X' := by
  have := hX.compactSpace
  have := hX.t2Space
  have := hX.nonempty
  have := hX.continuousSMul
  have := hX.isMinimal
  -- the action of `G'` on `X'` is that of `G` on `X`, read through `φ` and `ψ`
  have hψ' (g : G') (x : X') : ψ.symm (g • x) = φ.symm g • ψ.symm x :=
    ψ.injective (by rw [hψ, ψ.apply_symm_apply, φ.apply_symm_apply, ψ.apply_symm_apply])
  have : CompactSpace X' := ψ.compactSpace
  have : T2Space X' := ψ.t2Space
  have : Nonempty X' := .map ψ inferInstance
  have : ContinuousSMul G' X' := ⟨by
    have h : Continuous fun p : G' × X' => ψ (φ.symm p.1 • ψ.symm p.2) :=
      ψ.continuous.comp ((φ.symm.continuous.comp continuous_fst).smul
        (ψ.symm.continuous.comp continuous_snd))
    refine h.congr fun p => ?_
    rw [← hψ', ψ.apply_symm_apply]⟩
  have : IsMinimal G' X' := (isMinimal_iff_isClosed_smul_invariant G').2 fun s hs hinv => by
    -- `ψ ⁻¹' s` is closed and invariant under `G`
    rcases eq_empty_or_univ_of_smul_invariant_closed G (hs.preimage ψ.continuous) (fun g =>
      Set.smul_set_subset_iff.2 fun x hx => by
        rw [Set.mem_preimage, hψ]
        exact Set.smul_set_subset_iff.1 (hinv (φ g)) hx) with h | h
    · exact .inl (ψ.surjective.preimage_injective (h.trans Set.preimage_empty.symm))
    · exact .inr (ψ.surjective.preimage_injective (h.trans Set.preimage_univ.symm))
  refine .of_forall_exists_continuous fun Y _ _ _ _ _ _ _ => ?_
  -- `G` acts on `Y` through `φ`
  let _ : MulAction G Y := MulAction.compHom Y (φ : G →* G')
  have hY (g : G) (y : Y) : g • y = φ g • y := MulAction.compHom_smul_def _ g y
  have : ContinuousSMul G Y :=
    ⟨((φ.continuous.comp continuous_fst).smul continuous_snd).congr fun p => (hY p.1 p.2).symm⟩
  have : IsMinimal G Y := (isMinimal_iff_isClosed_smul_invariant G).2 fun s hs hinv =>
    eq_empty_or_univ_of_smul_invariant_closed G' hs fun g =>
      Set.smul_set_subset_iff.2 fun y hy => by
        simpa only [hY, φ.apply_symm_apply] using Set.smul_set_subset_iff.1 (hinv (φ.symm g)) hy
  obtain ⟨π, hπ, -⟩ := hX.exists_continuous_surjective Y
  refine ⟨⟨π ∘ ψ.symm, fun g x => ?_⟩, hπ.comp ψ.symm.continuous⟩
  simp only [Function.comp_apply, hψ', map_smul, hY, φ.apply_symm_apply, id]

/-- **Extension of orbit maps.** Let `x₀` have a dense orbit in `X`, and let `y₀` be a point of a
compact Hausdorff space `Y`, on which `G` acts continuously, that is fixed by a subgroup `S` of `G`.
Suppose that for each `x : X` and each neighbourhood `V` of `1` in `G`, any two `g`, `h` with
`g • x₀` and `h • x₀` close enough to `x` satisfy `h ∈ V g S`. Then some continuous equivariant map
from `X` to `Y` sends `x₀` to `y₀`. -/
theorem exists_continuous_mulActionHom_of_forall_smul_eq {S : Subgroup G} {X Y : Type*}
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y] {x₀ : X} {y₀ : Y}
    (hy₀ : ∀ s ∈ S, s • y₀ = y₀) (hx₀ : Dense (orbit G x₀))
    (hloc : ∀ (x : X), ∀ V ∈ 𝓝 (1 : G), ∃ N ∈ 𝓝 x, ∀ g h : G, g • x₀ ∈ N → h • x₀ ∈ N →
      ∃ v ∈ V, ∃ s ∈ S, h = v * g * s) :
    ∃ π : X →[G] Y, Continuous π ∧ π x₀ = y₀ := by
  -- if `g • x₀` and `h • x₀` are close to `x`, then `h • y₀` is close to any point `y` close to
  -- which `g • y₀` lies
  have key (x : X) (y : Y) (W : Set Y) (hW : W ∈ 𝓝 y) : ∃ N ∈ 𝓝 x, ∃ W' ∈ 𝓝 y, ∀ g h : G,
      g • x₀ ∈ N → h • x₀ ∈ N → g • y₀ ∈ W' → h • y₀ ∈ W := by
    have hc : Tendsto (fun p : G × Y => p.1 • p.2) (𝓝 1 ×ˢ 𝓝 y) (𝓝 y) := by
      simpa [nhds_prod_eq] using (continuous_smul (M := G) (X := Y)).tendsto (1, y)
    obtain ⟨V, hV, W', hW', hVW⟩ := mem_prod_iff.1 (hc hW)
    obtain ⟨N, hN, h⟩ := hloc x V hV
    refine ⟨N, hN, W', hW', fun g k hg hk hgy => ?_⟩
    obtain ⟨v, hv, s, hs, rfl⟩ := h g k hg hk
    rw [mul_smul, mul_smul, hy₀ s hs]
    exact hVW (Set.mk_mem_prod hv hgy)
  -- so `g • y₀` converges as `g • x₀` tends to `x`
  have hlim (x : X) : ∃ y, Tendsto (fun g : G => g • y₀) (comap (· • x₀) (𝓝 x)) (𝓝 y) := by
    have : (comap (fun g : G => g • x₀) (𝓝 x)).NeBot :=
      comap_neBot fun N hN => by
        obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hx₀.inter_nhds_nonempty hN
        exact ⟨g, hg⟩
    obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map (fun g : G => g • y₀)
      (comap (· • x₀) (𝓝 x)))
    refine ⟨y, fun W hW => ?_⟩
    obtain ⟨N, hN, W', hW', h⟩ := key x y W hW
    obtain ⟨_, hgW, g, hg, rfl⟩ := clusterPt_iff_nonempty.1 hy hW'
      (image_mem_map (preimage_mem_comap hN))
    exact mem_map.2 (mem_of_superset (preimage_mem_comap hN) fun k hk => h g k hg hk hgW)
  choose f hf using hlim
  have hf₀ (g : G) : f (g • x₀) = g • y₀ :=
    (tendsto_nhds_unique (tendsto_pure_nhds _ g)
      ((hf (g • x₀)).mono_left (map_le_iff_le_comap.1 (pure_le_nhds (g • x₀))))).symm
  have hf' (x : X) : Tendsto f (𝓝[orbit G x₀] x) (𝓝 (f x)) := by
    rw [nhdsWithin, orbit, ← map_comap, tendsto_map'_iff]
    exact (hf x).congr fun g => (hf₀ g).symm
  have hcont : Continuous f :=
    (continuous_extendFrom hx₀ fun x => ⟨f x, hf' x⟩).congr fun x => extendFrom_eq (hx₀ x) (hf' x)
  have hsmul (g : G) : (fun x => f (g • x)) = fun x => g • f x :=
    Continuous.ext_on hx₀ (by fun_prop) (by fun_prop) <| by
      rintro _ ⟨k, rfl⟩
      simp only [← mul_smul, hf₀]
  let π : X →[G] Y := ⟨f, fun g => congrFun (hsmul g)⟩
  -- by definition of `π`; Mathlib has no lemma for the coercion of `MulActionHom.mk`
  have hπ : ⇑π = f := rfl
  exact ⟨π, hπ ▸ hcont, by simpa [hπ] using hf₀ 1⟩

/-- **Maps from a dense orbit to every flow.** Let `x₀` have a dense orbit in `X`, and let `S` be an
extremely amenable subgroup of `G`. Suppose that for each `x : X` and each neighbourhood `V` of `1`
in `G`, any two `g`, `h` with `g • x₀` and `h • x₀` close enough to `x` satisfy `h ∈ V g S`. Then
`X` has a continuous equivariant map to every nonempty compact Hausdorff space on which `G` acts
continuously. It sends `x₀` to a point fixed by `S`. -/
theorem ExtremelyAmenable.exists_continuous_mulActionHom {S : Subgroup G}
    (hS : ExtremelyAmenable.{u, v} S) {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {x₀ : X} (hx₀ : Dense (orbit G x₀))
    (hloc : ∀ (x : X), ∀ V ∈ 𝓝 (1 : G), ∃ N ∈ 𝓝 x, ∀ g h : G, g • x₀ ∈ N → h • x₀ ∈ N →
      ∃ v ∈ V, ∃ s ∈ S, h = v * g * s)
    (Y : Type v) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y] [MulAction G Y]
    [ContinuousSMul G Y] :
    ∃ π : X →[G] Y, Continuous π ∧ ∀ s ∈ S, s • π x₀ = π x₀ := by
  obtain ⟨y₀, hy₀⟩ := hS.exists_forall_smul_eq Y
  have hy₀' (s : G) (hs : s ∈ S) : s • y₀ = y₀ := by simpa [Subgroup.smul_def] using hy₀ ⟨s, hs⟩
  obtain ⟨π, hπ, hπ₀⟩ := exists_continuous_mulActionHom_of_forall_smul_eq hy₀' hx₀ hloc
  exact ⟨π, hπ, by simpa only [hπ₀] using hy₀'⟩

end TauCeti

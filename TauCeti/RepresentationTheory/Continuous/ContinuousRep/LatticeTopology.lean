/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.Algebra.Module.LocalizedModule.BaseChange
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
public import TauCeti.Topology.Algebra.Module.LatticeTopology

/-!
# Continuous representations of compact monoids on localized modules

Let `ρ` be a jointly continuous representation of a compact monoid `G` on an `R`-module `M` with a
group topology, and `f : M → V` a localization of `M` at a submonoid `S` of `R`. Then `G` acts on
`V` by the localized operators, and this action is jointly continuous for the lattice topology
`TauCeti.latticeTopology S f` (`TauCeti.ContinuousRep.continuous_map_action_latticeTopology`).
No Hausdorff or finiteness hypothesis is needed on `M`. The motivating case is a Galois group `G`
acting continuously on an `ℓ`-adic cohomology group `M` with its inverse-limit topology, and its
action on the rational cohomology `ℚ_ℓ ⊗[ℤ_ℓ] M` (`TauCeti.ContinuousRep.latticeBaseChange`).

Compactness enters twice. Every open lattice `Ω` contains the `G`-stable lattice
`⋂_g g⁻¹ Ω` (`TauCeti.ContinuousRep.isOpenLattice_iInf_comap`): each orbit `G • m` is compact, so
it lies in one of the increasing open subgroups `f⁻¹(s⁻¹ Ω)`, and by the tube lemma the elements
`m` whose whole orbit stays in a given open submodule form an open submodule
(`TauCeti.ContinuousRep.isOpen_iInf_comap`). Joint
continuity at `(g₀, v₀)` then follows from the continuity of the orbit map of `v₀`, through that of
`M`.

## Main definitions

* `TauCeti.ContinuousRep.latticeBaseChange S K ρ`: the extension of scalars of `ρ` to a
  localization `K` of `R` at `S`, on `K ⊗[R] M` with the lattice topology.

## Main results

* `TauCeti.ContinuousRep.isOpen_iInf_comap`: for a compact monoid, the `G`-stable part of an open
  submodule is open.
* `TauCeti.ContinuousRep.isOpenLattice_iInf_comap`: the `G`-stable part of an open lattice is an
  open lattice.
* `TauCeti.ContinuousRep.continuous_map_action_latticeTopology`: the localized action is jointly
  continuous.
-/

public section

open Filter Topology TensorProduct

namespace TauCeti.ContinuousRep

/-- **The `G`-stable part of an open submodule is open.** For a jointly continuous representation
`ρ` of a compact monoid `G` on `M`, the `m` whose whole orbit lies in an open submodule `N` form an
open submodule, by the tube lemma. -/
theorem isOpen_iInf_comap {G A M : Type*} [Monoid G] [TopologicalSpace G] [CompactSpace G]
    [Ring A] [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (ρ : ContinuousRep G A M) {N : Submodule A M} (hN : IsOpen (N : Set M)) :
    IsOpen ((⨅ g, N.comap (ρ g) : Submodule A M) : Set M) := by
  obtain ⟨u, W, -, hW, hu, hW0, huW⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : M))) (hN.preimage ρ.continuous_action)
    (by rintro ⟨g, m⟩ ⟨-, rfl⟩; simp)
  exact (⨅ g, N.comap (ρ g)).toAddSubgroup.isOpen_of_mem_nhds (mem_of_superset
    (hW.mem_nhds (hW0 rfl)) fun m hm ↦ Submodule.mem_iInf _ |>.2 fun g ↦
      huW (Set.mk_mem_prod (hu (Set.mem_univ g)) hm))

variable {G R M V : Type*} [Monoid G] [TopologicalSpace G] [CompactSpace G] [CommRing R]
  (S : Submonoid R) [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [AddCommGroup V] [Module R V] (f : M →ₗ[R] V) [IsLocalizedModule S f]

/-- **The `G`-stable part of an open lattice is an open lattice.** For a jointly continuous
representation `ρ` of a compact monoid on `M`, the intersection of the preimages of an open
lattice `Ω` under the localized operators `IsLocalizedModule.map S f f (ρ g)` is again an open
lattice. -/
theorem isOpenLattice_iInf_comap (ρ : ContinuousRep G R M) {Ω : Submodule R V}
    (hΩ : IsOpenLattice S f Ω) :
    IsOpenLattice S f (⨅ g, Ω.comap (IsLocalizedModule.map S f f (ρ g))) where
  exists_smul_mem v := by
    -- the compact orbit of `m` lies in one of the increasing open sets `f⁻¹(s⁻¹ Ω)`
    obtain ⟨⟨m, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S f v
    let U : S → Set M := fun s ↦ {a | s • f a ∈ Ω}
    have hU (s : S) : IsOpen (U s) := by
      -- `U s` is the preimage under `f` of the open lattice `{v | s • v ∈ Ω} ⊇ Ω`
      have hle : Ω ≤ Ω.comap ((s : R) • LinearMap.id) := fun w hw ↦ Ω.smul_mem (s : R) hw
      convert (hΩ.mono hle).isOpen_preimage using 1
      ext a
      simp [U, Submonoid.smul_def]
    have hmono {s s' : S} {a : M} (ha : a ∈ U s) : a ∈ U (s' * s) := by
      change (s' * s) • f a ∈ Ω
      rw [mul_smul]
      exact Ω.smul_of_tower_mem s' ha
    obtain ⟨s, hs⟩ := (isCompact_range (ρ.continuous_orbit m)).elim_directed_cover U hU
      (fun a _ ↦ Set.mem_iUnion.2 (hΩ.exists_smul_mem (f a)))
      fun s s' ↦ ⟨s * s', fun _ ha ↦ mul_comm s s' ▸ hmono ha, fun _ ha ↦ hmono ha⟩
    refine ⟨s * t, Submodule.mem_iInf _ |>.2 fun g ↦ ?_⟩
    have hg : s • f (ρ g m) ∈ Ω := hs ⟨g, rfl⟩
    rw [Function.uncurry_apply_pair, Submodule.mem_comap, LinearMap.map_smul_of_tower,
      IsLocalizedModule.map_mk', mul_smul, IsLocalizedModule.mk'_cancel']
    exact hg
  isOpen_setOf_mk'_mem s := by
    -- the `m` whose orbit stays in the open submodule `{m | f m / s ∈ Ω}`
    have hset : {m | IsLocalizedModule.mk' f m s ∈
        ⨅ g, Ω.comap (IsLocalizedModule.map S f f (ρ g))} =
          ((⨅ g, (Ω.comap (IsLocalizedModule.mk'LinearMap f s)).comap (ρ g) : Submodule R M) :
            Set M) := by
      ext m
      simp [Submodule.mem_iInf]
    rw [hset]
    exact isOpen_iInf_comap ρ (hΩ.isOpen_comap_mk'LinearMap s)

/-- **The localized action of a compact monoid is jointly continuous.** For a jointly continuous
representation `ρ` of a compact monoid `G` on `M`, the action map `G × V → V` of the localized
operators `IsLocalizedModule.map S f f (ρ g)` is continuous for the lattice topology on `V`. -/
theorem continuous_map_action_latticeTopology (ρ : ContinuousRep G R M) :
    letI := latticeTopology S f
    Continuous fun p : G × V ↦ IsLocalizedModule.map S f f (ρ p.1) p.2 := by
  set σ : G → V →ₗ[R] V := fun g ↦ IsLocalizedModule.map S f f (ρ g)
  let _ := latticeTopology S f
  have := isTopologicalAddGroup_latticeTopology S f
  have hb := hasBasis_nhds_zero_latticeTopology S f
  refine continuous_iff_continuousAt.2 fun ⟨g₀, v₀⟩ ↦ ?_
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, hb.tendsto_right_iff]
  intro Ω hΩ
  -- the orbit map of `v₀ = f m / t` is the orbit map of `m`, followed by `m ↦ f m / t`
  obtain ⟨⟨m, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S f v₀
  simp only [Function.uncurry_apply_pair]
  have horbit : Continuous fun g ↦ σ g (IsLocalizedModule.mk' f m t) := by
    simp only [σ, IsLocalizedModule.map_mk']
    exact (continuous_mk'_latticeTopology S f t).comp (ρ.continuous_orbit m)
  have h₁ : ∀ᶠ g in 𝓝 g₀,
      σ g (IsLocalizedModule.mk' f m t) - σ g₀ (IsLocalizedModule.mk' f m t) ∈ Ω :=
    (tendsto_sub_nhds_zero_iff.2 (horbit.tendsto g₀)).eventually (hb.mem_of_mem hΩ)
  have h₂ : ∀ᶠ v in 𝓝 (IsLocalizedModule.mk' f m t),
      v - IsLocalizedModule.mk' f m t ∈ ⨅ g, Ω.comap (σ g) :=
    (tendsto_sub_nhds_zero_iff.2 tendsto_id).eventually
      (hb.mem_of_mem (isOpenLattice_iInf_comap S f ρ hΩ))
  filter_upwards [(h₁.prod_nhds h₂)] with ⟨g, v⟩ ⟨hg, hv⟩
  have hv' : σ g (v - IsLocalizedModule.mk' f m t) ∈ Ω := Submodule.mem_iInf _ |>.1 hv g
  rw [map_sub] at hv'
  simpa only [sub_add_sub_cancel, SetLike.mem_coe] using Ω.add_mem hv' hg

variable (K : Type*) [CommRing K] [Algebra R K] [IsLocalization S K]

/-- **Extension of scalars to a localization, with the lattice topology.** A jointly continuous
representation `ρ` of a compact monoid on `M` extends to the localization `K ⊗[R] M` of `M` at
`S`, a `K`-module with the lattice topology, by `Representation.baseChange`. For `R = ℤ_ℓ`,
`S` the powers of `ℓ` and `K = ℚ_ℓ` this is the rational representation `M[1/ℓ]`. -/
noncomputable def latticeBaseChange (ρ : ContinuousRep G R M) :
    @ContinuousRep G K (K ⊗[R] M) _ _ _ _ _ (latticeTopology S (TensorProduct.mk R K M 1)) :=
  @ContinuousRep.mk G K (K ⊗[R] M) _ _ _ _ _ (latticeTopology S (TensorProduct.mk R K M 1))
    (Representation.baseChange K ρ.toRepresentation)
    (by
      let _ := latticeTopology S (TensorProduct.mk R K M 1)
      refine (continuous_map_action_latticeTopology S (TensorProduct.mk R K M 1) ρ).congr
        fun p ↦ ?_
      -- the base-changed operators are the localized ones
      rw [Representation.baseChange_apply]
      exact (LinearMap.congr_fun (IsLocalization.restrictScalars_baseChange_eq_map S K (ρ p.1))
        p.2).symm)

/-- The underlying representation of `latticeBaseChange` is `Representation.baseChange`. -/
@[simp]
theorem toRepresentation_latticeBaseChange (ρ : ContinuousRep G R M) :
    letI := latticeTopology S (TensorProduct.mk R K M 1)
    (latticeBaseChange S K ρ).toRepresentation = Representation.baseChange K ρ.toRepresentation :=
  (rfl)

/-- The localized action is the base change of the original operators. -/
@[simp]
theorem latticeBaseChange_apply (ρ : ContinuousRep G R M) (g : G) :
    letI := latticeTopology S (TensorProduct.mk R K M 1)
    latticeBaseChange S K ρ g = (ρ g).baseChange K :=
  Representation.baseChange_apply (A := K) ρ.toRepresentation g

end TauCeti.ContinuousRep

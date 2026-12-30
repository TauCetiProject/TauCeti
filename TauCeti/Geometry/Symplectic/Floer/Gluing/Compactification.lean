/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OneDimensional
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Compactification
import TauCeti.Geometry.Manifold.Boundary.LocalModels
import TauCeti.Geometry.Symplectic.Floer.Gluing.End
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Chart

/-!
# The compactified one-dimensional moduli space

Let `(V, ω)` be a finite-dimensional symplectic vector space, let `H` be a one-periodic Hamiltonian
with nondegenerate one-periodic orbits in a compact set `K`, and let `x₀ ≠ x₁` be orbits between
which trajectories of the Floer equation break at most once. This file proves that, if there are
finitely many once-broken trajectories and all the trajectories involved are regular, the space of
connecting trajectories and once-broken trajectories from `x₀` to `x₁`, modulo translation
(`TauCeti.SymplecticForm.CompactifiedModuliSpace`), is a compact one-dimensional manifold with
boundary, and that its boundary consists of the once-broken trajectories
(`TauCeti.SymplecticForm.exists_chartedSpace_compactifiedModuliSpace_boundary_eq`).

* The connecting trajectories modulo translation form a one-dimensional manifold, by the implicit
  function theorem (`TauCeti.SymplecticForm.nonempty_chartedSpace_connectingModuliSpace`).
* Near a once-broken trajectory `b`, the connecting trajectories modulo translation are those
  obtained by gluing `b` with a parameter `R > R₀`, and each of them is obtained once
  (`TauCeti.SymplecticForm.exists_isOpenEmbedding_map_atTop_eq_breakingFilter`). So `b` and the
  trajectories near it form a half-open interval, with `b` as its endpoint `R = ∞`.
* The space is compact and Hausdorff, by the compactness of the space of trajectories up to
  breaking, the finiteness of the set of once-broken trajectories, and the uniqueness of broken
  limits (`TauCeti.SymplecticForm.compactSpace_compactifiedModuliSpace`,
  `TauCeti.SymplecticForm.t2Space_compactifiedModuliSpace`).

The trajectories obtained by gluing lie near the broken one, but not necessarily in the same compact
set. So all trajectories are assumed to lie in a compact set `K₀` of which the confining set `K` is
a neighbourhood. The manifold is topological: no smooth structure is constructed at the broken
trajectories.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the ends of the one-dimensional moduli spaces and `∂² = 0`.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 9, on the
  compactified spaces of trajectories as manifolds with boundary.
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

section Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x₁ : ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The glued trajectories are all the trajectories close to a broken one.** Let `H` and `J` be
smooth of period one in `t`, with a globally Lipschitz suspended Hamiltonian vector field, and let
`K` be a compact set on which `ω` tames `J` and in which all one-periodic orbits are nondegenerate.
Let `b` be a once-broken trajectory between orbits `x₀` and `x₁`, with intermediate orbit `y`.
Suppose that all connecting trajectories in `K` from `x₀` to `y`, and from `y` to `x₁`, take values
in a compact set `K₀` of which `K` is a neighbourhood and, for some `2 < q < ∞`, have linearized
operators on `W^{1,q}(ℝ × S¹, V)` which are onto with kernels of dimension one. Then there is an
open embedding of a ray `(R₀, ∞)` into the moduli space of connecting trajectories in `K` from `x₀`
to `x₁`, such that the sets containing the end of the ray are those containing all trajectories
close to `b`. -/
theorem exists_isOpenEmbedding_map_atTop_eq_breakingFilter (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    {K₀ : Set V} (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀) (b : ω.BrokenModuliSpace H J K x₀ x₁)
    (hreg : ∀ u v, ω.IsConnectingTrajectory H J K x₀ b.1 u →
      ω.IsConnectingTrajectory H J K b.1 x₁ v → ∀ w ∈ ({u, v} : Set (ℝ × ℝ → V)),
        (∀ z, w z ∈ K₀) ∧
        Surjective (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) w) ∧
        Module.finrank ℝ (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) w).ker = 1) :
    ∃ (R₀ : ℝ) (g : Ioi R₀ → ω.ConnectingModuliSpace H J K x₀ x₁),
      IsOpenEmbedding g ∧ map g atTop = breakingFilter b := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep b.2.1
  obtain ⟨v, hv⟩ := Quotient.exists_rep b.2.2
  have hub := isConnectingTrajectory_val u
  have hvb := isConnectingTrajectory_val v
  obtain ⟨hx, h₀, h₁⟩ := b.1.property
  obtain ⟨huK, hsu, hku⟩ := hreg _ _ hub hvb _ (mem_insert _ _)
  obtain ⟨hvK, hsv, hkv⟩ := hreg _ _ hub hvb _ (mem_insert_of_mem _ rfl)
  obtain ⟨R₀, G, -, hGo, hGu, hGv, -, hG⟩ :=
    exists_isOpenEmbedding_connectingModuliSpace hq hqt hH hHper hJ hJper hK hJt hL hnd hK₀ hK₀K
      hx₀ hx hx₁ { hub with mem := huK } { hvb with mem := hvK }
      (hub.exists_apply_ne_apply_zero h₀) (hvb.exists_apply_ne_apply_zero h₁) hsu hku hsv hkv
  refine ⟨R₀, _, hGo, le_antisymm
    (tendsto_mk_breakingFilter hu hv (tendsto_comp_val_Ioi_atTop.2 tendsto_id) hGu hGv) ?_⟩
  -- Conversely, a trajectory close to `b` is a translate of a glued one, far out on the ray.
  intro s hs
  obtain ⟨r, hr⟩ := mem_atTop_sets.1 (mem_map.1 hs)
  obtain ⟨U, hU, W, hW, ρ, hρ⟩ := hG r
  refine (mem_breakingFilter_iff hu hv).2 ⟨U, hU, W, hW, ρ, fun w R hR hwU hwW ↦ ?_⟩
  obtain ⟨R', hR', h⟩ := hρ w R hR hwU hwW
  exact h ▸ hr R' (Subtype.coe_le_coe.1 hR'.le)

/-- **The compactified one-dimensional moduli space is a compact one-manifold with boundary.** Let
`H` and `J` be smooth of period one in `t`, with a globally Lipschitz suspended Hamiltonian vector
field, and let `K` be a compact set on which `ω` tames `J` and in which all one-periodic orbits are
nondegenerate. Let `x₀ ≠ x₁` be orbits between which trajectories break at most once: some function
`μ` of loops increases by at least one along every nonstationary connecting trajectory in `K`
between orbits, and `μ x₁ < μ x₀ + 3`. Suppose that there are finitely many once-broken trajectories
in `K` from `x₀` to `x₁`, and that there is a compact set `K₀`, of which `K` is a neighbourhood, and
some `2 < q < ∞` such that

* every connecting trajectory in `K` from `x₀` to `x₁` lies in `K₀`, and its linearized operator on
  `W^{1,q}(ℝ × S¹, V)` is onto with kernel of dimension two;
* both members of every once-broken trajectory in `K` from `x₀` to `x₁` lie in `K₀`, and their
  linearized operators on `W^{1,q}(ℝ × S¹, V)` are onto with kernels of dimension one.

Then the space of connecting trajectories and once-broken trajectories in `K` from `x₀` to `x₁`,
modulo translation, is a compact Hausdorff space with an atlas modelled on the half-line, whose
boundary points are exactly the once-broken trajectories. The atlas is topological: no
compatibility of its charts is claimed. -/
theorem exists_chartedSpace_compactifiedModuliSpace_boundary_eq (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    (μ : (ℝ → V) → ℝ)
    (hμ : ∀ y₀ y₁ : ℝ → V, (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) →
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) →
      ∀ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
        μ y₀ + 1 ≤ μ y₁)
    (hμx : μ x₁ < μ x₀ + 3) [Finite (ω.BrokenModuliSpace H J K x₀ x₁)]
    {K₀ : Set V} (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hreg₁ : ∀ w, ω.IsConnectingTrajectory H J K x₀ x₁ w →
      (∀ z, w z ∈ K₀) ∧
      Surjective (ω.floerSobolevOperator q
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) w) ∧
      Module.finrank ℝ (ω.floerSobolevOperator q
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ H w.2) w).ker = 2)
    (hreg : ∀ x : ℝ → V, (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) →
      x₀ ≠ x → x ≠ x₁ → ∀ u v, ω.IsConnectingTrajectory H J K x₀ x u →
      ω.IsConnectingTrajectory H J K x x₁ v → ∀ w ∈ ({u, v} : Set (ℝ × ℝ → V)),
        (∀ z, w z ∈ K₀) ∧
        Surjective (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) w) ∧
        Module.finrank ℝ (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) w).ker = 1) :
    CompactSpace (ω.CompactifiedModuliSpace H J K x₀ x₁) ∧
    T2Space (ω.CompactifiedModuliSpace H J K x₀ x₁) ∧
    ∃ _ : ChartedSpace (EuclideanHalfSpace 1) (ω.CompactifiedModuliSpace H J K x₀ x₁),
      (𝓡∂ 1).boundary (ω.CompactifiedModuliSpace H J K x₀ x₁) = range AdjoinPoints.point := by
  have hT := t2Space_compactifiedModuliSpace (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hJper
    hK hJt hL hnd hx₀ hx₁ hne
  refine ⟨compactSpace_compactifiedModuliSpace hH hHper hJ hJper hK hJt hL hnd hx₀ hx₁ hne μ hμ hμx,
    hT, ?_⟩
  obtain ⟨_⟩ := nonempty_chartedSpace_connectingModuliSpace (d := 1) hq hqt hH hHper hJ hJper hK hJt
    hL hnd hx₀ hx₁ hne (fun w hw ↦ ⟨K₀, hK₀, hK₀K, (hreg₁ w hw).1⟩) fun w hw ↦ (hreg₁ w hw).2
  refine exists_chartedSpace_euclideanHalfSpace_one_boundary_eq
    (F := EuclideanSpace ℝ (Fin 1)) (by simp) ?_ ?_
  · rintro _ ⟨b, rfl⟩
    obtain ⟨hx, h₀, h₁⟩ := b.1.property
    obtain ⟨R₀, g, hg, hgb⟩ := exists_isOpenEmbedding_map_atTop_eq_breakingFilter hq hqt hH hHper hJ
      hJper hK hJt hL hnd hx₀ hx₁ hK₀ hK₀K b (hreg _ hx h₀ h₁)
    obtain ⟨S, hS, e, he⟩ := AdjoinPoints.exists_homeomorph_Ico_of_map_atTop_eq
      (N := breakingFilter) (fun _ ↦ interior_mem_breakingFilter) hg.continuous hg.injective hgb
    exact ⟨S, hS, 1, one_pos, e, he⟩
  · rintro (m | b) hb
    · exact AdjoinPoints.exists_nhds_homeomorph_of_chartedSpace m
    · exact (hb ⟨b, rfl⟩).elim

end Real

end TauCeti.SymplecticForm

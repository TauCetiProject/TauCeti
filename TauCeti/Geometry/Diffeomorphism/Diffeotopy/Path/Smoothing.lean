/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Path.Induction
import TauCeti.Topology.Homotopy.Path

/-!
# Smoothing paths from local isotopies

Let `G` be a topological group with a homomorphism `ι` to the group of `C^n` diffeomorphisms of
a manifold. Suppose a homotopy from the constant map at `1` to the inclusion of a neighbourhood
of `1` fixes `1` and, after applying `ι`, each point follows the time slices of a diffeotopy.
If `n ≤ ∞`, then any continuous path in `G` is homotopic with fixed endpoints to a path whose image
under `ι` is traced by a collared diffeotopy translated to the path's starting point.

The local interpolation gives a homotopy from a short path to the chosen path for its endpoint.
Path induction extends the replacement to all paths by collared concatenation. For a subgroup
`S` of the smooth diffeomorphisms of a compact manifold with the weak Whitney topology, use
`S.subtype` for the homomorphism and `le_rfl` for the regularity bound.

## Main declarations

* `MonoidHom.HasLocalIsotopy` expresses the existence of the relative homotopy with these traces.
* `MonoidHom.hasLocalIsotopy_iff` characterizes the predicate by this homotopy.
* `MonoidHom.HasLocalIsotopy.exists_path_homotopic_one` smooths paths from the identity.
* `MonoidHom.HasLocalIsotopy.exists_path_homotopic` smooths paths between arbitrary endpoints.
-/

public section

open TauCeti Topology
open scoped ContDiff

namespace MonoidHom

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {G : Type*} [Group G] [TopologicalSpace G]

/-- A homomorphism `ι` to a group of diffeomorphisms admits local isotopies if some neighbourhood
of `1` admits a homotopy from the constant map at `1` to its inclusion, fixing `1`, such that
applying `ι` to the trajectory of each point gives the time slices of a diffeotopy. -/
def HasLocalIsotopy (ι : G →* Diff J M n) : Prop :=
  ∃ W ∈ 𝓝 (1 : G),
    ∃ F : (ContinuousMap.const W (1 : G)).HomotopyRel (ContinuousMap.subtypeVal W) {g | g.val = 1},
      ∀ g, ∃ Φ : Diffeotopy J n M, ∀ t, ι (F (t, g)) = Φ.timeSlice t

/-- Characterization of local isotopies by a relative homotopy and its diffeotopy traces. -/
theorem hasLocalIsotopy_iff (ι : G →* Diff J M n) :
    ι.HasLocalIsotopy ↔
      ∃ W ∈ 𝓝 (1 : G),
        ∃ F : (ContinuousMap.const W (1 : G)).HomotopyRel
            (ContinuousMap.subtypeVal W) {g | g.val = 1},
          ∀ g, ∃ Φ : Diffeotopy J n M, ∀ t, ι (F (t, g)) = Φ.timeSlice t :=
  Iff.rfl

variable [IsTopologicalGroup G] {ι : G →* Diff J M n}

namespace HasLocalIsotopy

/-- Suppose `ι` has local isotopies and `n ≤ ∞` (finite or smooth regularity). Then every continuous
path from the identity in `G` is homotopic with fixed endpoints to a path whose image under `ι` is
traced by a collared diffeotopy. -/
theorem exists_path_homotopic_one (h : ι.HasLocalIsotopy) (hn : n ≤ ∞) {g : G} (γ : Path 1 g) :
    ∃ (Φ : Diffeotopy J n M) (p : Path 1 g),
      Φ.IsCollared ∧ (∀ t, ι (p t) = Φ.timeSlice t) ∧ γ.Homotopic p := by
  obtain ⟨W, hW, F, htrace⟩ := (ι.hasLocalIsotopy_iff).1 h
  refine Diffeotopy.exists_path_homotopic_of_nhds hn ι hW (fun q hq ↦ ?_) γ
  obtain ⟨p, hp, hqp⟩ := q.exists_homotopic_interpolation hq F
  obtain ⟨Φ, hΦ⟩ := htrace ⟨q 1, hq 1⟩
  exact ⟨Φ, p, fun t ↦ by rw [hp t, hΦ t], hqp⟩

/-- Suppose `ι` has local isotopies and `n ≤ ∞` (finite or smooth regularity). Then every continuous
path from `f` to `g` in `G` is homotopic with fixed endpoints to a path whose image under `ι` is
the left translate by `ι f` of a collared diffeotopy. The diffeotopy ends at `ι (f⁻¹ * g)`. -/
theorem exists_path_homotopic (h : ι.HasLocalIsotopy) (hn : n ≤ ∞) {f g : G} (γ : Path f g) :
    ∃ (Φ : Diffeotopy J n M) (p : Path f g), Φ.IsCollared ∧ Φ.final = ι (f⁻¹ * g) ∧
      (∀ t, ι (p t) = ι f * Φ.timeSlice t) ∧ γ.Homotopic p := by
  let γ₁ : Path (1 : G) (f⁻¹ * g) :=
    (γ.map (continuous_const_mul f⁻¹)).cast (inv_mul_cancel f).symm rfl
  obtain ⟨Φ, p, hΦ, hp, hh⟩ := h.exists_path_homotopic_one hn γ₁
  have hfg : f * (f⁻¹ * g) = g := mul_inv_cancel_left f g
  refine ⟨Φ, (p.map (continuous_const_mul f)).cast (mul_one f).symm hfg.symm, hΦ, ?_, ?_, ?_⟩
  · rw [Diffeotopy.final_def, ← hp 1, p.target]
  · intro t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, map_mul, hp]
  · refine Path.Homotopic.of_coe_eq ?_ ?_ (hh.map (ContinuousMap.mulLeft f))
    · funext t
      rw [Path.map_coe, Function.comp_apply, ContinuousMap.coe_mulLeft]
      simp only [γ₁, Path.cast_coe, Path.map_coe, Function.comp_apply, mul_inv_cancel_left]
    · rw [Path.cast_coe, Path.map_coe, Path.map_coe, ContinuousMap.coe_mulLeft]

end HasLocalIsotopy

end MonoidHom

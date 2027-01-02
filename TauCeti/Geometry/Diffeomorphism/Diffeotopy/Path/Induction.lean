/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Path
import TauCeti.Topology.Algebra.Group.PathInduction
import TauCeti.Topology.Homotopy.Path

/-!
# Replacing paths by diffeotopies via path induction

Let `G` be a topological group with a homomorphism to the group of `C^n` diffeomorphisms of a
manifold, with `n ≤ ∞` (finite or smooth regularity). If paths from the identity that stay in a
fixed neighbourhood of it can be replaced up to homotopy by paths traced by diffeotopies, then
so can all paths from the identity. For each short extension, right translation moves its start
to the identity, and collared concatenation combines the two diffeotopies after replacement.

## Main result

* `TauCeti.Diffeotopy.exists_path_homotopic_of_nhds` gives a collared diffeotopy from the local
  replacement hypothesis.

## References

* The induction is extracted from the [symplectic path-smoothing proof in Tau Ceti][symplectic]
  (Apache 2.0).

[symplectic]: https://github.com/TauCetiProject/TauCeti/blob/6b499472c3d0a85cfd01265ba898e62e04b82f77/TauCeti/Geometry/Symplectic/Flux/DiagonalChart/PathSmoothing.lean#L188-L212
-/

public section

namespace TauCeti.Diffeotopy

open Topology
open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For `n ≤ ∞` (finite or smooth regularity), suppose the paths from `1` staying in a neighbourhood
`W` are homotopic in `G`, with fixed endpoints, to paths whose images under `ι` are traced by
diffeotopies. Then any path from `1` in `G` is homotopic to such a path, and its diffeotopy can be
chosen stationary near both time ends. -/
theorem exists_path_homotopic_of_nhds (hn : n ≤ ∞) (ι : G →* Diff J M n)
    {W : Set G} (hW : W ∈ 𝓝 1)
    (hshort : ∀ {g : G} (q : Path 1 g), (∀ t, q t ∈ W) →
      ∃ (Ψ : Diffeotopy J n M) (p : Path 1 g),
        (∀ t, ι (p t) = Ψ.timeSlice t) ∧ q.Homotopic p)
    {g : G} (γ : Path 1 g) :
    ∃ (Φ : Diffeotopy J n M) (p : Path 1 g),
      Φ.IsCollared ∧ (∀ t, ι (p t) = Φ.timeSlice t) ∧ γ.Homotopic p := by
  refine path_induction_of_trans
    (P := fun {g} γ ↦ ∃ (Φ : Diffeotopy J n M) (p : Path (1 : G) g),
      Φ.IsCollared ∧ (∀ t, ι (p t) = Φ.timeSlice t) ∧ γ.Homotopic p)
    (fun hpq ⟨Φ, p, hΦ, hp, h⟩ ↦ ⟨Φ, p, hΦ, hp, hpq.symm.trans h⟩)
    (fun p hp ↦ ⟨refl J n M, p, isCollared_refl, fun t ↦ by
      rw [hp, timeSlice_refl, map_one, Diffeomorph.one_def], .refl p⟩)
    hW (fun {g g'} p q ⟨Φ, p', _, hp', hpp'⟩ hq ↦ ?_) γ
  let q₀ : Path (1 : G) (g' * g⁻¹) :=
    (q.map (continuous_mul_const g⁻¹)).cast (mul_inv_cancel g).symm rfl
  have hq₀ (t : unitInterval) : q₀ t = q t * g⁻¹ := by
    simp only [q₀, Path.cast_coe, Path.map_coe, Function.comp_apply]
  obtain ⟨Ψ, q', hq', hqq'⟩ := hshort q₀ (fun t ↦ by simpa only [hq₀] using hq t)
  obtain ⟨r, hr, hrh⟩ := exists_path_concat_homotopic hn ι hp' hq' (inv_mul_cancel_right g' g)
  refine ⟨Φ.concat Ψ hn, r, Φ.isCollared_concat Ψ hn, hr, (hpp'.hcomp ?_).trans hrh.symm⟩
  -- Translate the homotopy of the short extension back to the original starting point.
  refine Path.Homotopic.of_coe_eq ?_ ?_ (hqq'.map (ContinuousMap.mulRight g))
  · funext t
    rw [Path.map_coe, Function.comp_apply]
    simp only [ContinuousMap.coe_mulRight, hq₀, inv_mul_cancel_right]
  · rw [Path.cast_coe, Path.map_coe, Path.map_coe, ContinuousMap.coe_mulRight]

end TauCeti.Diffeotopy

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Energy.Limit
public import TauCeti.Analysis.SierpinskiGasket.Neighbors
import TauCeti.Analysis.SierpinskiGasket.LevelForm

/-!
# Energies of indicators of vertices of the Sierpiński gasket

The indicator of a vertex `x` of level `m` differs by `1` along each edge of level `m` at `x` and
is constant along the other edges, so its level-`m` energy is `(5/3)^m` times the number of
neighbours of `x` (`energy_single`). This is `2 (5/3)^m` at a corner of the gasket
(`energy_single_corner`) and `4 (5/3)^m` at every other vertex
(`energy_single_of_notMem_vertices_zero`).

Two consequences concern the theory of the energy `E(f) = lim E_m(f)`.

* The level energies of the indicator of a vertex tend to infinity, so its energy is infinite
  (`energyLimit_single`). No function continuous on the gasket agrees with it on the vertices
  (`not_exists_continuousOn_eqOn_single`). So a function on the vertices need not extend
  continuously to the gasket when its energy is not finite.
* Changing a function that follows the `(2/5, 2/5, 1/5)` rule from level `m` to level `m + 1` by
  `t` at one new vertex adds exactly `4 (5/3)^(m+1) t^2` to its level-`(m + 1)` energy
  (`energy_succ_add_single_of_rule`), because the function is harmonic there.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Corollary 6.14 and Theorem 7.4.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208.
-/

public section

open Set Filter Topology

namespace TauCeti.SierpinskiGasket

variable {m : ℕ} {x : Plane}

/-- The level-`m` energy of a multiple of the indicator of a point `x` is `(5/3)^m` times the
number of neighbours of `x`, times the square of the factor. Both sides vanish when `x` is not a
vertex of level `m`. -/
theorem energy_single (m : ℕ) (x : Plane) (t : ℝ) :
    energy m (Pi.single x t) = (5 / 3) ^ m * (neighbors m x).card * t ^ 2 := by
  classical
  have h : energy m (Pi.single x 1) = (5 / 3) ^ m * (neighbors m x).card := by
    by_cases hx : x ∈ vertices m
    · have hs : (fun y : vertices m ↦ (Pi.single x 1 : Plane → ℝ) y) = Pi.single ⟨x, hx⟩ 1 :=
        Function.update_comp_eq_of_injective' (0 : Plane → ℝ) Subtype.val_injective ⟨x, hx⟩ 1
      rw [← energyForm_self, energyForm_single_left_of_mem hx, hs, Matrix.mulVec_single_one,
        Matrix.col_apply, levelNetwork_laplacian, Matrix.smul_apply,
        SimpleGraph.lapMatrix_apply_self, degree_levelGraph, smul_eq_mul]
    · have hn : neighbors m x = ∅ :=
        Finset.eq_empty_of_forall_notMem fun _ hy ↦ hx (mem_vertices_of_mem_neighbors hy)
      rw [← energyForm_self, energyForm_single_left_of_notMem hx, hn, Finset.card_empty,
        Nat.cast_zero, mul_zero]
  rw [show (Pi.single x t : Plane → ℝ) = t • Pi.single x 1 by simp [← Pi.single_smul'],
    energy_smul, h]
  ring

/-- The level-`m` energy of `t` times the indicator of a corner of the gasket is
`2 (5/3)^m t^2`. -/
@[simp]
theorem energy_single_corner (m : ℕ) (i : Fin 3) (t : ℝ) :
    energy m (Pi.single (corner i) t) = 2 * (5 / 3) ^ m * t ^ 2 := by
  rw [energy_single, card_neighbors_corner]
  push_cast
  ring

/-- The level-`m` energy of `t` times the indicator of a vertex of level `m` other than the
corners is `4 (5/3)^m t^2`. -/
theorem energy_single_of_notMem_vertices_zero (hx : x ∈ vertices m) (hx₀ : x ∉ vertices 0)
    (t : ℝ) : energy m (Pi.single x t) = 4 * (5 / 3) ^ m * t ^ 2 := by
  rw [energy_single, card_neighbors_of_notMem_vertices_zero hx hx₀]
  push_cast
  ring

/-- The level energies of a nonzero multiple of the indicator of a vertex tend to infinity. -/
theorem tendsto_energy_single (hx : x ∈ vertexSet) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun m ↦ energy m (Pi.single x t)) atTop atTop := by
  obtain ⟨n, hn⟩ := mem_vertexSet.1 hx
  have hlim : Tendsto (fun m : ℕ ↦ (5 / 3 : ℝ) ^ m * (2 * t ^ 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ (eventually_atTop.2 ⟨n, fun m hm ↦ ?_⟩) hlim
  have hc : (2 : ℝ) ≤ (neighbors m x).card := by
    by_cases hx₀ : x ∈ vertices 0
    · obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hx₀
      simp [card_neighbors_corner]
    · rw [card_neighbors_of_notMem_vertices_zero (monotone_vertices hm hn) hx₀]
      norm_num
  simp only [energy_single, mul_assoc]
  gcongr

/-- **The indicator of a vertex has infinite energy.** -/
theorem energyLimit_single (hx : x ∈ vertexSet) {t : ℝ} (ht : t ≠ 0) :
    energyLimit (Pi.single x t) = ⊤ :=
  energyLimit_eq_top_of_tendsto (tendsto_energy_single hx ht)

/-- **The indicator of a vertex does not extend continuously to the gasket.** No function
continuous on an attractor of the Sierpiński system agrees on the vertices with a nonzero multiple
of the indicator of a vertex. -/
theorem not_exists_continuousOn_eqOn_single {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K)
    (hx : x ∈ vertexSet) {t : ℝ} (ht : t ≠ 0) :
    ¬∃ g : Plane → ℝ, ContinuousOn g K ∧ EqOn g (Pi.single x t) vertexSet := by
  rintro ⟨g, hg, hgx⟩
  -- Move `x` to a corner by restricting `g` to a cell; the vertices other than the corners are
  -- dense in the gasket, and `g` vanishes at their images.
  obtain ⟨n, hn⟩ := mem_vertexSet.1 hx
  obtain ⟨w, i, rfl⟩ := mem_vertices.1 hn
  set F := sierpinskiIFS.wordMap (List.ofFn w)
  have hF : ContinuousOn (g ∘ F) K :=
    hg.comp (sierpinskiIFS.lipschitzWith_wordMap _).continuous.continuousOn
      (sierpinskiIFS.mapsTo_wordMap hK.mapsTo _)
  have h0 : EqOn (g ∘ F) 0 (vertexSet \ (vertices 0 : Set Plane)) := fun y hy ↦ by
    have hne : F y ≠ F (corner i) := fun h ↦
      hy.2 (wordMap_injective _ h ▸ corner_mem_vertices 0 i)
    rw [Function.comp_apply, hgx (mapsTo_wordMap_vertexSet _ hy.1), Pi.single_eq_of_ne hne,
      Pi.zero_apply]
  have hK0 : EqOn (g ∘ F) 0 K :=
    h0.of_subset_closure hF continuousOn_const
      (subset_closure.trans (closure_vertexSet_sdiff_vertices_zero hK).subset)
      (closure_vertexSet_sdiff_vertices_zero hK).superset
  have hi := hK0 (corner_mem_of_isAttractor hK i)
  rw [Function.comp_apply, hgx hx, Pi.single_eq_same] at hi
  exact ht hi

/-- **The energy added by leaving the `(2/5, 2/5, 1/5)` rule at one vertex.** If `v` follows the
rule from level `m` to level `m + 1`, then adding `t` to its value at one vertex of level `m + 1`
outside level `m` gives a function of level-`(m + 1)` energy `E_m(v) + 4 (5/3)^(m+1) t^2`. In
particular this energy is larger than `E_m(v)` as soon as `t ≠ 0`. -/
theorem energy_succ_add_single_of_rule {v : Plane → ℝ}
    (hv : ∀ (w : Fin m → Fin 3) (i : Fin 3),
      v (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
        2 / 5 * (v (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) +
          v (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 2)))) +
        1 / 5 * v (sierpinskiIFS.wordMap (List.ofFn w) (corner i)))
    (hx₁ : x ∈ vertices (m + 1)) (hx : x ∉ vertices m) (t : ℝ) :
    energy (m + 1) (v + Pi.single x t) = energy m v + 4 * (5 / 3) ^ (m + 1) * t ^ 2 := by
  have hs : (Pi.single x t : Plane → ℝ) = t • Pi.single x 1 := by
    simp [← Pi.single_smul']
  have h0 : energyForm (m + 1) (Pi.single x t) v = 0 := by
    rw [hs, map_smul, LinearMap.smul_apply, energyForm_succ_of_rule hv,
      energyForm_single_left_of_notMem hx, smul_zero]
  rw [energy_add, ← energyForm_eq_sum_edges, energyForm_comm, h0, (energy_succ_eq_iff m v).2 hv,
    energy_single_of_notMem_vertices_zero hx₁ fun h ↦ hx (monotone_vertices (Nat.zero_le m) h)]
  ring

end TauCeti.SierpinskiGasket

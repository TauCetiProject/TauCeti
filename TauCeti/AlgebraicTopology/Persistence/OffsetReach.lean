/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.AlgebraicTopology.Persistence.Sublevel
public import TauCeti.Topology.MetricSpace.Reach
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Offsets below the reach

Let `K` be a subset of a proper real normed space, such as `ℝⁿ`. Below the reach of `K` every point
`x` has a unique nearest point `π x` in `K`, and `π` is continuous there
(`TauCeti.continuousOn_of_mem_nearestPoints`). Moving `x` along the segment towards `π x` decreases
its distance to `K` (`TauCeti.infDist_add_smul_sub_le_of_mem_nearestPoints`), so for
`0 ≤ a ≤ b` with `b` below the reach, the straight-line homotopy from the identity to `π` deforms
the offset `K^b = {x | d(x, K) ≤ b}` into `K ⊆ K^a` while keeping `K^a` inside `K^a`. Hence the
inclusion `K^a → K^b` is a homotopy equivalence, and it induces isomorphisms in singular homology
in every degree: the offset module of `K` is constant on `[0, reach K)`, with the homology of
`K = K^0` when `K` is closed (S. Y. Oudot, *Persistence Theory: From Quiver Representations to
Data Analysis*, AMS Mathematical Surveys and Monographs 209, 2015, Chapter 4, p. 72; H. Federer,
*Curvature measures*, Trans. Amer. Math. Soc. 93, 1959, Theorem 4.8).

## Main results

* `TauCeti.infDist_add_smul_sub_le_of_mem_nearestPoints`: the distance to `K` decreases linearly
  along the segment from `x` to a nearest point.
* `TauCeti.isIso_offsetModule_map_of_lt_reach`: for `0 ≤ a ≤ b` with `b` below the reach of `K`,
  the offset inclusion `K^a → K^b` induces isomorphisms in homology.
-/

public section

noncomputable section

open CategoryTheory Metric Set

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- Moving from `x` a fraction `t ∈ [0, 1]` of the way to a nearest point `y` of `K` multiplies
the distance to `K` by at most `1 - t`. -/
theorem infDist_add_smul_sub_le_of_mem_nearestPoints {x y : E} (hy : y ∈ nearestPoints K x)
    {t : ℝ} (ht : t ≤ 1) : infDist (x + t • (y - x)) K ≤ (1 - t) * infDist x K := by
  obtain ⟨hyK, hxy⟩ := mem_nearestPoints_iff.1 hy
  calc infDist (x + t • (y - x)) K ≤ dist (x + t • (y - x)) y := infDist_le_dist_of_mem hyK
    _ = (1 - t) * infDist x K := by
      rw [dist_eq_norm, show x + t • (y - x) - y = (1 - t) • (x - y) by module, norm_smul,
        Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hxy]

variable (R : Type) [Ring R]

/-- **Offsets below the reach** (Oudot, Chapter 4; Federer, Theorem 4.8). In a proper real normed
space, for `0 ≤ a ≤ b` with `b` below the reach of `K`, the inclusion of offsets
`K^a → K^b` induces isomorphisms in singular homology in every degree, with any coefficient ring:
the straight-line homotopy to the nearest-point map deforms `K^b` into `K` within `K^b`, keeping
`K^a` inside `K^a`. The reach is positive here, so `K` is closed and nonempty, and for `a = 0` the
offset `K^0` is `K`. -/
theorem isIso_offsetModule_map_of_lt_reach [ProperSpace E] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < reach K) (p : ℕ) :
    IsIso ((offsetModule R K p).map (homOfLE hab)) := by
  -- a selection of nearest points, which is the nearest-point map below the reach
  have hsel (x : E) : ∃ y, ENNReal.ofReal (infDist x K) < reach K → y ∈ nearestPoints K x := by
    by_cases hx : ENNReal.ofReal (infDist x K) < reach K
    · exact (existsUnique_mem_nearestPoints_of_lt_reach hx).exists.imp fun _ hy _ ↦ hy
    · exact ⟨x, fun h ↦ (hx h).elim⟩
  choose π hπ using hsel
  have hB (x : {x | infDist x K ≤ b}) : ENNReal.ofReal (infDist (x : E) K) < reach K :=
    (ENNReal.ofReal_le_ofReal x.property).trans_lt hb
  have hcont : Continuous fun x : {x | infDist x K ≤ b} ↦ π x :=
    ((continuousOn_of_mem_nearestPoints hπ).mono fun x hx ↦ hB ⟨x, hx⟩).domRestrict
  -- the straight-line homotopy from the identity to the nearest-point map
  set H : unitInterval × {x | infDist x K ≤ b} → E :=
    fun q ↦ (q.2 : E) + (q.1 : ℝ) • (π q.2 - q.2)
  have hH (q : unitInterval × {x | infDist x K ≤ b}) :
      infDist (H q) K ≤ (1 - (q.1 : ℝ)) * infDist (q.2 : E) K :=
    infDist_add_smul_sub_le_of_mem_nearestPoints (hπ _ (hB q.2)) q.1.property.2
  have hle (q : unitInterval × {x | infDist x K ≤ b}) : infDist (H q) K ≤ infDist (q.2 : E) K :=
    (hH q).trans (mul_le_of_le_one_left infDist_nonneg (by linarith [q.1.property.1]))
  have hHc : Continuous H := continuous_snd.subtypeVal.add (continuous_fst.subtypeVal.smul
    ((hcont.comp continuous_snd).sub continuous_snd.subtypeVal))
  -- at time `1` every point has reached `K ⊆ K^a`
  have h₁ (x : {x | infDist x K ≤ b}) : infDist (H (1, x)) K ≤ a :=
    ((hH (1, x)).trans_eq (by simp)).trans ha
  let e := ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction
    (sublevel_mono (fun x ↦ infDist x K) hab) H hHc (fun q ↦ (hle q).trans q.2.property)
    (fun x ↦ by simp [H]) h₁ fun t x hx ↦ (hle (t, x)).trans hx
  rw [offsetModule_eq_sublevelModule, sublevelModule_map]
  -- the inclusion of sublevels is the forward map of `e`
  have he : TopCat.ofHom e.toFun = TopCat.ofHom (sublevelInclusion _ a b hab) := by
    ext x
    simp only [TopCat.hom_ofHom, coe_sublevelInclusion_apply]
    exact ContinuousMap.HomotopyEquiv.coe_ofWeakDeformationRetraction_apply _ _ _ _ _ _ _ x
  have := (e.singularHomologyIso (ModuleCat.of R R) p).isIso_hom
  rwa [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom, he] at this

end TauCeti

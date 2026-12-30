/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import TauCeti.AlgebraicTopology.Persistence.Sublevel
public import TauCeti.Topology.MetricSpace.Reach
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Offsets below the reach

Let `K` be a subset of a proper real seminormed space, such as `ℝⁿ`. Below the reach of `K` every
point `x` has a unique nearest point `π x` in `K`, and `π` is continuous there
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

* `TauCeti.isIso_offsetModule_map_of_lt_reach`: for `0 ≤ a ≤ b` with `b` below the reach of `K`,
  the offset inclusion `K^a → K^b` induces isomorphisms in homology.
* `TauCeti.isIso_singularHomology_map_inclusion_offset_of_lt_reach`: the same for the inclusion
  `K → K^b`.
* `TauCeti.isIso_singularHomology_map_inclusion_of_lt_reach`: the general form, for the inclusion
  into `K^b` of a set `A ⊇ K` that is stable under moving towards the nearest points of `K`.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Metric Set

namespace TauCeti

variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
  (R : Type) [Ring R]

/-- **Deformation onto a set of positive reach.** In a proper real seminormed space, let `b` be
below the reach of `K`, and let `A` be a set with `K ⊆ A ⊆ K^b` that contains, with every point
`x`, the segment from `x` to its nearest point in `K`. Then the inclusion of `A` into the offset
`K^b` induces isomorphisms in singular homology in every degree, with any coefficient ring. -/
theorem isIso_singularHomology_map_inclusion_of_lt_reach [ProperSpace E] {A : Set E} {b : ℝ}
    (hKA : K ⊆ A) (hAb : A ⊆ {x | infDist x K ≤ b})
    (hA : ∀ x ∈ A, ∀ y ∈ nearestPoints K x, segment ℝ x y ⊆ A)
    (hb : ENNReal.ofReal b < reach K) (p : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (ContinuousMap.inclusion hAb))) := by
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
  have hle (q : unitInterval × {x | infDist x K ≤ b}) : infDist (H q) K ≤ infDist (q.2 : E) K :=
    (infDist_add_smul_sub_le_of_mem_nearestPoints (hπ _ (hB q.2)) q.1.property.2).trans
      (mul_le_of_le_one_left infDist_nonneg (by linarith [q.1.property.1]))
  have hHc : Continuous H := continuous_snd.subtypeVal.add (continuous_fst.subtypeVal.smul
    ((hcont.comp continuous_snd).sub continuous_snd.subtypeVal))
  let e := ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction
    hAb H hHc (fun q ↦ (hle q).trans q.2.property) (fun x ↦ by simp [H])
    (fun x ↦ hKA (by simpa [H] using nearestPoints_subset K _ (hπ _ (hB x))))
    fun t x hx ↦ hA _ hx _ (hπ _ (hB x)) (segment_eq_image' ℝ (x : E) _ ▸ ⟨t, t.property, rfl⟩)
  -- the inclusion is the forward map of `e`
  have he : TopCat.ofHom e.toFun = TopCat.ofHom (ContinuousMap.inclusion hAb) := by
    ext x
    exact ContinuousMap.HomotopyEquiv.coe_ofWeakDeformationRetraction_apply _ _ _ _ _ _ _ x
  have := (e.singularHomologyIso (ModuleCat.of R R) p).isIso_hom
  rwa [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom, he] at this

/-- **Offsets below the reach** (Oudot, Chapter 4; Federer, Theorem 4.8). In a proper real
seminormed space, for `0 ≤ a ≤ b` with `b` below the reach of `K`, the inclusion of offsets
`K^a → K^b` induces isomorphisms in singular homology in every degree, with any coefficient ring.
The reach is positive here, so `K` is nonempty, and in a normed space it is closed, so that for
`a = 0` the offset `K^0` is `K`. -/
theorem isIso_offsetModule_map_of_lt_reach [ProperSpace E] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < reach K) (p : ℕ) :
    IsIso ((offsetModule R K p).map (homOfLE hab)) := by
  rw [offsetModule_eq_sublevelModule, sublevelModule_map, sublevelInclusion_eq_inclusion]
  refine isIso_singularHomology_map_inclusion_of_lt_reach R
    (fun x hx ↦ (infDist_zero_of_mem hx).trans_le ha) _ (fun x hx y hy ↦ ?_) hb p
  rw [segment_eq_image']
  rintro _ ⟨t, ht, rfl⟩
  exact ((infDist_add_smul_sub_le_of_mem_nearestPoints hy ht.2).trans
    (mul_le_of_le_one_left infDist_nonneg (by linarith [ht.1]))).trans hx

/-- In a proper real seminormed space, for `b` below the reach of `K`, the inclusion of `K` into its
offset `K^b` induces isomorphisms in singular homology in every degree, with any coefficient ring.
The inclusion exists exactly for `0 ≤ b`, since `K` is nonempty here. -/
theorem isIso_singularHomology_map_inclusion_offset_of_lt_reach [ProperSpace E] {b : ℝ}
    (hKb : K ⊆ {x | infDist x K ≤ b}) (hb : ENNReal.ofReal b < reach K) (p : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (ContinuousMap.inclusion hKb))) := by
  refine isIso_singularHomology_map_inclusion_of_lt_reach R subset_rfl _ (fun x hx y hy ↦ ?_) hb p
  -- a point of `K` is its own unique nearest point
  have hx0 : ENNReal.ofReal (infDist x K) < reach K := by
    exact (ENNReal.ofReal_le_ofReal (hKb hx)).trans_lt hb
  rw [(existsUnique_mem_nearestPoints_of_lt_reach hx0).unique hy (self_mem_nearestPoints hx),
    segment_same]
  exact singleton_subset_iff.2 hx

end TauCeti

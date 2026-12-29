/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.ChainDegree
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Convex
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible
import TauCeti.AlgebraicTopology.Singular.PuncturedPlane

/-!
# The degree of a `2`-chain jumps across the arcs of its boundary

Let `b` be an integral singular `2`-chain of an oriented surface `X` with boundary `∑ c(a) γ(a)`, a
finite combination of paths `γ(a)`. Off the paths `b` has a locally constant degree
(`TauCeti.HomologicalOrientation.chainDegree`). Crossing the path `γ(a)` from right to left, at a
point which no other path passes, changes the degree by `κ c(a)`, where `κ = ±1` depends only on the
orientations and not on the chain, the paths or the crossing
(`TauCeti.HomologicalOrientation.exists_units_chainDegree_sub_eq_of_isArcChart`). This is the
homological form of the statement that a domain on a surface has multiplicity `c(a)` higher on the
left of the arc `a` of its boundary than on the right.

A crossing is described by an oriented chart `j : ℂ → X` which carries the segment `[-1, 1]` of the
real axis onto a part of the path, the upper half plane to its left and the lower half plane to its
right (`TauCeti.IsArcChart`).

## The argument

In the plane there is a singular chain `T`, the upper half disc, bounded by the segment `[-1, 1]`
and the upper half of the unit circle. It has degree `0` at `-i / 2`, and at `i / 2` it has the
degree of the full disc, which is `κ = ±1` because the unit circle generates the homology of the
punctured plane (`TauCeti.exists_sub_zsmul_pathChain_puncturedUnitCircleLoop_mem_boundaries₁`).
If the boundary of `b` contains the segment `j [-1, 1]` with coefficient `c`, then the boundary of
`b - c j_*(T)` misses the segment from `j (-i / 2)` to `j (i / 2)`, so this chain has the same
degree at both ends (`TauCeti.HomologicalOrientation.exists_units_chainDegree_sub_eq`).

The sign is not computed: it is `1` when the orientation of `ℂ` is the one that the boundary of the
standard disc determines, and `-1` for the opposite orientation. The charts across arcs refer to the
canonical orientation of `ℂ`, given by the basis `(1, i)`
(`TauCeti.complexHomologicalOrientation`), so left and right are determined by the orientation of
the surface.

## Main definitions

* `TauCeti.IsArcChart`: an oriented chart across an arc, with given sets on its two sides.

## Main results

* `TauCeti.HomologicalOrientation.exists_units_chainDegree_sub_eq`: the jump of the degree when the
  boundary contains the segment `j [-1, 1]` with coefficient `c`.
* `TauCeti.HomologicalOrientation.exists_units_chainDegree_sub_eq_of_isArcChart`: the jump of the
  degree across one arc of a boundary made of finitely many arcs.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.3.
-/

public section

noncomputable section

open CategoryTheory Complex Module Set TauCeti.HurewiczOne Topology unitInterval

namespace TauCeti

variable {X : Type} [TopologicalSpace X]

/-! ### The model crossing in the plane -/

/-- The segment `[-1, 1]` of the real axis, in real coordinates. -/
private theorem segment_neg_one_one_apply (t : I) :
    Path.segment (-1 : ℂ) 1 t = ((2 * (t : ℝ) - 1 : ℝ) : ℂ) := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_module', real_smul]
  push_cast
  ring

/-- The map `r ↦ exp (π i r)` of the line onto the unit circle. -/
private def halfTurn : C(ℝ, ({0}ᶜ : Set ℂ)) :=
  ⟨fun r ↦ ⟨exp (Real.pi * r * Complex.I), exp_ne_zero _⟩, by fun_prop⟩

/-- The path `t ↦ a + t` of the line. -/
private def unitPath (a : ℝ) : C(I, ℝ) := ⟨fun t ↦ a + t, by fun_prop⟩

/-- The upper half `t ↦ exp (π i t)` of the unit circle, from `1` to `-1`. -/
private def upperArc : C(I, ({0}ᶜ : Set ℂ)) := halfTurn.comp (unitPath 0)

/-- The lower half `t ↦ exp (π i (1 + t))` of the unit circle, from `-1` to `1`. -/
private def lowerArc : C(I, ({0}ᶜ : Set ℂ)) := halfTurn.comp (unitPath 1)

/-- The part of the unit circle between the times `x = a / 2` and `y = (a + 1) / 2` is the half turn
from `exp (π i a)`. -/
private theorem puncturedUnitCircleLoop_subpath_eq {x y : I} {a : ℝ} (hx : (x : ℝ) = a / 2)
    (hy : (y : ℝ) = (a + 1) / 2) :
    (puncturedUnitCircleLoop.subpath x y).toContinuousMap = halfTurn.comp (unitPath a) := by
  refine ContinuousMap.ext fun t ↦ Subtype.ext ?_
  simp only [Path.subpath, ContinuousMap.coe_mk, Function.comp_apply,
    coe_puncturedUnitCircleLoop_apply, unitCircleLoop_apply, unitCircle_def, circleMap,
    Icc.coe_convexComb, halfTurn, unitPath, ContinuousMap.comp_apply, hx, hy]
  push_cast
  ring_nf

/-- The two halves of the unit circle add up to the circle, modulo boundaries. -/
private theorem pathChain_puncturedUnitCircleLoop_sub_mem_boundaries₁ :
    pathChain ℤ (X := TopCat.of ({0}ᶜ : Set ℂ)) puncturedUnitCircleLoop.toContinuousMap -
      (pathChain ℤ (X := TopCat.of ({0}ᶜ : Set ℂ)) upperArc +
        pathChain ℤ (X := TopCat.of ({0}ᶜ : Set ℂ)) lowerArc) ∈
      boundaries₁ ℤ (TopCat.of ({0}ᶜ : Set ℂ)) := by
  -- Cut the unit circle at `-1`, the point at time `1 / 2`.
  let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hup : (puncturedUnitCircleLoop.subpath 0 h).toContinuousMap = upperArc :=
    puncturedUnitCircleLoop_subpath_eq (by simp) (by simp [h])
  have hlow : (puncturedUnitCircleLoop.subpath h 1).toContinuousMap = lowerArc :=
    puncturedUnitCircleLoop_subpath_eq (by simp [h]) (by norm_num)
  have hall : (puncturedUnitCircleLoop.subpath 0 1).toContinuousMap =
      puncturedUnitCircleLoop.toContinuousMap :=
    ContinuousMap.ext fun t ↦ by simp
  have := neg_mem (pathChain_subpath_add_sub_mem_boundaries₁ ℤ (X := TopCat.of ({0}ᶜ : Set ℂ))
    puncturedUnitCircleLoop 0 h 1)
  rwa [hup, hlow, hall, neg_sub] at this

/-- The half turn from `exp (π i a)` along the unit circle, as a path in the plane. -/
private def planeArc (a : ℝ) : C(I, ℂ) :=
  (ContinuousMap.subtypeVal ({0}ᶜ : Set ℂ)).comp (halfTurn.comp (unitPath a))

private theorem subtypeVal_comp_upperArc :
    (ContinuousMap.subtypeVal ({0}ᶜ : Set ℂ)).comp upperArc = planeArc 0 := by
  rw [upperArc, planeArc]

private theorem subtypeVal_comp_lowerArc :
    (ContinuousMap.subtypeVal ({0}ᶜ : Set ℂ)).comp lowerArc = planeArc 1 := by
  rw [lowerArc, planeArc]

private theorem planeArc_apply (a : ℝ) (t : I) :
    planeArc a t = exp ((Real.pi * (a + t) : ℝ) * Complex.I) := by
  simp [planeArc, halfTurn, unitPath]

/-- The upper half circle lies in the closed upper half plane. -/
private theorem planeArc_zero_im_nonneg (t : I) : 0 ≤ (planeArc 0 t).im := by
  rw [planeArc_apply, exp_ofReal_mul_I_im, zero_add]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg t.property.1)
    (mul_le_of_le_one_right Real.pi_nonneg t.property.2)

/-- The lower half circle is the upper half circle turned by `π`. -/
private theorem planeArc_one_im (t : I) : (planeArc 1 t).im = -(planeArc 0 t).im := by
  rw [planeArc_apply, planeArc_apply, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, zero_add, mul_add,
    mul_one, add_comm, Real.sin_add_pi]

private theorem pathChain_planeArc_mem_sphere (a : ℝ) :
    pathChain ℤ (X := TopCat.of ℂ) (planeArc a) ∈ singularChainsIn ℤ (Metric.sphere (0 : ℂ) 1) 1 :=
  pathChain_mem_singularChainsIn _ fun t ↦ by
    rw [mem_sphere_zero_iff_norm, planeArc_apply, norm_exp_ofReal_mul_I]

/-- The upper half disc: a chain of the closed upper half plane bounded by the segment `[-1, 1]` and
the upper half circle. -/
private theorem exists_upperHalfDisc :
    ∃ T ∈ singularChainsIn ℤ {z : ℂ | 0 ≤ z.im} 2,
      ((singularChains ℤ).obj (TopCat.of ℂ)).d 2 1 T =
        pathChain ℤ (X := TopCat.of ℂ) (Path.segment (-1 : ℂ) 1).toContinuousMap +
          pathChain ℤ (X := TopCat.of ℂ) (planeArc 0) := by
  have : ContractibleSpace {z : ℂ | 0 ≤ z.im} :=
    (convex_halfSpace_im_ge 0).contractibleSpace ⟨0, by simp⟩
  refine exists_mem_singularChainsIn_d_eq (add_mem
    (pathChain_mem_singularChainsIn _ fun t ↦ ?_)
    (pathChain_mem_singularChainsIn _ planeArc_zero_im_nonneg)) ?_
  · exact (congrArg im (segment_neg_one_one_apply t)).ge.trans' (by simp)
  · rw [map_add, singularChains_d_pathChain, singularChains_d_pathChain]
    simp only [planeArc_apply]
    norm_num

/-- The lower half disc: a chain of the closed lower half plane bounded by the lower half circle and
the reversed segment `[-1, 1]`. -/
private theorem exists_lowerHalfDisc :
    ∃ T ∈ singularChainsIn ℤ {z : ℂ | z.im ≤ 0} 2,
      ((singularChains ℤ).obj (TopCat.of ℂ)).d 2 1 T =
        pathChain ℤ (X := TopCat.of ℂ) (planeArc 1) -
          pathChain ℤ (X := TopCat.of ℂ) (Path.segment (-1 : ℂ) 1).toContinuousMap := by
  have : ContractibleSpace {z : ℂ | z.im ≤ 0} :=
    (convex_halfSpace_im_le 0).contractibleSpace ⟨0, by simp⟩
  refine exists_mem_singularChainsIn_d_eq (sub_mem
    (pathChain_mem_singularChainsIn _ fun t ↦
      (planeArc_one_im t).trans_le (neg_nonpos.2 (planeArc_zero_im_nonneg t)))
    (pathChain_mem_singularChainsIn _ fun t ↦ ?_)) ?_
  · exact (congrArg im (segment_neg_one_one_apply t)).trans_le (by simp)
  · rw [map_sub, singularChains_d_pathChain, singularChains_d_pathChain]
    have h : exp ((Real.pi * (1 + 1) : ℝ) * Complex.I) = 1 := by
      rw [← exp_two_pi_mul_I]; push_cast; ring_nf
    simp only [planeArc_apply, Icc.coe_one, h]
    norm_num

/-- A chain of the plane bounded by the unit circle has degree `±1` at the origin, because the
circle generates the homology of the punctured plane. -/
private theorem isUnit_chainDegree_of_d_eq (o : HomologicalOrientation ℂ ℂ 2)
    {D : ((singularChains ℤ).obj (TopCat.of ℂ)).X 2}
    (hD : ((singularChains ℤ).obj (TopCat.of ℂ)).d 2 1 D =
      pathChain ℤ (X := TopCat.of ℂ) (planeArc 0) + pathChain ℤ (X := TopCat.of ℂ) (planeArc 1))
    (h : D ∈ singularRelativeCycles ℤ ({0}ᶜ : Set ℂ) 2) :
    IsUnit (o.chainDegree (n := 1) finrank_real_complex 0 ⟨D, h⟩) := by
  let ι : C(({0}ᶜ : Set ℂ), ℂ) := ContinuousMap.subtypeVal _
  obtain ⟨⟨b, hb⟩, hb1⟩ := o.chainDegree_surjective (n := 1) finrank_real_complex 0 1
  obtain ⟨a, ha⟩ := mem_singularChainsIn_iff.1 (mem_singularRelativeCycles_iff.1 hb)
  have hda : ((singularChains ℤ).obj (TopCat.of ({0}ᶜ : Set ℂ))).d 1 0 a = 0 := by
    refine singularChains_map_subtypeVal_f_injective _ 0 ?_
    rw [← HomologicalComplex.Hom.comm_apply, ha, map_zero, HomologicalComplex.d_comp_d_apply]
  -- Up to a boundary, `a` is a multiple of the circle.
  obtain ⟨m, hm⟩ := exists_sub_zsmul_pathChain_puncturedUnitCircleLoop_mem_boundaries₁ hda
  obtain ⟨w, hw⟩ : a - m • (pathChain ℤ (X := TopCat.of ({0}ᶜ : Set ℂ)) upperArc +
      pathChain ℤ (X := TopCat.of ({0}ᶜ : Set ℂ)) lowerArc) ∈
        boundaries₁ ℤ (TopCat.of ({0}ᶜ : Set ℂ)) := by
    convert add_mem hm (zsmul_mem pathChain_puncturedUnitCircleLoop_sub_mem_boundaries₁ m) using 1
    rw [zsmul_sub]
    abel
  have hcyc : ((singularChains ℤ).obj (TopCat.of ℂ)).d 2 1 (b - m • D -
      ((singularChains ℤ).map (TopCat.ofHom ι)).f 2 w) = 0 := by
    have hw' := congrArg (((singularChains ℤ).map (TopCat.ofHom ι)).f 1) hw
    rw [map_sub, ha, map_zsmul, map_add, singularChains_map_f_pathChain,
      singularChains_map_f_pathChain, ConcreteCategory.hom_ofHom, subtypeVal_comp_upperArc,
      subtypeVal_comp_lowerArc] at hw'
    rw [map_sub, map_sub, map_zsmul, hD, HomologicalComplex.Hom.comm_apply]
    exact sub_eq_zero.2 hw'.symm
  obtain ⟨v, hv⟩ := singularChains_exists_d_eq_of_d_eq_zero (k := ℤ) (TopCat.of ℂ) 1 _ hcyc
  -- So `b - m • D` is a boundary up to a chain off the origin, and has degree zero there.
  have hdeg : o.chainDegree (n := 1) finrank_real_complex 0
      ⟨b - m • D, sub_mem hb (zsmul_mem h m)⟩ = 0 :=
    (o.chainDegree_eq_zero_iff _ _).2 ⟨v, by
      rw [hv, sub_sub_cancel]
      exact mem_singularChainsIn_iff.2 ⟨w, rfl⟩⟩
  rw [o.chainDegree_sub_zsmul (n := 1) finrank_real_complex hb h, hb1, sub_eq_zero] at hdeg
  exact IsUnit.of_mul_eq_one_right _ hdeg.symm

/-- **The half disc.** There is a singular `2`-chain of `ℂ` supported in the closed upper half
plane with boundary the segment `[-1, 1]` of the real axis followed by a chain on the unit circle,
and its degree at `i / 2` is a unit. -/
private theorem exists_halfDisc (o : HomologicalOrientation ℂ ℂ 2) :
    ∃ T : ((singularChains ℤ).obj (TopCat.of ℂ)).X 2,
      T ∈ singularChainsIn ℤ {z : ℂ | 0 ≤ z.im} 2 ∧
      ((singularChains ℤ).obj (TopCat.of ℂ)).d 2 1 T -
        pathChain ℤ (X := TopCat.of ℂ) (Path.segment (-1 : ℂ) 1).toContinuousMap ∈
          singularChainsIn ℤ (Metric.sphere 0 1) 1 ∧
      ∀ h, IsUnit (o.chainDegree (n := 1) finrank_real_complex (Complex.I / 2) ⟨T, h⟩) := by
  -- The two half discs, with common edge the segment.
  obtain ⟨T, hT, hdT⟩ := exists_upperHalfDisc
  obtain ⟨T', hT', hdT'⟩ := exists_lowerHalfDisc
  refine ⟨T, hT, by
    rw [hdT, add_sub_cancel_left]; exact pathChain_planeArc_mem_sphere 0, fun h ↦ ?_⟩
  -- Their sum is a disc bounded by the unit circle.
  have hdD : ((singularChains ℤ).obj (TopCat.of ℂ)).d 2 1 (T + T') =
      pathChain ℤ (X := TopCat.of ℂ) (planeArc 0) +
        pathChain ℤ (X := TopCat.of ℂ) (planeArc 1) := by
    rw [map_add, hdT, hdT']
    abel
  have hD : T + T' ∈ singularRelativeCycles ℤ (Metric.sphere (0 : ℂ) 1) 2 :=
    mem_singularRelativeCycles_iff.2 (hdD ▸
      add_mem (pathChain_planeArc_mem_sphere 0) (pathChain_planeArc_mem_sphere 1))
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hI : Complex.I / 2 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by norm_num)
  have hoff : T + T' ∈ singularRelativeCycles ℤ ({0}ᶜ : Set ℂ) 2 :=
    singularRelativeCycles_mono (subset_compl_singleton_iff.2 (by simp)) 2 hD
  -- The lower half disc misses `i / 2`, so the disc and the upper half disc have the same degree.
  have hT'' : T' ∈ singularChainsIn ℤ ({Complex.I / 2}ᶜ : Set ℂ) 2 :=
    singularChainsIn_mono (subset_compl_singleton_iff.2 (by simp)) 2 hT'
  have hT''' := singularChainsIn_le_singularRelativeCycles _ 2 hT''
  have hsplit : (⟨T + T', singularRelativeCycles_mono (subset_compl_singleton_iff.2
      (Metric.sphere_disjoint_ball.symm.notMem_of_mem_left hI)) 2 hD⟩ :
        singularRelativeCycles ℤ ({Complex.I / 2}ᶜ : Set ℂ) 2) = ⟨T, h⟩ + ⟨T', hT'''⟩ :=
    Subtype.ext (Submodule.coe_add (⟨T, h⟩ : singularRelativeCycles ℤ _ 2) ⟨T', hT'''⟩).symm
  have h₁ : o.chainDegree (n := 1) finrank_real_complex (Complex.I / 2) ⟨T, h⟩ =
      o.chainDegree (n := 1) finrank_real_complex 0 ⟨T + T', hoff⟩ := by
    rw [← o.chainDegree_eq_of_isPreconnected (n := 1) finrank_real_complex Metric.isClosed_sphere
      (convex_ball (0 : ℂ) 1).isPreconnected Metric.sphere_disjoint_ball.symm hD hI h0, hsplit,
      map_add, o.chainDegree_eq_zero_of_mem_singularChainsIn finrank_real_complex ⟨T', hT'''⟩ hT'',
      add_zero]
  exact h₁ ▸ isUnit_chainDegree_of_d_eq o hdD hoff

/-- The points of the segment from `-i / 2` to `i / 2` lie inside the unit circle. -/
private theorem notMem_sphere_of_mem_segment {z : ℂ}
    (hz : z ∈ segment ℝ (-(Complex.I / 2)) (Complex.I / 2)) : z ∉ Metric.sphere (0 : ℂ) 1 := by
  have hI : ‖Complex.I / 2‖ < 1 := by norm_num
  have := (convex_ball (0 : ℂ) 1).segment_subset (mem_ball_zero_iff.2 (by rwa [norm_neg]))
    (mem_ball_zero_iff.2 hI) hz
  exact fun h ↦ (mem_sphere_zero_iff_norm.1 h).not_lt (mem_ball_zero_iff.1 this)

/-- A chain with the boundary of the half disc is a cycle relative to the complement of any point
of the segment from `-i / 2` to `i / 2` off the real axis. -/
private theorem halfDisc_mem_singularRelativeCycles {T : ((singularChains ℤ).obj (TopCat.of ℂ)).X 2}
    (hT : ((singularChains ℤ).obj (TopCat.of ℂ)).d 2 1 T -
      pathChain ℤ (X := TopCat.of ℂ) (Path.segment (-1 : ℂ) 1).toContinuousMap ∈
          singularChainsIn ℤ (Metric.sphere 0 1) 1)
    {z : ℂ} (hz : z.im ≠ 0) (hz' : z ∈ segment ℝ (-(Complex.I / 2)) (Complex.I / 2)) :
    T ∈ singularRelativeCycles ℤ ({z}ᶜ : Set ℂ) 2 := by
  rw [mem_singularRelativeCycles_iff, ← sub_add_cancel (((singularChains ℤ).obj _).d 2 1 T)
    (pathChain ℤ (X := TopCat.of ℂ) (Path.segment (-1 : ℂ) 1).toContinuousMap)]
  refine add_mem (singularChainsIn_mono (subset_compl_singleton_iff.2
    (notMem_sphere_of_mem_segment hz')) 1 hT) (pathChain_mem_singularChainsIn _ fun t h ↦ hz ?_)
  rw [← mem_singleton_iff.1 h]
  exact (congrArg im (segment_neg_one_one_apply t)).trans (ofReal_im _)

/-! ### Crossing an arc of an oriented surface -/

/-- Subtracting `c` copies of the image of the half disc removes the segment from the boundary. -/
private theorem sub_zsmul_map_mem_singularRelativeCycles (j : C(ℂ, X)) {A : Set X} {c : ℤ}
    {T : ((singularChains ℤ).obj (TopCat.of ℂ)).X 2}
    (hT : ((singularChains ℤ).obj (TopCat.of ℂ)).d 2 1 T -
      pathChain ℤ (X := TopCat.of ℂ) (Path.segment (-1 : ℂ) 1).toContinuousMap ∈
          singularChainsIn ℤ (Metric.sphere 0 1) 1)
    {b : ((singularChains ℤ).obj (TopCat.of X)).X 2}
    (hb : ((singularChains ℤ).obj (TopCat.of X)).d 2 1 b -
      c • pathChain ℤ (X := TopCat.of X) (j.comp (Path.segment (-1 : ℂ) 1).toContinuousMap) ∈
          singularChainsIn ℤ A 1) :
    b - c • ((singularChains ℤ).map (TopCat.ofHom j)).f 2 T ∈
      singularRelativeCycles ℤ (A ∪ j '' Metric.sphere 0 1) 2 := by
  have hd : ((singularChains ℤ).obj (TopCat.of X)).d 2 1
        (b - c • ((singularChains ℤ).map (TopCat.ofHom j)).f 2 T) =
      (((singularChains ℤ).obj (TopCat.of X)).d 2 1 b -
        c • pathChain ℤ (X := TopCat.of X) (j.comp (Path.segment (-1 : ℂ) 1).toContinuousMap)) -
      c • ((singularChains ℤ).map (TopCat.ofHom j)).f 1
        (((singularChains ℤ).obj (TopCat.of ℂ)).d 2 1 T -
          pathChain ℤ (X := TopCat.of ℂ) (Path.segment (-1 : ℂ) 1).toContinuousMap) := by
    rw [map_sub, map_zsmul, HomologicalComplex.Hom.comm_apply, map_sub,
      singularChains_map_f_pathChain, ConcreteCategory.hom_ofHom, zsmul_sub,
      sub_sub_sub_cancel_right]
  rw [mem_singularRelativeCycles_iff, hd]
  exact sub_mem (singularChainsIn_mono subset_union_left 1 hb)
    (zsmul_mem (map_f_mem_singularChainsIn j ((mapsTo_image _ _).mono_right subset_union_right)
      hT) c)

variable [T2Space X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X]

/-- **The jump of the degree across a coordinate axis.** Let `X` be an oriented surface and fix an
orientation `oℂ` of `ℂ`. There is a sign `κ` such that, for every oriented open embedding `j` of
`ℂ` in `X` and every singular `2`-chain `b` whose boundary is `c` times the segment `j [-1, 1]` plus
a chain supported in a closed set disjoint from the image under `j` of the segment from `-i / 2` to
`i / 2`, the degree of `b` at `j (i / 2)` exceeds the degree at `j (-i / 2)` by `κ c`. -/
theorem HomologicalOrientation.exists_units_chainDegree_sub_eq (oℂ : HomologicalOrientation ℂ ℂ 2)
    (o : HomologicalOrientation X E 2) (hE : finrank ℝ E = 2) :
    ∃ κ : ℤˣ, ∀ (j : C(ℂ, X)) (hj : IsOpenEmbedding j)
      (_ : ∀ z, hj.localOrientationEquiv z 2 (oℂ z) = o (j z)) (c : ℤ)
      (b : ((singularChains ℤ).obj (TopCat.of X)).X 2) (A : Set X) (_ : IsClosed A)
      (_ : Disjoint (j '' segment ℝ (-(Complex.I / 2)) (Complex.I / 2)) A)
      (_ : ((singularChains ℤ).obj (TopCat.of X)).d 2 1 b -
        c • pathChain ℤ (X := TopCat.of X) (j.comp (Path.segment (-1 : ℂ) 1).toContinuousMap) ∈
          singularChainsIn ℤ A 1)
      (h₁ : b ∈ singularRelativeCycles ℤ ({j (Complex.I / 2)}ᶜ : Set X) 2)
      (h₂ : b ∈ singularRelativeCycles ℤ ({j (-(Complex.I / 2))}ᶜ : Set X) 2),
      o.chainDegree (n := 1) hE _ ⟨b, h₁⟩ - o.chainDegree (n := 1) hE _ ⟨b, h₂⟩ = κ * c := by
  obtain ⟨T, hT, hdT, hu⟩ := exists_halfDisc oℂ
  have hTp {z : ℂ} := halfDisc_mem_singularRelativeCycles hdT (z := z)
  have hI₁ : (Complex.I / 2).im ≠ 0 := by norm_num
  have hI₂ : (-(Complex.I / 2)).im ≠ 0 := by norm_num
  have hs₁ := right_mem_segment ℝ (-(Complex.I / 2)) (Complex.I / 2)
  have hs₂ := left_mem_segment ℝ (-(Complex.I / 2)) (Complex.I / 2)
  obtain ⟨κ, hκ⟩ := hu (hTp hI₁ hs₁)
  refine ⟨κ, fun j hj ho c b A hA hdisj hb h₁ h₂ ↦ ?_⟩
  -- Subtract `c` half discs from `b`: the new boundary misses the segment from `-i/2` to `i/2`.
  have hconst := o.chainDegree_eq_of_isPreconnected (n := 1) hE
    (hA.union ((isCompact_sphere (0 : ℂ) 1).image j.continuous).isClosed)
    ((convex_segment (𝕜 := ℝ) _ _).isPreconnected.image j j.continuous.continuousOn)
    (disjoint_union_right.2 ⟨hdisj, (disjoint_image_iff hj.injective).2
      (disjoint_left.2 fun _ ↦ notMem_sphere_of_mem_segment)⟩)
    (sub_zsmul_map_mem_singularRelativeCycles j hdT hb)
    (mem_image_of_mem j hs₁) (mem_image_of_mem j hs₂)
  -- The half disc has degree `κ` above the axis and `0` below it.
  have hjT {z : ℂ} (hz : z.im ≠ 0) (hz' : z ∈ segment ℝ (-(Complex.I / 2)) (Complex.I / 2)) :
      ((singularChains ℤ).map (TopCat.ofHom j)).f 2 T ∈
        singularRelativeCycles ℤ ({j z}ᶜ : Set X) 2 :=
    map_f_mem_singularRelativeCycles (V := {z}ᶜ) (U := {j z}ᶜ) j
      (fun _ h h' ↦ h (hj.injective h')) (hTp hz hz')
  have hdeg {z : ℂ} (hz : z.im ≠ 0) (hz' : z ∈ segment ℝ (-(Complex.I / 2)) (Complex.I / 2)) :
      o.chainDegree (n := 1) hE (j z) ⟨_, hjT hz hz'⟩ =
        oℂ.chainDegree (n := 1) finrank_real_complex z ⟨T, hTp hz hz'⟩ :=
    o.chainDegree_map (n := 1) hE oℂ finrank_real_complex j hj (ho z) ⟨T, hTp hz hz'⟩
  have hT₀ := oℂ.chainDegree_eq_zero_of_mem_singularChainsIn (n := 1) finrank_real_complex
    ⟨T, hTp hI₂ hs₂⟩ (singularChainsIn_mono (subset_compl_singleton_iff.2 (by simp)) 2 hT)
  rw [o.chainDegree_sub_zsmul (n := 1) hE h₁ (hjT hI₁ hs₁),
    o.chainDegree_sub_zsmul (n := 1) hE h₂ (hjT hI₂ hs₂),
    hdeg hI₁ hs₁, hdeg hI₂ hs₂, ← hκ, hT₀] at hconst
  linarith

/-- **An oriented chart across an arc.** Let `γ` be an arc in an oriented surface `X`, and let `U`
and `V` be subsets of `X`. The open embedding `j` of `ℂ` in `X` is an oriented chart across `γ` with
`U` on its left and `V` on its right when it carries the canonical orientation of `ℂ`, given by the
basis `(1, i)`, to the orientation of `X`, runs along `γ` at constant speed as one moves along
`[-1, 1]`, and sends the open upper half plane into `U` and the open lower half plane into `V`. So
left and right are determined by the orientation of `X`. -/
structure IsArcChart (o : HomologicalOrientation X E 2) (γ : C(I, X)) (U V : Set X)
    (j : C(ℂ, X)) : Prop where
  /-- The chart is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding j
  /-- The chart carries the canonical orientation of `ℂ` to that of the surface. -/
  localOrientationEquiv_apply (z : ℂ) :
    isOpenEmbedding.localOrientationEquiv z 2 (complexHomologicalOrientation ℂ z) = o (j z)
  /-- Along `[-1, 1]` the chart runs along an arc of `γ` at constant positive speed. -/
  exists_path : ∃ t₀ ε : ℝ, 0 < ε ∧ 0 ≤ t₀ - ε ∧ t₀ + ε ≤ 1 ∧
    ∀ (t : I) (s : ℝ), |s| ≤ 1 → (t : ℝ) = t₀ + ε * s → j s = γ t
  /-- The upper half plane is on the left. -/
  apply_mem_left {z : ℂ} : 0 < z.im → j z ∈ U
  /-- The lower half plane is on the right. -/
  apply_mem_right {z : ℂ} : z.im < 0 → j z ∈ V

/-- The centre of a chart across an arc is an interior point of the arc. -/
theorem IsArcChart.exists_apply_zero_eq {o : HomologicalOrientation X E 2} {γ : C(I, X)}
    {U V : Set X} {j : C(ℂ, X)} (hj : IsArcChart o γ U V j) :
    ∃ t : I, 0 < t ∧ t < 1 ∧ j 0 = γ t := by
  obtain ⟨t₀, ε, hε, ht₀, ht₁, hγ⟩ := hj.exists_path
  refine ⟨⟨t₀, by linarith, by linarith⟩, Subtype.coe_lt_coe.1 (by simp; linarith),
    Subtype.coe_lt_coe.1 (by simp; linarith), ?_⟩
  simpa using hγ ⟨t₀, by linarith, by linarith⟩ 0 (by simp) (by simp)

/-- Cutting the unit interval at `x` and `y` changes its chain by a boundary. -/
private theorem exists_d_eq_pathChain_id_sub (x y : I) :
    ∃ w, ((singularChains ℤ).obj (TopCat.of I)).d 2 1 w =
      pathChain ℤ (X := TopCat.of I) (ContinuousMap.id I) -
        (pathChain ℤ (X := TopCat.of I) (Path.id.subpath 0 x).toContinuousMap +
          pathChain ℤ (X := TopCat.of I) (Path.id.subpath x y).toContinuousMap +
          pathChain ℤ (X := TopCat.of I) (Path.id.subpath y 1).toContinuousMap) := by
  have hid : (Path.id.subpath 0 1).toContinuousMap = ContinuousMap.id I :=
    ContinuousMap.ext fun t ↦ by simp
  obtain ⟨w, hw⟩ := neg_mem (add_mem
    (pathChain_subpath_add_sub_mem_boundaries₁ ℤ (X := TopCat.of I) Path.id 0 x y)
    (pathChain_subpath_add_sub_mem_boundaries₁ ℤ (X := TopCat.of I) Path.id 0 y 1))
  refine ⟨w, ?_⟩
  rw [hw, hid]
  abel

omit [T2Space X] in
/-- An arc that contains the segment `j [-1, 1]` differs from it by a chain on the rest of the arc,
up to the boundary of a chain on the arc. -/
private theorem exists_pathChain_sub_mem_singularChainsIn {γ : C(I, X)} {j : C(ℂ, X)} {t₀ ε : ℝ}
    (hε : 0 < ε) (ht₀ : 0 ≤ t₀ - ε) (ht₁ : t₀ + ε ≤ 1)
    (hγ : ∀ (t : I) (s : ℝ), |s| ≤ 1 → (t : ℝ) = t₀ + ε * s → j s = γ t) :
    ∃ w ∈ singularChainsIn ℤ (range γ) 2,
      pathChain ℤ (X := TopCat.of X) γ - ((singularChains ℤ).obj (TopCat.of X)).d 2 1 w -
        pathChain ℤ (X := TopCat.of X) (j.comp (Path.segment (-1 : ℂ) 1).toContinuousMap) ∈
          singularChainsIn ℤ (γ '' {t | ε ≤ |(t : ℝ) - t₀|}) 1 := by
  let x : I := ⟨t₀ - ε, ht₀, by linarith⟩
  let y : I := ⟨t₀ + ε, by linarith, ht₁⟩
  obtain ⟨w, hw⟩ := exists_d_eq_pathChain_id_sub x y
  refine ⟨((singularChains ℤ).map (TopCat.ofHom γ)).f 2 w,
    map_f_mem_singularChainsIn_of_forall γ mem_range_self w, ?_⟩
  have hsub (u v t : I) : (Path.id.subpath u v).toContinuousMap t = Icc.convexComb u v t := by
    simp [Path.subpath]
  have hmid : γ.comp (Path.id.subpath x y).toContinuousMap =
      j.comp (Path.segment (-1 : ℂ) 1).toContinuousMap := by
    refine ContinuousMap.ext fun t ↦ ((congrArg j (segment_neg_one_one_apply t)).trans
      (hγ _ (2 * t - 1) (abs_le.2 ⟨?_, ?_⟩) ?_)).symm
    · linarith [t.property.1]
    · linarith [t.property.2]
    · simp only [Path.subpath, ContinuousMap.coe_mk, Function.comp_apply, Path.id_apply,
        Icc.coe_convexComb, x, y]
      ring
  have hd : pathChain ℤ (X := TopCat.of X) γ - ((singularChains ℤ).obj (TopCat.of X)).d 2 1
        (((singularChains ℤ).map (TopCat.ofHom γ)).f 2 w) -
        pathChain ℤ (X := TopCat.of X) (j.comp (Path.segment (-1 : ℂ) 1).toContinuousMap) =
      pathChain ℤ (X := TopCat.of X) (γ.comp (Path.id.subpath 0 x).toContinuousMap) +
        pathChain ℤ (X := TopCat.of X) (γ.comp (Path.id.subpath y 1).toContinuousMap) := by
    rw [HomologicalComplex.Hom.comm_apply, hw, map_sub, map_add, map_add,
      singularChains_map_f_pathChain, singularChains_map_f_pathChain,
      singularChains_map_f_pathChain, singularChains_map_f_pathChain, ConcreteCategory.hom_ofHom,
      ContinuousMap.comp_id, ← hmid]
    abel
  rw [hd]
  refine add_mem (pathChain_mem_singularChainsIn _ fun t ↦ mem_image_of_mem γ ?_)
    (pathChain_mem_singularChainsIn _ fun t ↦ mem_image_of_mem γ ?_)
  · -- The first piece ends at `t₀ - ε`.
    have h : (Icc.convexComb 0 x t : ℝ) ≤ t₀ - ε :=
      Subtype.coe_le_coe.2 (Icc.convexComb_le (unitInterval.nonneg' (t := x)) t)
    rw [mem_ofPred_eq, hsub]
    exact le_abs.2 (Or.inr (by linarith))
  · -- The last piece starts at `t₀ + ε`.
    have h : t₀ + ε ≤ (Icc.convexComb y 1 t : ℝ) :=
      Subtype.coe_le_coe.2 (Icc.le_convexComb (unitInterval.le_one' (t := y)) t)
    rw [mem_ofPred_eq, hsub]
    exact le_abs.2 (Or.inl (by linarith))

/-- A chart across an arc `γ a` meets the arcs only in the segment `j [-1, 1]`, near `j 0`. -/
private theorem IsArcChart.disjoint_image_segment {o : HomologicalOrientation X E 2} {ι : Type*}
    {γ : ι → C(I, X)} {a : ι} {U V : Set X} {j : C(ℂ, X)} (hj : IsArcChart o (γ a) U V j)
    (hU : ∀ a, Disjoint U (range (γ a)))
    (hV : ∀ a, Disjoint V (range (γ a)))
    (hsimple : ∀ a' t t', γ a t = j 0 → γ a' t' = j 0 → a' = a ∧ t' = t) {t₀ ε : ℝ}
    (hε : 0 < ε) (t : I) (ht : (t : ℝ) = t₀) (h0 : γ a t = j 0) :
    Disjoint (j '' segment ℝ (-(Complex.I / 2)) (Complex.I / 2))
      ((⋃ a' : {a' // a' ≠ a}, range (γ a')) ∪ γ a '' {t | ε ≤ |(t : ℝ) - t₀|}) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hmem
  have hex : ∃ a' t', γ a' t' = j z ∧ (a' = a → ε ≤ |(t' : ℝ) - t₀|) := by
    rcases hmem with h | ⟨t', ht', h⟩
    · obtain ⟨⟨a', ha'⟩, t', h⟩ := mem_iUnion.1 h
      exact ⟨a', t', h, fun h ↦ (ha' h).elim⟩
    · exact ⟨a, t', h, fun _ ↦ ht'⟩
  obtain ⟨a', t', h, ht'⟩ := hex
  rcases lt_trichotomy z.im 0 with him | him | him
  · exact disjoint_left.1 (hV a') (hj.apply_mem_right him) ⟨t', h⟩
  · have hz0 : z = 0 := by
      obtain ⟨u, v, _, _, _, rfl⟩ := hz
      refine Complex.ext (by simp) him
    subst hz0
    obtain ⟨rfl, rfl⟩ := hsimple a' t t' h0 h
    exact absurd (ht' rfl) (by simp [ht, hε])
  · exact disjoint_left.1 (hU a') (hj.apply_mem_left him) ⟨t', h⟩

/-- **The jump of the degree across the arcs of a boundary.** Let `X` be an oriented surface. There
is a sign `κ` with the following property. Let `b` be a singular `2`-chain of `X` with boundary
`∑ c a • γ a`, for finitely many arcs `γ a`, and let `j` be an oriented chart across the arc `γ a`
with `U` on its left and `V` on its right, where `U` and `V` are disjoint from all the arcs. If the
point `j 0` is a simple point of the arcs, then the degree of `b` at the point `j (i / 2)` of `U`
exceeds the degree at the point `j (-i / 2)` of `V` by `κ` times the coefficient `c a`. -/
theorem HomologicalOrientation.exists_units_chainDegree_sub_eq_of_isArcChart
    (o : HomologicalOrientation X E 2)
    (hE : finrank ℝ E = 2) :
    ∃ κ : ℤˣ, ∀ {ι : Type*} [Fintype ι] (γ : ι → C(I, X)) (c : ι → ℤ)
      (b : ((singularChains ℤ).obj (TopCat.of X)).X 2)
      (_ : ((singularChains ℤ).obj (TopCat.of X)).d 2 1 b =
        ∑ a, c a • pathChain ℤ (X := TopCat.of X) (γ a))
      (a : ι) (U V : Set X) (j : C(ℂ, X)) (_ : IsArcChart o (γ a) U V j)
      (_ : ∀ a, Disjoint U (range (γ a))) (_ : ∀ a, Disjoint V (range (γ a)))
      (_ : ∀ a' t t', γ a t = j 0 → γ a' t' = j 0 → a' = a ∧ t' = t)
      (h₁ : b ∈ singularRelativeCycles ℤ ({j (Complex.I / 2)}ᶜ : Set X) 2)
      (h₂ : b ∈ singularRelativeCycles ℤ ({j (-(Complex.I / 2))}ᶜ : Set X) 2),
      o.chainDegree (n := 1) hE _ ⟨b, h₁⟩ - o.chainDegree (n := 1) hE _ ⟨b, h₂⟩ = κ * c a := by
  classical
  obtain ⟨κ, hκ⟩ := (complexHomologicalOrientation ℂ).exists_units_chainDegree_sub_eq o hE
  refine ⟨κ, fun {ι} _ γ c b hb a U V j hj hU hV hsimple h₁ h₂ ↦ ?_⟩
  obtain ⟨t₀, ε, hε, ht₀, ht₁, hγ⟩ := hj.exists_path
  -- Replace the arc `γ a` by the segment `j [-1, 1]` and the rest of the arc.
  obtain ⟨w, hw, hwd⟩ := exists_pathChain_sub_mem_singularChainsIn hε ht₀ ht₁ hγ
  have hwz {z : ℂ} (hz : j z ∉ range (γ a)) : w ∈ singularChainsIn ℤ ({j z}ᶜ : Set X) 2 :=
    singularChainsIn_mono (subset_compl_singleton_iff.2 hz) 2 hw
  have hz₁ := hwz (disjoint_left.1 (hU a) (hj.apply_mem_left (z := Complex.I / 2) (by norm_num)))
  have hz₂ := hwz (disjoint_left.1 (hV a)
    (hj.apply_mem_right (z := -(Complex.I / 2)) (by norm_num)))
  have hr {z : ℂ} (hz : w ∈ singularChainsIn ℤ ({j z}ᶜ : Set X) 2) :=
    singularChainsIn_le_singularRelativeCycles _ 2 hz
  let A := (⋃ a' : {a' // a' ≠ a}, range (γ a')) ∪ γ a '' {t | ε ≤ |(t : ℝ) - t₀|}
  have hA : IsClosed A := by
    have hcl : IsClosed {t : I | ε ≤ |(t : ℝ) - t₀|} := isClosed_le continuous_const (by fun_prop)
    have hrest : IsClosed (⋃ a' : {a' // a' ≠ a}, range (γ a')) :=
      isClosed_iUnion_of_finite fun a' ↦ (isCompact_range (γ a').continuous).isClosed
    exact hrest.union (hcl.isCompact.image (γ a).continuous).isClosed
  have hb' : ((singularChains ℤ).obj (TopCat.of X)).d 2 1 (b - c a • w) -
      c a • pathChain ℤ (X := TopCat.of X) (j.comp (Path.segment (-1 : ℂ) 1).toContinuousMap) ∈
          singularChainsIn ℤ A 1 := by
    rw [map_sub, map_zsmul, hb, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have := add_mem (zsmul_mem (singularChainsIn_mono (subset_union_right
      (s := ⋃ a' : {a' // a' ≠ a}, range (γ a'))) 1 hwd) (c a))
      (sum_mem fun a' (ha' : a' ∈ Finset.univ.erase a) ↦
        zsmul_mem (pathChain_mem_singularChainsIn (U := A) (γ a') fun t ↦ Or.inl
          (mem_iUnion.2 ⟨⟨a', Finset.ne_of_mem_erase ha'⟩, mem_range_self t⟩)) (c a'))
    rw [zsmul_sub, zsmul_sub] at this
    convert this using 1
    abel
  have ht : j 0 = γ a ⟨t₀, by linarith, by linarith⟩ := by
    simpa using hγ ⟨t₀, by linarith, by linarith⟩ 0 (by simp) (by simp)
  have h := hκ j hj.isOpenEmbedding hj.localOrientationEquiv_apply (c a) _ A hA
    (hj.disjoint_image_segment hU hV hsimple hε _ rfl ht.symm) hb'
    (sub_mem h₁ (zsmul_mem (hr hz₁) (c a))) (sub_mem h₂ (zsmul_mem (hr hz₂) (c a)))
  rw [o.chainDegree_sub_zsmul (n := 1) hE h₁ (hr hz₁),
    o.chainDegree_sub_zsmul (n := 1) hE h₂ (hr hz₂),
    o.chainDegree_eq_zero_of_mem_singularChainsIn (n := 1) hE ⟨w, hr hz₁⟩ hz₁,
    o.chainDegree_eq_zero_of_mem_singularChainsIn (n := 1) hE ⟨w, hr hz₂⟩ hz₂] at h
  simpa using h

end TauCeti

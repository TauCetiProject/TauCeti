/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Sphere
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Comparison
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization

/-!
# A non-PL transition between smooth triangulations of the circle

Radially project two triangles with the same rays through their vertices. Doubling
one vertex changes the parameter on the adjacent edge from t to 2t / (1 + t).

## Why the original simplices may need to be subdivided

In angular coordinates modulo 1, triangulate the source circle by three equal arcs with
affine parameters. Triangulate the target circle by four arcs, using the angular coordinate
(j + ψ(s)) / 4 on edge j, where ψ(s) = s + s²(1 − s)³ / 8 for 0 ≤ s ≤ 1. The derivative of
ψ is at least 5/8. Its first derivatives at both ends equal 1, while the second derivatives
at 0 and 1 are 1/4 and 0.

Under any PL homeomorphism between these realizations, some target vertex has preimage
inside a source edge. The two local affine branches have nonzero slopes, and a C¹
composite would force their slopes to agree by equality of the first angular derivatives.
The unequal second derivatives would then be multiplied by the same nonzero square.
Thus the composite cannot be C² on that original source edge. Reversing orientation
exchanges the branches and gives the same obstruction.
-/

noncomputable section

open Set Function Metric AbstractSimplicialComplex
open TauCeti TauCeti.AbstractSimplicialComplex
open scoped ContDiff Manifold EuclideanSpace Topology

namespace RelativeComparisonCircle

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "K" => standardSuccSimplexBoundary 1

private def points (a : ℝ) : Fin 3 → E := ![!₂[a, 0], !₂[0, 1], !₂[-1, -1]]

private theorem independent_points (a : ℝ) (ha : 0 < a) : AffineIndependent ℝ (points a) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w v hw hv h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hv] at h
  have h₀ : w 0 * a + -w 2 = v 0 * a + -v 2 := by
    simpa [points, Fin.sum_univ_three] using congrArg (fun z : E => z 0) h
  have h₁ : w 1 + -w 2 = v 1 + -v 2 := by
    simpa [points, Fin.sum_univ_three] using congrArg (fun z : E => z 1) h
  simp only [Fin.sum_univ_three] at hw hv
  have hΔ : (1 + 2 * a) * (w 0 - v 0) = 0 := by nlinarith only [h₀, h₁, hw, hv]
  have hfirst : w 0 = v 0 := sub_eq_zero.mp ((mul_eq_zero.mp hΔ).resolve_left (by linarith))
  rw [hfirst] at h₀
  have hlast : w 2 = v 2 := by linarith only [h₀]
  have hmid : w 1 = v 1 := by linarith only [h₁, hlast]
  funext i
  fin_cases i
  · exact hfirst
  · exact hmid
  · exact hlast

private def basis (a : ℝ) (ha : 0 < a) : AffineBasis (Fin 3) ℝ E :=
  ⟨points a, independent_points a ha,
    (independent_points a ha).affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩

@[simp] private theorem basis_apply (a : ℝ) (ha : 0 < a) (i : Fin 3) :
    basis a ha i = points a i := rfl

private theorem zero_interior (a : ℝ) (ha : 0 < a) :
    (0 : E) ∈ interior (convexHull ℝ (range (basis a ha))) := by
  let b := basis a ha
  let v : Fin 3 → ℝ := ![1 / (1 + 2 * a), a / (1 + 2 * a), a / (1 + 2 * a)]
  have hden : 0 < 1 + 2 * a := by positivity
  have hv : ∑ i, v i = 1 := by
    simp [v, Fin.sum_univ_three]
    field_simp
    ring
  have hzero : Finset.univ.affineCombination ℝ b v = (0 : E) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hv]
    ext i
    fin_cases i <;> simp [b, points, v, Fin.sum_univ_three, div_eq_mul_inv, mul_comm]
  rw [b.interior_convexHull]
  change ∀ i, 0 < b.coord i (0 : E)
  intro i
  have hi : b.coord i (0 : E) = v i := by
    have hcoords := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ b).mp b.ind
      (fun j => b.coord j 0) v (b.sum_coord_apply_eq_one 0) hv
      ((b.affineCombination_coord_eq_self 0).trans hzero.symm)
    exact congrFun hcoords i
  rw [hi]
  fin_cases i <;> simp [v, ha, hden]

private def edgeWeights (t : ℝ) : Fin 3 → ℝ := ![1 - t, t, 0]

private theorem edgeWeights_mem_range {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    edgeWeights t ∈ range (fun x : Realization K => (x.val : Fin 3 → ℝ)) := by
  rw [range_realization_coe_standardSuccSimplexBoundary]
  refine ⟨Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨?_, ?_⟩, ⟨2, rfl⟩⟩
  · intro i
    fin_cases i <;> simp [edgeWeights, ht.1, ht.2]
  · simp [edgeWeights, Fin.sum_univ_three]

private def edgePoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Realization K :=
  (edgeWeights_mem_range ht).choose

private theorem edgePoint_weights (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((edgePoint t ht).val : Fin 3 → ℝ) = (edgeWeights t : Fin 3 → ℝ) :=
  (edgeWeights_mem_range ht).choose_spec

private theorem radial_transition {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let f := (basis 1 zero_lt_one).realizationBoundaryHomeomorphSphere (zero_interior 1 zero_lt_one)
    let g :=
      (basis 2 (by norm_num)).realizationBoundaryHomeomorphSphere (zero_interior 2 (by norm_num))
    (g.symm (f (edgePoint t ht))).val 1 = 2 * t / (1 + t) := by
  let s := 2 * t / (1 + t)
  have hden : 0 < 1 + t := by linarith [ht.1]
  have hs : s ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by positivity [ht.1]) hden.le, (div_le_iff₀ hden).2 (by linarith [ht.2])⟩
  dsimp only
  have hval (a : ℝ) (ha : 0 < a) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ∑ j, (edgePoint u hu).val j • (basis a ha) j = !₂[a * (1 - u), u] := by
    have hw := edgePoint_weights u hu
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, congrFun hw, edgeWeights, points, mul_comm]
  have heq : (basis 1 zero_lt_one).realizationBoundaryHomeomorphSphere
      (zero_interior 1 zero_lt_one) (edgePoint t ht) =
      (basis 2 (by norm_num)).realizationBoundaryHomeomorphSphere
        (zero_interior 2 (by norm_num)) (edgePoint s hs) := by
    apply Subtype.ext
    rw [AffineBasis.coe_realizationBoundaryHomeomorphSphere_apply,
      AffineBasis.coe_realizationBoundaryHomeomorphSphere_apply, hval, hval]
    have hsc : (!₂[2 * (1 - s), s] : E) = (2 / (1 + t)) • !₂[1 * (1 - t), t] := by
      ext i
      fin_cases i
      · simp [s]
        field_simp
        ring
      · simp [s, div_eq_mul_inv, mul_comm, mul_left_comm]
    rw [hsc, NormedSpace.normalize_smul_of_pos (div_pos (by norm_num) hden)]
  rw [heq, Homeomorph.symm_apply_apply]
  exact congrFun (edgePoint_weights s hs) 1

private theorem fractional_parameter_not_pl :
    ¬ IsPLOn (fun t : ℝ => 2 * t / (1 + t)) (Ioo 0 1) := by
  intro hp
  let t : ℝ := 1 / 2
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds (by norm_num [t]) (by norm_num [t])
  obtain ⟨ε, hε, _, B, _, hB⟩ := hp.exists_eqOn_Icc hmem
  have hl := hB (show t ∈ Icc t (t + ε) from ⟨le_rfl, by linarith⟩)
  have hr := hB (show t + ε ∈ Icc t (t + ε) from ⟨by linarith, le_rfl⟩)
  have hm := hB (show t + ε / 2 ∈ Icc t (t + ε) from ⟨by linarith, by linarith⟩)
  have ha := B.toAffineMap.apply_lineMap t (t + ε) (1 / 2 : ℝ)
  change B (AffineMap.lineMap t (t + ε) (1 / 2 : ℝ)) =
    AffineMap.lineMap (B t) (B (t + ε)) (1 / 2 : ℝ) at ha
  simp only [AffineMap.lineMap_apply_module, smul_eq_mul] at ha
  have hlm : (1 - 1 / 2) * t + 1 / 2 * (t + ε) = t + ε / 2 := by ring
  rw [hlm, ← hl, ← hr, ← hm] at ha
  dsimp only [t] at ha
  have d₀ : (1 + 1 / 2 : ℝ) ≠ 0 := by norm_num
  have d₁ : (1 + (1 / 2 + ε / 2) : ℝ) ≠ 0 := by positivity
  have d₂ : (1 + (1 / 2 + ε) : ℝ) ≠ 0 := by positivity
  field_simp [d₀, d₁, d₂] at ha
  nlinarith [sq_pos_of_pos hε]

private def a₀ : AffineBasis (Fin 3) ℝ E := basis 1 zero_lt_one
private def a₁ : AffineBasis (Fin 3) ℝ E := basis 2 (by norm_num)

private def f : Realization K ≃ₜ sphere (0 : E) 1 :=
  a₀.realizationBoundaryHomeomorphSphere (zero_interior 1 zero_lt_one)

private def g : Realization K ≃ₜ sphere (0 : E) 1 :=
  a₁.realizationBoundaryHomeomorphSphere (zero_interior 2 (by norm_num))

private theorem comparison_not_pl : ¬ IsPLOnCoords (f.trans g.symm) univ := by
  intro h
  obtain ⟨F, hF, hcmp⟩ := isPLOnCoords_iff.mp h
  let l := ContinuousAffineMap.lineMap (R := ℝ) (edgeWeights 0) (edgeWeights 1)
  have hl (t : ℝ) : l t = edgeWeights t := by
    ext i
    fin_cases i <;> simp [l, edgeWeights, ContinuousAffineMap.coe_lineMap_eq,
      AffineMap.lineMap_apply_module]
  let p : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj 1).toContinuousAffineMap
  have hlF := hF.comp (isPLOn_continuousAffineMap l (Ioo 0 1)) (fun t ht => by
    rw [mem_preimage, hl]
    exact ⟨edgePoint t ⟨ht.1.le, ht.2.le⟩, mem_univ _,
      edgePoint_weights t ⟨ht.1.le, ht.2.le⟩⟩)
  have hpF := (isPLOn_continuousAffineMap p univ).comp hlF (fun _ _ => mem_univ _)
  apply fractional_parameter_not_pl
  refine hpF.congr fun t ht => ?_
  have htc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hh := congrFun (hcmp (edgePoint t htc) (mem_univ _)) 1
  simp only [comp_apply, p, ContinuousLinearMap.coe_toContinuousAffineMap,
    ContinuousLinearMap.proj_apply, hl, ← edgePoint_weights t htc]
  exact (radial_transition htc).symm.trans hh.symm

/-- The original PL transition can fail even for two analytic triangulations of the circle. -/
public theorem exists_radial_circle_transition_not_pl :
    ∃ f g : Realization K ≃ₜ sphere (0 : E) 1,
      IsSmoothTriangulation (𝓡 1) ω f ∧ IsSmoothTriangulation (𝓡 1) ω g ∧
      ¬ IsPLHomeomorph (f.trans g.symm) := by
  refine ⟨f, g, AffineBasis.isSmoothTriangulation_realizationBoundaryHomeomorphSphere _,
    AffineBasis.isSmoothTriangulation_realizationBoundaryHomeomorphSphere _, ?_⟩
  exact fun h => comparison_not_pl (isPLHomeomorph_iff.mp h).1

attribute [local instance] Classical.decEq

-- Any output comparison with the specified PL witnesses must move this input map.
example {J : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hJ : J.IsSubdivision ((K).imageComplex
      (fun v => @Pi.single (Fin 3) (fun _ => ℝ) _ (Classical.decEq _) v 1)
      (@injective_linearExtension_single (Fin 3) K (Classical.decEq _))))
    (hJf : J.faces.Finite) {h : Realization J.vertexScheme ≃ₜ sphere (0 : E) 1}
    (hpl : IsPLHomeomorph (h.trans g.symm)) :
    h ∘ (hJ.coordinateRealizationHomeomorph hJf).symm ≠ f := by
  intro heq
  let q := hJ.coordinateRealizationHomeomorph hJf
  have hq := hJ.isPLHomeomorph_coordinateRealizationHomeomorph hJf
  have hcomp : q.symm.trans (h.trans g.symm) = f.trans g.symm := by
    apply Homeomorph.ext
    intro x
    exact congrArg g.symm (congrFun heq x)
  exact comparison_not_pl (isPLHomeomorph_iff.mp (hcomp ▸ hq.symm.trans hpl)).1

end RelativeComparisonCircle

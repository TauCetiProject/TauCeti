/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.LowDimTopology.Heegaard.CurveSystem.FirstHomology
public import TauCeti.LowDimTopology.Heegaard.LensSpace.StraightDiagram
import Mathlib.Tactic.FieldSimp

/-!
# The straight drawing of the lens space diagram

Fix `p ≥ 1`, a unit `q` of `ℤ/p` and an integer `m` lifting it. The curves of the region system
`TauCeti.HeegaardRegionSystem.lensSpace p q r` are drawn on the torus `T² = ℝ² / ℤ²` by the straight
circles of directions `(1, 0)` and `(m, p)`
(`TauCeti.HeegaardRegionSystem.lensSpaceDrawing`). The arcs of the drawing are straight segments,
from `x_j = [(j / p, 0)]` to `x_{j + 1}` along `α` and to `x_{j + q}` along `β`.

The class in `H₁(T²; ℤ) = ℤ²` of the singular cycle drawn by a cycle of `α ∪ β` is its total
displacement `TauCeti.HeegaardRegionSystem.lensSpaceArcClass`
(`TauCeti.HeegaardRegionSystem.torusFirstHomologyEquiv_arcClass_lensSpaceDrawing`). Multiplication
by `p` on the torus shows this: it turns every arc into a full straight loop, of class `(1, 0)` or
`(m, p)`, and it multiplies classes by `p`, while `ℤ²` has no torsion.

Hence the boundaries of domains of the region system are exactly the cycles of `α ∪ β` that are
null-homologous in `T²`, the condition under which `CurveHomology` embeds in
`H₁(T²; ℤ) ⧸ ⟨[α], [β]⟩` for a general diagram
(`TauCeti.HeegaardRegionSystem.curveHomologyMap_lensSpaceDrawing_injective`).

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 and §3.1 (the genus-one diagrams of
  lens spaces).
-/

public section

noncomputable section

open CategoryTheory Matrix Set TauCeti.HurewiczOne unitInterval

namespace TauCeti

namespace HeegaardRegionSystem

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {r : ZMod p} {m : ℤ}

/-- The straight circles of directions `(1, 0)` and `(m, p)`. -/
private def lensCurves (p : ℕ) [NeZero p] (hm : IsCoprime m p) :
    HeegaardCurveSystem 1 UnitAddCircle (UnitAddTorus (Fin 2)) :=
  straightCurveSystem (u := ![1, 0]) (v := ![m, (p : ℤ)]) (by simp [isCoprime_one_left])
    (by simpa using hm) (by simp [NeZero.ne p])

private theorem lensCurves_alpha_curve (hm : IsCoprime m p) (i : Fin 1) :
    (lensCurves p hm).alpha.curve i = straightCircleHom UnitAddCircle ![1, 0] :=
  straightCurveSystem_alpha_curve _ _ _ i

private theorem lensCurves_beta_curve (hm : IsCoprime m p) (j : Fin 1) :
    (lensCurves p hm).beta.curve j = straightCircleHom UnitAddCircle ![m, (p : ℤ)] :=
  straightCurveSystem_beta_curve _ _ _ j

private theorem mem_intersectionPoints_lensCurves (hm : IsCoprime m p)
    {x : UnitAddTorus (Fin 2)} : x ∈ (lensCurves p hm).intersectionPoints ↔
      x ∈ straightDiagramGenerators ![1, 0] ![m, (p : ℤ)] := by
  rw [HeegaardCurveSystem.mem_intersectionPoints_iff_exists, mem_straightDiagramGenerators_iff]
  simp only [Fin.exists_fin_one, lensCurves_alpha_curve, lensCurves_beta_curve, mem_inter_iff,
    mem_range]

/-- The points of `ℤ/p` are the intersection points of the straight circles. -/
private def lensPointEquiv (hm : IsCoprime m p) :
    ZMod p ≃ (lensCurves p hm).intersectionPoints :=
  (lensSpaceTorusPointEquiv p hm).toEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ (mem_intersectionPoints_lensCurves hm).symm)

private theorem coe_lensPointEquiv (hm : IsCoprime m p) (j : ZMod p) :
    (lensPointEquiv hm j : UnitAddTorus (Fin 2)) = lensSpaceTorusPoint p j :=
  coe_lensSpaceTorusPointEquiv_apply hm j

private theorem continuous_straightCircleHom (w : Fin 2 → ℤ) :
    Continuous (straightCircleHom UnitAddCircle w) :=
  continuous_pi fun i ↦ by simpa using continuous_zsmul (w i)

section Straight

variable {S : CircleSystem 1 UnitAddCircle (UnitAddTorus (Fin 2))} {w : Fin 2 → ℤ}
  (hS : S.curve 0 = straightCircleHom UnitAddCircle w) {P : Set (UnitAddTorus (Fin 2))} [Finite P]
  (hP : P ⊆ S.support) (x : P)
  (hmem : (x : UnitAddTorus (Fin 2)) +
    straightCircleHom UnitAddCircle w (((p : ℝ)⁻¹ : ℝ) : UnitAddCircle) ∈ P)
  (hbtw : ∀ t : ℝ, 0 < t → t < (p : ℝ)⁻¹ →
    (x : UnitAddTorus (Fin 2)) + straightCircleHom UnitAddCircle w (t : UnitAddCircle) ∉ P)

include hS hP hmem hbtw

private theorem exists_param_of_straight : ∃ (θ : UnitAddCircle) (h : S.curve 0 θ ∈ P),
    x = ⟨S.curve 0 θ, h⟩ ∧
      ((S.markedParams P 0).cyclicSucc ⟨θ, S.mem_markedParams.2 h⟩ : UnitAddCircle) =
        θ + ((p : ℝ)⁻¹ : ℝ) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨i, θ, hθ⟩ := S.mem_support.1 (hP hx)
  obtain rfl := Subsingleton.elim i 0
  subst hθ
  refine ⟨θ, hx, rfl, AddCircle.cyclicSucc_eq_add_of_forall_notMem _
    (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos p)))
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 NeZero.one_le)) ?_ fun t ht₀ ht h ↦ ?_⟩
  · simpa [S.mem_markedParams, hS] using hmem
  · exact hbtw t ht₀ ht (by simpa [S.mem_markedParams, hS] using h)

/-- On a system of circles made of one straight circle of the torus of direction `w`, the marked
point following `x` is `x + [w / p]` if this is a marked point and there is none in between. -/
private theorem coe_next_of_straight : (S.next hP x : UnitAddTorus (Fin 2)) =
    x + straightCircleHom UnitAddCircle w (((p : ℝ)⁻¹ : ℝ) : UnitAddCircle) := by
  obtain ⟨θ, h, rfl, hsucc⟩ := exists_param_of_straight hS hP x hmem hbtw
  rw [CircleSystem.coe_next_curve, hsucc]
  exact (congrFun hS _).trans ((map_add _ _ _).trans (congrArg (· + _) (congrFun hS θ).symm))

/-- The arc from `x` to the next marked point is then the straight segment `t ↦ x + [t w / p]`. -/
private theorem arc_of_straight (hc : ∀ i, Continuous (S.curve i)) (t : I) :
    S.arc hc hP x t =
      x + straightCircleHom UnitAddCircle w ((t * (p : ℝ)⁻¹ : ℝ) : UnitAddCircle) := by
  obtain ⟨θ, h, rfl, hsucc⟩ := exists_param_of_straight hS hP x hmem hbtw
  rw [CircleSystem.arc_curve, ContinuousMap.comp_apply, Path.coe_toContinuousMap,
    AddCircle.positiveArc_apply, CircleSystem.curveMap_apply, hsucc,
    AddCircle.positiveArcLength_self_add _ (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos p)))
      (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 NeZero.one_le))]
  exact (congrFun hS _).trans ((map_add _ _ _).trans (congrArg (· + _) (congrFun hS θ).symm))

end Straight

section Arcs

variable (hm : IsCoprime m p) (j : ZMod p)

private theorem alpha_mem : (lensPointEquiv hm j : UnitAddTorus (Fin 2)) +
    straightCircleHom UnitAddCircle ![1, 0] (((p : ℝ)⁻¹ : ℝ) : UnitAddCircle) ∈
      (lensCurves p hm).intersectionPoints := by
  rw [coe_lensPointEquiv, lensSpaceTorusPoint_add_straightCircleHom_one_zero_inv,
    ← coe_lensPointEquiv hm]
  exact Subtype.property _

private theorem beta_mem : (lensPointEquiv hm j : UnitAddTorus (Fin 2)) +
    straightCircleHom UnitAddCircle ![m, (p : ℤ)] (((p : ℝ)⁻¹ : ℝ) : UnitAddCircle) ∈
      (lensCurves p hm).intersectionPoints := by
  rw [coe_lensPointEquiv, lensSpaceTorusPoint_add_straightCircleHom_inv, ← coe_lensPointEquiv hm]
  exact Subtype.property _

private theorem alpha_notMem (t : ℝ) (ht₀ : 0 < t) (ht : t < (p : ℝ)⁻¹) :
    (lensPointEquiv hm j : UnitAddTorus (Fin 2)) +
      straightCircleHom UnitAddCircle ![1, 0] (t : UnitAddCircle) ∉
        (lensCurves p hm).intersectionPoints := by
  rw [mem_intersectionPoints_lensCurves, coe_lensPointEquiv]
  exact lensSpaceTorusPoint_add_straightCircleHom_one_zero_notMem hm j ht₀ ht

private theorem beta_notMem (t : ℝ) (ht₀ : 0 < t) (ht : t < (p : ℝ)⁻¹) :
    (lensPointEquiv hm j : UnitAddTorus (Fin 2)) +
      straightCircleHom UnitAddCircle ![m, (p : ℤ)] (t : UnitAddCircle) ∉
        (lensCurves p hm).intersectionPoints := by
  rw [mem_intersectionPoints_lensCurves, coe_lensPointEquiv]
  exact lensSpaceTorusPoint_add_straightCircleHom_notMem j ht₀ ht

end Arcs

/-- **The straight drawing of the lens space diagram.** For an integer `m` lifting the unit `q` of
`ℤ/p`, the curves of the region system `lensSpace p q r` are drawn on the torus `ℝ² / ℤ²` by the
straight circles of directions `(1, 0)` and `(m, p)`, the point `j` of the region system being the
intersection point `[(j / p, 0)]`. -/
def lensSpaceDrawing (r : ZMod p) (hm : (m : ZMod p) = q) :
    (lensSpace p q r).Drawing 1 (UnitAddTorus (Fin 2)) where
  curves := lensCurves p (ZMod.isCoprime_of_intCast_eq_unit hm)
  continuous_alpha _ := by
    rw [lensCurves_alpha_curve]
    exact continuous_straightCircleHom _
  continuous_beta _ := by
    rw [lensCurves_beta_curve]
    exact continuous_straightCircleHom _
  pointEquiv := lensPointEquiv (ZMod.isCoprime_of_intCast_eq_unit hm)
  alpha_pointEquiv _ := Subsingleton.elim _ _
  beta_pointEquiv _ := Subsingleton.elim _ _
  pointEquiv_alphaNext j := by
    have hc := ZMod.isCoprime_of_intCast_eq_unit hm
    refine Subtype.ext ?_
    rw [HeegaardCurveSystem.alphaNext_def, coe_next_of_straight (lensCurves_alpha_curve hc 0) _ _
      (alpha_mem hc j) (alpha_notMem hc j), coe_lensPointEquiv, coe_lensPointEquiv,
      lensSpaceTorusPoint_add_straightCircleHom_alphaNext]
  pointEquiv_betaNext j := by
    have hc := ZMod.isCoprime_of_intCast_eq_unit hm
    refine Subtype.ext ?_
    rw [HeegaardCurveSystem.betaNext_def, coe_next_of_straight (lensCurves_beta_curve hc 0) _ _
      (beta_mem hc j) (beta_notMem hc j), coe_lensPointEquiv, coe_lensPointEquiv,
      lensSpaceTorusPoint_add_straightCircleHom_betaNext hm]

/-! ### The classes of the arcs -/

/-- Multiplication by `p` on the torus `ℝ² / ℤ²`. -/
private def torusMul (p : ℕ) : C(UnitAddTorus (Fin 2), UnitAddTorus (Fin 2)) :=
  ContinuousMap.ofClass (((p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).smulVecHom UnitAddCircle)

omit [NeZero p] in
private theorem torusMul_apply (x : UnitAddTorus (Fin 2)) : torusMul p x = (p : ℤ) • x := by
  ext i
  rw [torusMul, ContinuousMap.coe_ofClass, Matrix.smulVecHom_apply]
  simp [Matrix.one_apply, ite_smul]

/-- Multiplication by `p` turns the straight segment `t ↦ x_j + [t w / p]` into the full straight
loop of direction `w`. -/
private theorem torusMul_segment (w : Fin 2 → ℤ) (j : ZMod p) (t : I) :
    torusMul p (lensSpaceTorusPoint p j +
      straightCircleHom UnitAddCircle w ((t * (p : ℝ)⁻¹ : ℝ) : UnitAddCircle)) =
        torusLoop (fun _ ↦ (1 : ℝ)) w t := by
  have hj : (p : ℤ) • lensSpaceTorusPoint p j = 0 := by
    rw [← map_zsmul]
    simp
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rw [torusMul_apply, smul_add, hj, zero_add]
  ext i
  rw [Pi.smul_apply, straightCircleHom_apply, torusLoop_apply, ← AddCircle.coe_zsmul,
    ← AddCircle.coe_zsmul]
  congr 1
  simp only [zsmul_eq_mul, Int.cast_natCast]
  field_simp

/-- The chain drawn by a chain of arcs, multiplied by `p` on the torus: every `α`-arc becomes the
loop of direction `(1, 0)` and every `β`-arc the loop of direction `(m, p)`. -/
private theorem map_torusMul_arcChain (hm : (m : ZMod p) = q) (c : (ZMod p → ℤ) × (ZMod p → ℤ)) :
    ((singularChains ℤ).map (TopCat.ofHom (torusMul p))).f 1 ((lensSpaceDrawing r hm).arcChain c) =
      (∑ j, c.1 j) • pathChain ℤ (X := TopCat.of (UnitAddTorus (Fin 2)))
          (torusLoop (fun _ ↦ (1 : ℝ)) ![1, 0]).toContinuousMap +
        (∑ j, c.2 j) • pathChain ℤ (X := TopCat.of (UnitAddTorus (Fin 2)))
          (torusLoop (fun _ ↦ (1 : ℝ)) ![m, (p : ℤ)]).toContinuousMap := by
  have hc := ZMod.isCoprime_of_intCast_eq_unit hm
  let := Fintype.ofFinite (lensSpaceDrawing r hm).curves.intersectionPoints
  rw [Drawing.arcChain_apply, CircleSystem.arcChain_apply, CircleSystem.arcChain_apply, map_add,
    map_sum, map_sum, ← Equiv.sum_comp (lensSpaceDrawing r hm).pointEquiv,
    ← Equiv.sum_comp (lensSpaceDrawing r hm).pointEquiv]
  simp only [map_zsmul, singularChains_map_f_pathChain, Function.comp_apply,
    Equiv.symm_apply_apply]
  have hα (j : ZMod p) : (torusMul p).comp ((lensSpaceDrawing r hm).curves.alpha.arc
      (lensSpaceDrawing r hm).continuous_alpha
      (lensSpaceDrawing r hm).curves.intersectionPoints_subset_support_alpha
      ((lensSpaceDrawing r hm).pointEquiv j)) =
      (torusLoop (fun _ ↦ (1 : ℝ)) ![1, 0]).toContinuousMap := ContinuousMap.ext fun t ↦ by
    rw [ContinuousMap.comp_apply]
    exact (congrArg (torusMul p) ((arc_of_straight (lensCurves_alpha_curve hc 0) _ _
      (alpha_mem hc j) (alpha_notMem hc j) _ t).trans
        (congrArg (· + _) (coe_lensPointEquiv hc j)))).trans (torusMul_segment _ j t)
  have hβ (j : ZMod p) : (torusMul p).comp ((lensSpaceDrawing r hm).curves.beta.arc
      (lensSpaceDrawing r hm).continuous_beta
      (lensSpaceDrawing r hm).curves.intersectionPoints_subset_support_beta
      ((lensSpaceDrawing r hm).pointEquiv j)) =
      (torusLoop (fun _ ↦ (1 : ℝ)) ![m, (p : ℤ)]).toContinuousMap := ContinuousMap.ext fun t ↦ by
    rw [ContinuousMap.comp_apply]
    exact (congrArg (torusMul p) ((arc_of_straight (lensCurves_beta_curve hc 0) _ _
      (beta_mem hc j) (beta_notMem hc j) _ t).trans
        (congrArg (· + _) (coe_lensPointEquiv hc j)))).trans (torusMul_segment _ j t)
  exact congrArg₂ (· + ·)
    ((Finset.sum_congr rfl fun j _ ↦ congrArg (c.1 j • pathChain ℤ ·) (hα j)).trans
      (map_sum (zmultiplesHom _ (pathChain ℤ _)) c.1 _).symm)
    ((Finset.sum_congr rfl fun j _ ↦ congrArg (c.2 j • pathChain ℤ ·) (hβ j)).trans
      (map_sum (zmultiplesHom _ (pathChain ℤ _)) c.2 _).symm)

/-- **The class of a cycle of arcs of the lens space diagram.** Under `H₁(ℝ² / ℤ²; ℤ) = ℤ²`, the
class of the singular cycle drawn by a cycle of `α ∪ β` is its total displacement
`TauCeti.HeegaardRegionSystem.lensSpaceArcClass`. -/
theorem torusFirstHomologyEquiv_arcClass_lensSpaceDrawing (hm : (m : ZMod p) = q)
    (c : (lensSpace p q r).arcCycles) :
    torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
      ((lensSpaceDrawing r hm).arcClass c) = lensSpaceArcClass r hm c := by
  set E := torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have h₁ := torusFirstHomologyEquiv_homologyMap_smulVecHom
    ((p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) one_ne_zero ((lensSpaceDrawing r hm).arcClass c)
  have h₂ : (HomologicalComplex.homologyMap ((singularChains ℤ).map
      (TopCat.ofHom (torusMul p))) 1).hom ((lensSpaceDrawing r hm).arcClass c) =
      (∑ j, c.val.1 j) • H₁AddEquivHomology ℤ _
          (loopClass ℤ (X := TopCat.of (UnitAddTorus (Fin 2)))
            (torusLoop (fun _ ↦ (1 : ℝ)) ![1, 0])) +
        (∑ j, c.val.2 j) • H₁AddEquivHomology ℤ _
          (loopClass ℤ (X := TopCat.of (UnitAddTorus (Fin 2)))
            (torusLoop (fun _ ↦ (1 : ℝ)) ![m, (p : ℤ)])) := by
    rw [Drawing.arcClass_apply, homologyMap_H₁AddEquivHomology_mk, loopClass_def, loopClass_def,
      ← map_zsmul, ← map_zsmul, ← map_zsmul, ← map_zsmul, ← map_add, ← map_add]
    exact congrArg _ (congrArg _ (Subtype.ext (map_torusMul_arcChain hm c.val)))
  have h₃ := h₁.symm.trans (congrArg E h₂)
  rw [map_add, map_zsmul, map_zsmul, torusFirstHomologyEquiv_loopClass,
    torusFirstHomologyEquiv_loopClass, Matrix.smul_mulVec, Matrix.one_mulVec] at h₃
  ext i
  refine mul_left_cancel₀ hp ((congrFun h₃ i).trans ?_)
  fin_cases i
  · simpa [mul_comm] using (natCast_mul_lensSpaceArcClass_apply_zero hm c).symm
  · simp [mul_comm]

/-- In the straight drawing of the lens space diagram, the boundaries of domains are
null-homologous. -/
theorem arcClass_domainBoundary_lensSpaceDrawing (hm : (m : ZMod p) = q) (D : ZMod p → ℤ) :
    (lensSpaceDrawing r hm).arcClass
      ⟨_, (lensSpace p q r).domainBoundary_mem_arcCycles D⟩ = 0 := by
  rw [← (torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)).map_eq_zero_iff,
    torusFirstHomologyEquiv_arcClass_lensSpaceDrawing, lensSpaceArcClass_domainBoundary]

/-- In the straight drawing of the lens space diagram, every null-homologous cycle of `α ∪ β` is the
boundary of a domain. -/
theorem mem_range_domainBoundary_of_arcClass_lensSpaceDrawing_eq_zero (hm : (m : ZMod p) = q)
    {c : (lensSpace p q r).arcCycles} (h : (lensSpaceDrawing r hm).arcClass c = 0) :
    c.val ∈ (lensSpace p q r).domainBoundary.range := by
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hc : lensSpaceArcClass r hm c = 0 := by
    rw [← torusFirstHomologyEquiv_arcClass_lensSpaceDrawing, h, map_zero]
  have hmk : CurveHomology.mk _ c = 0 := (lensSpaceCurveHomologyStraightEquiv r hm).injective <| by
    rw [lensSpaceCurveHomologyStraightEquiv_mk, hc, map_zero, QuotientAddGroup.mk_zero]
  obtain ⟨D, hD⟩ := mem_arcRelations_iff.1 ((CurveHomology.mk_eq_zero_iff _).1 hmk)
  obtain ⟨⟨a, ha⟩, b, hb⟩ := mem_curveCycles_iff_exists.1 hD
  -- The whole curves left over have class `a (1, 0) + b (m, p) = 0`, so there are none.
  let e : (lensSpace p q r).arcCycles := c - ⟨_, (lensSpace p q r).domainBoundary_mem_arcCycles D⟩
  have he : lensSpaceArcClass r hm e = 0 := by
    rw [map_sub, hc, lensSpaceArcClass_domainBoundary, sub_zero]
  have hb' : ∑ j, e.val.2 j = p * b 0 := (Finset.sum_congr rfl fun j _ ↦ hb j).trans <| by
    simp [Subsingleton.elim ((lensSpace p q r).beta _) 0]
  have ha' : ∑ j, e.val.1 j = p * a 0 := (Finset.sum_congr rfl fun j _ ↦ ha j).trans <| by
    simp [Subsingleton.elim ((lensSpace p q r).alpha _) 0]
  have hb0 : b 0 = 0 := by
    have h1 := lensSpaceArcClass_apply_one hm e
    rw [he, hb'] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hp
  have ha0 : a 0 = 0 := by
    have h0 := natCast_mul_lensSpaceArcClass_apply_zero hm e
    rw [he, hb', ha', hb0] at h0
    simpa [NeZero.ne p] using h0
  refine ⟨D, (sub_eq_zero.1 (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))).symm⟩
  · rw [ha j, Subsingleton.elim ((lensSpace p q r).alpha j) 0, ha0]
    rfl
  · rw [hb j, Subsingleton.elim ((lensSpace p q r).beta j) 0, hb0]
    rfl

/-- **The curve homology of the lens space diagram embeds in `H₁(T²; ℤ) ⧸ ⟨[α], [β]⟩`** through the
singular cycles drawn by the cycles of `α ∪ β`. -/
theorem curveHomologyMap_lensSpaceDrawing_injective (hm : (m : ZMod p) = q) :
    Function.Injective ((lensSpaceDrawing r hm).curveHomologyMap
      (arcClass_domainBoundary_lensSpaceDrawing hm)) :=
  Drawing.curveHomologyMap_injective _ _ (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
    (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩) fun _ ↦
      mem_range_domainBoundary_of_arcClass_lensSpaceDrawing_eq_zero hm

end HeegaardRegionSystem

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Basic
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.MappingSpace.FreeLoop
public import TauCeti.Topology.PathComponent
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Topology.Homotopy.Homotopic.With

/-!
# Filling width of free-loop families

The width of a continuous family of nullhomotopic free loops is the supremum of the
disk filling areas of its loops. The class width is the infimum of the widths of
all continuous families freely homotopic to it. With the extended nonnegative
reals, the definitions include loops or families without a finite filling bound.

`ModelWithCorners.componentFillingWidth` takes the infimum over a path component of the
mapping space for any topological parameter space. Under `LocallyCompactPair` the component
width agrees with `classFillingWidth` of any representative.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Definition 18.17.
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Function Manifold
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M]
  [TopologicalSpace P] [TopologicalSpace Q]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The supremum of the filling areas of the loops in a continuous null-loop family. -/
def familyFillingWidth (F : C(P, contractibleLoops M)) : ℝ≥0∞ :=
  ⨆ p, fillingArea I ((F p).val ∘ EuclideanSpace.sphereHomeomorphCircle)

/-- The family width as the supremum of the filling areas of its parametrized loops. -/
theorem familyFillingWidth_eq_iSup (F : C(P, contractibleLoops M)) :
    familyFillingWidth I F =
      ⨆ p, fillingArea I ((F p).val ∘ EuclideanSpace.sphereHomeomorphCircle) :=
  (rfl)

/-- A family has width at most `a` exactly when every loop has filling area at most `a`. -/
theorem familyFillingWidth_le_iff {F : C(P, contractibleLoops M)} {a : ℝ≥0∞} :
    familyFillingWidth I F ≤ a ↔
      ∀ p, fillingArea I ((F p).val ∘ EuclideanSpace.sphereHomeomorphCircle) ≤ a :=
  iSup_le_iff

/-- Each loop in a family has filling area at most the width of the family. -/
theorem fillingArea_le_familyFillingWidth (F : C(P, contractibleLoops M)) (p : P) :
    fillingArea I ((F p).val ∘ EuclideanSpace.sphereHomeomorphCircle) ≤ familyFillingWidth I F :=
  (familyFillingWidth_le_iff.mp le_rfl) p

/-- Restricting or reparametrizing a family cannot increase its width. -/
theorem familyFillingWidth_comp_le (F : C(P, contractibleLoops M)) (f : C(Q, P)) :
    familyFillingWidth I (F.comp f) ≤ familyFillingWidth I F :=
  familyFillingWidth_le_iff.mpr fun q ↦ fillingArea_le_familyFillingWidth F (f q)

/-- A surjective parameter map preserves family width. -/
theorem familyFillingWidth_comp_eq (F : C(P, contractibleLoops M)) {f : C(Q, P)}
    (hf : Surjective f) :
    familyFillingWidth I (F.comp f) = familyFillingWidth I F :=
  hf.iSup_comp fun p ↦ fillingArea I ((F p).val ∘ EuclideanSpace.sphereHomeomorphCircle)

/-- A family of constant loops has zero width, even when their basepoints vary. -/
@[simp]
theorem familyFillingWidth_constContractibleLoop (f : C(P, M)) :
    familyFillingWidth I (constContractibleLoop.comp f) = 0 := by
  refine nonpos_iff_eq_zero.mp (familyFillingWidth_le_iff.mpr fun p ↦ ?_)
  simp only [ContinuousMap.comp_apply, coe_constContractibleLoop, ContinuousMap.const_apply,
    Function.comp_def, fillingArea_const, le_refl]

/-- An upper semicontinuous filling-area function on a nonempty compact parameter space attains the
width. -/
theorem exists_fillingArea_eq_familyFillingWidth [CompactSpace P] [Nonempty P]
    (F : C(P, contractibleLoops M))
    (hF : UpperSemicontinuous
      (fun p ↦ fillingArea I ((F p).val ∘ EuclideanSpace.sphereHomeomorphCircle))) :
    ∃ p, fillingArea I ((F p).val ∘ EuclideanSpace.sphereHomeomorphCircle) =
      familyFillingWidth I F := by
  obtain ⟨p, -, hp⟩ := (hF.upperSemicontinuousOn Set.univ).exists_isMaxOn
    Set.univ_nonempty isCompact_univ
  exact ⟨p, le_antisymm (fillingArea_le_familyFillingWidth F p)
    (familyFillingWidth_le_iff.mpr fun q ↦ hp (Set.mem_univ q))⟩

variable (I) in
/-- The infimum of the widths of all continuous null-loop families freely homotopic to `F`. -/
def classFillingWidth (F : C(P, contractibleLoops M)) : ℝ≥0∞ :=
  ⨅ (G : C(P, contractibleLoops M)) (_ : F.Homotopic G), familyFillingWidth I G

/-- The class width as the infimum over all freely homotopic null-loop families. -/
theorem classFillingWidth_eq_iInf (F : C(P, contractibleLoops M)) :
    classFillingWidth I F =
      ⨅ (G : C(P, contractibleLoops M)) (_ : F.Homotopic G), familyFillingWidth I G :=
  (rfl)

/-- The class width is at most the width of any representative of the class. -/
theorem classFillingWidth_le_of_homotopic {F G : C(P, contractibleLoops M)}
    (h : F.Homotopic G) :
    classFillingWidth I F ≤ familyFillingWidth I G :=
  iInf_le_of_le G (iInf_le _ h)

/-- The class width is at most the width of the original family. -/
theorem classFillingWidth_le (F : C(P, contractibleLoops M)) :
    classFillingWidth I F ≤ familyFillingWidth I F :=
  classFillingWidth_le_of_homotopic (ContinuousMap.Homotopic.refl F)

/-- A lower bound for the width of every representative bounds the class width. -/
theorem le_classFillingWidth_iff {F : C(P, contractibleLoops M)} {a : ℝ≥0∞} :
    a ≤ classFillingWidth I F ↔
      ∀ G, F.Homotopic G → a ≤ familyFillingWidth I G :=
  by simp only [classFillingWidth, le_iInf_iff]

/-- A strict upper bound on the class width is witnessed by a representative. -/
theorem classFillingWidth_lt_iff {F : C(P, contractibleLoops M)} {a : ℝ≥0∞} :
    classFillingWidth I F < a ↔
      ∃ G, F.Homotopic G ∧ familyFillingWidth I G < a := by
  simp only [classFillingWidth, iInf_lt_iff, exists_prop]

/-- A class of finite width has representatives within every positive error of its width. -/
theorem exists_familyFillingWidth_lt_add {F : C(P, contractibleLoops M)}
    (hF : classFillingWidth I F ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ G, F.Homotopic G ∧ familyFillingWidth I G < classFillingWidth I F + ε :=
  classFillingWidth_lt_iff.mp (ENNReal.lt_add_right hF hε)

/-- Freely homotopic families have the same class filling width. -/
theorem classFillingWidth_eq_of_homotopic {F G : C(P, contractibleLoops M)}
    (h : F.Homotopic G) :
    classFillingWidth I F = classFillingWidth I G := by
  apply le_antisymm
  · exact le_classFillingWidth_iff.mpr fun _ hG ↦ classFillingWidth_le_of_homotopic (h.trans hG)
  · exact le_classFillingWidth_iff.mpr fun _ hF ↦
      classFillingWidth_le_of_homotopic (h.symm.trans hF)

/-- A class represented by a family of constant loops has zero width. -/
@[simp]
theorem classFillingWidth_constContractibleLoop (f : C(P, M)) :
    classFillingWidth I (constContractibleLoop.comp f) = 0 :=
  nonpos_iff_eq_zero.mp <|
    (classFillingWidth_le _).trans_eq (familyFillingWidth_constContractibleLoop f)

variable (I) in
/-- Infimum of family filling widths over a path component of the continuous mapping space. -/
def _root_.ModelWithCorners.componentFillingWidth
    (c : ZerothHomotopy C(P, contractibleLoops M)) : ℝ≥0∞ :=
  ⨅ (F : C(P, contractibleLoops M)) (_ : c = .mk F), familyFillingWidth I F

/-- The component width is the infimum of widths of all continuous families in the component. -/
theorem componentFillingWidth_eq_iInf
    (c : ZerothHomotopy C(P, contractibleLoops M)) :
    I.componentFillingWidth c =
      ⨅ (F : C(P, contractibleLoops M)) (_ : c = .mk F), familyFillingWidth I F := by
  rw [ModelWithCorners.componentFillingWidth]

/-- When paths of continuous families correspond to homotopies, a component's width agrees
with the homotopy-class width of any representative. -/
@[simp]
theorem _root_.ContinuousMap.componentFillingWidth_mk [LocallyCompactPair P (contractibleLoops M)]
    (F : C(P, contractibleLoops M)) :
    I.componentFillingWidth (.mk F) = classFillingWidth I F := by
  rw [componentFillingWidth_eq_iInf, classFillingWidth_eq_iInf]
  simp only [ZerothHomotopy.mk_eq_mk_iff, ContinuousMap.homotopic_iff_joined]

/-- The width of each representative bounds the component width from above. -/
theorem componentFillingWidth_le {c : ZerothHomotopy C(P, contractibleLoops M)}
    {F : C(P, contractibleLoops M)} (hF : c = .mk F) :
    I.componentFillingWidth c ≤ familyFillingWidth I F := by
  rw [componentFillingWidth_eq_iInf]
  exact iInf_le_of_le F (iInf_le _ hF)

/-- A lower bound for all family widths in the component bounds the component width. -/
theorem le_componentFillingWidth_iff {c : ZerothHomotopy C(P, contractibleLoops M)}
    {a : ℝ≥0∞} : a ≤ I.componentFillingWidth c ↔
      ∀ F, c = .mk F → a ≤ familyFillingWidth I F := by
  simp only [componentFillingWidth_eq_iInf, le_iInf_iff]

/-- A strict upper bound on the component width is attained as a strict bound by some
representative. -/
theorem componentFillingWidth_lt_iff {c : ZerothHomotopy C(P, contractibleLoops M)}
    {a : ℝ≥0∞} : I.componentFillingWidth c < a ↔
      ∃ F, c = .mk F ∧ familyFillingWidth I F < a := by
  simp only [componentFillingWidth_eq_iInf, iInf_lt_iff, exists_prop]

/-- Restricting or reparametrizing families by a continuous map cannot increase component width. -/
theorem componentFillingWidth_map_compRightContinuousMap_le (f : C(Q, P))
    (c : ZerothHomotopy C(P, contractibleLoops M)) :
    I.componentFillingWidth
      (ZerothHomotopy.map (ContinuousMap.compRightContinuousMap _ f) c) ≤
      I.componentFillingWidth c := by
  refine le_componentFillingWidth_iff.mpr fun F hF ↦ ?_
  rw [hF, ZerothHomotopy.map_mk, ContinuousMap.compRightContinuousMap_apply]
  exact (componentFillingWidth_le rfl).trans (familyFillingWidth_comp_le F f)

/-- Changing parameters by a homeomorphism preserves the width of a free component. -/
theorem _root_.Homeomorph.componentFillingWidth_map_compRightContinuousMap (e : Q ≃ₜ P)
    (c : ZerothHomotopy C(P, contractibleLoops M)) :
    I.componentFillingWidth (ZerothHomotopy.map
      (ContinuousMap.compRightContinuousMap _ e.toContinuousMap) c) =
      I.componentFillingWidth c := by
  apply le_antisymm (componentFillingWidth_map_compRightContinuousMap_le e.toContinuousMap c)
  let f := ContinuousMap.compRightContinuousMap (contractibleLoops M) e.toContinuousMap
  let g := ContinuousMap.compRightContinuousMap (contractibleLoops M) e.symm.toContinuousMap
  have h : g.comp f = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro F
    apply ContinuousMap.ext
    intro p
    simp only [f, g, ContinuousMap.comp_apply, ContinuousMap.compRightContinuousMap_apply,
      ContinuousMap.id_apply, Homeomorph.coe_toContinuousMap, e.apply_symm_apply]
  have hc : ZerothHomotopy.map g (ZerothHomotopy.map f c) = c := by
    rw [ZerothHomotopy.map_map, h, ZerothHomotopy.map_id]
  exact (congrArg I.componentFillingWidth hc).symm.le.trans
    (componentFillingWidth_map_compRightContinuousMap_le e.symm.toContinuousMap
      (ZerothHomotopy.map f c))

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Symplectic.Cayley.Smooth
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import TauCeti.Topology.VectorBundle.Complex.Structure
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Cayley paths of complex structures on symplectic vector bundles

Let `V → B` be a real vector bundle of finite rank carrying a field `σ` of symplectic forms on its
fibres, let `J₀` be a continuous complex structure on `V` compatible with `σ` on every fibre and
let `J₁` be one tamed by `σ` on every fibre. At each point `b`, the Cayley chart based at the
compatible structure `J₀ b` identifies the `σ b`-tame complex structures on `V b` with a balanced
convex ball containing `0`, and the linear Cayley path
`TauCeti.SymplecticForm.Compatible.cayleyPath` joins `J₀ b` to `J₁ b` by scaling the Cayley
coordinate of `J₁ b` with `smoothTransition t`. This file assembles these pointwise paths into
the family of continuous complex structures

`J_t = TauCeti.Bundle.ContinuousComplexStructure.cayleyPath h₀ h₁ t`

on `V` (`h₀` and `h₁` are the fibrewise compatibility and tameness hypotheses). Each `J_t` is
tamed by `σ`, and is compatible with `σ` when `J₁` is; `J_t = J₀` for `t ≤ 0` and `J_t = J₁` for
`t ≥ 1`; and the path from a compatible structure to itself is constant. Read backwards,
`t ↦ J_{1 - t}` is the linear contraction of the tame complex structures of each fibre onto `J₀`,
carried out simultaneously over the base.

The value of `J_t` at `b` is the rational expression `J₀ (1 + β C) (1 - β C)⁻¹` in `J₀ b` and
`J₁ b`, where `C = -(1 + J₀ J₁)(1 - J₀ J₁)⁻¹` is the Cayley coordinate of `J₁ b` and
`β = smoothTransition t` (`TauCeti.cayleyPathFormula`). It does not depend on any choice. Both
inverses exist because `J₀ b` is compatible and `J₁ b` is tame; this, and the properties of the
path, are checked by transporting the fibre to the model fibre `F` along a trivialization, since
the linear Cayley chart is stated on normed spaces. Reading an endomorphism of a fibre in a
trivialization is conjugation by a linear isomorphism, an algebra isomorphism, so it commutes
with the rational expression (`ContinuousLinearMap.inCoordinates_cayleyPathFormula`). Hence the
expression is continuous, respectively `C^n`, as a section of the endomorphism bundle along any
continuous, respectively `C^n`, base map wherever its two denominators are invertible
(`ContinuousAt.cayleyPathFormula_hom_bundle`, `ContMDiffAt.cayleyPathFormula_hom_bundle`). In
particular, the path is jointly continuous in the time and the base point
(`TauCeti.Bundle.ContinuousComplexStructure.continuous_cayleyPath`), so it is a homotopy of
continuous complex structures, and for `C^n` structures `J₀` and `J₁` it is jointly `C^n`
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_cayleyPath`). Both statements also hold for
continuous, respectively `C^n`, families of endpoints and times over a parameter space
(`TauCeti.Bundle.ContinuousComplexStructure.continuous_cayleyPath_family`,
`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_cayleyPath_family`).

For the tangent bundle of a manifold, the Cayley path of smooth almost complex structures is
`TauCeti.SmoothTwoForm.Compatible.cayleyPath`. The bundle version applies to symplectic vector
bundles that are not tangent bundles, such as the symplectic normal bundle of a symplectic
submanifold or the vertical bundle of a symplectic mapping torus, on which compatible complex
structures exist by `TauCeti.Bundle.exists_compatible_contMDiff`. No compactness of the base and
no smoothness of `σ` is used.

## Main definitions

* `TauCeti.Bundle.ContinuousComplexStructure.cayleyPath h₀ h₁ t`: the Cayley path at time `t`
  from a compatible complex structure to a tame one on a symplectic vector bundle.

## Main results

* `ContinuousAt.cayleyPathFormula_hom_bundle`, `ContMDiffAt.cayleyPathFormula_hom_bundle`: the
  Cayley path expression of two sections of an endomorphism bundle is continuous, respectively
  `C^n`, wherever its denominators are invertible.
* `TauCeti.Bundle.ContinuousComplexStructure.cayley_almostComplexStructureAt_cayleyPath`: at each
  point, the Cayley coordinate of `J_t` relative to `J₀` is `smoothTransition t` times that of
  `J₁`.
* `TauCeti.Bundle.ContinuousComplexStructure.tames_cayleyPath`,
  `TauCeti.Bundle.ContinuousComplexStructure.compatible_cayleyPath`: the path consists of tame
  structures, and of compatible ones for a compatible endpoint.
* `TauCeti.Bundle.ContinuousComplexStructure.cayleyPath_of_nonpos`,
  `TauCeti.Bundle.ContinuousComplexStructure.cayleyPath_of_one_le`,
  `TauCeti.Bundle.ContinuousComplexStructure.cayleyPath_self`: the path is constant on both
  collars, and constant when its endpoints agree.
* `TauCeti.Bundle.ContinuousComplexStructure.continuous_cayleyPath`,
  `TauCeti.Bundle.ContinuousComplexStructure.continuous_cayleyPath_family`: joint continuity in
  the time and the base point.
* `TauCeti.Bundle.ContinuousComplexStructure.contMDiff_cayleyPath`,
  `TauCeti.Bundle.ContinuousComplexStructure.contMDiff_cayleyPath_family`: joint `C^n`
  regularity in the time and the base point.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.5 (the Cayley chart on compatible and tame complex structures)
  and Section 2.6 (contractibility of the spaces of compatible and tame complex structures on a
  symplectic vector bundle).
-/

public section

noncomputable section

open Bundle Filter Real
open scoped Manifold Topology ContDiff

/-! ### The Cayley path expression in coordinates -/

section Coordinates

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- Reading endomorphisms of a fibre in the coordinates of a trivialization commutes with the
Cayley path expression: reading in coordinates is conjugation by the fibre equivalence of the
trivialization, an algebra isomorphism. -/
theorem ContinuousLinearMap.inCoordinates_cayleyPathFormula {b₀ b : B}
    (hb : b ∈ (trivializationAt F V b₀).baseSet) (c : ℝ) (A C : V b →L[ℝ] V b) :
    inCoordinates F V F V b₀ b b₀ b (TauCeti.cayleyPathFormula c A C) =
      TauCeti.cayleyPathFormula c (inCoordinates F V F V b₀ b b₀ b A)
        (inCoordinates F V F V b₀ b b₀ b C) := by
  simp only [inCoordinates_eq_conjContinuousAlgEquiv hb, TauCeti.map_cayleyPathFormula]

/-- Read in the coordinates of a trivialization, the first denominator `1 - A C` of the Cayley path
expression is invertible exactly when it is invertible on the fibre. -/
theorem ContinuousLinearMap.isUnit_one_sub_inCoordinates_mul_iff {b₀ b : B}
    (hb : b ∈ (trivializationAt F V b₀).baseSet) {A C : V b →L[ℝ] V b} :
    IsUnit (1 - inCoordinates F V F V b₀ b b₀ b A * inCoordinates F V F V b₀ b b₀ b C) ↔
      IsUnit (1 - A * C) := by
  simp only [inCoordinates_eq_conjContinuousAlgEquiv hb, TauCeti.isUnit_one_sub_map_mul_map_iff]

/-- Read in the coordinates of a trivialization, the second denominator `1 - c C'` of the Cayley
path expression, for the Cayley coordinate `C'` of `C` relative to `A`, is invertible exactly when
it is invertible on the fibre. -/
theorem ContinuousLinearMap.isUnit_one_sub_smul_cayleyFormula_inCoordinates_iff {b₀ b : B}
    (hb : b ∈ (trivializationAt F V b₀).baseSet) {c : ℝ} {A C : V b →L[ℝ] V b} :
    IsUnit (1 - c • TauCeti.cayleyFormula (inCoordinates F V F V b₀ b b₀ b A)
        (inCoordinates F V F V b₀ b b₀ b C)) ↔
      IsUnit (1 - c • TauCeti.cayleyFormula A C) := by
  simp only [inCoordinates_eq_conjContinuousAlgEquiv hb,
    TauCeti.isUnit_one_sub_smul_cayleyFormula_map_iff]

variable [CompleteSpace F]

/-- **Continuity of the Cayley path expression in an endomorphism bundle.** For families `A q`
and `C q` of endomorphisms of the fibres over a base map `f`, continuous at `q₀` as sections of
the endomorphism bundle, and a time `c` continuous at `q₀`, the Cayley path expression
`cayleyPathFormula (c q) (A q) (C q)` is continuous at `q₀` as soon as both its denominators are
invertible at `q₀`. -/
theorem ContinuousAt.cayleyPathFormula_hom_bundle {P : Type*} [TopologicalSpace P] {f : P → B}
    {c : P → ℝ} {A C : (q : P) → V (f q) →L[ℝ] V (f q)} {q₀ : P}
    (hf : ContinuousAt f q₀) (hc : ContinuousAt c q₀)
    (hA : ContinuousAt (fun q ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun b ↦ V b →L[ℝ] V b) (f q) (A q)) q₀)
    (hC : ContinuousAt (fun q ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun b ↦ V b →L[ℝ] V b) (f q) (C q)) q₀)
    (hu₁ : IsUnit (1 - A q₀ * C q₀))
    (hu₂ : IsUnit (1 - c q₀ • TauCeti.cayleyFormula (A q₀) (C q₀))) :
    ContinuousAt (fun q ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) (f q)
      (TauCeti.cayleyPathFormula (c q) (A q) (C q))) q₀ := by
  rw [continuousAt_hom_bundle]
  refine ⟨hf, ?_⟩
  have hb₀ := mem_baseSet_trivializationAt F V (f q₀)
  have hu₁' := (ContinuousLinearMap.isUnit_one_sub_inCoordinates_mul_iff hb₀).2 hu₁
  have hu₂' := (ContinuousLinearMap.isUnit_one_sub_smul_cayleyFormula_inCoordinates_iff hb₀).2 hu₂
  -- In coordinates, the expression is the composite of the smooth rational map on operators with
  -- the coordinates of `c`, `A` and `C`.
  refine ((TauCeti.contDiffAt_cayleyPathFormula (n := 0) hu₁' hu₂').continuousAt.comp
    (f := fun q ↦ (c q, ContinuousLinearMap.inCoordinates F V F V (f q₀) (f q) (f q₀) (f q) (A q),
      ContinuousLinearMap.inCoordinates F V F V (f q₀) (f q) (f q₀) (f q) (C q)))
    (hc.prodMk (((continuousAt_hom_bundle _ _).1 hA).2.prodMk
      ((continuousAt_hom_bundle _ _).1 hC).2))).congr ?_
  filter_upwards [hf.preimage_mem_nhds ((trivializationAt F V (f q₀)).open_baseSet.mem_nhds hb₀)]
    with q hq
  exact (ContinuousLinearMap.inCoordinates_cayleyPathFormula hq _ _ _).symm

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]

/-- **Smoothness of the Cayley path expression in an endomorphism bundle.** For families `A q`
and `C q` of endomorphisms of the fibres over a base map `f`, `C^n` at `q₀` as sections of the
endomorphism bundle, and a time `c` which is `C^n` at `q₀`, the Cayley path expression
`cayleyPathFormula (c q) (A q) (C q)` is `C^n` at `q₀` as soon as both its denominators are
invertible at `q₀`. Only pointwise regularity and invertibility are needed. -/
theorem ContMDiffAt.cayleyPathFormula_hom_bundle {n : WithTop ℕ∞} {f : P → B} {c : P → ℝ}
    {A C : (q : P) → V (f q) →L[ℝ] V (f q)} {q₀ : P}
    (hf : ContMDiffAt IP IB n f q₀) (hc : ContMDiffAt IP 𝓘(ℝ) n c q₀)
    (hA : ContMDiffAt IP (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) (f q) (A q)) q₀)
    (hC : ContMDiffAt IP (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) (f q) (C q)) q₀)
    (hu₁ : IsUnit (1 - A q₀ * C q₀))
    (hu₂ : IsUnit (1 - c q₀ • TauCeti.cayleyFormula (A q₀) (C q₀))) :
    ContMDiffAt IP (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) (f q)
        (TauCeti.cayleyPathFormula (c q) (A q) (C q))) q₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨hf, ?_⟩
  have hb₀ := mem_baseSet_trivializationAt F V (f q₀)
  have hu₁' := (ContinuousLinearMap.isUnit_one_sub_inCoordinates_mul_iff hb₀).2 hu₁
  have hu₂' := (ContinuousLinearMap.isUnit_one_sub_smul_cayleyFormula_inCoordinates_iff hb₀).2 hu₂
  -- In coordinates, the expression is the composite of the smooth rational map on operators with
  -- the coordinates of `c`, `A` and `C`.
  refine ((TauCeti.contDiffAt_cayleyPathFormula hu₁' hu₂').comp_contMDiffAt
    (f := fun q ↦ (c q, ContinuousLinearMap.inCoordinates F V F V (f q₀) (f q) (f q₀) (f q) (A q),
      ContinuousLinearMap.inCoordinates F V F V (f q₀) (f q) (f q₀) (f q) (C q)))
    (hc.prodMk_space (((contMDiffAt_hom_bundle _).1 hA).2.prodMk_space
      ((contMDiffAt_hom_bundle _).1 hC).2))).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    ((trivializationAt F V (f q₀)).open_baseSet.mem_nhds hb₀)] with q hq
  exact ContinuousLinearMap.inCoordinates_cayleyPathFormula hq _ _ _

end Coordinates

namespace TauCeti.Bundle.ContinuousComplexStructure

/-! ### The Cayley path on a symplectic vector bundle -/

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {σ : ∀ b, SymplecticForm (V b)} {J₀ J₁ : ContinuousComplexStructure F V}

section Fiber

variable {b : B} (K : V b ≃L[ℝ] F)

variable (h₀ : (σ b).Compatible (J₀.almostComplexStructureAt b))
  (h₁ : (σ b).Tames (J₁.almostComplexStructureAt b))

include K h₀ h₁ in
/-- The two denominators of the Cayley path expression in `J₀ b` and `J₁ b` are invertible. -/
private theorem isUnit_cayley {c : ℝ} (hc : |c| ≤ 1) :
    IsUnit (1 - J₀ b * J₁ b) ∧ IsUnit (1 - c • cayleyFormula (J₀ b) (J₁ b)) := by
  have h₀' := h₀.transport K.toLinearEquiv
  have h₁' := h₁.transport K.toLinearEquiv
  exact ⟨(isUnit_one_sub_map_mul_map_iff K.conjContinuousAlgEquiv).1
      (h₀'.tames.isUnit_one_sub_mul_of_toLinearMap h₁'
        (J₀.toLinearMap_conjContinuousAlgEquiv K) (J₁.toLinearMap_conjContinuousAlgEquiv K)),
    (isUnit_one_sub_smul_cayleyFormula_map_iff K.conjContinuousAlgEquiv).1
      (h₀'.isUnit_one_sub_smul_cayleyFormula h₁' hc
        (J₀.toLinearMap_conjContinuousAlgEquiv K) (J₁.toLinearMap_conjContinuousAlgEquiv K))⟩

/-- Transported to the model fibre, the Cayley path expression in `J₀ b` and `J₁ b` is the linear
Cayley path between the transported structures. -/
private theorem conj_cayleyPathFormula (t : ℝ) :
    K.conjContinuousAlgEquiv (cayleyPathFormula (smoothTransition t) (J₀ b) (J₁ b)) =
      LinearMap.toContinuousLinearMap ((h₀.transport K.toLinearEquiv).cayleyPath
        (h₁.transport K.toLinearEquiv) t).toLinearMap := by
  rw [map_cayleyPathFormula, SymplecticForm.Compatible.toContinuousLinearMap_cayleyPath
    (h₀.transport K.toLinearEquiv) (h₁.transport K.toLinearEquiv) t
    (J₀.toLinearMap_conjContinuousAlgEquiv K) (J₁.toLinearMap_conjContinuousAlgEquiv K)]

/-- The Cayley path expression in `J₀ b` and `J₁ b` is the linear Cayley path between the
transported structures, read back through `K`. -/
private theorem cayleyPathFormula_apply_eq (t : ℝ) (v : V b) :
    cayleyPathFormula (smoothTransition t) (J₀ b) (J₁ b) v =
      K.symm ((h₀.transport K.toLinearEquiv).cayleyPath (h₁.transport K.toLinearEquiv) t
        (K v)) := by
  have h := ContinuousLinearMap.ext_iff.1 (conj_cayleyPathFormula K h₀ h₁ t) (K v)
  simp only [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, LinearMap.coe_toContinuousLinearMap'] at h
  rw [← h, ContinuousLinearEquiv.symm_apply_apply]

end Fiber

/-- The identification of the fibre `V b` with the model fibre `F` by the preferred trivialization
at `b`, along which the linear Cayley chart is applied. -/
private def fiberModelEquiv (b : B) : V b ≃L[ℝ] F :=
  (trivializationAt F V b).continuousLinearEquivAt ℝ b (mem_baseSet_trivializationAt F V b)

variable (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b))
  (h₁ : ∀ b, (σ b).Tames (J₁.almostComplexStructureAt b))

/-- **The Cayley path of complex structures on a symplectic vector bundle.** For a complex
structure `J₀` compatible with `σ` and a complex structure `J₁` tamed by `σ` on every fibre, the
Cayley path at time `t` is the continuous complex structure whose value at `b` is the linear
Cayley path from `J₀ b` to `J₁ b` at time `t`: the tame structure whose Cayley coordinate
relative to `J₀ b` is `smoothTransition t` times that of `J₁ b`. It is `J₀` for `t ≤ 0` and `J₁`
for `1 ≤ t`. -/
def cayleyPath (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b))
    (h₁ : ∀ b, (σ b).Tames (J₁.almostComplexStructureAt b)) (t : ℝ) :
    ContinuousComplexStructure F V where
  toFun b := cayleyPathFormula (smoothTransition t) (J₀ b) (J₁ b)
  comp_self b := by
    -- Transported to the model fibre, this is the square of an almost complex structure.
    ext v
    simp [cayleyPathFormula_apply_eq (fiberModelEquiv b) (h₀ b) (h₁ b)]
  continuous := continuous_iff_continuousAt.2 fun b ↦
    ContinuousAt.cayleyPathFormula_hom_bundle continuousAt_id continuousAt_const
      J₀.continuous.continuousAt J₁.continuous.continuousAt
      (isUnit_cayley (fiberModelEquiv b) (h₀ b) (h₁ b) (smoothTransition.abs_le_one t)).1
      (isUnit_cayley (fiberModelEquiv b) (h₀ b) (h₁ b) (smoothTransition.abs_le_one t)).2

/-- The value of the Cayley path at `b` is the Cayley path expression in `J₀ b` and `J₁ b`. -/
@[simp]
theorem cayleyPath_apply (t : ℝ) (b : B) :
    cayleyPath h₀ h₁ t b = cayleyPathFormula (smoothTransition t) (J₀ b) (J₁ b) :=
  (rfl)

/-- Transported to the model fibre along any identification `K`, the Cayley path at `b` is the
linear Cayley path between the transported endpoints. -/
theorem transport_almostComplexStructureAt_cayleyPath (t : ℝ) (b : B) (K : V b ≃L[ℝ] F) :
    ((cayleyPath h₀ h₁ t).almostComplexStructureAt b).transport K.toLinearEquiv =
      ((h₀ b).transport K.toLinearEquiv).cayleyPath ((h₁ b).transport K.toLinearEquiv) t := by
  refine AlmostComplexStructure.ext fun w ↦ ?_
  simp [cayleyPathFormula_apply_eq K (h₀ b) (h₁ b)]

/-- At every point, the Cayley coordinate of `J_t` relative to `J₀` is the Cayley coordinate of
`J₁` scaled by `smoothTransition t`. Since tame structures are determined by their Cayley
coordinate relative to a compatible structure, this characterizes the path. -/
@[simp]
theorem cayley_almostComplexStructureAt_cayleyPath (t : ℝ) (b : B) :
    (J₀.almostComplexStructureAt b).cayley ((cayleyPath h₀ h₁ t).almostComplexStructureAt b) =
      smoothTransition t •
        (J₀.almostComplexStructureAt b).cayley (J₁.almostComplexStructureAt b) := by
  -- Conjugation by the fibre identification is an algebra isomorphism, so it commutes with the
  -- Cayley transform and reduces the claim to the linear Cayley path on the model fibre.
  let K : V b ≃L[ℝ] F := fiberModelEquiv b
  let e := K.toLinearEquiv.conjAlgEquiv ℝ
  refine e.injective ?_
  have hcayley (J : ContinuousComplexStructure F V) :
      e ((J₀.almostComplexStructureAt b).cayley (J.almostComplexStructureAt b)) =
        ((J₀.almostComplexStructureAt b).transport K.toLinearEquiv).cayley
          ((J.almostComplexStructureAt b).transport K.toLinearEquiv) := by
    simp only [AlmostComplexStructure.cayley_eq_cayleyFormula, map_cayleyFormula,
      AlmostComplexStructure.transport_toLinearMap, LinearEquiv.conj_apply, e,
      LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_assoc]
  rw [map_smul, hcayley, hcayley, transport_almostComplexStructureAt_cayleyPath]
  exact SymplecticForm.Compatible.cayley_cayleyPath _ _ t

/-- Every structure on the Cayley path is tamed by `σ`. -/
theorem tames_cayleyPath (t : ℝ) (b : B) :
    (σ b).Tames ((cayleyPath h₀ h₁ t).almostComplexStructureAt b) := by
  rw [← SymplecticForm.tames_transport_iff _ _ (fiberModelEquiv (F := F) b).toLinearEquiv,
    transport_almostComplexStructureAt_cayleyPath]
  exact SymplecticForm.Compatible.tames_cayleyPath _ _ t

/-- For a compatible endpoint, every structure on the Cayley path is compatible with `σ`. -/
theorem compatible_cayleyPath (h₁ : ∀ b, (σ b).Compatible (J₁.almostComplexStructureAt b))
    (t : ℝ) (b : B) :
    (σ b).Compatible ((cayleyPath h₀ (fun b ↦ (h₁ b).tames) t).almostComplexStructureAt b) := by
  rw [← SymplecticForm.compatible_transport_iff _ _ (fiberModelEquiv (F := F) b).toLinearEquiv,
    transport_almostComplexStructureAt_cayleyPath]
  exact SymplecticForm.Compatible.compatible_cayleyPath _ ((h₁ b).transport _) t

/-- The Cayley path agrees with `J₀` on the whole incoming collar `t ≤ 0`. -/
@[simp]
theorem cayleyPath_of_nonpos {t : ℝ} (ht : t ≤ 0) : cayleyPath h₀ h₁ t = J₀ :=
  ext fun b v ↦ by
    rw [cayleyPath_apply, cayleyPathFormula_apply_eq (fiberModelEquiv b) (h₀ b) (h₁ b),
      SymplecticForm.Compatible.cayleyPath_of_nonpos _ _ ht]
    simp

/-- The Cayley path agrees with `J₁` on the whole outgoing collar `1 ≤ t`. -/
@[simp]
theorem cayleyPath_of_one_le {t : ℝ} (ht : 1 ≤ t) : cayleyPath h₀ h₁ t = J₁ :=
  ext fun b v ↦ by
    rw [cayleyPath_apply, cayleyPathFormula_apply_eq (fiberModelEquiv b) (h₀ b) (h₁ b),
      SymplecticForm.Compatible.cayleyPath_of_one_le _ _ ht]
    simp

/-- The Cayley path from a compatible structure to itself is constant. -/
@[simp]
theorem cayleyPath_self (t : ℝ) : cayleyPath h₀ (fun b ↦ (h₀ b).tames) t = J₀ :=
  ext fun b v ↦ by
    rw [cayleyPath_apply, cayleyPathFormula_apply_eq (fiberModelEquiv b) (h₀ b) (h₀ b).tames,
      SymplecticForm.Compatible.cayleyPath_self]
    simp

/-! ### Continuity -/

section Continuity

variable {P : Type*} [TopologicalSpace P]

/-- **Continuous families of Cayley paths.** For families `K₀ p` of complex structures compatible
with `σ` and `K₁ p` of complex structures tamed by `σ`, depending continuously on a parameter `p`
in the sense that `(p, b) ↦ K₀ p b` and `(p, b) ↦ K₁ p b` are continuous sections of the
endomorphism bundle along the projection `P × B → B`, and a continuous time `τ p`, the Cayley
paths `(p, b) ↦ cayleyPath (K₀ p) (K₁ p) (τ p) b` form a continuous section along the same
projection. -/
theorem continuous_cayleyPath_family {K₀ K₁ : P → ContinuousComplexStructure F V}
    (hc₀ : ∀ p b, (σ b).Compatible ((K₀ p).almostComplexStructureAt b))
    (hc₁ : ∀ p b, (σ b).Tames ((K₁ p).almostComplexStructureAt b))
    (hs₀ : Continuous fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b)
      q.2 (K₀ q.1 q.2))
    (hs₁ : Continuous fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b)
      q.2 (K₁ q.1 q.2))
    {τ : P → ℝ} (hτ : Continuous τ) :
    Continuous fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) q.2
      (cayleyPath (hc₀ q.1) (hc₁ q.1) (τ q.1) q.2) :=
  continuous_iff_continuousAt.2 fun q₀ ↦
    ContinuousAt.cayleyPathFormula_hom_bundle continuousAt_snd
      (smoothTransition.continuous.comp (hτ.comp continuous_fst)).continuousAt
      hs₀.continuousAt hs₁.continuousAt
      (isUnit_cayley (fiberModelEquiv q₀.2) (hc₀ q₀.1 q₀.2) (hc₁ q₀.1 q₀.2)
        (smoothTransition.abs_le_one (τ q₀.1))).1
      (isUnit_cayley (fiberModelEquiv q₀.2) (hc₀ q₀.1 q₀.2) (hc₁ q₀.1 q₀.2)
        (smoothTransition.abs_le_one (τ q₀.1))).2

/-- **The Cayley path is jointly continuous.** `(t, b) ↦ J_t b` is a continuous section of the
endomorphism bundle of `V` along the projection `ℝ × B → B`, so the Cayley path is a homotopy of
continuous complex structures from `J₀` to `J₁`. -/
theorem continuous_cayleyPath :
    Continuous fun p : ℝ × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) p.2
      (cayleyPath h₀ h₁ p.1 p.2) :=
  -- This is the case of constant endpoint families, with the time as parameter.
  continuous_cayleyPath_family (K₀ := fun _ : ℝ ↦ J₀) (K₁ := fun _ : ℝ ↦ J₁) (fun _ ↦ h₀)
    (fun _ ↦ h₁) (J₀.continuous.comp continuous_snd) (J₁.continuous.comp continuous_snd)
    continuous_id

end Continuity

/-! ### Smoothness -/

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] {n : ℕ∞}

/-- **Smooth families of Cayley paths.** For families `K₀ p` of complex structures compatible with
`σ` and `K₁ p` of complex structures tamed by `σ`, depending `C^n` on a parameter `p` in a
manifold `P` in the sense that `(p, b) ↦ K₀ p b` and `(p, b) ↦ K₁ p b` are `C^n` sections of the
endomorphism bundle along the projection `P × B → B`, and a `C^n` time `τ p`, the Cayley paths
`(p, b) ↦ cayleyPath (K₀ p) (K₁ p) (τ p) b` form a `C^n` section along the same projection. -/
theorem contMDiff_cayleyPath_family {K₀ K₁ : P → ContinuousComplexStructure F V}
    (hc₀ : ∀ p b, (σ b).Compatible ((K₀ p).almostComplexStructureAt b))
    (hc₁ : ∀ p b, (σ b).Tames ((K₁ p).almostComplexStructureAt b))
    (hs₀ : ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) q.2
        (K₀ q.1 q.2)))
    (hs₁ : ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) q.2
        (K₁ q.1 q.2)))
    {τ : P → ℝ} (hτ : ContMDiff IP 𝓘(ℝ) n τ) :
    ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) q.2
        (cayleyPath (hc₀ q.1) (hc₁ q.1) (τ q.1) q.2)) := fun q₀ ↦
  ContMDiffAt.cayleyPathFormula_hom_bundle contMDiffAt_snd
    (smoothTransition.contDiff.contMDiff.comp (hτ.comp contMDiff_fst)).contMDiffAt
    (hs₀ q₀) (hs₁ q₀)
    (isUnit_cayley (fiberModelEquiv q₀.2) (hc₀ q₀.1 q₀.2) (hc₁ q₀.1 q₀.2)
      (smoothTransition.abs_le_one (τ q₀.1))).1
    (isUnit_cayley (fiberModelEquiv q₀.2) (hc₀ q₀.1 q₀.2) (hc₁ q₀.1 q₀.2)
      (smoothTransition.abs_le_one (τ q₀.1))).2

/-- **The Cayley path is jointly smooth.** For `C^n` structures `J₀` and `J₁`, `(t, b) ↦ J_t b` is
a `C^n` section of the endomorphism bundle of `V` along the projection `ℝ × B → B`. -/
theorem contMDiff_cayleyPath
    (hJ₀ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J₀ b)))
    (hJ₁ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J₁ b))) :
    ContMDiff (𝓘(ℝ).prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun p : ℝ × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) p.2
        (cayleyPath h₀ h₁ p.1 p.2)) :=
  -- This is the case of constant endpoint families, with the time as parameter.
  contMDiff_cayleyPath_family (K₀ := fun _ : ℝ ↦ J₀) (K₁ := fun _ : ℝ ↦ J₁) (fun _ ↦ h₀)
    (fun _ ↦ h₁) (hJ₀.comp contMDiff_snd) (hJ₁.comp contMDiff_snd) contMDiff_id

/-- For `C^n` structures `J₀` and `J₁`, the Cayley path at each time is a `C^n` section of the
endomorphism bundle of `V`. -/
theorem contMDiff_cayleyPath_apply
    (hJ₀ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J₀ b)))
    (hJ₁ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J₁ b)))
    (t : ℝ) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b
        (cayleyPath h₀ h₁ t b)) :=
  (contMDiff_cayleyPath h₀ h₁ hJ₀ hJ₁).comp (contMDiff_const.prodMk contMDiff_id)

end TauCeti.Bundle.ContinuousComplexStructure

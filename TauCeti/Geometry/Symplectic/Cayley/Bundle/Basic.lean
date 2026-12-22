/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Symplectic.Cayley.Smooth
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# The Cayley path expression on endomorphism bundles

For two endomorphisms `A` and `C` of a fibre of a real vector bundle `V → B` and a scalar `c`,
`TauCeti.cayleyPathFormula c A C = A (1 + c C') (1 - c C')⁻¹` with `C' = TauCeti.cayleyFormula A C`
is the rational expression giving the linear Cayley path. Reading an endomorphism of a fibre in
the coordinates of a trivialization is conjugation by the fibre equivalence of the trivialization,
an algebra isomorphism, so it commutes with this expression
(`ContinuousLinearMap.inCoordinates_cayleyPathFormula`) and preserves the invertibility of its two
denominators. Since the expression is a smooth map of operators wherever its denominators are
invertible, it is continuous as a section of the endomorphism bundle along any continuous base map
wherever its two denominators are invertible (`ContinuousAt.cayleyPathFormula_hom_bundle`).
The `C^n` version over manifolds is in `TauCeti.Geometry.Symplectic.Cayley.Bundle.Smooth`.

Nothing here involves complex structures or symplectic forms; these lemmas are used for the Cayley
paths of complex structures on symplectic vector bundles in
`TauCeti.Topology.VectorBundle.Complex.Cayley`.

## Main results

* `ContinuousLinearMap.inCoordinates_cayleyPathFormula`: reading in coordinates commutes with the
  Cayley path expression.
* `ContinuousLinearMap.isUnit_one_sub_inCoordinates_mul_iff`,
  `ContinuousLinearMap.isUnit_one_sub_smul_cayleyFormula_inCoordinates_iff`: the two denominators
  are invertible in coordinates exactly when they are invertible on the fibre.
* `ContinuousAt.cayleyPathFormula_hom_bundle`: the Cayley path expression of two sections of an
  endomorphism bundle is continuous wherever its denominators are invertible.
-/

public section

noncomputable section

open Bundle Filter
open scoped Topology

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

end Coordinates

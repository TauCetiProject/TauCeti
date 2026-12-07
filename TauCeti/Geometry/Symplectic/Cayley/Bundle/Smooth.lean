/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Symplectic.Cayley.Bundle.Basic

/-!
# Smoothness of the Cayley path expression on endomorphism bundles

For two endomorphisms `A` and `C` of a fibre of a real vector bundle `V → B` over a manifold and a
scalar `c`, `TauCeti.cayleyPathFormula c A C` is the rational expression giving the linear Cayley
path. Read in a trivialization it is the same rational expression in the coordinates of `A` and
`C` (`ContinuousLinearMap.inCoordinates_cayleyPathFormula`), and that expression is a smooth map
of operators wherever its denominators are invertible. Hence the expression is `C^n` as a section
of the endomorphism bundle along any `C^n` base map wherever its two denominators are invertible
(`ContMDiffAt.cayleyPathFormula_hom_bundle`).

## Main results

* `ContMDiffAt.cayleyPathFormula_hom_bundle`: the Cayley path expression of two sections of an
  endomorphism bundle is `C^n` wherever its denominators are invertible.
-/

public section

noncomputable section

open Bundle Filter
open scoped Manifold Topology ContDiff

section Coordinates

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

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

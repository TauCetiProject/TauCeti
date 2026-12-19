/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.LineBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.Section.Zeros

/-!
# The divisor sheaf of the zeros of a line section

A holomorphic line section with a nonzero value on a compact preconnected Riemann surface
has finitely many zeros, each of finite order. Their multiplicities give a divisor `D`.
The comparison `holomorphicSectionSheafIsoDivisorSheaf` then identifies the sheaf of
holomorphic sections with `𝒪(D)` by division by this section.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§16, 29.
-/

public section

open Bundle CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

open TauCeti.AlgebraicGeometry (WeilDivisor)

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [PreconnectedSpace X]
  {L : X → Type u} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle ℂ L] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [VectorBundle ℂ ℂ L]
  [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)]

/-- A holomorphic section `σ` of a line bundle `L` with a nonzero value presents `𝒪(L)` as
the sheaf of the divisor whose coefficient at each point is the vanishing order of `σ`. -/
theorem exists_divisorSheaf_iso_of_section {σ : ∀ x, L x}
    (hσ : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) 1 (fun y ↦ TotalSpace.mk' ℂ y (σ y)))
    (hne : ∃ y, σ y ≠ 0) :
    ∃ D : WeilDivisor X,
      (∀ x, D x = (analyticOrderNatAt (preferredChartReading ℂ ℂ σ x) (chartAt ℂ x x) : ℤ)) ∧
      Nonempty (holomorphicSectionSheaf 𝓘(ℂ) ℂ L ≅ divisorSheaf D) := by
  let m (x : X) : ℤ := analyticOrderNatAt (preferredChartReading ℂ ℂ σ x) (chartAt ℂ x x)
  have hm : (Function.support m).Finite := by
    have hf := finite_setOf_section_eq_zero_of_contMDiff hσ hne
    rw [← setOf_analyticOrderNatAt_preferredChartReading_pos_eq_setOf_section_eq_zero hσ hne] at hf
    refine hf.subset fun x hx ↦ Nat.pos_of_ne_zero fun h ↦ ?_
    exact hx (by simp [m, h])
  refine ⟨Finsupp.ofSupportFinite m hm, fun x ↦ congrFun Finsupp.ofSupportFinite_coe x,
    ⟨holomorphicSectionSheafIsoDivisorSheaf σ (fun x ↦ ?_) (fun x ↦ ?_)⟩⟩
  · rw [meromorphicAt_def, ← preferredChartReading_eq_comp]
    exact (analyticAt_preferredChartReading (hσ x)).meromorphicAt
  · rw [meromorphicOrderAt_def, ← preferredChartReading_eq_comp,
      (analyticAt_preferredChartReading (hσ x)).meromorphicOrderAt_eq]
    have hfin := analyticOrderAt_preferredChartReading_ne_top_of_contMDiff hσ hne x
    rw [Finsupp.ofSupportFinite_coe]
    unfold m analyticOrderNatAt
    exact (congrArg (ENat.map (Nat.cast : ℕ → ℤ)) (ENat.natCast_toNat hfin).symm).trans
      (ENat.map_natCast _ _)

end TauCeti.RiemannSurface

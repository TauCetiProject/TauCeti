/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
import TauCeti.LinearAlgebra.Prod.Graph

/-!
# Sections meeting the zero section transversally

Let `s` be a section of a vector bundle `V → B` with fibre model `F`, over a manifold modelled on
`E`, and let `b` be a zero of `s`. The graph `x ↦ (x, s x)` of `s` and the zero section of `V` both
pass through the zero vector `0_b`. In the preferred chart of the total space at `0_b` its tangent
space is `E × F`; there the differential of the zero section is `u ↦ (u, 0)`, with range the
axis `E × 0` (`TauCeti.Bundle.range_mfderiv_zeroSection`), and that of `s` is `u ↦ (u, c' u)`, with
range the graph of `c'` (`TauCeti.Manifold.range_mfderiv_totalSpaceMk`), where `c'` is the
derivative of the fibre coordinate of `s` in the preferred trivialization at `b`. At a zero of `s`
that trivialization identifies `c'` with the intrinsic linearization `L` of `s` at `b`
(`TauCeti.sectionLinearization`, `TauCeti.injective_sectionLinearization_iff`,
`TauCeti.surjective_sectionLinearization_iff`). So the two tangent
spaces at `0_b` are the axis `E × 0` and the graph of `c'`, and the linear algebra of
`LinearMap.isCompl_range_inl_graph_iff` turns transversality into a condition on `L`:

* the two tangent spaces meet only in `0` exactly when `L` is injective;
* they span the tangent space of the total space exactly when `L` is surjective;
* they are complementary, so that the graph of `s` meets the zero section transversally at `0_b`,
  exactly when `L` is bijective.

For a bundle whose rank is the dimension of the base, such as the cotangent bundle with the
differential of a function as section, these three conditions agree, and the transverse
intersections of the graph of `s` with the zero section are exactly the regular zeros of `s`.

The statements compare the two ranges inside the model `E × F` of the tangent spaces of the total
space, which is the tangent space at `0_b` when `s b = 0`.

## Main results

* `TauCeti.Bundle.disjoint_range_mfderiv_zeroSection_iff_injective_sectionLinearization`,
  `TauCeti.Bundle.codisjoint_range_mfderiv_zeroSection_iff_surjective_sectionLinearization` and
  `TauCeti.Bundle.isCompl_range_mfderiv_zeroSection_iff_bijective_sectionLinearization`: the
  tangent spaces of the zero section and of the graph of `s` at `0_b` meet trivially, span, or are
  complementary exactly when the linearization of `s` at `b` is injective, surjective, or
  bijective.

## References

* M. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976, Chapter 3,
  §2 (transversality of a section to the zero section).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications **52**, 2012, Appendix A.3 (the vertical differential of a section at a zero).
-/

public section

open Bundle Function Set
open scoped Manifold

namespace TauCeti.Bundle

variable {𝕜 B E H F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {s : ∀ b, V b} {b : B}

/-- **The tangent spaces of a section and the zero section meet trivially exactly at an injective
zero.** At a zero `b` of a section `s`, differentiable as a map into the total space, the tangent
spaces of the zero section and of the graph of `s` at `0_b` meet only in `0` exactly when the
linearization of `s` at `b` is injective. -/
theorem disjoint_range_mfderiv_zeroSection_iff_injective_sectionLinearization
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) b)
    (h0 : s b = 0) :
    Disjoint
        (LinearMap.range (mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b).toLinearMap)
        (LinearMap.range
          (mfderiv I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) b).toLinearMap) ↔
      Injective (sectionLinearization (F := F) I (fun y ↦ y) s b) := by
  -- Both ranges are submodules of the model `E × F` of the tangent spaces of the total space,
  -- where they are the axis and the graph of the derivative of the fibre coordinate of `s`.
  refine (congrArg₂ (Disjoint (α := Submodule 𝕜 (E × F))) (range_mfderiv_zeroSection b)
    (TauCeti.Manifold.range_mfderiv_totalSpaceMk hs)).to_iff.trans
    ((LinearMap.disjoint_range_inl_graph_iff _).trans ?_)
  exact (injective_sectionLinearization_iff continuousAt_id
    (FiberBundle.mem_baseSet_trivializationAt F V b)
    ((mdifferentiableAt_totalSpace_iff _ _).1 hs).2 h0).symm

/-- **The graph of a section spans with the zero section at a surjective zero.** At a zero `b` of
a section `s`, differentiable as a map into the total space, the tangent spaces of the zero section
and of the graph of `s` at `0_b` span the tangent space of the total space exactly when the
linearization of `s` at `b` is surjective. -/
theorem codisjoint_range_mfderiv_zeroSection_iff_surjective_sectionLinearization
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) b)
    (h0 : s b = 0) :
    Codisjoint
        (LinearMap.range (mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b).toLinearMap)
        (LinearMap.range
          (mfderiv I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) b).toLinearMap) ↔
      Surjective (sectionLinearization (F := F) I (fun y ↦ y) s b) := by
  -- Both ranges are submodules of the model `E × F` of the tangent spaces of the total space,
  -- where they are the axis and the graph of the derivative of the fibre coordinate of `s`.
  refine (congrArg₂ (Codisjoint (α := Submodule 𝕜 (E × F))) (range_mfderiv_zeroSection b)
    (TauCeti.Manifold.range_mfderiv_totalSpaceMk hs)).to_iff.trans
    ((LinearMap.codisjoint_range_inl_graph_iff _).trans ?_)
  exact (surjective_sectionLinearization_iff continuousAt_id
    (FiberBundle.mem_baseSet_trivializationAt F V b)
    ((mdifferentiableAt_totalSpace_iff _ _).1 hs).2 h0).symm

/-- **A section meets the zero section transversally exactly at its bijective zeros.** At a zero
`b` of a section `s`, differentiable as a map into the total space, the tangent spaces of the zero
section and of the graph of `s` at `0_b` are complementary exactly when the linearization of `s`
at `b` is bijective. -/
theorem isCompl_range_mfderiv_zeroSection_iff_bijective_sectionLinearization
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) b)
    (h0 : s b = 0) :
    IsCompl
        (LinearMap.range (mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b).toLinearMap)
        (LinearMap.range
          (mfderiv I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) b).toLinearMap) ↔
      Bijective (sectionLinearization (F := F) I (fun y ↦ y) s b) := by
  rw [isCompl_iff, disjoint_range_mfderiv_zeroSection_iff_injective_sectionLinearization hs h0,
    codisjoint_range_mfderiv_zeroSection_iff_surjective_sectionLinearization hs h0, Bijective]

end TauCeti.Bundle

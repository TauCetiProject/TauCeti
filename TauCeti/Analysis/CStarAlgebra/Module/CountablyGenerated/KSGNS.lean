/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Module.KSGNS.Basic
import TauCeti.Topology.Algebra.Module.Span

/-!
# Countable generation of KSGNS modules

The KSGNS module of a completely positive map `φ : A →CP AdjointableMap C E E` is countably
generated when `A` is separable and `E` is countably generated. For the interior tensor product of
a `⋆`-homomorphism it suffices that both factors are countably generated
(`CStarModule.IsCountablyGenerated.interiorTensorProduct`): that tensor product is balanced, so the
first factor need not be separable.

## Main statements

* `CompletelyPositiveMap.isCountablyGenerated_ksgns`: countable generation of `φ.KSGNS`.

## References

* G. G. Kasparov, *Hilbert C⋆-modules: theorems of Stinespring and Voiculescu*, J. Operator
  Theory 4 (1980), 133–150.
-/

public section

open TauCeti
open scoped CStarAlgebra

namespace CompletelyPositiveMap

variable {A C E : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C E] [CStarModule C E] [CompleteSpace E]

/-- The KSGNS module of a completely positive map is countably generated when the domain is
separable and the module acted on is countably generated. Strictness is not needed. -/
theorem isCountablyGenerated_ksgns [TopologicalSpace.SeparableSpace A]
    (φ : A →CP AdjointableMap C E E) (hE : CStarModule.IsCountablyGenerated C E) :
    CStarModule.IsCountablyGenerated C φ.KSGNS := by
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense A
  obtain ⟨t, ht, htd⟩ := CStarModule.isCountablyGenerated_iff.1 hE
  let g : Set φ.KSGNS := Set.image2 (fun a x ↦ φ.toKSGNS a x) s t
  refine CStarModule.isCountablyGenerated_of_topologicalClosure_eq_top (s := g)
    (hs.image2 ht _) (eq_top_iff.2 ?_)
  set P := (Submodule.span ℂ {z | ∃ c : C, ∃ x ∈ g, c • x = z}).topologicalClosure
  have hPc : IsClosed (P : Set φ.KSGNS) := Submodule.isClosed_topologicalClosure _
  -- first `a ⊗ x ∈ P` for `a ∈ s` and every `x`, then for every `a`
  have h₁ (a : A) (ha : a ∈ s) (x : E) : φ.toKSGNS a x ∈ P :=
    CStarModule.apply_mem_topologicalClosure_span_smul (t := g) (φ.toKSGNS a)
      (fun c x ↦ (φ.smul_toKSGNS c a x).symm) htd
      (fun x hx ↦ ⟨a, ha, x, hx, rfl⟩) x
  have h₂ (a : A) (x : E) : φ.toKSGNS a x ∈ P :=
    (φ.toKSGNS.flip x).continuous.apply_mem_of_dense_span
      (hsd.mono Submodule.subset_span) hPc (fun a ha ↦ h₁ a ha x) a
  rw [← Submodule.dense_iff_topologicalClosure_eq_top.mp φ.dense_span_range_toKSGNS]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hPc
  rintro _ ⟨⟨a, x⟩, rfl⟩
  exact h₂ a x

end CompletelyPositiveMap

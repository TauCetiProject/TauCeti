/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Module.KSGNS.Basic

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
  exact hE.of_denseRange_tensorProduct φ.denseRange_toKSGNSLinearMap
    (fun x ↦ (φ.toKSGNS.flip x).continuous.congr fun _ ↦ by simp)
    (fun a ↦ (φ.toKSGNS a).continuous.congr fun _ ↦ by simp)
    (fun a c x ↦ by simp [← smul_toKSGNS]) hs (hsd.mono Submodule.subset_span)
    fun a ha x ↦ ⟨a, ha, x, rfl⟩

end CompletelyPositiveMap

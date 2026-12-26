/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Valued

import Mathlib.Topology.Algebra.Field

/-!
# Density of residue fields along a ring map

Let `f : B →+* C` be a ring map and `z` a continuous point of `Spv C`. The map `f` induces a map
from the residue field of the image of `z` in `Spv B` to the residue field of `z`. If the fractions
`f b / f s`, with `f s` a unit of `C`, are dense in `C`, then this map has dense image for the
valuation topology.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, (1.2.4).
-/

public section

namespace TauCeti.ValuationSpectrum

variable {B C : Type*} [CommRing B] [CommRing C] [TopologicalSpace C] [IsSemitopologicalRing C]

/-- **The residue field of the image point is dense in the residue field of the point** when the
fractions of elements of `B` are dense in `C`. The residue fields carry the topologies of their
valuations. -/
theorem denseRange_withValMap_residueFieldMap (f : B →+* C) {z : Spv C} (hz : z.IsContinuous)
    (hf : Dense {c : C | ∃ b s : B, IsUnit (f s) ∧ c * f s = f b}) :
    DenseRange (WithVal.map (residueFieldValuation (comap f z)) (residueFieldValuation z)
      (Ideal.ResidueField.map _ _ f (supp_comap f z))) := by
  set φ := WithVal.map (residueFieldValuation (comap f z)) (residueFieldValuation z)
    (Ideal.ResidueField.map _ _ f (supp_comap f z))
  set g := algebraMap C (WithVal (residueFieldValuation z))
  have hφ (b : B) : φ (algebraMap B _ b) = g (f b) :=
    congrArg (WithVal.toVal _) (Ideal.ResidueField.map_algebraMap ..)
  have hg (c : C) : g c ∈ φ.fieldRange.topologicalClosure := by
    refine map_mem_closure (continuous_algebraMap_residueFieldValuation hz) (hf c) ?_
    rintro d ⟨b, s, hs, h⟩
    refine ⟨algebraMap B _ b / algebraMap B _ s, ?_⟩
    rw [map_div₀, hφ, hφ, div_eq_iff (hs.map g).ne_zero, ← map_mul, h]
  intro y
  obtain ⟨c, d, -, h⟩ := IsFractionRing.div_surjective (A := C ⧸ z.supp) y.ofVal
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  have hy : y = g c / g d := WithVal.ofVal_injective _ h.symm
  rw [hy]
  exact Subfield.div_mem _ (hg c) (hg d)

end TauCeti.ValuationSpectrum

end

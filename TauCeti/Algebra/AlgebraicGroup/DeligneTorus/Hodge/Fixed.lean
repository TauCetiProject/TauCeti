/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer

/-!
# The real vectors of type `(0, 0)` of a representation of the Deligne torus

Let `V` be a real representation of the Deligne torus `S`. A real vector `v ∈ V` is fixed by `S`
exactly when it is of Hodge type `(0, 0)`, that is, when `1 ⊗ v` lies in the Hodge component
`V^{0,0} ⊆ ℂ ⊗[ℝ] V` (`TauCeti.DeligneTorus.one_tmul_mem_hodgeComponent_zero_zero_iff`). A point of
`S_ℂ` with coordinates `(z₁, z₂)` acts on `V^{p,q}` by `z₁ ^ (-p) * z₂ ^ (-q)`, so it acts trivially
on `V^{0,0}`; conversely `V^{0,0}` is cut out by the universal point of `S_ℂ`, and
`O(S) → ℂ ⊗[ℝ] O(S)` is injective.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, *Hodge structures as representations of
  `S`*, pp. 26–27.
-/

public section

open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-- The universal point `splittingPoint` of the split torus `S_ℂ` is injective on `O(S)`. -/
theorem splittingPoint_injective : Function.Injective splittingPoint.ofConv := fun s t hst ↦
  Algebra.TensorProduct.includeRight_injective (algebraMap ℝ ℂ).injective
    (splittingBialgEquiv.injective (by simpa using hst))

/-- **The real vectors of type `(0, 0)` are the vectors fixed by `S`.** -/
theorem one_tmul_mem_hodgeComponent_zero_zero_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Comodule ℝ S V] {v : V} :
    (1 : ℂ) ⊗ₜ[ℝ] v ∈ hodgeComponent V 0 0 ↔
      (‹Comodule ℝ S V›).coact v = v ⊗ₜ[ℝ] (1 : S) := by
  rw [mem_hodgeComponent_iff, ← Comodule.stabilizerHopfIdeal_eq_bot_iff,
    ← HopfIdeal.toIdeal_le_ker_iff_of_injective splittingPoint_injective,
    Comodule.stabilizerHopfIdeal_le_ker_iff]
  simp only [neg_zero, Prod.mk_zero_zero, ofAdd_zero, ← MonoidAlgebra.one_def, one_smul,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]

end TauCeti.DeligneTorus

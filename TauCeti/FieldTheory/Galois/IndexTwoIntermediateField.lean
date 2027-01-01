/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.Basic

/-!
# Intermediate fields of relative degree two

An intermediate field over which a Galois extension has degree two is the fixed field of a
single nontrivial automorphism.

## Main results

* `IntermediateField.exists_algEquiv_ne_one_forall_mem_iff`: the elements of such an intermediate
  field are exactly those fixed by one nontrivial automorphism.
-/

public section

namespace IntermediateField

/-- If `K / E` is Galois and `K / F` has degree two for an intermediate field `F`, then the
elements of `F` are exactly the elements fixed by a single nontrivial automorphism of `K / E`. -/
theorem exists_algEquiv_ne_one_forall_mem_iff {E K : Type*} [Field E] [Field K] [Algebra E K]
    [IsGalois E K] (F : IntermediateField E K)
    (hF : Module.finrank F K = 2) :
    ∃ σ : K ≃ₐ[E] K, σ ≠ 1 ∧ ∀ x, x ∈ F ↔ σ x = x := by
  have : Algebra.IsQuadraticExtension F K := ⟨hF⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one F K
  refine ⟨σ.restrictScalars E, fun h ↦ hσ (AlgEquiv.ext fun y ↦ DFunLike.congr_fun h y),
    fun x ↦ ?_⟩
  rw [AlgEquiv.restrictScalars_apply,
    ← Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self F K hσ]
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.property

end IntermediateField

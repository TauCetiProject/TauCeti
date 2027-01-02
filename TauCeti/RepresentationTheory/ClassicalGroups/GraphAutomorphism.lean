/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GraphAutomorphism
public import TauCeti.RepresentationTheory.ClassicalGroups.Standard

/-!
# The standard representation and the pinned graph automorphism

Let `θ(g) = Q (g⁻¹)ᵀ Q⁻¹` be the pinned graph automorphism of `GL_{n+1}(A)`, where `Q` is the signed
reversal matrix. The equivalence `TauCeti.typeAGraphForm` of `A ^ (n + 1)` with its dual given by
`Q` carries the standard representation to the dual of its twist by `θ`.

## Main results

* `TauCeti.typeAGraphForm_stdRep`: the intertwining property of the form.
-/

public section

open Matrix

namespace TauCeti

variable {n : ℕ} {A : Type*} [CommRing A]

/-- The form carries the standard representation to the dual of its twist by the pinned graph
automorphism. -/
theorem typeAGraphForm_stdRep (g : GL (Fin (n + 1)) A) (v : Fin (n + 1) → A) :
    typeAGraphForm n A (stdRep A (n + 1) g v) =
      (stdRep A (n + 1)).dual (typeAGraphAutomorphism n A g) (typeAGraphForm n A v) := by
  -- The invariance equation of the automorphism at `θ(g)⁻¹` and `g⁻¹`, multiplied by `g`.
  have h := (Units.mul_inv_eq_iff_eq_mul g).1
    ((typeAGraphAutomorphism_eq_iff_transpose_mul_conjugator_mul_eq n
      (typeAGraphAutomorphism n A g)⁻¹ g⁻¹).1 (by simp only [map_inv,
        typeAGraphAutomorphism_typeAGraphAutomorphism]))
  refine LinearMap.ext fun u ↦ ?_
  rw [typeAGraphForm_apply_apply, Representation.dual_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply, typeAGraphForm_apply_apply, stdRep_apply_apply, stdRep_apply_apply,
    dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec, h]

end TauCeti

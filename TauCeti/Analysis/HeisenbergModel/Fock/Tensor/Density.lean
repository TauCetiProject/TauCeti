/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
import TauCeti.Analysis.HeisenbergModel.Fock.Fischer

/-!
# External products span a dense subspace of Fock space

For a finite type `T`, the external products `⊗_τ v_τ` of Fock vectors for the signs `ε` on `ι` span
a dense subspace of the Fock space for the signs `(τ, i) ↦ ε i` on `T × ι`. This is stated as an
extensionality principle: bounded linear maps that agree on the external products are equal. It
reduces statements about a finite family of places to the single places.

## Main results

* `TauCeti.Fock.ext_piTensor`: bounded linear maps that agree on external products are equal.
-/

public section

open MvPolynomial

namespace TauCeti.Fock

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T] {ε : ι → ℤˣ}

/-- Bounded linear maps on the Fock space of the signs `(τ, i) ↦ ε i` on `T × ι` that agree on the
external products `⊗_τ v_τ` are equal. -/
theorem ext_piTensor {Y : Type*} [AddCommMonoid Y] [Module ℂ Y] [TopologicalSpace Y] [T2Space Y]
    {L L' : FockSpace (blockSign T ε) →L[ℂ] Y}
    (h : ∀ v : T → FockSpace ε, L (piTensor ε T v) = L' (piTensor ε T v)) : L = L' := by
  -- Polynomial vectors are dense, and a monomial is a product of monomials in the variables of the
  -- single `τ`, so its polynomial vector is an external product.
  refine DFunLike.coe_injective (denseRange_polyVector.equalizer L.continuous L'.continuous
    (funext fun P ↦ ?_))
  simp only [Function.comp_apply]
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial u c =>
    have hu : monomial u c = c • ∏ τ, rename (fun i ↦ (τ, i)) (∏ i, X i ^ u (τ, i)) := by
      simp [monomial_eq, Finsupp.prod_fintype, Fintype.prod_prod_type, smul_eq_C_mul]
    rw [hu, map_smul, map_smul, map_smul, ← piTensor_polyVector, h]

end TauCeti.Fock

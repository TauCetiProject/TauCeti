/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic

/-!
# The substitution `v ↦ v^d` in Laurent polynomials

For a node `i` of a Cartan datum with symmetrizer `d`, the quantum integers and binomials in
`vᵢ = v^(dᵢ)` are the values of those in `v` under the substitution `v ↦ v^(dᵢ)` of `ℤ[v, v⁻¹]`.
This file defines the substitution and evaluates it at units.

## Main definitions

* `TauCeti.laurentExpand`: the ring endomorphism `p(v) ↦ p(v^d)` of `ℤ[v, v⁻¹]`.

## Main results

* `TauCeti.laurentEval_laurentExpand`: the value of `p(v^d)` at a unit `u` is the value of `p` at
  `u^d`.
* `TauCeti.algebraMap_laurentExpand`: the same for the image `q` of `v` in a field over
  `ℤ[v, v⁻¹]`.
-/

public section

open LaurentPolynomial

namespace TauCeti

/-- The substitution `p(v) ↦ p(v^d)` on `ℤ[v, v⁻¹]`. -/
noncomputable def laurentExpand (d : ℕ) : ℤ[T;T⁻¹] →ₐ[ℤ] ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (d : ℤ))

@[simp]
theorem laurentEval_laurentExpand {A : Type*} [Ring A] (u : Aˣ) (d : ℕ) (p : ℤ[T;T⁻¹]) :
    laurentEval u (laurentExpand d p) = laurentEval (u ^ d) p := by
  rw [laurentExpand, ← AlgHom.comp_apply, laurentEval_comp_mapDomainAlgHom_mulRight, zpow_natCast]

@[simp]
theorem laurentExpand_T (d : ℕ) (n : ℤ) : laurentExpand d (T n) = T (n * d) :=
  mapDomainAlgHom_mulRight_T d n

/-- The image of `p(v^d)` in a field with parameter `q`, the image of `v`, is `p(q^d)`. -/
theorem algebraMap_laurentExpand (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K] (d : ℕ)
    (p : ℤ[T;T⁻¹]) :
    algebraMap ℤ[T;T⁻¹] K (laurentExpand d p) = laurentEval (laurentParameterUnit K ^ d) p := by
  rw [algebraMap_eq_laurentEval_laurentParameter, laurentEval_laurentExpand]

end TauCeti

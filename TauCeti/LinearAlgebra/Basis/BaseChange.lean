/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coordinates in base-changed bases adapted to a submodule

Let `A` be an `R`-algebra, `U` a submodule of an `R`-module `M`, and write `M_A = A ⊗[R] M`.
For a basis `e` of `M` adapted to `U`, this file computes the coordinates in the base-changed
bases `e.baseChange A` of the scalar extensions `U_A → M_A` and `M_A → (M ⧸ U)_A` of the inclusion
and of the projection. When the vectors of a basis of `U` are the `κ`-vectors of a basis `e` of `M`
indexed by `ι ⊕ κ`, the image of `u ∈ U_A` has coordinates `(0, u)`; when the `κ`-vectors of `e`
lie in `U` and the images of its `ι`-vectors form a basis of `M ⧸ U`, the image of `y ∈ M_A` in
`(M ⧸ U)_A` has the `ι`-coordinates of `y`.

## Main results

* `Module.Basis.baseChange_equivFun_baseChange_subtype`: the coordinates of the image of `u ∈ U_A`
  for a basis of `U` whose vectors are vectors of `e`.
* `Module.Basis.baseChange_equivFun_baseChange_subtype_inl`,
  `Module.Basis.baseChange_equivFun_baseChange_subtype_inr`: the same when the basis of `U` is the
  `ι`-part or the `κ`-part of a basis indexed by `ι ⊕ κ`.
* `Module.Basis.baseChange_equivFun_baseChange_mkQ`: the coordinates of the image of `y ∈ M_A` in
  `(M ⧸ U)_A`.
-/

public section

open Module TensorProduct

namespace Module.Basis

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  {ι κ η : Type*} {U : Submodule R M}

/-- The coordinates in `e.baseChange A` of the image in `M_A` of `u ∈ U_A`, for a basis `eU` of
`U` whose vectors are those of `e` along `σ`. -/
theorem baseChange_equivFun_baseChange_subtype [Finite η] [Fintype κ] [DecidableEq η]
    (e : Basis η R M) (eU : Basis κ R U) {σ : κ → η} (he : ∀ k, (eU k : M) = e (σ k))
    (u : A ⊗[R] U) (j : η) :
    (e.baseChange A).equivFun (U.subtype.baseChange A u) j =
      ∑ k, if σ k = j then (eU.baseChange A).equivFun u k else 0 := by
  conv_lhs => rw [← (eU.baseChange A).sum_equivFun u]
  have h (k : κ) : U.subtype.baseChange A (eU.baseChange A k) = e.baseChange A (σ k) := by
    rw [baseChange_apply, baseChange_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply, he]
  simp only [map_sum, map_smul, h, equivFun_self, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- If the vectors of a basis `eU` of `U` are the `κ`-vectors of a basis `e` of `M`, the image of
`u ∈ U_A` in `M_A` has coordinates `(0, u)` in `e.baseChange A`. -/
theorem baseChange_equivFun_baseChange_subtype_inr [Finite ι] [Finite κ] (e : Basis (ι ⊕ κ) R M)
    (eU : Basis κ R U) (he : ∀ k, (eU k : M) = e (.inr k)) (u : A ⊗[R] U) :
    (e.baseChange A).equivFun (U.subtype.baseChange A u) =
      Sum.elim (0 : ι → A) ((eU.baseChange A).equivFun u) := by
  classical
  cases nonempty_fintype κ
  funext j
  rcases j with i | k <;> simp [baseChange_equivFun_baseChange_subtype e eU he]

/-- If the vectors of a basis `eU` of `U` are the `ι`-vectors of a basis `e` of `M`, the image of
`u ∈ U_A` in `M_A` has coordinates `(u, 0)` in `e.baseChange A`. -/
theorem baseChange_equivFun_baseChange_subtype_inl [Finite ι] [Finite κ] (e : Basis (ι ⊕ κ) R M)
    (eU : Basis ι R U) (he : ∀ i, (eU i : M) = e (.inl i)) (u : A ⊗[R] U) :
    (e.baseChange A).equivFun (U.subtype.baseChange A u) =
      Sum.elim ((eU.baseChange A).equivFun u) (0 : κ → A) := by
  classical
  cases nonempty_fintype ι
  funext j
  rcases j with i | k <;> simp [baseChange_equivFun_baseChange_subtype e eU he]

/-- If the `κ`-vectors of a basis `e` of `M` lie in `U` and the images of its `ι`-vectors form a
basis `q` of `M ⧸ U`, the image of `y ∈ M_A` in `(M ⧸ U)_A` has the `ι`-coordinates of `y` in
`e.baseChange A` as its coordinates in `q.baseChange A`. -/
theorem baseChange_equivFun_baseChange_mkQ [Finite ι] [Finite κ] (e : Basis (ι ⊕ κ) R M)
    (q : Basis ι R (M ⧸ U)) (hq : ∀ i, q i = U.mkQ (e (.inl i))) (hU : ∀ k, e (.inr k) ∈ U)
    (y : A ⊗[R] M) :
    (q.baseChange A).equivFun (U.mkQ.baseChange A y) =
      fun i ↦ (e.baseChange A).equivFun y (.inl i) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  conv_lhs => rw [← (e.baseChange A).sum_equivFun y]
  have h (j : ι ⊕ κ) : U.mkQ.baseChange A (e.baseChange A j) = Sum.elim (q.baseChange A) 0 j := by
    rcases j with i | k
    · rw [baseChange_apply, LinearMap.baseChange_tmul, ← hq, Sum.elim_inl, baseChange_apply]
    · rw [baseChange_apply, LinearMap.baseChange_tmul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero U).2 (hU k), TensorProduct.tmul_zero, Sum.elim_inr,
        Pi.zero_apply]
  funext i
  simp only [map_sum, map_smul, h]
  rw [Fintype.sum_sum_type]
  simp [Finsupp.single_apply]

end Module.Basis

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
public import TauCeti.LinearAlgebra.Matrix.Residue.Kernel
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Submodule.QPochhammer
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel

/-!
# Weighted sums over the subspaces of the residue space

Let `R` be a discrete valuation ring with uniformizer `ϖ` and residue field `k`, let `K` be a
commutative `R`-algebra, for example the fraction field of `R`, let `q = Nat.card k`, and let `ι` be
a finite index set such that `k^ι` has finitely many subspaces, for example with `k` finite. For
each subspace `U` of `k^ι` let `γ_U ∈ GL_ι(K)` be the image of an integral matrix `A` with
`A B = ϖ 1` for an integral `B`, whose reduction has kernel `U`; when `K` is a field in which `ϖ` is
not zero, it exists by `HeckeRing.GLn.exists_generalLinearGroup_residueKer_eq`. These elements
represent the single cosets of the minuscule double cosets of `GL_ι(R)`, and the Hecke polynomial
of `GL_ι` at `X` is a sum over `U` with the weights `(-X) ^ dim U * q ^ (dim U choose 2)`.

For a matrix `y` over `K`, the product `y γ_U⁻¹` is integral exactly when `y` is integral and its
reduction kills `U` (`HeckeRing.GLn.forall_mul_inv_apply_mem_range_iff`). So, by the `q`-binomial
theorem, the total weight of the `U` for which `y γ_U⁻¹` is integral is a `q`-Pochhammer product
whose length is the dimension of the kernel of the reduction of `y`. The kernels of `y` and of `yᵀ`
differ in dimension by the difference of the two sizes of `y`, which compares the sums for the two
sizes.

## Main results

* `HeckeRing.GLn.sum_submodule_mul_ite_mul_inv_mem_range`: the total weight of the `U` for which
  `y γ_U⁻¹` is integral.
* `HeckeRing.GLn.sum_submodule_mul_ite_transpose_inv_mul_mem_range`: the comparison of the sums for
  the two sizes of a matrix.

## Attribution

Adapted from the private `New.SiegelWeil.sum_heckePolyCoeff_mul_ite_integral_eq` and steps of
`New.SiegelWeil.heckePolyOp_pairWeilTarget` in `src/Lib/Weil/Unramified/HeckeTransfer.lean`, of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). There `R` is
the ring of integers of a completion of a number field, and the weights are complex numbers.
-/

public section

open IsLocalRing Matrix Module TauCeti

namespace HeckeRing.GLn

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [CommRing K] [Algebra R K] {ϖ : R}
  {a ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype (Submodule (ResidueField R) (ι → ResidueField R))]
  {S : Type*} [CommRing S]

/-- **The `q`-binomial theorem weighted by integrality.** For each subspace `U` of `k^ι` let
`γ_U ∈ GL_ι(K)` be the image of an integral matrix `A` with `A B = ϖ 1` for an integral `B`, whose
reduction has kernel `U`. For an integral matrix `Y` with columns indexed by `ι`, the sum of
`(-X) ^ dim U * q ^ (dim U choose 2)` over the subspaces `U` such that `Y γ_U⁻¹` is integral is the
`q`-Pochhammer product `(X; q)_{|ι| - r}`, where `r` is the rank of the reduction of `Y`. -/
theorem sum_submodule_mul_ite_mul_inv_mem_range [Nontrivial K] (hϖ : Irreducible ϖ)
    {γ : Submodule (ResidueField R) (ι → ResidueField R) → GL ι K}
    (hγ : ∀ U, ∃ A B : Matrix ι ι R,
      A.map (algebraMap R K) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    (X : S) (Y : Matrix a ι R)
    [∀ U, Decidable (∀ i j, (Y.map (algebraMap R K) * (((γ U)⁻¹ : GL ι K) : Matrix ι ι K)) i j ∈
      (algebraMap R K).range)] :
    ∑ U : Submodule (ResidueField R) (ι → ResidueField R),
        (-X) ^ finrank (ResidueField R) U *
            (Nat.card (ResidueField R) : S) ^ (finrank (ResidueField R) U).choose 2 *
          (if ∀ i j, (Y.map (algebraMap R K) * (((γ U)⁻¹ : GL ι K) : Matrix ι ι K)) i j ∈
            (algebraMap R K).range then 1 else 0) =
      qPochhammer X (Nat.card (ResidueField R) : S)
        (Fintype.card ι - (Y.map (residue R)).rank) := by
  classical
  have hinj : Function.Injective fun Z : Matrix a ι R ↦ Z.map (algebraMap R K) := by
    rcases isEmpty_or_nonempty ι with _ | _
    · exact Function.injective_of_subsingleton _
    · obtain ⟨A, -, hA, -, hU⟩ := hγ ⊤
      exact Matrix.map_injective (injective_algebraMap_of_residueKer_eq_top hA hU)
  have hiff (U : Submodule (ResidueField R) (ι → ResidueField R)) :
      (∀ i j, (Y.map (algebraMap R K) * (((γ U)⁻¹ : GL ι K) : Matrix ι ι K)) i j ∈
        (algebraMap R K).range) ↔ U ≤ LinearMap.ker (Y.map (residue R)).mulVecLin := by
    obtain ⟨A, B, hA, hAB, hU⟩ := hγ U
    rw [forall_mul_inv_apply_mem_range_iff hϖ hA hAB, hU]
    refine ⟨fun ⟨Y', hY', h⟩ ↦ hinj hY' ▸ h, fun h ↦ ⟨Y, rfl, h⟩⟩
  simp only [hiff, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← finrank_ker_mulVecLin, ← sum_submodule_le_neg_pow_mul_pow_choose X]
  exact Finset.sum_subtype _ (by simp) _

open scoped Classical in
/-- **Comparison of the weighted sums over the subspaces of `k^a` and of `k^ι`.** Let
`|a| = |ι| + k` and let `y` be an `a × ι` matrix over `K`. With the weights
`c_X(U) = (-X) ^ dim U * q ^ (dim U choose 2)`, the sum of `c_X(U)` over the subspaces `U` of `k^a`
such that `(γ'_Uᵀ)⁻¹ y` is integral is `(X; q)_k` times the sum of `c_{X q ^ k}(U)` over the
subspaces `U` of `k^ι` such that `y γ_U⁻¹` is integral. Here `γ_U` and `γ'_U` are images of integral
matrices `A` with `A B = ϖ 1` for an integral `B`, whose reductions have kernel `U`. This is the
identity of functions behind the transfer of Hecke polynomials through the Weil representation. -/
theorem sum_submodule_mul_ite_transpose_inv_mul_mem_range [Fintype a] [DecidableEq a]
    [Fintype (Submodule (ResidueField R) (a → ResidueField R))] (hϖ : Irreducible ϖ)
    {γ : Submodule (ResidueField R) (ι → ResidueField R) → GL ι K}
    (hγ : ∀ U, ∃ A B : Matrix ι ι R,
      A.map (algebraMap R K) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    {γ' : Submodule (ResidueField R) (a → ResidueField R) → GL a K}
    (hγ' : ∀ U, ∃ A B : Matrix a a R,
      A.map (algebraMap R K) = γ' U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    {k : ℕ} (hk : Fintype.card a = Fintype.card ι + k) (X : S) (y : Matrix a ι K) :
    ∑ U : Submodule (ResidueField R) (a → ResidueField R),
        (-X) ^ finrank (ResidueField R) U *
            (Nat.card (ResidueField R) : S) ^ (finrank (ResidueField R) U).choose 2 *
          (if ∀ i j, ((((GeneralLinearGroup.transposeMulEquiv a (γ' U)).unop⁻¹ : GL a K) :
            Matrix a a K) * y) i j ∈ (algebraMap R K).range then 1 else 0) =
      qPochhammer X (Nat.card (ResidueField R) : S) k *
        ∑ U : Submodule (ResidueField R) (ι → ResidueField R),
          (-(X * (Nat.card (ResidueField R) : S) ^ k)) ^ finrank (ResidueField R) U *
              (Nat.card (ResidueField R) : S) ^ (finrank (ResidueField R) U).choose 2 *
            (if ∀ i j, (y * (((γ U)⁻¹ : GL ι K) : Matrix ι ι K)) i j ∈
              (algebraMap R K).range then 1 else 0) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · -- over the zero ring every condition holds, and both sides are `(X; q)_{|a|}`
    have hr (z : K) : z ∈ (algebraMap R K).range := ⟨0, Subsingleton.elim _ _⟩
    simp only [hr, implies_true, ite_true, mul_one, sum_submodule_neg_pow_mul_pow_choose,
      Module.finrank_fintype_fun_eq_card, ← qPochhammer_add, hk, add_comm]
  -- on the left, transpose
  have htr (U : Submodule (ResidueField R) (a → ResidueField R)) :
      (∀ i j, ((((GeneralLinearGroup.transposeMulEquiv a (γ' U)).unop⁻¹ : GL a K) :
        Matrix a a K) * y) i j ∈ (algebraMap R K).range) ↔
      ∀ i j, (yᵀ * (((γ' U)⁻¹ : GL a K) : Matrix a a K)) i j ∈ (algebraMap R K).range := by
    have h : (((GeneralLinearGroup.transposeMulEquiv a (γ' U)).unop⁻¹ : GL a K) :
        Matrix a a K) * y = (yᵀ * (((γ' U)⁻¹ : GL a K) : Matrix a a K))ᵀ := by
      rw [Matrix.transpose_mul, transpose_transpose, ← MulOpposite.unop_inv, ← map_inv,
        GeneralLinearGroup.coe_unop_transposeMulEquiv]
    rw [h]
    exact forall_comm
  simp only [htr]
  by_cases hy : ∃ Y : Matrix a ι R, Y.map (algebraMap R K) = y
  · obtain ⟨Y, rfl⟩ := hy
    have hle : (Y.map (residue R)).rank ≤ Fintype.card ι := Matrix.rank_le_card_width _
    rw [sum_submodule_mul_ite_mul_inv_mem_range hϖ hγ, ← Matrix.transpose_map,
      sum_submodule_mul_ite_mul_inv_mem_range hϖ hγ', Matrix.transpose_map, rank_transpose,
      ← qPochhammer_add]
    congr 1
    omega
  · -- if `y` is not integral, neither is any of the products
    have hι (U) : ¬ ∀ i j, (y * (((γ U)⁻¹ : GL ι K) : Matrix ι ι K)) i j ∈
        (algebraMap R K).range := fun h ↦ by
      obtain ⟨A, B, hA, hAB, -⟩ := hγ U
      obtain ⟨Y, hY, -⟩ := (forall_mul_inv_apply_mem_range_iff hϖ hA hAB y).1 h
      exact hy ⟨Y, hY⟩
    have ha (U) : ¬ ∀ i j, (yᵀ * (((γ' U)⁻¹ : GL a K) : Matrix a a K)) i j ∈
        (algebraMap R K).range := fun h ↦ by
      obtain ⟨A, B, hA, hAB, -⟩ := hγ' U
      obtain ⟨Y, hY, -⟩ := (forall_mul_inv_apply_mem_range_iff hϖ hA hAB yᵀ).1 h
      exact hy ⟨Yᵀ, by rw [Matrix.transpose_map, hY, transpose_transpose]⟩
    simp only [hι, ha, ite_false, mul_zero, Finset.sum_const_zero]

end HeckeRing.GLn

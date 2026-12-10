/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
public import TauCeti.RepresentationTheory.HeckeOperator
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.InverseTranspose
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# The minuscule Hecke operators of `GL_n` as sums over subspaces of the residue space

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` with image `π` in
`K`, residue field `k` and `K₀ = GL_n(R)`. For `0 ≤ j ≤ n` let
`η_j = diag(π^{(j)}, 1^{(n - j)})` (`HeckeRing.GLn.minusculeDiag π n j`). For each subspace
`U ⊆ kⁿ` of dimension `j` let `γ_U ∈ GL_n(K)` be the image of an integral matrix `A`, whose
reduction has kernel `U`, with `A B = ϖ 1` for an integral `B`; such a `γ_U` exists
(`HeckeRing.GLn.exists_mul_eq_smul_one_and_residueKer_eq`) and lies in `K₀ η_j K₀`. The cosets
`K₀ γ_U` are the single cosets of `K₀ η_j K₀`
(`HeckeRing.GLn.mul_inv_mem_integralGL_iff_residueKer_eq`), so, since transposition preserves
`K₀ η_j K₀` and swaps left and right cosets
(`HeckeRing.GLn.transpose_mem_doubleCoset_minusculeDiag_iff`,
`HeckeRing.GLn.transpose_inv_mul_transpose_mem_integralGL_iff`), the cosets `γ_Uᵀ K₀` are the left
cosets making up `K₀ η_j K₀`. Hence, on the `K₀`-invariant vectors `v` of a
representation `ρ` of `GL_n(K)`, the double coset operator `[K₀ η_j K₀]`
(`Representation.doubleCosetOperator`) is `v ↦ ∑_U ρ(γ_Uᵀ) v`.

## Main results

* `HeckeRing.GLn.isCosetSystem_transpose_minusculeDiag`: the cosets `γ_Uᵀ K₀` are the left cosets
  making up `K₀ η_j K₀`, each once.
* `HeckeRing.GLn.doubleCosetOperator_minusculeDiag_apply_eq_sum`: `[K₀ η_j K₀] v = ∑_U ρ(γ_Uᵀ) v`
  on `K₀`-invariant vectors.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2, Proposition 3.16.

The sum over subspaces is adapted from `New.heckeGL_eq_sum` in
`src/Lib/Weil/Unramified/HeckeGL.lean` and its use in `New.Variety.asAlgebraHom_heckeSum` in
`src/Lib/Shimura/HeckeTower/Model.lean` of the Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

open Matrix Module IsLocalRing DoubleCoset TauCeti

namespace HeckeRing.GLn

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K]
  [Algebra R K] {ϖ : R} {π : Kˣ} {n : ℕ}

/-- **The single cosets of `K₀ η_j K₀` indexed by subspaces.** Let `j ≤ n` and let `s` be the
finite set of `j`-dimensional subspaces `U` of `kⁿ`, and for `U ∈ s` let `γ_U ∈ GL_n(K)` be the
image of an integral matrix `A` with `A B = ϖ 1` for an integral `B` and with `ker Ā = U`. Then the
cosets `γ_Uᵀ K₀`, `U ∈ s`, are distinct and their union is `K₀ η_j K₀`. -/
theorem isCosetSystem_transpose_minusculeDiag (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {j : ℕ} (hj : j ≤ n) (s : Finset (Submodule (ResidueField R) (Fin n → ResidueField R)))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField R) U = j)
    (γ : Submodule (ResidueField R) (Fin n → ResidueField R) → GL (Fin n) K)
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) R,
      A.map (algebraMap R K) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    Subgroup.IsCosetSystem (integralGL R K (Fin n)) (integralGL R K (Fin n)) (minusculeDiag π n j)
      fun U : s ↦ (GeneralLinearGroup.transposeMulEquiv (Fin n) (γ U)).unop := by
  have hinj := IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ
  set K₀ := integralGL R K (Fin n)
  set tr : GL (Fin n) K → GL (Fin n) K := fun g ↦ (GeneralLinearGroup.transposeMulEquiv _ g).unop
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun g hg ↦ ?_, fun ⟨U, hU⟩ ⟨U', hU'⟩ h ↦ Subtype.ext ?_⟩
  · -- each `γ_Uᵀ` lies in `K₀ η_j K₀`, as `det A` is associated to `ϖ ^ dim U = ϖ ^ j`
    obtain ⟨A, B, hA, hAB, hker⟩ := hγ U hU
    rw [transpose_mem_doubleCoset_minusculeDiag_iff, mem_doubleCoset_minusculeDiag_iff hϖ hπ hj]
    refine ⟨A, B, hA, hAB, ?_⟩
    have hdet := associated_det_pow_finrank_residueKer hϖ hAB
    rwa [hker, (hs U).1 hU] at hdet
  · -- every `g ∈ K₀ η_j K₀` lies in `γ_Uᵀ K₀` for `U` the kernel of `gᵀ`
    have hg' : tr g ∈ doubleCoset (minusculeDiag π n j) K₀ K₀ :=
      (transpose_mem_doubleCoset_minusculeDiag_iff π j g).2 hg
    obtain ⟨A', B', hA', hAB', hdet⟩ := (mem_doubleCoset_minusculeDiag_iff hϖ hπ hj _).1 hg'
    have hU : A'.residueKer ∈ s := (hs _).2 (finrank_residueKer_eq_of_associated_det hϖ hAB' hdet)
    obtain ⟨A, B, hA, hAB, hker⟩ := hγ _ hU
    refine Set.mem_iUnion.2 ⟨⟨_, hU⟩, (mem_leftCoset_iff _).2 (SetLike.mem_coe.2 ?_)⟩
    have hgg : tr (tr g) = g := GeneralLinearGroup.transposeMulEquiv_transposeMulEquiv g
    rw [← hgg, transpose_inv_mul_transpose_mem_integralGL_iff,
      mul_inv_mem_integralGL_iff_residueKer_eq hϖ hinj hA' hAB' hA hAB, hker]
  · -- distinct subspaces give distinct cosets `γ_Uᵀ K₀`
    obtain ⟨A, B, hA, hAB, rfl⟩ := hγ U hU
    obtain ⟨A', B', hA', hAB', rfl⟩ := hγ U' hU'
    have h' := QuotientGroup.eq.mp h
    rw [transpose_inv_mul_transpose_mem_integralGL_iff,
      mul_inv_mem_integralGL_iff_residueKer_eq hϖ hinj hA' hAB' hA hAB] at h'
    exact h'.symm

/-- **`[K₀ η_j K₀]` as a sum over subspaces.** Let `j ≤ n` and let `s` be the finite set of
`j`-dimensional subspaces `U` of `kⁿ`, and for `U ∈ s` let `γ_U ∈ GL_n(K)` be the image of an
integral matrix `A` with `A B = ϖ 1` for an integral `B` and with `ker Ā = U`. On a `K₀`-invariant
vector `v` of a representation `ρ` of `GL_n(K)` over a coefficient semiring `S`, the double coset
operator of `K₀ η_j K₀` is `v ↦ ∑_{U ∈ s} ρ(γ_Uᵀ) v`. -/
theorem doubleCosetOperator_minusculeDiag_apply_eq_sum {S V : Type*} [CommSemiring S]
    [AddCommMonoid V] [Module S V] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {j : ℕ}
    (hj : j ≤ n) (s : Finset (Submodule (ResidueField R) (Fin n → ResidueField R)))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField R) U = j)
    (γ : Submodule (ResidueField R) (Fin n → ResidueField R) → GL (Fin n) K)
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) R,
      A.map (algebraMap R K) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    (ρ : Representation S (GL (Fin n) K) V) {v : V}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j) v =
      ∑ U ∈ s, ρ (GeneralLinearGroup.transposeMulEquiv (Fin n) (γ U)).unop v := by
  rw [Representation.doubleCosetOperator_apply_eq_finsum_of_isCosetSystem
    (isCosetSystem_transpose_minusculeDiag hϖ hπ hj s hs γ hγ) hv, finsum_eq_sum_of_fintype,
    Finset.sum_coe_sort s fun U ↦ ρ (GeneralLinearGroup.transposeMulEquiv (Fin n) (γ U)).unop v]

end HeckeRing.GLn

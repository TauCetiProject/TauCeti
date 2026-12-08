/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
public import TauCeti.RepresentationTheory.HeckeOperator
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# The minuscule Hecke operators of `GL_n` as sums over subspaces of the residue space

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` with image `π` in
`K`, residue field `k` and `K₀ = GL_n(R)`. For `0 ≤ j ≤ n` let
`η_j = diag(π^{(j)}, 1^{(n - j)})` (`HeckeRing.GLn.minusculeDiag π n j`). For each subspace
`W ⊆ kⁿ` of dimension `j` let `γ_W ∈ GL_n(K)` be the image of an integral matrix `A` with
`A B = ϖ 1` for an integral `B` whose reduction has kernel `W`; such a `γ_W` exists
(`HeckeRing.GLn.exists_mul_eq_smul_one_and_residueKer_eq`) and lies in `K₀ η_j K₀`. The cosets
`K₀ γ_W` are the single cosets of `K₀ η_j K₀`
(`HeckeRing.GLn.mul_inv_mem_integralGL_iff_residueKer_eq`), so transposing, the cosets `γ_Wᵀ K₀`
are the left cosets making up `K₀ η_j K₀`. Hence, on the `K₀`-invariant vectors `v` of a
representation `ρ` of `GL_n(K)`, the double coset operator `[K₀ η_j K₀]`
(`Representation.doubleCosetOperator`) is `v ↦ ∑_W ρ(γ_Wᵀ) v`.

## Main results

* `HeckeRing.GLn.exists_mul_eq_smul_one_and_residueKer_eq`: every subspace of `kⁿ` is the
  kernel of the reduction of an integral matrix `A` with `A B = ϖ 1` for an integral `B`.
* `HeckeRing.GLn.transpose_inv_mul_transpose_mem_integralGL_iff`: `gᵀ K₀ = hᵀ K₀` exactly when
  `K₀ g = K₀ h`.
* `HeckeRing.GLn.transpose_mem_doubleCoset_minusculeDiag_iff`: transposition preserves
  `K₀ η_j K₀`.
* `HeckeRing.GLn.doubleCosetOperator_minusculeDiag_apply_eq_sum`: `[K₀ η_j K₀] v = ∑_W ρ(γ_Wᵀ) v`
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

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {n : ℕ}

/-- **Transposition preserves `K₀ η_j K₀`.** -/
theorem transpose_mem_doubleCoset_minusculeDiag_iff (j : ℕ) (g : GL (Fin n) K) :
    (GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop ∈
        doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      g ∈ doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  -- `gᵀ = θ(g⁻¹)` for the inverse transpose `θ`, which sends `η_j⁻¹` to `η_j`
  have hη : minusculeDiag π n j = GeneralLinearGroup.inverseTranspose (minusculeDiag π n j)⁻¹ := by
    rw [map_inv, inverseTranspose_minusculeDiag, inv_inv]
  conv_lhs => rw [hη]
  rw [GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv,
    inverseTranspose_mem_doubleCoset_integralGL_iff, inv_mem_doubleCoset_inv_iff]

/-- `gᵀ K₀ = hᵀ K₀` exactly when `K₀ g = K₀ h`. -/
theorem transpose_inv_mul_transpose_mem_integralGL_iff (g h : GL (Fin n) K) :
    ((GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹ *
        (GeneralLinearGroup.transposeMulEquiv (Fin n) h).unop ∈ integralGL R K (Fin n) ↔
      h * g⁻¹ ∈ integralGL R K (Fin n) := by
  rw [GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv,
    GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv, ← map_inv, ← map_mul,
    inverseTranspose_mem_integralGL_iff, ← inv_mem_iff, _root_.mul_inv_rev, inv_inv, inv_inv]

section DiscreteValuationRing

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- **Representatives for the subspaces of the residue space.** For a uniformizer `ϖ`, every
subspace `W` of `kⁿ` is the kernel of the reduction of an integral matrix `A` with `A B = ϖ 1` for
an integral `B`: for `W` of dimension `j`, take `A = diag(ϖ^{(j)}, 1^{(n - j)}) u` with
`u ∈ GL_n(R)`. -/
theorem exists_mul_eq_smul_one_and_residueKer_eq (hϖ : Irreducible ϖ)
    (W : Submodule (ResidueField R) (Fin n → ResidueField R)) :
    ∃ A B : Matrix (Fin n) (Fin n) R, A * B = ϖ • 1 ∧ A.residueKer = W := by
  obtain ⟨u, hu⟩ := exists_residueKer_minusculeDiagLift_mul_eq hϖ (W := W) rfl
  refine ⟨_, ((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
    minusculeDiagLiftCompl ϖ n (finrank (ResidueField R) W), ?_, hu⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin n) (Fin n) R), ← Units.val_mul,
    mul_inv_cancel, Units.val_one, Matrix.one_mul, minusculeDiagLift_mul_minusculeDiagLiftCompl]

/-- **`[K₀ η_j K₀]` as a sum over subspaces.** Let `s` be the finite set of `j`-dimensional
subspaces `W` of `kⁿ`, and for `W ∈ s` let `γ_W ∈ GL_n(K)` be the image of an integral matrix `A`
with `A B = ϖ 1` for an integral `B` and with `ker Ā = W`. On a `K₀`-invariant vector `v` of a
representation `ρ` of `GL_n(K)`, the double coset operator of `K₀ η_j K₀` is
`v ↦ ∑_{W ∈ s} ρ(γ_Wᵀ) v`. -/
theorem doubleCosetOperator_minusculeDiag_apply_eq_sum {A W : Type*} [CommSemiring A]
    [AddCommMonoid W] [Module A W] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {j : ℕ}
    (hj : j ≤ n) (s : Finset (Submodule (ResidueField R) (Fin n → ResidueField R)))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField R) U = j)
    (γ : Submodule (ResidueField R) (Fin n → ResidueField R) → GL (Fin n) K)
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) R,
      A.map (algebraMap R K) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    (ρ : Representation A (GL (Fin n) K) W) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j) v =
      ∑ U ∈ s, ρ (GeneralLinearGroup.transposeMulEquiv (Fin n) (γ U)).unop v := by
  have hinj := IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ
  set K₀ := integralGL R K (Fin n)
  set tr : GL (Fin n) K → GL (Fin n) K := fun g ↦ (GeneralLinearGroup.transposeMulEquiv _ g).unop
  -- each `γ_W` lies in `K₀ η_j K₀`, as `det A` is associated to `ϖ ^ dim W = ϖ ^ j`
  have hmem (U : Submodule (ResidueField R) (Fin n → ResidueField R)) (hU : U ∈ s) :
      tr (γ U) ∈ doubleCoset (minusculeDiag π n j) K₀ K₀ := by
    obtain ⟨A, B, hA, hAB, hker⟩ := hγ U hU
    rw [transpose_mem_doubleCoset_minusculeDiag_iff, mem_doubleCoset_minusculeDiag_iff hϖ hπ hj]
    refine ⟨A, B, hA, hAB, ?_⟩
    have hdet := associated_det_pow_finrank_residueKer hϖ hAB
    rwa [hker, (hs U).1 hU] at hdet
  rw [Representation.doubleCosetOperator_def,
    Representation.heckeOperator_apply_eq_sum (r := fun U ↦ tr (γ U))
      (fun g k hk ↦ DoubleCoset.indicator_doubleCoset_mul_right _ g hk) hv]
  · refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [Set.indicator_of_mem (hmem U hU), Pi.one_apply, one_smul]
  · -- distinct subspaces give distinct cosets `γ_Wᵀ K₀`
    intro U hU U' hU' h
    obtain ⟨A, B, hA, hAB, rfl⟩ := hγ U hU
    obtain ⟨A', B', hA', hAB', rfl⟩ := hγ U' hU'
    have h' := QuotientGroup.eq.mp h
    rw [transpose_inv_mul_transpose_mem_integralGL_iff,
      mul_inv_mem_integralGL_iff_residueKer_eq hϖ hinj hA' hAB' hA hAB] at h'
    exact h'.symm
  · -- every coset `g K₀ ⊆ K₀ η_j K₀` is some `γ_Wᵀ K₀`, for `W` the kernel of `gᵀ`
    intro g hg
    have hg' : tr g ∈ doubleCoset (minusculeDiag π n j) K₀ K₀ :=
      (transpose_mem_doubleCoset_minusculeDiag_iff j g).2 (Set.mem_of_indicator_ne_zero hg)
    obtain ⟨A', B', hA', hAB', hdet⟩ := (mem_doubleCoset_minusculeDiag_iff hϖ hπ hj _).1 hg'
    have hU : A'.residueKer ∈ s := (hs _).2 (finrank_residueKer_eq_of_associated_det hϖ hAB' hdet)
    obtain ⟨A, B, hA, hAB, hker⟩ := hγ _ hU
    refine ⟨_, hU, QuotientGroup.eq.mpr ?_⟩
    have hgg : tr (tr g) = g := GeneralLinearGroup.transposeMulEquiv_transposeMulEquiv g
    rw [← hgg, transpose_inv_mul_transpose_mem_integralGL_iff,
      mul_inv_mem_integralGL_iff_residueKer_eq hϖ hinj hA' hAB' hA hAB, hker]

end DiscreteValuationRing

end HeckeRing.GLn

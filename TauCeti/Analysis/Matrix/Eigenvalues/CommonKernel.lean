/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import TauCeti.Algebra.Order.Star.Basic
import TauCeti.Algebra.Star.Projection.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection
import TauCeti.LinearAlgebra.Matrix.Idempotent.RightRange
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.StarProjection.Range

/-!
# Common kernels and spectral gaps of commuting positive semidefinite matrices

A positive semidefinite matrix `A` over `𝕜 = ℝ` or `ℂ` satisfies the quadratic gap condition
`A² ≥ γ A` exactly when its spectrum lies in `{0} ∪ [γ, ∞)`
(`Matrix.PosSemidef.posSemidef_mul_self_sub_smul_iff_spectrum_subset`), equivalently when
`γ (1 - P_A) ≤ A` in the Loewner order
(`Matrix.PosSemidef.posSemidef_mul_self_sub_smul_iff_smul_one_sub_le`), where
`P_A = cfc (Set.indicator {0} (1 : ℝ → ℝ)) A` is the zero-eigenspace projector of `A`.
This quadratic positivity condition is preserved by every `⋆`-algebra homomorphism (unital or
non-unital) between finite matrix algebras (`Matrix.PosSemidef.map_mul_self_sub_smul`).

For a finite family of positive semidefinite matrices `G i` (`i ∈ s`), if each term satisfies
`G i ^ 2 ≥ γ • G i`, then `∑ i ∈ s, G i ≥ γ • ∑ i ∈ s, (1 - P_(G i))`, with no commutativity
needed (`Matrix.smul_sum_one_sub_cfc_indicator_zero_le_sum`). When the zero-eigenspace projectors
`P_(G i)` pairwise commute (in particular when the terms `G i` pairwise commute),
the zero-eigenspace projector of the sum is the product `∏ i ∈ s, P_(G i)`
(`Matrix.cfc_indicator_zero_sum_eq_noncommProd`), and the sum inherits the gap
`γ (1 - ∏ i ∈ s, P_(G i)) ≤ ∑ i ∈ s, G i`
(`Matrix.smul_one_sub_noncommProd_cfc_indicator_zero_le_sum`), the quadratic gap
(`Matrix.posSemidef_sum_mul_self_sub_smul`), and spectrum in `{0} ∪ [γ, ∞)`
(`Matrix.spectrum_sum_subset_zero_union_Ici`).

## References

* S. Bravyi, M. B. Hastings, S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), §2.1, (2.1)–(2.3),
  pp. 7–8.
-/

public section

noncomputable section

open Function
open scoped ComplexOrder MatrixOrder

namespace Matrix

section GapCharacterization

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- A positive semidefinite matrix satisfies `A² ≥ γ A` iff its real spectrum lies in
`{0} ∪ [γ, ∞)`. -/
theorem PosSemidef.posSemidef_mul_self_sub_smul_iff_spectrum_subset (hA : A.PosSemidef) (γ : ℝ) :
    (A * A - γ • A).PosSemidef ↔ spectrum ℝ A ⊆ {0} ∪ Set.Ici γ := by
  have := Matrix.instNonnegSpectrumClass (n := n) (𝕜 := 𝕜)
  rw [← nonneg_iff_posSemidef, sub_nonneg]
  exact TauCeti.smul_le_mul_self_iff_spectrum_subset hA.nonneg γ

/-- A positive semidefinite matrix satisfies `A² ≥ γ A` iff `γ (1 - P_A) ≤ A`, where `P_A` is
the zero-eigenspace projector of `A`. -/
theorem PosSemidef.posSemidef_mul_self_sub_smul_iff_smul_one_sub_le (hA : A.PosSemidef) (γ : ℝ) :
    (A * A - γ • A).PosSemidef ↔
      γ • (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) A) ≤ A := by
  have := Matrix.instNonnegSpectrumClass (n := n) (𝕜 := 𝕜)
  rw [← nonneg_iff_posSemidef, sub_nonneg]
  exact TauCeti.smul_le_mul_self_iff_smul_one_sub_cfc_indicator_zero_le hA.nonneg
    (A.finite_real_spectrum.continuousOn _) γ

omit [DecidableEq n] in
/-- A `⋆`-algebra homomorphism (unital or non-unital) between finite matrix algebras preserves
the quadratic gap condition `A * A - γ • A ≥ 0`. -/
theorem PosSemidef.map_mul_self_sub_smul {m F R : Type*} [Fintype m]
    [Monoid R] [SMul ℝ R] [DistribMulAction R (Matrix m m 𝕜)] [DistribMulAction R (Matrix n n 𝕜)]
    [IsScalarTower ℝ R (Matrix m m 𝕜)] [IsScalarTower ℝ R (Matrix n n 𝕜)]
    [FunLike F (Matrix m m 𝕜) (Matrix n n 𝕜)]
    [NonUnitalAlgHomClass F R (Matrix m m 𝕜) (Matrix n n 𝕜)]
    [StarHomClass F (Matrix m m 𝕜) (Matrix n n 𝕜)]
    {B : Matrix m m 𝕜} {γ : ℝ} (hB : (B * B - γ • B).PosSemidef) (φ : F) :
    (φ B * φ B - γ • φ B).PosSemidef := by
  rw [← nonneg_iff_posSemidef, sub_nonneg, ← smul_one_smul R γ (φ B)]
  have hB' : (γ • (1 : R)) • B ≤ B * B := by
    rwa [smul_one_smul R γ B, ← sub_nonneg, nonneg_iff_posSemidef]
  exact TauCeti.smul_map_le_mul_self φ hB'

end GapCharacterization

section CommutingPosSemidef

variable {n ι 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The zero-eigenspace projector of a sum of positive semidefinite matrices whose zero-eigenspace
projectors pairwise commute is the product of those zero-eigenspace projectors. -/
theorem cfc_indicator_zero_sum_eq_noncommProd (s : Finset ι) {G : ι → Matrix n n 𝕜}
    (hG : ∀ i ∈ s, (G i).PosSemidef)
    (hC : (s : Set ι).Pairwise (Commute on fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i))) :
    cfc (Set.indicator {0} (1 : ℝ → ℝ)) (∑ i ∈ s, G i) =
      s.noncommProd (fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) hC := by
  have hS : (∑ i ∈ s, G i).PosSemidef := posSemidef_sum s hG
  have hP : ∀ i ∈ s, IsStarProjection (cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) :=
    fun i _ => TauCeti.isStarProjection_cfc_indicator (G i) _
  refine (TauCeti.isStarProjection_cfc_indicator _ _).eq_of_forall_mulVec_eq_self_iff
    (Finset.isStarProjection_noncommProd s _ hP hC) fun v => ?_
  rw [hS.1.mulVec_cfc_indicator_zero_eq_self_iff,
    noncommProd_mulVec_eq_self_iff s _ (fun i hi => (hP i hi).isIdempotentElem) hC,
    sum_mulVec_eq_zero_iff_of_posSemidef s hG]
  exact forall₂_congr fun i hi => ((hG i hi).1.mulVec_cfc_indicator_zero_eq_self_iff v).symm

/-- Lower bound by the sum of complementary zero-eigenspace projectors: if each positive
semidefinite term `G i` satisfies `G i ^ 2 ≥ γ • G i`, then
`γ • ∑ i ∈ s, (1 - P_(G i)) ≤ ∑ i ∈ s, G i`. -/
theorem smul_sum_one_sub_cfc_indicator_zero_le_sum (s : Finset ι)
    {G : ι → Matrix n n 𝕜} {γ : ℝ} (hG : ∀ i ∈ s, (G i).PosSemidef)
    (hgap : ∀ i ∈ s, (G i * G i - γ • G i).PosSemidef) :
    γ • ∑ i ∈ s, (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) ≤ ∑ i ∈ s, G i :=
  have := Matrix.instNonnegSpectrumClass (n := n) (𝕜 := 𝕜)
  TauCeti.smul_sum_one_sub_cfc_indicator_zero_le_sum s
    (fun i hi => (hG i hi).nonneg)
    (fun i _ => (G i).finite_real_spectrum.continuousOn _)
    (fun i hi => sub_nonneg.mp (hgap i hi).nonneg)

/-- Lower bound by the complement of the common-kernel projector: if positive semidefinite terms
`G i` with pairwise commuting zero-eigenspace projectors satisfy `G i ^ 2 ≥ γ • G i`, then
`γ • (1 - ∏ i ∈ s, P_(G i)) ≤ ∑ i ∈ s, G i`. -/
theorem smul_one_sub_noncommProd_cfc_indicator_zero_le_sum (s : Finset ι)
    {G : ι → Matrix n n 𝕜} {γ : ℝ} (hG : ∀ i ∈ s, (G i).PosSemidef)
    (hC : (s : Set ι).Pairwise (Commute on fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)))
    (hgap : ∀ i ∈ s, (G i * G i - γ • G i).PosSemidef) :
    γ • (1 - s.noncommProd (fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) hC) ≤
      ∑ i ∈ s, G i :=
  have := Matrix.instNonnegSpectrumClass (n := n) (𝕜 := 𝕜)
  TauCeti.smul_one_sub_noncommProd_cfc_indicator_zero_le_sum s
    (fun i hi => (hG i hi).nonneg)
    (fun i _ => (G i).finite_real_spectrum.continuousOn _)
    hC
    (fun i hi => sub_nonneg.mp (hgap i hi).nonneg)

/-- A sum of positive semidefinite matrices whose zero-eigenspace projectors pairwise commute and
which satisfy `G i ^ 2 ≥ γ • G i` inherits the quadratic gap `(∑ G i)² ≥ γ • ∑ G i`. -/
theorem posSemidef_sum_mul_self_sub_smul (s : Finset ι) {G : ι → Matrix n n 𝕜} {γ : ℝ}
    (hG : ∀ i ∈ s, (G i).PosSemidef)
    (hC : (s : Set ι).Pairwise (Commute on fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)))
    (hgap : ∀ i ∈ s, (G i * G i - γ • G i).PosSemidef) :
    ((∑ i ∈ s, G i) * (∑ i ∈ s, G i) - γ • ∑ i ∈ s, G i).PosSemidef := by
  have hS : (∑ i ∈ s, G i).PosSemidef := posSemidef_sum s hG
  rw [hS.posSemidef_mul_self_sub_smul_iff_smul_one_sub_le,
    cfc_indicator_zero_sum_eq_noncommProd s hG hC]
  exact smul_one_sub_noncommProd_cfc_indicator_zero_le_sum s hG hC hgap

/-- A sum of positive semidefinite matrices whose zero-eigenspace projectors pairwise commute and
which satisfy `G i ^ 2 ≥ γ • G i` has real spectrum in `{0} ∪ [γ, ∞)`. -/
theorem spectrum_sum_subset_zero_union_Ici (s : Finset ι) {G : ι → Matrix n n 𝕜}
    {γ : ℝ} (hG : ∀ i ∈ s, (G i).PosSemidef)
    (hC : (s : Set ι).Pairwise (Commute on fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)))
    (hgap : ∀ i ∈ s, (G i * G i - γ • G i).PosSemidef) :
    spectrum ℝ (∑ i ∈ s, G i) ⊆ {0} ∪ Set.Ici γ :=
  ((posSemidef_sum s hG).posSemidef_mul_self_sub_smul_iff_spectrum_subset γ).1
    (posSemidef_sum_mul_self_sub_smul s hG hC hgap)

end CommutingPosSemidef

end Matrix

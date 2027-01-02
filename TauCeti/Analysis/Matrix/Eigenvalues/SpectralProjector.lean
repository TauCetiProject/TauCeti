/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Eigenvector
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral projectors of Hermitian matrices

For a Hermitian matrix `A` and a set `Ω ⊆ ℝ`, the spectral projector `cfc (Ω.indicator 1) A` is
the orthogonal projection onto the sum of the eigenspaces of `A` at eigenvalues in `Ω`
(`Matrix.IsHermitian.toEuclideanLin_cfc_indicator`). Its rank is the number `d` of eigenvalues
of `A` in `Ω`, counted with multiplicity. This file shows that it is `∑ₖ vₖ vₖᴴ` for *every*
orthonormal family `v₁, …, v_d` of vectors in that sum of eigenspaces, not only for the vectors of
a particular eigenbasis. In particular, when exactly one eigenvalue lies in `Ω` and `θ` is a unit
eigenvector for it, the spectral projector is the rank-one matrix `θ θᴴ`.

Taking `Ω = [c, ∞)`, this describes the projection onto the principal subspace of a
second-moment matrix `X Xᴴ`: the span of the eigenvectors of its eigenvalues at least `c`, the
projection with which principal component analysis reconstructs the data.

The proof compares dimensions. The sum of eigenspaces has dimension the number `d` of eigenvalues
in `Ω` (`LinearMap.IsSymmetric.finrank_pointSpectralSubspace`); an orthonormal family of `d`
vectors in it therefore spans it, and the orthogonal projection onto the span of an orthonormal
family is its frame operator `x ↦ ∑ₖ ⟪vₖ, x⟫ vₖ`
(`Orthonormal.toLinearMap_starProjection_eq_frameOperator`), whose matrix is `∑ₖ vₖ vₖᴴ`.

More generally, `cfc (Ω.indicator f) A` is the part of `f(A)` on these eigenspaces. Its norm is at
most the largest value of `|f|` at the eigenvalues in `Ω`. Its compression by a matrix `U` does not
change if `U` is replaced by the product of the projector and `U`. For `f(x) = x - ρ` it is the
product of the projector and `A - ρ`. For `ρ ∈ Ω` the complementary projector is the product of
`g(A)` and `A - ρ`, where `g(x) = (x - ρ)⁻¹` for `x ∉ Ω` and `g(x) = 0` for `x ∈ Ω`.

## Main statements

* `Matrix.IsHermitian.cfc_indicator_eq_sum_vecMulVec`: the spectral projector is `∑ₖ vₖ vₖᴴ` for
  every orthonormal family `v` in the point-spectral subspace with at least as many members as
  there are eigenvalues in `Ω`.
* `Matrix.IsHermitian.cfc_indicator_eq_sum_vecMulVec_eigenvectorBasis`: the case of the vectors
  of Mathlib's eigenbasis `hA.eigenvectorBasis` with eigenvalues in `Ω`.
* `Matrix.IsHermitian.cfc_indicator_eq_vecMulVec`: if at most one eigenvalue, counted with
  multiplicity, lies in `Ω`, the spectral projector is `θ θᴴ` for a unit eigenvector `θ` with
  eigenvalue in `Ω`; also `Matrix.IsHermitian.cfc_indicator_eq_vecMulVec_of_mulVec_eq_smul`.
* `Matrix.IsHermitian.cfc_indicator_eq_vecMulVec_of_ordConnected`: if an order-connected set `O`
  contains the eigenvalue with index `j` in decreasing order, but not its two neighbours, the
  spectral projector on `O` is `v vᴴ` for a unit eigenvector `v` with this eigenvalue.
* `Matrix.IsHermitian.l2_opNorm_cfc_indicator_le`, `Matrix.tendsto_l2_opNorm_cfc_indicator`: the
  norm of `cfc (Ω.indicator f) A` is small if `f` is small at the eigenvalues in `Ω`.
* `Matrix.cfc_indicator_one_mul_cfc`: the product of the spectral projector on `Ω` and `cfc f A` is
  `cfc (Ω.indicator f) A`.
* `Matrix.cfc_indicator_mul_eq`, `Matrix.conjTranspose_mul_cfc_indicator_eq`,
  `Matrix.conjTranspose_mul_cfc_indicator_mul_eq`: the products of `cfc (Ω.indicator f) A` with `U`,
  with `Uᴴ`, and with both do not change if `U` is replaced by its product with the spectral
  projector on `Ω`.
* `Matrix.IsHermitian.cfc_indicator_one_mul_sub_smul_one`,
  `Matrix.IsHermitian.sub_smul_one_mul_cfc_indicator_one`,
  `Matrix.IsHermitian.one_sub_cfc_indicator_one`: products of the projectors with `A - ρ`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  §2.5 (the spectral theorem for normal matrices).
-/

public section

open Finset Module.End

namespace Matrix.IsHermitian

variable {𝕜 n κ : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype κ] {A : Matrix n n 𝕜}

/-- **The spectral projector as a sum of rank-one projections.** Let `v` be an orthonormal
family in the sum of the eigenspaces of a Hermitian matrix `A` at eigenvalues in `Ω`, with at
least as many members as there are eigenvalues of `A` in `Ω`, counted with multiplicity. Then the
spectral projector `cfc (Ω.indicator 1) A` is `∑ₖ vₖ vₖᴴ`. -/
theorem cfc_indicator_eq_sum_vecMulVec (hA : A.IsHermitian) {Ω : Set ℝ} [DecidablePred (· ∈ Ω)]
    {v : κ → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v)
    (hvΩ : ∀ k, v k ∈ pointSpectralSubspace (toEuclideanLin A) Ω)
    (hcard : #{i | hA.eigenvalues i ∈ Ω} ≤ Fintype.card κ) :
    cfc (Ω.indicator 1) A = ∑ k, vecMulVec ⇑(v k) (star ⇑(v k)) := by
  classical
  set U := pointSpectralSubspace (toEuclideanLin A) Ω
  -- The dimension of `U` is the number of eigenvalues in `Ω`.
  have hU : Module.finrank 𝕜 U = #{i | hA.eigenvalues i ∈ Ω} := by
    rw [(isSymmetric_toEuclideanLin_iff.mpr hA).finrank_pointSpectralSubspace
      finrank_euclideanSpace, ← hA.eigenvalues₀_eq_eigenvalues, ← Fintype.card_subtype,
      hA.card_eigenvalues_eq_card_eigenvalues₀ (· ∈ Ω), ← Set.ncard_coe_finset, coe_filter_univ]
  -- So the orthonormal family `v` spans `U`.
  have hspan : Submodule.span 𝕜 (Set.range v) = U :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.range_subset_iff.mpr hvΩ))
      (by rw [hU, finrank_span_eq_card hv.linearIndependent]; exact hcard)
  -- The matrix `V` whose columns are the vectors `v k` represents the frame operator of `v`.
  set V : Matrix n κ 𝕜 := Matrix.of fun i k ↦ v k i
  have hV : v = fun k ↦ WithLp.toLp 2 (V.col k) := by
    ext k i
    simp [V]
  have hP : cfc (Ω.indicator 1) A = V * Vᴴ := by
    apply toEuclideanLin.injective
    rw [hA.toEuclideanLin_cfc_indicator, hv.toLinearMap_starProjection_eq_frameOperator hspan,
      toEuclideanLin_mul_conjTranspose_eq_frameOperator, ← hV]
  rw [hP]
  ext i j
  simp [V, Matrix.mul_apply, vecMulVec_apply, Matrix.sum_apply]

/-- The spectral projector `cfc (Ω.indicator 1) A` of a Hermitian matrix is `∑ vᵢ vᵢᴴ` over the
vectors `vᵢ` of the orthonormal eigenvector basis `hA.eigenvectorBasis` with eigenvalue in `Ω`. -/
theorem cfc_indicator_eq_sum_vecMulVec_eigenvectorBasis (hA : A.IsHermitian) (Ω : Set ℝ)
    [DecidablePred (· ∈ Ω)] :
    cfc (Ω.indicator 1) A = ∑ i with hA.eigenvalues i ∈ Ω,
      vecMulVec ⇑(hA.eigenvectorBasis i) (star ⇑(hA.eigenvectorBasis i)) := by
  rw [Finset.sum_subtype _ fun i ↦ Finset.mem_filter_univ i]
  exact hA.cfc_indicator_eq_sum_vecMulVec
    (v := fun i : {i // hA.eigenvalues i ∈ Ω} ↦ hA.eigenvectorBasis i)
    (hA.eigenvectorBasis.orthonormal.comp _ Subtype.val_injective)
    (fun i ↦ eigenspace_le_pointSpectralSubspace i.property
      (mem_eigenspace_iff.mpr (hA.toEuclideanLin_eigenvectorBasis i)))
    (by rw [Fintype.card_subtype])

/-- **The spectral projector onto a simple eigenvalue.** If at most one eigenvalue of a Hermitian
matrix `A`, counted with multiplicity, lies in `Ω`, and `θ` is a unit eigenvector of `A` whose
eigenvalue lies in `Ω`, then the spectral projector `cfc (Ω.indicator 1) A` is `θ θᴴ`. -/
theorem cfc_indicator_eq_vecMulVec (hA : A.IsHermitian) {Ω : Set ℝ} [DecidablePred (· ∈ Ω)]
    {θ : EuclideanSpace 𝕜 n}
    (hθ : ‖θ‖ = 1) {μ : ℝ} (hθμ : toEuclideanLin A θ = (μ : 𝕜) • θ) (hμ : μ ∈ Ω)
    (hcard : #{i | hA.eigenvalues i ∈ Ω} ≤ 1) :
    cfc (Ω.indicator 1) A = vecMulVec ⇑θ (star ⇑θ) := by
  simpa using hA.cfc_indicator_eq_sum_vecMulVec (κ := Unit) (v := fun _ ↦ θ)
    (orthonormal_subsingleton_iff.mpr fun _ ↦ hθ)
    (fun _ ↦ eigenspace_le_pointSpectralSubspace hμ (mem_eigenspace_iff.mpr hθμ))
    (by simpa using hcard)

/-- **The spectral projector onto a simple eigenvalue**, for a coordinate vector: if at most one
eigenvalue of a Hermitian matrix `A`, counted with multiplicity, lies in `Ω`, and `v` satisfies
`vᴴ v = 1` and `A v = μ v` with `μ ∈ Ω`, then `cfc (Ω.indicator 1) A` is `v vᴴ`. -/
theorem cfc_indicator_eq_vecMulVec_of_mulVec_eq_smul (hA : A.IsHermitian) {Ω : Set ℝ}
    [DecidablePred (· ∈ Ω)] {v : n → 𝕜} (hv : star v ⬝ᵥ v = 1) {μ : ℝ} (hvμ : A *ᵥ v = (μ : 𝕜) • v)
    (hμ : μ ∈ Ω) (hcard : #{i | hA.eigenvalues i ∈ Ω} ≤ 1) :
    cfc (Ω.indicator 1) A = vecMulVec v (star v) := by
  refine hA.cfc_indicator_eq_vecMulVec (θ := WithLp.toLp 2 v) ?_
    (by rw [toLpLin_apply, hvμ, WithLp.toLp_smul]) hμ hcard
  have h := EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 v)
  rw [hv, eq_comm, ← RCLike.ofReal_one, RCLike.ofReal_inj] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- **The spectral projector on an order-connected set around one eigenvalue.** Let the
order-connected set `O` contain the eigenvalue with index `j` of the Hermitian matrix `A`, in
decreasing order, but no eigenvalue with one of the neighbouring indices `j - 1` and `j + 1`. If `v`
is a unit eigenvector for the eigenvalue with index `j`, then the spectral projector
`cfc (O.indicator 1) A` is `v vᴴ`. -/
theorem cfc_indicator_eq_vecMulVec_of_ordConnected (hA : A.IsHermitian) {O : Set ℝ}
    (hO : O.OrdConnected) {j : Fin (Fintype.card n)} (hj : hA.eigenvalues₀ j ∈ O)
    (hout : ∀ m : Fin (Fintype.card n), (m : ℕ) + 1 = j ∨ (m : ℕ) = j + 1 →
      hA.eigenvalues₀ m ∉ O) {v : n → 𝕜} (hv : star v ⬝ᵥ v = 1)
    (hvj : A *ᵥ v = (hA.eigenvalues₀ j : 𝕜) • v) :
    cfc (O.indicator 1) A = vecMulVec v (star v) := by
  classical
  exact hA.cfc_indicator_eq_vecMulVec_of_mulVec_eq_smul hv hvj hj
    (hA.card_eigenvalues_mem_le_one hO hj hout)

/-! ### Functions cut off outside a set of eigenvalues -/

open scoped Matrix.Norms.L2Operator in
/-- A bound for `f` at the eigenvalues in `Ω` bounds the norm of `cfc (Ω.indicator f) A`. -/
theorem l2_opNorm_cfc_indicator_le (hA : A.IsHermitian) {Ω : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ j, hA.eigenvalues j ∈ Ω → |f (hA.eigenvalues j)| ≤ c) :
    ‖cfc (Ω.indicator f) A‖ ≤ c := by
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  refine norm_cfc_le hc fun x hx ↦ ?_
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  by_cases hj : hA.eigenvalues j ∈ Ω
  · simpa only [Set.indicator_of_mem hj, Real.norm_eq_abs] using h j hj
  · rwa [Set.indicator_of_notMem hj, norm_zero]

/-- The product of the spectral projector on `Ω` and the function `f` of a matrix `A` is the
function `f` of `A`, cut off outside `Ω`. No continuity is needed, since the spectrum is finite. -/
theorem _root_.Matrix.cfc_indicator_one_mul_cfc (A : Matrix n n 𝕜) (Ω : Set ℝ) (f : ℝ → ℝ) :
    cfc (Ω.indicator 1) A * cfc f A = cfc (Ω.indicator f) A :=
  TauCeti.cfc_indicator_one_mul_cfc A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)

/-- If a function of `A`, cut off outside `Ω`, is multiplied by `U` on the right, then `U` may be
replaced by the product `P U` with the spectral projector `P` of `A` on `Ω`. -/
theorem _root_.Matrix.cfc_indicator_mul_eq {m : Type*} (A : Matrix n n 𝕜) (Ω : Set ℝ) (f : ℝ → ℝ)
    (U : Matrix n m 𝕜) :
    cfc (Ω.indicator f) A * U = cfc (Ω.indicator f) A * (cfc (Ω.indicator 1) A * U) := by
  rw [← Matrix.mul_assoc, (cfc_commute_cfc _ _ A).eq, cfc_indicator_one_mul_cfc,
    Set.indicator_indicator, Set.inter_self]

/-- If a function of `A`, cut off outside `Ω`, is multiplied by `Uᴴ` on the left, then `U` may be
replaced by the product `P U` with the spectral projector `P` of `A` on `Ω`. -/
theorem _root_.Matrix.conjTranspose_mul_cfc_indicator_eq {m : Type*} (A : Matrix n n 𝕜) (Ω : Set ℝ)
    (f : ℝ → ℝ) (U : Matrix n m 𝕜) :
    Uᴴ * cfc (Ω.indicator f) A = (cfc (Ω.indicator 1) A * U)ᴴ * cfc (Ω.indicator f) A := by
  have hP : (cfc (Ω.indicator 1) A).IsHermitian := cfc_predicate _ _
  rw [conjTranspose_mul, hP.eq, Matrix.mul_assoc, cfc_indicator_one_mul_cfc,
    Set.indicator_indicator, Set.inter_self]

/-- The compression by `U` of a function of `A` cut off outside `Ω` is its compression by the
product `P U`, where `P` is the spectral projector of `A` on `Ω`. -/
theorem _root_.Matrix.conjTranspose_mul_cfc_indicator_mul_eq {m : Type*} (A : Matrix n n 𝕜)
    (Ω : Set ℝ) (f : ℝ → ℝ) (U : Matrix n m 𝕜) :
    Uᴴ * cfc (Ω.indicator f) A * U = (cfc (Ω.indicator 1) A * U)ᴴ * cfc (Ω.indicator f) A *
      (cfc (Ω.indicator 1) A * U) := by
  rw [conjTranspose_mul_cfc_indicator_eq A Ω f U, Matrix.mul_assoc, cfc_indicator_mul_eq A Ω f U,
    ← Matrix.mul_assoc]

/-- The product of the spectral projector on `Ω` and the shift `A - ρ` is the function `x ↦ x - ρ`
of `A`, cut off outside `Ω`. -/
theorem cfc_indicator_one_mul_sub_smul_one (hA : A.IsHermitian) (Ω : Set ℝ) (ρ : ℝ) :
    cfc (Ω.indicator 1) A * (A - (ρ : 𝕜) • 1) = cfc (Ω.indicator fun x ↦ x - ρ) A := by
  rw [hA.sub_smul_one_eq_cfc, cfc_indicator_one_mul_cfc]

/-- The product of the shift `A - ρ` and the spectral projector on `Ω`, in this order, is the
function `x ↦ x - ρ` of `A`, cut off outside `Ω`. By
`Matrix.IsHermitian.cfc_indicator_one_mul_sub_smul_one` it is also the product in the other order,
so the two factors commute. -/
theorem sub_smul_one_mul_cfc_indicator_one (hA : A.IsHermitian) (Ω : Set ℝ) (ρ : ℝ) :
    (A - (ρ : 𝕜) • 1) * cfc (Ω.indicator 1) A = cfc (Ω.indicator fun x ↦ x - ρ) A := by
  rw [← hA.cfc_indicator_one_mul_sub_smul_one Ω ρ, hA.sub_smul_one_eq_cfc]
  exact cfc_commute_cfc _ _ A

/-- For `ρ ∈ Ω` the complementary spectral projector is the product of the function
`x ↦ (x - ρ)⁻¹` of `A`, cut off outside the complement `Ωᶜ`, and the shift `A - ρ`. -/
theorem one_sub_cfc_indicator_one (hA : A.IsHermitian) {Ω : Set ℝ} {ρ : ℝ} (hρ : ρ ∈ Ω) :
    1 - cfc (Ω.indicator 1) A = cfc (Ωᶜ.indicator fun x ↦ (x - ρ)⁻¹) A * (A - (ρ : 𝕜) • 1) := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have h := TauCeti.cfc_sub_algebraMap_eq_mul (Ωᶜ.indicator 1) A ρ (hc _) hA.isSelfAdjoint
  rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hρ), map_zero, sub_zero,
    Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := 𝕜)] at h
  nth_rw 1 [← cfc_one ℝ A hA.isSelfAdjoint]
  rw [← cfc_sub _ _ A (hc _) (hc _), ← Pi.sub_def, ← Set.indicator_compl, h]
  congr 2
  ext x
  by_cases hx : x ∈ Ω <;> simp [hx]

end Matrix.IsHermitian

open Filter Topology in
open scoped Matrix.Norms.L2Operator in
/-- If a function is eventually small at the eigenvalues in `Ω` of Hermitian matrices `A k`, then
the corresponding parts of the functional calculus tend to `0` in norm. -/
theorem Matrix.tendsto_l2_opNorm_cfc_indicator {𝕜 κ : Type*} [RCLike 𝕜] {l : Filter κ}
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] {A : ∀ k, Matrix (ι k) (ι k) 𝕜}
    (hA : ∀ k, (A k).IsHermitian) {Ω : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ ε, 0 < ε → ∀ᶠ k in l, ∀ j, (hA k).eigenvalues j ∈ Ω →
      |f ((hA k).eigenvalues j)| ≤ ε) : Tendsto (fun k ↦ ‖cfc (Ω.indicator f) (A k)‖) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ (hf _ (half_pos hε)).mono fun k hk ↦ ?_
  rw [dist_zero_right, norm_norm]
  exact ((hA k).l2_opNorm_cfc_indicator_le (half_pos hε).le hk).trans_lt (half_lt_self hε)

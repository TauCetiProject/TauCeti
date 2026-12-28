/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Eigenvector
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

More generally, `cfc (Ω.indicator f) A` is the part of `f(A)` on these eigenspaces. Its operator
norm is at most the largest value of `|f|` at the eigenvalues in `Ω`. For `f(x) = x - ρ` it is the
product of the projector and `A - ρ`, in either order, and for `ρ ∈ Ω` the complementary projector
is a multiple of `A - ρ`.

## Main statements

* `Matrix.IsHermitian.cfc_indicator_eq_sum_vecMulVec`: the spectral projector is `∑ₖ vₖ vₖᴴ` for
  every orthonormal family `v` in the point-spectral subspace with at least as many members as
  there are eigenvalues in `Ω`.
* `Matrix.IsHermitian.cfc_indicator_eq_sum_vecMulVec_eigenvectorBasis`: the case of the vectors
  of Mathlib's eigenbasis `hA.eigenvectorBasis` with eigenvalues in `Ω`.
* `Matrix.IsHermitian.cfc_indicator_eq_vecMulVec`: if at most one eigenvalue, counted with
  multiplicity, lies in `Ω`, the spectral projector is `θ θᴴ` for a unit eigenvector `θ` with
  eigenvalue in `Ω`; `Matrix.IsHermitian.cfc_indicator_eq_vecMulVec_of_mulVec_eq_smul` states this
  for coordinate vectors.
* `Matrix.IsHermitian.card_eigenvalues_mem_le_one`: an interval contains at most one eigenvalue if
  it contains the one with index `j` but not its neighbours in the decreasing order.
* `Matrix.exists_mem_nhds_eventually_cfc_indicator_eq_vecMulVec`: if the ordered eigenvalues of a
  family of matrices converge, the spectral projectors near a simple limit are eventually `e eᴴ` for
  the unit eigenvectors `e` with the corresponding index.
* `Matrix.IsHermitian.l2_opNorm_cfc_indicator_le`, `Matrix.tendsto_l2_opNorm_cfc_indicator`: the
  norm of `cfc (Ω.indicator f) A` is small if `f` is small at the eigenvalues in `Ω`.
* `Matrix.IsHermitian.cfc_indicator_one_mul_sub_smul_one`,
  `Matrix.IsHermitian.sub_smul_one_mul_cfc_indicator_one`,
  `Matrix.IsHermitian.one_sub_cfc_indicator_one`: the products of the spectral projector and its
  complement with `A - ρ`.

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

/-- If an interval `O` contains the eigenvalue with index `j`, in decreasing order, but not the
eigenvalues with the neighbouring indices, then it contains at most one eigenvalue. -/
theorem card_eigenvalues_mem_le_one (hA : A.IsHermitian) {O : Set ℝ} [DecidablePred (· ∈ O)]
    (hO : O.OrdConnected) {j : Fin (Fintype.card n)} (hj : hA.eigenvalues₀ j ∈ O)
    (hout : ∀ m : Fin (Fintype.card n), (m : ℕ) + 1 = j ∨ (m : ℕ) = j + 1 →
      hA.eigenvalues₀ m ∉ O) :
    #{i | hA.eigenvalues i ∈ O} ≤ 1 := by
  have hmem (m : Fin (Fintype.card n)) (hm : hA.eigenvalues₀ m ∈ O) : m = j := by
    rcases lt_trichotomy m j with h | h | h
    · refine absurd (hO.out hj hm ⟨hA.eigenvalues₀_antitone ?_, hA.eigenvalues₀_antitone ?_⟩)
        (hout ⟨j - 1, by omega⟩ (.inl ?_)) <;> simp only [Fin.le_def, Fin.lt_def] at h ⊢ <;> omega
    · exact h
    · refine absurd (hO.out hm hj ⟨hA.eigenvalues₀_antitone ?_, hA.eigenvalues₀_antitone ?_⟩)
        (hout ⟨j + 1, by omega⟩ (.inr rfl)) <;> simp only [Fin.le_def, Fin.lt_def] at h ⊢ <;> omega
  rw [← Fintype.card_subtype, hA.card_eigenvalues_eq_card_eigenvalues₀ (· ∈ O)]
  refine Finset.card_le_one.2 fun m hm m' hm' ↦ ?_
  rw [hmem m (by simpa using hm), hmem m' (by simpa using hm')]

/-! ### Functions cut off outside a set of eigenvalues -/

open scoped Matrix.Norms.L2Operator in
/-- A bound for a function at the eigenvalues in `Ω` bounds the norm of the corresponding part of
the functional calculus. -/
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

/-- The shift of a Hermitian matrix by a real number, as a function of the matrix. -/
theorem sub_smul_one_eq_cfc (hA : A.IsHermitian) (ρ : ℝ) :
    A - (ρ : 𝕜) • 1 = cfc (fun x ↦ x - ρ) A := by
  rw [cfc_sub (fun x ↦ x) (fun _ ↦ ρ) A, cfc_id' ℝ A hA.isSelfAdjoint,
    cfc_const ρ A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- The product of the spectral projector on `Ω` and the shift `A - ρ` is the function `x ↦ x - ρ`
of `A`, cut off outside `Ω`. -/
theorem cfc_indicator_one_mul_sub_smul_one (hA : A.IsHermitian) (Ω : Set ℝ) (ρ : ℝ) :
    cfc (Ω.indicator 1) A * (A - (ρ : 𝕜) • 1) = cfc (Ω.indicator fun x ↦ x - ρ) A := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  rw [hA.sub_smul_one_eq_cfc, ← _root_.cfc_mul _ _ A (hc _) (hc _)]
  congr 1
  ext x
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- The spectral projector on `Ω` commutes with the shift `A - ρ`. -/
theorem sub_smul_one_mul_cfc_indicator_one (hA : A.IsHermitian) (Ω : Set ℝ) (ρ : ℝ) :
    (A - (ρ : 𝕜) • 1) * cfc (Ω.indicator 1) A = cfc (Ω.indicator fun x ↦ x - ρ) A := by
  rw [← hA.cfc_indicator_one_mul_sub_smul_one Ω ρ, hA.sub_smul_one_eq_cfc]
  exact cfc_commute_cfc _ _ A

/-- The complementary spectral projector is a multiple of the shift of the matrix by a point `ρ` of
`Ω`. -/
theorem one_sub_cfc_indicator_one (hA : A.IsHermitian) {Ω : Set ℝ} {ρ : ℝ} (hρ : ρ ∈ Ω) :
    1 - cfc (Ω.indicator 1) A =
      cfc (Ωᶜ.indicator fun x ↦ (x - ρ)⁻¹) A * (A - (ρ : 𝕜) • 1) := by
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
      |f ((hA k).eigenvalues j)| ≤ ε) :
    Tendsto (fun k ↦ ‖cfc (Ω.indicator f) (A k)‖) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ (hf _ (half_pos hε)).mono fun k hk ↦ ?_
  rw [dist_zero_right, norm_norm]
  exact ((hA k).l2_opNorm_cfc_indicator_le (half_pos hε).le hk).trans_lt (half_lt_self hε)

open Filter Topology Matrix in
/-- **The spectral projector at a simple limit of eigenvalues.** For every `i`, let the eigenvalue
with index `i` of the Hermitian matrices `S k`, in decreasing order, tend to `lam i`. Suppose that
`lam j > b` differs from all other `lam i`, and that `lam i ≤ b` for `i ≥ r`. Then `lam j` has a
compact neighbourhood `O` above `b` that contains no other `lam i`, such that for all unit
eigenvectors `e k` of `S k` with index `j`, the spectral projector of `S k` on `O` is eventually
`e k (e k)ᴴ`. -/
theorem Matrix.exists_mem_nhds_eventually_cfc_indicator_eq_vecMulVec {𝕜 κ : Type*} [RCLike 𝕜]
    {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {S : ∀ k, Matrix (ι k) (ι k) 𝕜} (hS : ∀ k, (S k).IsHermitian) {lam : ℕ → ℝ} {b : ℝ} {r j : ℕ}
    (hlam : ∀ i : ℕ, Tendsto (fun k ↦ if h : i < Fintype.card (ι k) then
      (hS k).eigenvalues₀ ⟨i, h⟩ else 0) l (𝓝 (lam i)))
    (hr : ∀ i, r ≤ i → lam i ≤ b) (hb : b < lam j) (hj : ∀ i, lam i = lam j → i = j) :
    ∃ O ∈ 𝓝 (lam j), IsCompact O ∧ (∀ x ∈ O, b < x) ∧ (∀ i, lam i ∈ O → i = j) ∧
      ∀ e : ∀ k, ι k → 𝕜, (∀ᶠ k in l, ∃ h : j < Fintype.card (ι k),
          S k *ᵥ e k = ((hS k).eigenvalues₀ ⟨j, h⟩ : 𝕜) • e k) →
        (∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) →
        ∀ᶠ k in l, cfc (O.indicator 1) (S k) = vecMulVec (e k) (star (e k)) := by
  classical
  have hF : IsClosed (lam '' (Set.Iio r ∩ {i | i ≠ j}) ∪ Set.Iic b) :=
    (((Set.finite_Iio r).inter_of_left _).image _).isClosed.union isClosed_Iic
  obtain ⟨δ, hδ, hδF⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hF.isOpen_compl.mem_nhds
    (x := lam j) (by rintro (⟨i, ⟨_, hi⟩, h⟩ | h); exacts [hi (hj i h), hb.not_ge h]))
  have hO := Metric.closedBall_mem_nhds (lam j) hδ
  have hOb (x : ℝ) (hx : x ∈ Metric.closedBall (lam j) δ) : b < x :=
    not_le.1 fun h ↦ hδF hx (.inr h)
  have hOj (i : ℕ) (hi : lam i ∈ Metric.closedBall (lam j) δ) : i = j := by
    by_contra h
    exact hδF hi (.inl ⟨i, ⟨not_le.1 fun hir ↦ (hOb _ hi).not_ge (hr i hir), h⟩, rfl⟩)
  refine ⟨_, hO, isCompact_closedBall _ _, hOb, hOj, fun e he he₁ ↦ ?_⟩
  have hout (i : ℕ) : ∀ᶠ k in l, i ≠ j → (if h : i < Fintype.card (ι k) then
      (hS k).eigenvalues₀ ⟨i, h⟩ else 0) ∉ Metric.closedBall (lam j) δ :=
    eventually_imp_distrib_left.2 fun hi ↦
      (hlam i).eventually (Metric.isClosed_closedBall.isOpen_compl.mem_nhds (mt (hOj i) hi))
  filter_upwards [hout (j - 1), hout (j + 1), (hlam j).eventually hO, he, he₁]
    with k h₁ h₂ hjO ⟨hjk, hek⟩ hek₁
  rw [dite_eq_left hjk] at hjO
  refine (hS k).cfc_indicator_eq_vecMulVec_of_mulVec_eq_smul hek₁ hek hjO ?_
  refine (hS k).card_eigenvalues_mem_le_one (O := Metric.closedBall (lam j) δ) (j := ⟨j, hjk⟩) ?_
    hjO fun m hm ↦ ?_
  · rw [Real.closedBall_eq_Icc]
    exact Set.ordConnected_Icc
  · rcases hm with hm | hm
    · obtain rfl : j = m + 1 := hm.symm
      simpa using h₁ (by omega)
    · simpa [← hm] using h₂ j.succ_ne_self

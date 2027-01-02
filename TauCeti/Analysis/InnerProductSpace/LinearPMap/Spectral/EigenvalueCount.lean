/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import TauCeti.LinearAlgebra.LinearPMap.PointSpectralSubspace
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.MinMax
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Order.Northcott.Topology

/-!
# The eigenvalue counting function of a self-adjoint operator

For a self-adjoint operator `A` on a complex Hilbert space, `LinearPMap.eigenvalueCount A hA R`
is the rank of the spectral projection of `A` for the window `[-R, R]`. When `A` has compact
resolvent this is the number `N_A(R)` of eigenvalues of `A` of absolute value at most `R`,
counted with multiplicity: in any Hilbert basis of eigenvectors, it is the number of basis
vectors whose eigenvalue lies in the window (`LinearPMap.eigenvalueCount_eq_card`), and it is the
dimension of the point-spectral subspace of `A` for the window
(`LinearPMap.eigenvalueCount_eq_finrank_pointSpectralSubspace`).

The counting function is determined by the approximation numbers of the resolvent at `i`.
In an eigenbasis the resolvent `(i - A)⁻¹` is diagonal with entries of modulus
`(1 + λ²)^(-1/2)`, so `|λ| ≤ R` exactly when the entry has modulus at least
`(1 + R²)^(-1/2)`. Comparing with the counting form of the approximation numbers of a diagonal
operator gives `n < N_A(R)` if and only if `(1 + R²)^(-1/2) ≤ μₙ((i - A)⁻¹)`
(`LinearPMap.lt_eigenvalueCount_iff`). This is the dictionary between the singular-value and the
eigenvalue-counting forms of growth conditions on the spectrum of `A`, such as the dimension
condition for spectral triples. It also shows that, for compact resolvent, the counting function
is monotone in `R` (`LinearPMap.eigenvalueCount_mono`).

## References

* A. Connes, *On the spectral characterization of manifolds*, J. Noncommut. Geom. 7 (2013), §2.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.15.
-/

public section

noncomputable section

open Complex
open scoped lp ENNReal

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- The **eigenvalue counting function** `N_A(R)` of a self-adjoint operator `A`: the rank of the
spectral projection of `A` for the window `[-R, R]`. When `A` has compact resolvent it is the
number of eigenvalues of `A` of absolute value at most `R`, counted with multiplicity
(`LinearPMap.eigenvalueCount_eq_card`). If the spectral projection has infinite rank, the value is
`0`, as for `Module.finrank`. -/
def eigenvalueCount (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (R : ℝ) : ℕ :=
  Module.finrank ℂ ((A.spectralPVM hA).proj (Set.Icc (-R) R) measurableSet_Icc).range

theorem eigenvalueCount_def (hA : IsSelfAdjoint A) (R : ℝ) :
    A.eigenvalueCount hA R =
      Module.finrank ℂ ((A.spectralPVM hA).proj (Set.Icc (-R) R) measurableSet_Icc).range :=
  (rfl)

/-- The window `[-R, R]` is empty for `R < 0`, so no eigenvalue is counted there. -/
theorem eigenvalueCount_of_neg (hA : IsSelfAdjoint A) {R : ℝ} (hR : R < 0) :
    A.eigenvalueCount hA R = 0 := by
  have h0 : (A.spectralPVM hA).proj (Set.Icc (-R) R) measurableSet_Icc = 0 := by
    rw [← (A.spectralPVM hA).proj_empty]
    congr 1
    exact Set.Icc_eq_empty (by linarith)
  rw [eigenvalueCount_def, h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero,
    finrank_bot]

/-- **The counting function in an eigenbasis.** If `b` is a Hilbert basis of eigenvectors of `A`
with eigenvalues `lam`, and `s` is the finite set of indices with `|lam i| ≤ R`, then `N_A(R)` is
the cardinality of `s`. -/
theorem eigenvalueCount_eq_card (hA : IsSelfAdjoint A) {ι : Type*} (b : HilbertBasis ι ℂ H)
    {lam : ι → ℝ} (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : ℂ) • b i)
    {R : ℝ} {s : Finset ι} (hs : ∀ i, i ∈ s ↔ |lam i| ≤ R) :
    A.eigenvalueCount hA R = s.card := by
  have hset : lam ⁻¹' Set.Icc (-R) R = (s : Set ι) := by
    ext i
    simp [hs, abs_le]
  rw [eigenvalueCount_def, spectralPVM_proj_eq_projection hA b hb, hset,
    b.projection_eq_starProjection_of_finite, Submodule.range_starProjection, b.finrank_span_image,
    Set.ncard_coe_finset]

/-- For compact resolvent, `N_A(R)` is the dimension of the point-spectral subspace of `A` for the
window `[-R, R]`, the span of the eigenvectors with eigenvalue in the window. -/
theorem eigenvalueCount_eq_finrank_pointSpectralSubspace (hA : IsSelfAdjoint A)
    (h : A.HasCompactResolvent) (R : ℝ) :
    A.eigenvalueCount hA R = Module.finrank ℂ (A.pointSpectralSubspace (Set.Icc (-R) R)) := by
  obtain ⟨κ, b, lam, hb⟩ :=
    hA.isFormalAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent h
  have hb' := hb
  simp only [RCLike.ofReal_eq_complex_ofReal] at hb'
  have hfin : {k | |lam k| ≤ R}.Finite := by
    simpa using (h.northcott_norm_of_orthonormal b.orthonormal hb).finite_le R
  have hset : {k | lam k ∈ Set.Icc (-R) R} = (hfin.toFinset : Set κ) := by
    ext k
    simp [abs_le]
  rw [eigenvalueCount_eq_card hA b hb' (s := hfin.toFinset) (by simp),
    hA.isFormalAdjoint.finrank_pointSpectralSubspace_of_hilbertBasis b hb, hset,
    Set.ncard_coe_finset]

/-! ### The counting function and the approximation numbers of the resolvent -/

/-- The bounded family `(i - lam k)⁻¹` of entries of the resolvent at `i` in an eigenbasis. -/
private def resolventIEntries {ι : Type*} (lam : ι → ℝ) : ℓ^∞(ι, ℂ) :=
  ⟨fun k ↦ (I - lam k)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [norm_inv, norm_I_sub_ofReal]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt_one_add_sq _)⟩⟩

private theorem resolventIEntries_apply {ι : Type*} (lam : ι → ℝ) (k : ι) :
    resolventIEntries lam k = (I - lam k)⁻¹ :=
  rfl

/-- In a Hilbert basis of eigenvectors, the resolvent at `i` is diagonal. -/
private theorem resolvent_I_eq_diagonal (hA : IsSelfAdjoint A) {ι : Type*}
    (b : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : ℂ) • b i) :
    A.resolvent I = b.diagonal (resolventIEntries lam) := by
  refine b.ext_continuousLinearMap fun k ↦ ?_
  obtain ⟨hk, hAk⟩ := hb k
  rw [resolvent_apply_of_apply_eq_smul hA.I_mem_continuousResolventSet ⟨b k, hk⟩ hAk,
    b.diagonal_apply_self, resolventIEntries_apply]

/-- **Counting eigenvalues by approximation numbers.** Let `A` be self-adjoint with compact
resolvent and `R ≥ 0`. Then more than `n` eigenvalues of `A`, counted with multiplicity, have
absolute value at most `R` exactly when the approximation number of index `n` of the resolvent
`(i - A)⁻¹` is at least `(1 + R²)^(-1/2)`. -/
theorem lt_eigenvalueCount_iff (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent) {R : ℝ}
    (hR : 0 ≤ R) (n : ℕ) :
    n < A.eigenvalueCount hA R ↔
      (√(1 + R ^ 2))⁻¹ ≤ ((A.resolvent I).singularValue n : ℝ) := by
  obtain ⟨κ, b, lam, hb⟩ :=
    hA.isFormalAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent h
  simp only [RCLike.ofReal_eq_complex_ofReal] at hb
  have hnorm (k : κ) : ‖(lam k : ℂ)‖ = |lam k| := by simp
  have hfin (r : ℝ) : {k | |lam k| ≤ r}.Finite := by
    simpa only [hnorm] using (h.northcott_norm_of_orthonormal b.orthonormal hb).finite_le r
  set m := resolventIEntries lam
  have hm (k : κ) : ‖m k‖ = (√(1 + lam k ^ 2))⁻¹ := by
    rw [resolventIEntries_apply, norm_inv, norm_I_sub_ofReal]
  set s := (hfin R).toFinset
  have hs (k : κ) : k ∈ s ↔ |lam k| ≤ R := by simp [s]
  have hsv : (A.resolvent I).singularValue n = (lp.diagonalCLM (p := 2) m).singularValue n := by
    rw [resolvent_I_eq_diagonal hA b hb, b.singularValue_diagonal]
  rw [eigenvalueCount_eq_card hA b hb hs, hsv]
  set t := (√(1 + R ^ 2))⁻¹
  constructor
  · -- The `n + 1` or more indices of `s` all carry an entry of modulus at least `t`.
    intro hn
    have hle := lp.le_singularValue_diagonalCLM (p := 2) m hn (c := t.toNNReal) fun k hk ↦ by
      rw [Real.toNNReal_le_iff_le_coe, coe_nnNorm, hm, Real.inv_sqrt_one_add_sq_le_iff,
        abs_of_nonneg hR]
      exact (hs k).1 hk
    exact Real.toNNReal_le_iff_le_coe.mp hle
  · -- If at most `n` eigenvalues lie in the window, the next eigenvalue modulus `R' > R` bounds
    -- every entry off `s` by `(1 + R'²)^(-1/2) < t`.
    intro hn
    by_contra hns
    have : Northcott fun k ↦ |lam k| := ⟨hfin⟩
    obtain ⟨R', hRR', hR'⟩ := Northcott.exists_gt_forall_lt_imp_le (fun k ↦ |lam k|) (exists_gt R)
    have hC : ∀ k ∉ s, ‖m k‖₊ ≤ (√(1 + R' ^ 2))⁻¹.toNNReal := fun k hk ↦ by
      rw [Real.le_toNNReal_iff_coe_le (by positivity), coe_nnNorm, hm,
        Real.inv_sqrt_one_add_sq_le_iff,
        abs_of_nonneg (hR.trans hRR'.le)]
      exact hR' k (lt_of_not_ge ((hs k).not.mp hk))
    have hle := lp.singularValue_diagonalCLM_le (p := 2) m (Nat.le_of_not_lt hns) hC
    have hle' : ((lp.diagonalCLM (p := 2) m).singularValue n : ℝ) ≤ (√(1 + R' ^ 2))⁻¹ := by
      simpa [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (√(1 + R' ^ 2))⁻¹)] using
        NNReal.coe_le_coe.mpr hle
    have hR't : (√(1 + R' ^ 2))⁻¹ < t := Real.inv_sqrt_one_add_sq_lt_iff.mpr (by
      rwa [abs_of_nonneg hR, abs_of_nonneg (hR.trans hRR'.le)])
    linarith

/-- For compact resolvent, the eigenvalue counting function is monotone in the radius. -/
theorem eigenvalueCount_mono (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent) :
    Monotone (A.eigenvalueCount hA) := by
  intro R R' hRR'
  rcases lt_or_ge R 0 with hR | hR
  · rw [eigenvalueCount_of_neg hA hR]
    exact Nat.zero_le _
  refine forall_lt_iff_le.mp fun n hn ↦ ?_
  rw [lt_eigenvalueCount_iff hA h (hR.trans hRR')]
  rw [lt_eigenvalueCount_iff hA h hR] at hn
  refine le_trans ?_ hn
  rw [Real.inv_sqrt_one_add_sq_le_iff, abs_of_nonneg hR, abs_of_nonneg (hR.trans hRR')]
  exact hRR'

end LinearPMap

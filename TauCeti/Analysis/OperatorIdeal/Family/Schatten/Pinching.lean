/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
public import Mathlib.Algebra.Star.Orthogonal
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Analysis.InnerProductSpace.Operator.OrthogonalSum
import TauCeti.Analysis.Normed.Module.RademacherSum.Signs
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density

/-!
# Pinching by orthogonal projections on Schatten classes

Let `Pᵢ` be pairwise orthogonal projections on a Hilbert space `H` and `Qⱼ` pairwise orthogonal
projections on a Hilbert space `K`. An operator `A : K → H` has blocks `Pᵢ A Qⱼ`. This file bounds
the extended Schatten gauge `‖·‖_p` (`TauCeti.schattenGauge`), `1 ≤ p ≤ ∞`, of operators
assembled from these blocks.

* **Phase contraction.** Multiplying the blocks of `∑ᵢ ∑ⱼ wᵢⱼ Pᵢ A Qⱼ` by `cᵢ dⱼ` with
  `‖cᵢ‖ ≤ M` and `‖dⱼ‖ ≤ N` multiplies the gauge by at most `M N`
  (`TauCeti.schattenGauge_sum_sum_mul_smul_comp_comp_le`): the new operator is
  `(∑ᵢ cᵢ Pᵢ) (∑ᵢ ∑ⱼ wᵢⱼ Pᵢ A Qⱼ) (∑ⱼ dⱼ Qⱼ)`, and the outer factors have norms at most `M` and
  `N` (`ContinuousLinearMap.norm_sum_smul_le_of_isStarProjection`). With unimodular phases the
  outer factors are partial isometries.
* **Pinching.** Keeping only the blocks whose labels agree is a contraction:
  `‖∑_{a i = b j} Pᵢ A Qⱼ‖_p ≤ ‖A‖_p` for arbitrary labels `a : ι → γ` and `b : κ → γ`
  (`TauCeti.schattenGauge_sum_sum_ite_eq_comp_comp_le`). The kept part is the average, over all
  sign functions `σ` on the finitely many labels, of `(∑ᵢ σ(aᵢ) Pᵢ) A (∑ⱼ σ(bⱼ) Qⱼ)`, since the
  signs average to `σ(v) σ(w) ↦ [v = w]`.
* **Weighted pinching.** Weighting the kept blocks by `cᵢ` with `‖cᵢ‖ ≤ M` costs at most the
  factor `M` (`TauCeti.schattenGauge_sum_sum_ite_eq_smul_comp_comp_le`). For a common index set
  this reads `‖∑ᵢ cᵢ Pᵢ A Qᵢ‖_p ≤ M ‖A‖_p` (`TauCeti.schattenGauge_sum_smul_comp_comp_le`); with
  `cᵢ = 1` it is the classical pinching inequality `‖∑ᵢ Pᵢ A Qᵢ‖_p ≤ ‖A‖_p`.
* **Compression.** `‖(∑ᵢ Pᵢ) A (∑ⱼ Qⱼ)‖_p ≤ ‖A‖_p`
  (`TauCeti.schattenGauge_sum_sum_comp_comp_le`).
* **Deleting the matching blocks.** The complementary part `∑_{a i ≠ b j} Pᵢ A Qⱼ` is the
  compression minus the pinching, so its gauge is at most `2 ‖A‖_p`
  (`TauCeti.schattenGauge_sum_sum_ite_ne_comp_comp_le`).
* **Infinite families.** For arbitrary (not necessarily finite or countable) families of
  pairwise orthogonal projections and `‖A‖_p < ∞`, the weighted pinchings `∑_{i ∈ s} cᵢ Pᵢ A Qᵢ`
  over finite sets `s` converge in `‖·‖_p`, to an operator of gauge at most `M ‖A‖_p`
  (`TauCeti.exists_schattenGauge_le_and_tendsto_schattenGauge_sum_smul_comp_comp_sub`). The
  partial sums of `∑ᵢ Pᵢ` converge strongly and `A` is compact, so the compressions
  `(∑_{i ∈ u} Pᵢ) A` form a Cauchy net in `‖·‖_p`
  (`TauCeti.tendsto_schattenGauge_sum_sub_sum_comp`); the finite weighted pinching bounds each
  block of the series by such a compression. Changing two-sided compressions
  `(∑_{i ∈ s} Pᵢ) A (∑_{j ∈ t} Qⱼ)` is controlled by the left compression errors of `A` and of
  `A†` (`TauCeti.schattenGauge_sum_comp_comp_sum_sub_le`). Hence, if weights `wᵢⱼ` bound the
  finite Schur sums `∑_{i ∈ s} ∑_{j ∈ t} wᵢⱼ Pᵢ A Qⱼ` by `M ‖A‖_p` uniformly in `s` and `t`, these
  sums converge in `‖·‖_p` as `s` and `t` increase independently, to an operator of gauge at most
  `M ‖A‖_p`
  (`TauCeti.exists_schattenGauge_le_and_tendsto_schattenGauge_sum_sum_smul_comp_comp_sub`).

These estimates control the diagonal of a spectral Schur multiplier `A ↦ ∑ m(aᵢ - bⱼ) Pᵢ A Qⱼ`:
transferring a Fourier multiplier uses the phase contraction, and deleting or reweighting the
blocks with matching spectral values uses the pinching.

## References

* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators*,
  Translations of Mathematical Monographs 18, AMS, 1969, Chapter III (pinching in symmetrically
  normed ideals).
* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
-/

public section

noncomputable section

open ContinuousLinearMap Filter
open scoped ENNReal Function InnerProduct NNReal StarRing Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι κ H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

section Finite

variable {P : ι → H →L[𝕜] H} {Q : κ → K →L[𝕜] K} {s : Finset ι} {t : Finset κ}

variable (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
  (hQ : ∀ j ∈ t, IsStarProjection (Q j)) (hQo : (t : Set κ).Pairwise ((· ⋆⟂ ·) on Q))
include hP hPo hQ hQo

/-- **Phase contraction.** Multiplying the blocks `wᵢⱼ Pᵢ A Qⱼ` by `cᵢ dⱼ`, with `‖cᵢ‖ ≤ M` and
`‖dⱼ‖ ≤ N`, multiplies the extended Schatten gauge by at most `M N`. -/
theorem schattenGauge_sum_sum_mul_smul_comp_comp_le {c : ι → 𝕜} {d : κ → 𝕜} {M N : ℝ≥0}
    (hc : ∀ i ∈ s, ‖c i‖ ≤ M) (hd : ∀ j ∈ t, ‖d j‖ ≤ N) (w : ι → κ → 𝕜) (A : K →L[𝕜] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, (c i * d j * w i j) • P i ∘L A ∘L Q j) ≤
      M * N * schattenGauge p (∑ i ∈ s, ∑ j ∈ t, w i j • P i ∘L A ∘L Q j) := by
  have hU := eNorm_sum_smul_le_of_isStarProjection hP hPo hc
  have hW := eNorm_sum_smul_le_of_isStarProjection hQ hQo hd
  have hl (i : ι) (hi : i ∈ s) : (∑ k ∈ s, c k • P k) ∘L P i = c i • P i :=
    sum_smul_mul_eq_smul_of_pairwise_mul_eq_zero
      (fun k hk l hl hkl ↦ (hPo hk hl hkl).mul_eq_zero' (hP l hl).isSelfAdjoint)
      (hP i hi).isIdempotentElem c hi
  have hr (j : κ) (hj : j ∈ t) : Q j ∘L (∑ l ∈ t, d l • Q l) = d j • Q j :=
    mul_sum_smul_eq_smul_of_pairwise_mul_eq_zero
      (fun k hk l hl hkl ↦ (hQo hk hl hkl).mul_eq_zero' (hQ l hl).isSelfAdjoint)
      (hQ j hj).isIdempotentElem d hj
  generalize (∑ k ∈ s, c k • P k) = U at hU hl
  generalize (∑ l ∈ t, d l • Q l) = W at hW hr
  -- The outer factors multiply the block `Pᵢ A Qⱼ` by `cᵢ dⱼ`.
  have hid : U ∘L (∑ i ∈ s, ∑ j ∈ t, w i j • P i ∘L A ∘L Q j) ∘L W =
      ∑ i ∈ s, ∑ j ∈ t, (c i * d j * w i j) • P i ∘L A ∘L Q j := by
    simp only [finsetSum_comp, comp_finsetSum, smul_comp, comp_smul]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [comp_assoc]
    rw [hr j hj, ← comp_assoc U, hl i hi]
    simp only [smul_comp, comp_smul, smul_smul]
    congr 1
    ring
  rw [← hid]
  calc _ ≤ ‖U‖ₑ * _ * ‖W‖ₑ := schattenGauge_comp_comp_le p U _ W
    _ ≤ M * _ * N := by gcongr
    _ = _ := by ring

/-- Compressing `A` by combinations of the projections with coefficients of norm at most `M` and
`N` multiplies its gauge by at most `M N`: `‖∑ᵢ ∑ⱼ cᵢ dⱼ Pᵢ A Qⱼ‖_p ≤ M N ‖A‖_p`. -/
private theorem schattenGauge_sum_sum_mul_smul_comp_comp_le_self {c : ι → 𝕜} {d : κ → 𝕜}
    {M N : ℝ≥0} (hc : ∀ i ∈ s, ‖c i‖ ≤ M) (hd : ∀ j ∈ t, ‖d j‖ ≤ N) (A : K →L[𝕜] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, (c i * d j) • P i ∘L A ∘L Q j) ≤
      M * N * schattenGauge p A := by
  -- The double sum is `(∑ᵢ cᵢ Pᵢ) A (∑ⱼ dⱼ Qⱼ)`.
  have hexp : (∑ i ∈ s, c i • P i) ∘L A ∘L (∑ j ∈ t, d j • Q j) =
      ∑ i ∈ s, ∑ j ∈ t, (c i * d j) • P i ∘L A ∘L Q j := by
    simp only [finsetSum_comp, comp_finsetSum, smul_comp, comp_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  rw [← hexp]
  calc _ ≤ ‖∑ i ∈ s, c i • P i‖ₑ * _ * ‖∑ j ∈ t, d j • Q j‖ₑ := schattenGauge_comp_comp_le p _ A _
    _ ≤ M * _ * N := by
      gcongr
      exacts [eNorm_sum_smul_le_of_isStarProjection hP hPo hc,
        eNorm_sum_smul_le_of_isStarProjection hQ hQo hd]
    _ = _ := by ring

/-- **Compression is a contraction.** Compressing `A` by the sums of the projections does not
increase its gauge: `‖∑ᵢ ∑ⱼ Pᵢ A Qⱼ‖_p = ‖(∑ᵢ Pᵢ) A (∑ⱼ Qⱼ)‖_p ≤ ‖A‖_p`. -/
theorem schattenGauge_sum_sum_comp_comp_le (A : K →L[𝕜] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, P i ∘L A ∘L Q j) ≤ schattenGauge p A := by
  simpa using schattenGauge_sum_sum_mul_smul_comp_comp_le_self p hP hPo hQ hQo (c := 1) (d := 1)
    (M := 1) (N := 1) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) A

/-- **Pinching.** For arbitrary labels `a : ι → γ` and `b : κ → γ`, keeping only the blocks
`Pᵢ A Qⱼ` whose labels agree does not increase the extended Schatten gauge:
`‖∑_{a i = b j} Pᵢ A Qⱼ‖_p ≤ ‖A‖_p`. -/
theorem schattenGauge_sum_sum_ite_eq_comp_comp_le {γ : Type*} [DecidableEq γ] (a : ι → γ)
    (b : κ → γ) (A : K →L[𝕜] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, if a i = b j then P i ∘L A ∘L Q j else 0) ≤
      schattenGauge p A := by
  classical
  let U : Finset γ := s.image a ∪ t.image b
  have haU (i : ι) (hi : i ∈ s) : a i ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem a hi)
  have hbU (j : κ) (hj : j ∈ t) : b j ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem b hj)
  -- The sign of a label under a sign function on `U`, and zero off `U`.
  let sg : (U → ℤˣ) → γ → 𝕜 := fun σ v ↦ if hv : v ∈ U then ((σ ⟨v, hv⟩ : ℤ) : 𝕜) else 0
  have hsg (σ : U → ℤˣ) (v : γ) : ‖sg σ v‖ ≤ (1 : ℝ≥0) := by
    by_cases hv : v ∈ U
    · rcases Int.units_eq_one_or (σ ⟨v, hv⟩) with h | h <;> simp [sg, hv, h]
    · simp [sg, hv]
  set N : ℕ := Fintype.card (U → ℤˣ) with hN
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by simp [hN]
  -- The signs are orthogonal: `∑_σ σ(v) σ(w) = [v = w] N`.
  have hsign (v w : U) : ∑ σ : U → ℤˣ, (σ v : ℤ) * σ w = if v = w then (N : ℤ) else 0 := by
    simpa [Units.smul_def, hN] using sum_units_smul_units_smul v w (1 : ℤ)
  -- Averaging the signed compressions over all sign functions keeps the matching blocks.
  have havg : (N : 𝕜) • (∑ i ∈ s, ∑ j ∈ t, if a i = b j then P i ∘L A ∘L Q j else 0) =
      ∑ σ : U → ℤˣ, ∑ i ∈ s, ∑ j ∈ t, (sg σ (a i) * sg σ (b j)) • P i ∘L A ∘L Q j := by
    symm
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_smul]
    simp only [sg, haU i hi, hbU j hj, ↓reduceDIte, ← Int.cast_mul, ← Int.cast_sum,
      hsign, Subtype.mk.injEq]
    split_ifs <;> simp [hN]
  have hle := Finset.le_sum_of_subadditive (schattenGauge p) (by simp)
    (schattenGauge_add_le p) Finset.univ
    (fun σ : U → ℤˣ ↦ ∑ i ∈ s, ∑ j ∈ t, (sg σ (a i) * sg σ (b j)) • P i ∘L A ∘L Q j)
  have hNe : ‖(N : 𝕜)‖ₑ = N := by
    rw [← ofReal_norm, RCLike.norm_natCast, ENNReal.ofReal_natCast]
  rw [← havg, schattenGauge_smul, hNe] at hle
  refine (ENNReal.mul_le_mul_iff_right hN0 (by simp)).1 (hle.trans ?_)
  calc ∑ σ : U → ℤˣ, schattenGauge p
          (∑ i ∈ s, ∑ j ∈ t, (sg σ (a i) * sg σ (b j)) • P i ∘L A ∘L Q j)
      ≤ ∑ _σ : U → ℤˣ, schattenGauge p A := Finset.sum_le_sum fun σ _ ↦ by
        simpa using schattenGauge_sum_sum_mul_smul_comp_comp_le_self p hP hPo hQ hQo
          (fun i _ ↦ hsg σ (a i)) (fun j _ ↦ hsg σ (b j)) A
    _ = N * schattenGauge p A := by simp [hN]

/-- **Weighted pinching.** For arbitrary labels `a : ι → γ` and `b : κ → γ` and weights with
`‖cᵢ‖ ≤ M`, keeping only the blocks `Pᵢ A Qⱼ` whose labels agree, weighted by `cᵢ`, multiplies the
extended Schatten gauge by at most `M`: `‖∑_{a i = b j} cᵢ Pᵢ A Qⱼ‖_p ≤ M ‖A‖_p`. -/
theorem schattenGauge_sum_sum_ite_eq_smul_comp_comp_le {γ : Type*} [DecidableEq γ] (a : ι → γ)
    (b : κ → γ) {c : ι → 𝕜} {M : ℝ≥0} (hc : ∀ i ∈ s, ‖c i‖ ≤ M) (A : K →L[𝕜] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, if a i = b j then c i • P i ∘L A ∘L Q j else 0) ≤
      M * schattenGauge p A := by
  have h := schattenGauge_sum_sum_mul_smul_comp_comp_le p hP hPo hQ hQo hc (d := 1) (N := 1)
    (fun _ _ ↦ by simp) (fun i j ↦ if a i = b j then 1 else 0) A
  have hw : ∑ i ∈ s, ∑ j ∈ t, (if a i = b j then (1 : 𝕜) else 0) • P i ∘L A ∘L Q j =
      ∑ i ∈ s, ∑ j ∈ t, if a i = b j then P i ∘L A ∘L Q j else 0 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have hcw : ∑ i ∈ s, ∑ j ∈ t, (c i * (1 : κ → 𝕜) j * if a i = b j then 1 else 0) •
      P i ∘L A ∘L Q j =
      ∑ i ∈ s, ∑ j ∈ t, if a i = b j then c i • P i ∘L A ∘L Q j else 0 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hw, hcw, ENNReal.coe_one, mul_one] at h
  exact h.trans (by gcongr; exact schattenGauge_sum_sum_ite_eq_comp_comp_le p hP hPo hQ hQo a b A)

/-- **Deleting the matching blocks.** Removing from `A` the blocks `Pᵢ A Qⱼ` whose labels agree
costs at most a factor two: `‖∑_{a i ≠ b j} Pᵢ A Qⱼ‖_p ≤ 2 ‖A‖_p`. -/
theorem schattenGauge_sum_sum_ite_ne_comp_comp_le {γ : Type*} [DecidableEq γ] (a : ι → γ)
    (b : κ → γ) (A : K →L[𝕜] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, if a i ≠ b j then P i ∘L A ∘L Q j else 0) ≤
      2 * schattenGauge p A := by
  -- The off-diagonal part is the compression minus the pinching.
  have hsplit : (∑ i ∈ s, ∑ j ∈ t, if a i ≠ b j then P i ∘L A ∘L Q j else 0) =
      (∑ i ∈ s, ∑ j ∈ t, P i ∘L A ∘L Q j) -
        ∑ i ∈ s, ∑ j ∈ t, if a i = b j then P i ∘L A ∘L Q j else 0 := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
  rw [hsplit, two_mul]
  exact (schattenGauge_sub_le p _ _).trans (add_le_add
    (schattenGauge_sum_sum_comp_comp_le p hP hPo hQ hQo A)
    (schattenGauge_sum_sum_ite_eq_comp_comp_le p hP hPo hQ hQo a b A))

end Finite

section Compression

variable {P : ι → H →L[𝕜] H} {Q : κ → K →L[𝕜] K}

/-- **Changing two-sided compressions.** For pairwise orthogonal projections `Pᵢ`, `i ∈ s'`,
pairwise orthogonal projections `Qⱼ`, `j ∈ t`, and pairwise orthogonal projections `Qⱼ`, `j ∈ t'`,
changing the compression `(∑_{i ∈ s} Pᵢ) A (∑_{j ∈ t} Qⱼ)` to `(∑_{i ∈ s'} Pᵢ) A (∑_{j ∈ t'} Qⱼ)`
costs at most the errors `‖(∑_{i ∈ s} Pᵢ - ∑_{i ∈ s'} Pᵢ) A‖_p` and
`‖(∑_{j ∈ t} Qⱼ - ∑_{j ∈ t'} Qⱼ) A†‖_p` of the left compressions of `A` and of `A†`. -/
theorem schattenGauge_sum_comp_comp_sum_sub_le {s s' : Finset ι} {t t' : Finset κ}
    (hP : ∀ i ∈ s', IsStarProjection (P i)) (hPo : (s' : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    (hQ : ∀ j ∈ t, IsStarProjection (Q j)) (hQo : (t : Set κ).Pairwise ((· ⋆⟂ ·) on Q))
    (hQ' : ∀ j ∈ t', IsStarProjection (Q j)) (hQo' : (t' : Set κ).Pairwise ((· ⋆⟂ ·) on Q))
    (A : K →L[𝕜] H) :
    schattenGauge p ((∑ i ∈ s, P i) ∘L A ∘L (∑ j ∈ t, Q j) -
        (∑ i ∈ s', P i) ∘L A ∘L (∑ j ∈ t', Q j)) ≤
      schattenGauge p ((∑ i ∈ s, P i - ∑ i ∈ s', P i) ∘L A) +
        schattenGauge p ((∑ j ∈ t, Q j - ∑ j ∈ t', Q j) ∘L A†) := by
  have hnormP : ‖∑ i ∈ s', P i‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (IsStarProjection.sum hP hPo).norm_le
  have hQt : IsStarProjection (∑ j ∈ t, Q j) := IsStarProjection.sum hQ hQo
  have hQt' : IsStarProjection (∑ j ∈ t', Q j) := IsStarProjection.sum hQ' hQo'
  have hnormQ : ‖∑ j ∈ t, Q j‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 hQt.norm_le
  have hW : (∑ j ∈ t, Q j - ∑ j ∈ t', Q j)† = ∑ j ∈ t, Q j - ∑ j ∈ t', Q j :=
    isSelfAdjoint_iff'.1 (hQt.isSelfAdjoint.sub hQt'.isSelfAdjoint)
  have hsplit : (∑ i ∈ s, P i) ∘L A ∘L (∑ j ∈ t, Q j) - (∑ i ∈ s', P i) ∘L A ∘L (∑ j ∈ t', Q j) =
      ((∑ i ∈ s, P i - ∑ i ∈ s', P i) ∘L A) ∘L (∑ j ∈ t, Q j) +
        (∑ i ∈ s', P i) ∘L (A ∘L (∑ j ∈ t, Q j - ∑ j ∈ t', Q j)) := by
    simp only [sub_comp, comp_sub, comp_assoc]
    abel
  rw [hsplit]
  refine (schattenGauge_add_le p _ _).trans (add_le_add ?_ ?_)
  · exact (schattenGauge_comp_le_right p _ _).trans (mul_le_of_le_one_right' hnormQ)
  · calc _ ≤ schattenGauge p (A ∘L (∑ j ∈ t, Q j - ∑ j ∈ t', Q j)) :=
          (schattenGauge_comp_le_left p _ _).trans (mul_le_of_le_one_left' hnormP)
      _ = _ := by rw [← schattenGauge_adjoint, adjoint_comp, hW]

end Compression

variable {P : ι → H →L[𝕜] H} {Q : ι → K →L[𝕜] K}

/-- **Weighted diagonal pinching.** If the `Pᵢ` and the `Qᵢ`, `i ∈ s`, are pairwise orthogonal
projections and `‖cᵢ‖ ≤ M`, then `‖∑_{i ∈ s} cᵢ Pᵢ A Qᵢ‖_p ≤ M ‖A‖_p`. -/
theorem schattenGauge_sum_smul_comp_comp_le {s : Finset ι}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    (hQ : ∀ i ∈ s, IsStarProjection (Q i)) (hQo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on Q))
    {c : ι → 𝕜} {M : ℝ≥0} (hc : ∀ i ∈ s, ‖c i‖ ≤ M) (A : K →L[𝕜] H) :
    schattenGauge p (∑ i ∈ s, c i • P i ∘L A ∘L Q i) ≤ M * schattenGauge p A := by
  classical
  have h := schattenGauge_sum_sum_ite_eq_smul_comp_comp_le p hP hPo hQ hQo id id hc A
  have hdiag : ∑ i ∈ s, ∑ j ∈ s, (if id i = id j then c i • P i ∘L A ∘L Q j else 0) =
      ∑ i ∈ s, c i • P i ∘L A ∘L Q i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.sum_ite_eq, hi]
  rwa [hdiag] at h

/-- The weighted diagonal pinching over `s` only sees the compression of `A` by `∑_{i ∈ s} Pᵢ`:
`‖∑_{i ∈ s} cᵢ Pᵢ A Qᵢ‖_p ≤ M ‖(∑_{i ∈ s} Pᵢ) A‖_p`. -/
private theorem schattenGauge_sum_smul_comp_comp_le_sum_comp {s : Finset ι}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    (hQ : ∀ i ∈ s, IsStarProjection (Q i)) (hQo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on Q))
    {c : ι → 𝕜} {M : ℝ≥0} (hc : ∀ i ∈ s, ‖c i‖ ≤ M) (A : K →L[𝕜] H) :
    schattenGauge p (∑ i ∈ s, c i • P i ∘L A ∘L Q i) ≤
      M * schattenGauge p ((∑ i ∈ s, P i) ∘L A) := by
  have hblock : ∑ i ∈ s, c i • P i ∘L A ∘L Q i =
      ∑ i ∈ s, c i • P i ∘L ((∑ k ∈ s, P k) ∘L A) ∘L Q i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hPR : P i ∘L ∑ k ∈ s, P k = P i := by
      rw [← mul_def]
      simpa using mul_sum_smul_eq_smul_of_pairwise_mul_eq_zero
        (fun k hk l hl hkl ↦ (hPo hk hl hkl).mul_eq_zero' (hP l hl).isSelfAdjoint)
        (hP i hi).isIdempotentElem (fun _ ↦ (1 : 𝕜)) hi
    simp only [← comp_assoc, hPR]
  rw [hblock]
  exact schattenGauge_sum_smul_comp_comp_le p hP hPo hQ hQo hc _

/-- **Compressions by partial sums of orthogonal projections are Cauchy in `S_p`.** If the `Pᵢ`
are pairwise orthogonal projections, indexed by an arbitrary type, and `‖A‖_p < ∞`, then
`‖(∑_{i ∈ u} Pᵢ - ∑_{i ∈ v} Pᵢ) A‖_p → 0` as the finite sets `u` and `v` increase: the partial
sums of `∑ᵢ Pᵢ` converge strongly and have norm at most one. -/
theorem tendsto_schattenGauge_sum_sub_sum_comp (hP : ∀ i, IsStarProjection (P i))
    (hPo : Pairwise ((· ⋆⟂ ·) on P)) {A : K →L[𝕜] H} (hA : schattenGauge p A < ∞) :
    Tendsto (fun uv : Finset ι × Finset ι ↦
      schattenGauge p ((∑ i ∈ uv.1, P i - ∑ i ∈ uv.2, P i) ∘L A)) (atTop ×ˢ atTop) (𝓝 0) := by
  refine tendsto_schattenGauge_comp_of_tendsto_apply p hA (C := 2) (fun uv ↦ ?_) fun y ↦ ?_
  · have h (t : Finset ι) : ‖∑ i ∈ t, P i‖ ≤ 1 :=
      (IsStarProjection.sum (fun i _ ↦ hP i) (hPo.set_pairwise t)).norm_le
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat]
    linarith [norm_sub_le (∑ i ∈ uv.1, P i) (∑ i ∈ uv.2, P i), h uv.1, h uv.2]
  · have hsum := (summable_apply_of_isStarProjection hP hPo y).hasSum
    rw [HasSum, SummationFilter.unconditional_filter] at hsum
    simpa [sum_apply] using (hsum.comp tendsto_fst).sub (hsum.comp tendsto_snd)

/-- **Weighted diagonal pinching for infinite families.** Let the `Pᵢ` and the `Qᵢ` be pairwise
orthogonal projections indexed by an arbitrary type, let `‖cᵢ‖ ≤ M`, and let `‖A‖_p < ∞`. Then the
finite partial sums of `∑ᵢ cᵢ Pᵢ A Qᵢ` converge in `‖·‖_p`, as the finite sets increase, to an
operator `B` with `‖B‖_p ≤ M ‖A‖_p`. -/
theorem exists_schattenGauge_le_and_tendsto_schattenGauge_sum_smul_comp_comp_sub
    (hP : ∀ i, IsStarProjection (P i)) (hPo : Pairwise ((· ⋆⟂ ·) on P))
    (hQ : ∀ i, IsStarProjection (Q i)) (hQo : Pairwise ((· ⋆⟂ ·) on Q))
    {c : ι → 𝕜} {M : ℝ≥0} (hc : ∀ i, ‖c i‖ ≤ M) {A : K →L[𝕜] H}
    (hA : schattenGauge p A < ∞) :
    ∃ B : K →L[𝕜] H, schattenGauge p B ≤ M * schattenGauge p A ∧
      Tendsto (fun s : Finset ι ↦ schattenGauge p (∑ i ∈ s, c i • P i ∘L A ∘L Q i - B))
        atTop (𝓝 0) := by
  classical
  have hdiag (s : Finset ι) :=
    schattenGauge_sum_smul_comp_comp_le p (fun i _ ↦ hP i) (hPo.set_pairwise s)
      (fun i _ ↦ hQ i) (hQo.set_pairwise s) (fun i _ ↦ hc i) A
  -- The terms of the series, as elements of `S_p`.
  have hmem (i : ι) : c i • P i ∘L A ∘L Q i ∈ (schattenOperatorGauge p K H).finiteSubmodule := by
    rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]
    simpa using (hdiag {i}).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hA)
  let f : ι → SchattenClass 𝕜 p K H := fun i ↦ ⟨c i • P i ∘L A ∘L Q i, hmem i⟩
  have hsumf (s : Finset ι) :
      (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, c i • P i ∘L A ∘L Q i := by
    rw [← OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum]
    simp only [OperatorGauge.Carrier.toContinuousLinearMapL_apply, f]
  have hf (s : Finset ι) :
      ‖∑ i ∈ s, f i‖ₑ = schattenGauge p (∑ i ∈ s, c i • P i ∘L A ∘L Q i) := by
    rw [SchattenClass.enorm_eq_schattenGauge, hsumf]
  -- The series is Cauchy: a block `t` disjoint from `s₀` is controlled by the compression of
  -- `A` by `∑_{i ∈ t} Pᵢ = ∑_{i ∈ t ∪ s₀} Pᵢ - ∑_{i ∈ s₀} Pᵢ`.
  have hsum : Summable f := by
    refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
    have hlim := ENNReal.Tendsto.const_mul (tendsto_schattenGauge_sum_sub_sum_comp p hP hPo hA)
      (Or.inr ENNReal.coe_ne_top) (a := M)
    rw [mul_zero, prod_atTop_atTop_eq] at hlim
    obtain ⟨s₀, hs₀⟩ := eventually_atTop_prod_self.1
      (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε)))
    refine ⟨s₀, fun t ht ↦ ?_⟩
    have hsmall := hs₀ (t ∪ s₀) s₀ Finset.subset_union_right le_rfl
    rw [Finset.sum_union ht, add_sub_cancel_right] at hsmall
    rw [← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm, hf]
    exact (schattenGauge_sum_smul_comp_comp_le_sum_comp p (fun i _ ↦ hP i) (hPo.set_pairwise t)
      (fun i _ ↦ hQ i) (hQo.set_pairwise t) (fun i _ ↦ hc i) A).trans_lt hsmall
  obtain ⟨B, hB⟩ := hsum
  rw [HasSum, SummationFilter.unconditional_filter] at hB
  refine ⟨B.toContinuousLinearMap, SchattenClass.schattenGauge_le_of_tendsto p hB fun s ↦ ?_, ?_⟩
  · rw [hsumf]
    exact hdiag s
  · simpa only [hsumf] using (SchattenClass.tendsto_iff_tendsto_schattenGauge_sub p).1 hB

section Compression

variable {P : ι → H →L[𝕜] H} {Q : κ → K →L[𝕜] K}

/-- If weights `wᵢⱼ` bound the finite Schur sums by `M`, two finite Schur sums of `A` differ by at
most `M` times the errors of the compressions of `A` and of `A†` by the partial sums of the
projections. -/
private theorem schattenGauge_sum_sum_smul_comp_comp_sub_le
    (hP : ∀ i, IsStarProjection (P i)) (hPo : Pairwise ((· ⋆⟂ ·) on P))
    (hQ : ∀ j, IsStarProjection (Q j)) (hQo : Pairwise ((· ⋆⟂ ·) on Q)) {w : ι → κ → 𝕜}
    {M : ℝ≥0} (hM : ∀ (s : Finset ι) (t : Finset κ) (X : K →L[𝕜] H), schattenGauge p X < ∞ →
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t, w i j • P i ∘L X ∘L Q j) ≤ M * schattenGauge p X)
    {A : K →L[𝕜] H} (hA : schattenGauge p A < ∞) (st st' : Finset ι × Finset κ) :
    schattenGauge p ((∑ i ∈ st.1, ∑ j ∈ st.2, w i j • P i ∘L A ∘L Q j) -
        ∑ i ∈ st'.1, ∑ j ∈ st'.2, w i j • P i ∘L A ∘L Q j) ≤
      M * (schattenGauge p ((∑ i ∈ st.1, P i - ∑ i ∈ st'.1, P i) ∘L A) +
        schattenGauge p ((∑ j ∈ st.2, Q j - ∑ j ∈ st'.2, Q j) ∘L A†)) := by
  classical
  let T (st : Finset ι × Finset κ) (X : K →L[𝕜] H) : K →L[𝕜] H :=
    ∑ i ∈ st.1, ∑ j ∈ st.2, w i j • P i ∘L X ∘L Q j
  -- Both sums are Schur sums, over the union of the index sets, of compressions of `A`.
  have hres {uv : Finset ι × Finset κ} (hle : uv ≤ st ⊔ st') :
      T (st ⊔ st') ((∑ k ∈ uv.1, P k) ∘L A ∘L ∑ l ∈ uv.2, Q l) = T uv A :=
    sum_sum_smul_comp_sum_comp_comp_sum_comp hle.1 hle.2 (fun i _ ↦ hP i)
      (hPo.set_pairwise _) (fun j _ ↦ hQ j) (hQo.set_pairwise _) w A
  have hsub (X Y : K →L[𝕜] H) : T (st ⊔ st') X - T (st ⊔ st') Y = T (st ⊔ st') (X - Y) := by
    simp only [T, ← Finset.sum_sub_distrib, comp_sub, sub_comp, smul_sub]
  -- The difference of the two compressions of `A` lies in `S_p`.
  have hmem : A ∈ (schattenOperatorGauge p K H).finiteSubmodule := by
    rwa [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]
  have hD := Submodule.sub_mem _
    (comp_comp_mem_finiteSubmodule_schattenOperatorGauge p (∑ k ∈ st.1, P k) hmem
      (∑ l ∈ st.2, Q l))
    (comp_comp_mem_finiteSubmodule_schattenOperatorGauge p (∑ k ∈ st'.1, P k) hmem
      (∑ l ∈ st'.2, Q l))
  rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply] at hD
  change schattenGauge p (T st A - T st' A) ≤ _
  rw [← hres le_sup_left, ← hres le_sup_right, hsub]
  exact (hM _ _ _ hD).trans (mul_le_mul_right (schattenGauge_sum_comp_comp_sum_sub_le p
    (fun i _ ↦ hP i) (hPo.set_pairwise _) (fun j _ ↦ hQ j) (hQo.set_pairwise _)
    (fun j _ ↦ hQ j) (hQo.set_pairwise _) A) _)

/-- **Schur multipliers of infinite families.** Let the `Pᵢ` and the `Qⱼ` be pairwise orthogonal
projections indexed by arbitrary types, and let the weights `wᵢⱼ` bound the finite Schur sums
`X ↦ ∑_{i ∈ s} ∑_{j ∈ t} wᵢⱼ Pᵢ X Qⱼ` by `M` in `‖·‖_p`, uniformly in the finite sets `s` and `t`.
Then for `‖A‖_p < ∞` the finite Schur sums of `A` converge in `‖·‖_p`, as `s` and `t` increase
independently, to an operator `B` with `‖B‖_p ≤ M ‖A‖_p`. -/
theorem exists_schattenGauge_le_and_tendsto_schattenGauge_sum_sum_smul_comp_comp_sub
    (hP : ∀ i, IsStarProjection (P i)) (hPo : Pairwise ((· ⋆⟂ ·) on P))
    (hQ : ∀ j, IsStarProjection (Q j)) (hQo : Pairwise ((· ⋆⟂ ·) on Q)) {w : ι → κ → 𝕜}
    {M : ℝ≥0} (hM : ∀ (s : Finset ι) (t : Finset κ) (X : K →L[𝕜] H), schattenGauge p X < ∞ →
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t, w i j • P i ∘L X ∘L Q j) ≤ M * schattenGauge p X)
    {A : K →L[𝕜] H} (hA : schattenGauge p A < ∞) :
    ∃ B : K →L[𝕜] H, schattenGauge p B ≤ M * schattenGauge p A ∧
      Tendsto (fun st : Finset ι × Finset κ ↦
        schattenGauge p ((∑ i ∈ st.1, ∑ j ∈ st.2, w i j • P i ∘L A ∘L Q j) - B)) atTop (𝓝 0) := by
  classical
  -- The finite Schur sums, as elements of `S_p`.
  let T (st : Finset ι × Finset κ) : K →L[𝕜] H := ∑ i ∈ st.1, ∑ j ∈ st.2, w i j • P i ∘L A ∘L Q j
  have hT (st : Finset ι × Finset κ) : schattenGauge p (T st) ≤ M * schattenGauge p A :=
    hM st.1 st.2 A hA
  let y (st : Finset ι × Finset κ) : SchattenClass 𝕜 p K H :=
    ⟨T st, by
      rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]
      exact (hT st).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hA)⟩
  -- They form a Cauchy net, since the compression errors of `A` and of `A†` tend to zero.
  have hA' : schattenGauge p (A†) < ∞ := by rwa [schattenGauge_adjoint]
  have hg₁ := tendsto_schattenGauge_sum_sub_sum_comp p hP hPo hA
  have hg₂ := tendsto_schattenGauge_sum_sub_sum_comp p hQ hQo hA'
  have hfst : Tendsto (fun n : (Finset ι × Finset κ) × (Finset ι × Finset κ) ↦ (n.1.1, n.2.1))
      atTop (atTop ×ˢ atTop) := by
    simp only [← prod_atTop_atTop_eq]
    exact tendsto_fst.prodMap tendsto_fst
  have hsnd : Tendsto (fun n : (Finset ι × Finset κ) × (Finset ι × Finset κ) ↦ (n.1.2, n.2.2))
      atTop (atTop ×ˢ atTop) := by
    simp only [← prod_atTop_atTop_eq]
    exact tendsto_snd.prodMap tendsto_snd
  have hG := ENNReal.Tendsto.const_mul ((hg₁.comp hfst).add (hg₂.comp hsnd))
    (Or.inr ENNReal.coe_ne_top) (a := M)
  rw [add_zero, mul_zero] at hG
  have hy : CauchySeq y := by
    rw [cauchySeq_iff_tendsto, uniformity_basis_edist.tendsto_right_iff]
    intro ε hε
    filter_upwards [(tendsto_order.1 hG).2 ε hε] with n hn
    rw [Prod.map_fst, Prod.map_snd, eDist_eq_eNorm_sub, SchattenClass.enorm_eq_schattenGauge,
      OperatorGauge.Carrier.toContinuousLinearMap_sub]
    exact (schattenGauge_sum_sum_smul_comp_comp_sub_le p hP hPo hQ hQo hM hA n.1 n.2).trans_lt hn
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete hy
  -- Stating the limit with the Schur sums read through `y` before matching it with the
  -- conclusion avoids an expensive unification when both are elaborated together.
  have hlim : Tendsto (fun st : Finset ι × Finset κ ↦
      schattenGauge p ((y st).toContinuousLinearMap - B.toContinuousLinearMap)) atTop (𝓝 0) :=
    (SchattenClass.tendsto_iff_tendsto_schattenGauge_sub p).1 hB
  exact ⟨B.toContinuousLinearMap, SchattenClass.schattenGauge_le_of_tendsto p hB hT, hlim⟩

end Compression

end TauCeti

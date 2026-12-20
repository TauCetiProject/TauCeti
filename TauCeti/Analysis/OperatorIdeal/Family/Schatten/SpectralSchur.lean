/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Pinching
public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Analysis.Fourier.Multiplier.TorusRestriction
import TauCeti.MeasureTheory.Integral.Average.Tendsto

/-!
# Spectral Schur multipliers from Fourier multipliers on Schatten classes

Let `Pᵢ` be pairwise orthogonal projections on a Hilbert space `H`, labelled by real spectral
values `aᵢ`, and `Qⱼ` pairwise orthogonal projections on a Hilbert space `K`, labelled by `bⱼ`.
A function `m : ℝ → ℂ` acts on the blocks of an operator `A : K → H` by the *spectral Schur
multiplier* `A ↦ ∑ᵢ ∑ⱼ m(aᵢ - bⱼ) Pᵢ A Qⱼ`. This file bounds it in the extended Schatten gauge
`‖·‖_p` (`TauCeti.schattenGauge`) by the norm of the Fourier multiplier with symbol `m` on the
Bochner space `L^q(ℝ; S_p(K, H))`, for every time exponent `1 ≤ q ≤ ∞`.

The proof is transference. With the unitary groups `U_y = ∑ᵢ 𝐞(aᵢ y) Pᵢ` and
`V_y = ∑ⱼ 𝐞(-bⱼ y) Qⱼ` (completed by the identity off the ranges), the function
`y ↦ U_y A V_y = ∑ᵢ ∑ⱼ 𝐞((aᵢ - bⱼ) y) Pᵢ A Qⱼ` is a trigonometric sum with values in `S_p` and
frequencies `aᵢ - bⱼ`, and its gauge does not depend on `y`
(`TauCeti.schattenGauge_sum_sum_fourierChar_mul_smul_comp_comp`). The multiplier acts on its
frequency `aᵢ - bⱼ` by `m(aᵢ - bⱼ)`, so Fourier multiplier bounds on such sums
(`TauCeti.FourierMultiplierBound.le_mul_of_forall_norm_sum_fourierChar_smul`) give
`‖∑ᵢ ∑ⱼ m(aᵢ - bⱼ) wᵢⱼ Pᵢ A Qⱼ‖_p ≤ C ‖∑ᵢ ∑ⱼ wᵢⱼ Pᵢ A Qⱼ‖_p` for arbitrary weights `wᵢⱼ`
(`TauCeti.FourierMultiplierBound.schattenGauge_sum_sum_mul_smul_comp_comp_le`), as soon as each
weighted frequency is a Lebesgue point of `m`.

A symbol continuous off zero has in general no meaningful value at zero, the frequency of the
blocks with equal spectral values. Deleting those blocks, `aᵢ = bⱼ`, costs at most a factor `2`
by pinching, so `‖∑_{aᵢ ≠ bⱼ} m(aᵢ - bⱼ) Pᵢ A Qⱼ‖_p ≤ 2 C ‖A‖_p`
(`TauCeti.FourierMultiplierBound.schattenGauge_sum_sum_ite_ne_smul_comp_comp_le`). For arbitrary
families of pairwise orthogonal projections and `‖A‖_p < ∞`, the finite partial sums converge in
`‖·‖_p` as the two finite sets of indices increase independently, to an operator of gauge at most
`2 C ‖A‖_p`, by
`exists_schattenGauge_le_and_tendsto_schattenGauge_sum_sum_ite_ne_smul_comp_comp_sub`
in the namespace `TauCeti.FourierMultiplierBound`. In particular the off-diagonal spectral Schur
multiplier of two spectral resolutions with countably many real spectral values is a well-defined
operator on `S_p` of norm at most `2 C`. Here `1 ≤ p ≤ ∞`; at `p = ∞` the class `S_∞` consists of
the compact operators.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 5.4.
* D. Potapov and F. Sukochev, *Operator-Lipschitz functions in Schatten–von Neumann classes*,
  Acta Math. 207 (2011), 375–389.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory
open scoped ENNReal FourierTransform Function InnerProduct NNReal RealInnerProductSpace StarRing
  Topology

namespace TauCeti

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι κ H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P : ι → H →L[ℂ] H} {Q : κ → K →L[ℂ] K}

section Finite

variable {s : Finset ι} {t : Finset κ}

variable {p} in
/-- The blocks `Pᵢ A Qⱼ` of an operator of `S_p` as elements of `S_p`: the norm of a combination
of them is the extended Schatten gauge of the corresponding combination of operators. -/
private theorem enorm_sum_smul_compCompₗ (A : SchattenClass ℂ p K H) (g : ι → κ → ℂ) :
    ‖∑ k ∈ s ×ˢ t, g k.1 k.2 • SchattenClass.compCompₗ (P k.1) (Q k.2) A‖ₑ =
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t, g i j • P i ∘L A.toContinuousLinearMap ∘L Q j) := by
  rw [SchattenClass.enorm_eq_schattenGauge, ← OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    map_sum, Finset.sum_product]
  simp [OperatorGauge.Carrier.toContinuousLinearMapL_apply]

section Orthogonal

variable (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
  (hQ : ∀ j ∈ t, IsStarProjection (Q j)) (hQo : (t : Set κ).Pairwise ((· ⋆⟂ ·) on Q))
include hP hPo hQ hQo

/-- **Unitary orbits.** Multiplying the blocks `wᵢⱼ Pᵢ A Qⱼ` by the phases `𝐞((aᵢ - bⱼ) y)` does not
change the extended Schatten gauge: the new operator is `U A' V` with the unitaries
`U = ∑ᵢ 𝐞(aᵢ y) Pᵢ` and `V = ∑ⱼ 𝐞(-bⱼ y) Qⱼ` on the ranges. -/
theorem schattenGauge_sum_sum_fourierChar_mul_smul_comp_comp (a : ι → ℝ) (b : κ → ℝ) (y : ℝ)
    (w : ι → κ → ℂ) (A : K →L[ℂ] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, ((𝐞 ((a i - b j) * y) : ℂ) * w i j) • P i ∘L A ∘L Q j) =
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t, w i j • P i ∘L A ∘L Q j) := by
  -- Phase contraction by the unimodular factors `𝐞 (c i)` and `𝐞 (d j)`, in both directions.
  have hle (c : ι → ℝ) (d : κ → ℝ) (w : ι → κ → ℂ) :
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
          ((𝐞 (c i) : ℂ) * (𝐞 (d j) : ℂ) * w i j) • P i ∘L A ∘L Q j) ≤
        schattenGauge p (∑ i ∈ s, ∑ j ∈ t, w i j • P i ∘L A ∘L Q j) := by
    simpa using schattenGauge_sum_sum_mul_smul_comp_comp_le p hP hPo hQ hQo (M := 1) (N := 1)
      (fun i _ ↦ (Circle.norm_coe _).le) (fun j _ ↦ (Circle.norm_coe _).le) w A
  have hsplit (i : ι) (j : κ) (z : ℂ) : (𝐞 ((a i - b j) * y) : ℂ) * z =
      (𝐞 (a i * y) : ℂ) * (𝐞 (-(b j * y)) : ℂ) * z := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]
  have hinv (i : ι) (j : κ) (z : ℂ) :
      (𝐞 (-(a i * y)) : ℂ) * (𝐞 (b j * y) : ℂ) * ((𝐞 ((a i - b j) * y) : ℂ) * z) = z := by
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, show -(a i * y) + b j * y + (a i - b j) * y = 0 by ring,
      AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
  refine le_antisymm ?_ ?_
  · simpa only [hsplit] using hle (fun i ↦ a i * y) (fun j ↦ -(b j * y)) w
  · simpa only [hinv] using
      hle (fun i ↦ -(a i * y)) (fun j ↦ b j * y) fun i j ↦ (𝐞 ((a i - b j) * y) : ℂ) * w i j

variable {p}

/-- **Transference of Fourier multipliers to spectral Schur multipliers.** Let `m` satisfy a
Fourier multiplier bound with constant `C` on `L^q(ℝ; S_p(K, H))`, `1 ≤ q ≤ ∞`. Let `Pᵢ` and `Qⱼ`
be pairwise orthogonal projections with real labels `aᵢ` and `bⱼ`, and let `wᵢⱼ` be weights such
that `aᵢ - bⱼ` is a Lebesgue point of `m` whenever `wᵢⱼ ≠ 0`. Then for every `A ∈ S_p(K, H)`,
`‖∑ᵢ ∑ⱼ m(aᵢ - bⱼ) wᵢⱼ Pᵢ A Qⱼ‖_p ≤ C ‖∑ᵢ ∑ⱼ wᵢⱼ Pᵢ A Qⱼ‖_p`. -/
theorem FourierMultiplierBound.schattenGauge_sum_sum_mul_smul_comp_comp_le {q : ℝ≥0∞}
    {m : ℝ → ℂ} {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : 1 ≤ q) (a : ι → ℝ) (b : κ → ℝ) (w : ι → κ → ℂ)
    (hm : ∀ i ∈ s, ∀ j ∈ t, w i j ≠ 0 →
      Tendsto (fun r ↦ ⨍ ξ in Metric.ball (a i - b j) r, ‖m ξ - m (a i - b j)‖) (𝓝[>] 0) (𝓝 0))
    {A : K →L[ℂ] H} (hA : schattenGauge p A < ∞) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, (m (a i - b j) * w i j) • P i ∘L A ∘L Q j) ≤
      C * schattenGauge p (∑ i ∈ s, ∑ j ∈ t, w i j • P i ∘L A ∘L Q j) := by
  let A' : SchattenClass ℂ p K H :=
    ⟨A, by rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]; exact hA⟩
  -- The blocks of `A`, weighted by `w`, with frequencies `aᵢ - bⱼ`.
  let x : ι × κ → SchattenClass ℂ p K H := fun k ↦
    w k.1 k.2 • SchattenClass.compCompₗ (P k.1) (Q k.2) A'
  let ν : ι × κ → ℝ := fun k ↦ a k.1 - b k.2
  -- Both trigonometric sums have constant norm, by the invariance of the gauge on unitary orbits.
  have horbit (g : ι → κ → ℂ) (y : ℝ) :
      ‖∑ k ∈ s ×ˢ t, (𝐞 ⟪ν k, y⟫ : ℂ) • (g k.1 k.2 • SchattenClass.compCompₗ (P k.1) (Q k.2) A')‖ =
        ‖∑ k ∈ s ×ˢ t, g k.1 k.2 • SchattenClass.compCompₗ (P k.1) (Q k.2) A'‖ := by
    rw [← toReal_eNorm, ← toReal_eNorm]
    congr 1
    simp only [smul_smul]
    rw [enorm_sum_smul_compCompₗ (g := fun i j ↦ (𝐞 ⟪a i - b j, y⟫ : ℂ) * g i j),
      enorm_sum_smul_compCompₗ]
    simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm (a _ - b _) y] using
      schattenGauge_sum_sum_fourierChar_mul_smul_comp_comp p hP hPo hQ hQo a b y g A
  have hT := h.le_mul_of_forall_norm_sum_fourierChar_smul hq (s ×ˢ t) ν x
    (a := ‖∑ k ∈ s ×ˢ t, (m (ν k) * w k.1 k.2) • SchattenClass.compCompₗ (P k.1) (Q k.2) A'‖)
    (M := ‖∑ k ∈ s ×ˢ t, w k.1 k.2 • SchattenClass.compCompₗ (P k.1) (Q k.2) A'‖)
    (fun k hk ↦ ?_) (fun y ↦ ?_) (fun y ↦ (horbit w y).le)
  · have hAA : A = A'.toContinuousLinearMap := rfl
    rw [hAA, ← enorm_sum_smul_compCompₗ, ← enorm_sum_smul_compCompₗ, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hT
  · -- The orbit of a scalar symbol: its mean oscillation is that of `m`, times `‖x k‖`.
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 hk
    by_cases hw : w k.1 k.2 = 0
    · simp [x, hw]
    have hav (r : ℝ) : ⨍ ξ in Metric.ball (ν k) r,
        ‖(m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) (x k) -
          (m (ν k) • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) (x k)‖ =
        (⨍ ξ in Metric.ball (ν k) r, ‖m ξ - m (ν k)‖) * ‖x k‖ := by
      simp only [smul_apply, id_apply, ← sub_smul, norm_smul]
      exact average_mul_const _ _ _
    simpa only [hav, zero_mul] using (hm _ hi _ hj hw).mul_const ‖x k‖
  · simpa only [smul_smul, x, mul_left_comm, mul_comm (m _), smul_apply, id_apply] using
      (horbit (fun i j ↦ m (a i - b j) * w i j) y).ge

/-- **Spectral Schur multipliers off the diagonal.** Let `m` be continuous off zero and satisfy a
Fourier multiplier bound with constant `C` on `L^q(ℝ; S_p(K, H))`, `1 ≤ q ≤ ∞`. For pairwise
orthogonal projections `Pᵢ` and `Qⱼ` with real labels `aᵢ` and `bⱼ` and every `A ∈ S_p(K, H)`,
`‖∑_{aᵢ ≠ bⱼ} m(aᵢ - bⱼ) Pᵢ A Qⱼ‖_p ≤ 2 C ‖A‖_p`. -/
theorem FourierMultiplierBound.schattenGauge_sum_sum_ite_ne_smul_comp_comp_le {q : ℝ≥0∞}
    {m : ℝ → ℂ} {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : 1 ≤ q) (hm : ContinuousOn m {0}ᶜ) (a : ι → ℝ) (b : κ → ℝ) {A : K →L[ℂ] H}
    (hA : schattenGauge p A < ∞) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
        if a i ≠ b j then m (a i - b j) • P i ∘L A ∘L Q j else 0) ≤
      2 * C * schattenGauge p A := by
  classical
  have hT := h.schattenGauge_sum_sum_mul_smul_comp_comp_le hP hPo hQ hQo hq a b
    (fun i j ↦ if a i ≠ b j then 1 else 0) (fun i _ j _ hw ↦ ?_) hA
  · have hpin := schattenGauge_sum_sum_ite_ne_comp_comp_le p hP hPo hQ hQo a b A
    simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, one_smul] at hT
    calc _ ≤ _ := hT
      _ ≤ C * (2 * schattenGauge p A) := by gcongr
      _ = _ := by rw [mul_left_comm, mul_assoc]
  · have hne : a i - b j ≠ 0 := sub_ne_zero.2 (by simpa using hw)
    exact (hm.continuousAt (isOpen_compl_singleton.mem_nhds hne)).tendsto_setAverage_ball_norm_sub
      volume

end Orthogonal

end Finite

section Infinite

variable {p}

/-- Compressing `X` by `∑_{k ∈ s} Pₖ` and `∑_{l ∈ t} Qₗ` before taking the blocks over larger index
sets `u ⊇ s` and `v ⊇ t` gives the blocks of `X` over `s` and `t`. -/
private theorem sum_sum_smul_comp_sum_comp_comp_sum_comp {s u : Finset ι} {t v : Finset κ}
    (hsu : s ⊆ u) (htv : t ⊆ v) (hP : ∀ i ∈ u, IsStarProjection (P i))
    (hPo : (u : Set ι).Pairwise ((· ⋆⟂ ·) on P)) (hQ : ∀ j ∈ v, IsStarProjection (Q j))
    (hQo : (v : Set κ).Pairwise ((· ⋆⟂ ·) on Q)) (g : ι → κ → ℂ) (X : K →L[ℂ] H) :
    ∑ i ∈ u, ∑ j ∈ v, g i j • P i ∘L ((∑ k ∈ s, P k) ∘L X ∘L ∑ l ∈ t, Q l) ∘L Q j =
      ∑ i ∈ s, ∑ j ∈ t, g i j • P i ∘L X ∘L Q j := by
  classical
  have hPs : ∑ k ∈ s, P k = ∑ k ∈ u, (if k ∈ s then (1 : ℂ) else 0) • P k := by
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsu]
  have hQt : ∑ l ∈ t, Q l = ∑ l ∈ v, (if l ∈ t then (1 : ℂ) else 0) • Q l := by
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 htv]
  have hl (i : ι) (hi : i ∈ u) : P i ∘L ∑ k ∈ s, P k = (if i ∈ s then (1 : ℂ) else 0) • P i := by
    rw [hPs, ← mul_def]
    exact mul_sum_smul_eq_smul_of_pairwise_mul_eq_zero
      (fun k hk l hl hkl ↦ (hPo hk hl hkl).mul_eq_zero' (hP l hl).isSelfAdjoint)
      (hP i hi).isIdempotentElem _ hi
  have hr (j : κ) (hj : j ∈ v) : (∑ l ∈ t, Q l) ∘L Q j = (if j ∈ t then (1 : ℂ) else 0) • Q j := by
    rw [hQt, ← mul_def]
    exact sum_smul_mul_eq_smul_of_pairwise_mul_eq_zero
      (fun k hk l hl hkl ↦ (hQo hk hl hkl).mul_eq_zero' (hQ l hl).isSelfAdjoint)
      (hQ j hj).isIdempotentElem _ hj
  have hassoc (i : ι) (j : κ) : P i ∘L ((∑ k ∈ s, P k) ∘L X ∘L ∑ l ∈ t, Q l) ∘L Q j =
      (P i ∘L ∑ k ∈ s, P k) ∘L X ∘L ((∑ l ∈ t, Q l) ∘L Q j) := by
    simp only [comp_assoc]
  calc _ = ∑ i ∈ u, if i ∈ s then
        ∑ j ∈ v, (if j ∈ t then g i j • P i ∘L X ∘L Q j else 0) else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        split_ifs with his
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hassoc, hl i hi, hr j hj]
          split_ifs <;> simp_all
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [hassoc, hl i hi]
          simp [his]
    _ = _ := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsu]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 htv]

/-- Changing the compressions of `A` by partial sums of orthogonal projections on either side is
controlled by the errors of the left compressions of `A` and of `A†`. -/
private theorem schattenGauge_sum_comp_comp_sum_sub_le (hP : ∀ i, IsStarProjection (P i))
    (hPo : Pairwise ((· ⋆⟂ ·) on P)) (hQ : ∀ j, IsStarProjection (Q j))
    (hQo : Pairwise ((· ⋆⟂ ·) on Q)) (A : K →L[ℂ] H) (s s' : Finset ι) (t t' : Finset κ) :
    schattenGauge p ((∑ i ∈ s, P i) ∘L A ∘L (∑ j ∈ t, Q j) -
        (∑ i ∈ s', P i) ∘L A ∘L (∑ j ∈ t', Q j)) ≤
      schattenGauge p ((∑ i ∈ s, P i - ∑ i ∈ s', P i) ∘L A) +
        schattenGauge p ((∑ j ∈ t, Q j - ∑ j ∈ t', Q j) ∘L A†) := by
  have hnormP : ‖∑ i ∈ s', P i‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (IsStarProjection.sum (fun i _ ↦ hP i)
      (hPo.set_pairwise s')).norm_le
  have hnormQ : ‖∑ j ∈ t, Q j‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (IsStarProjection.sum (fun j _ ↦ hQ j)
      (hQo.set_pairwise t)).norm_le
  have hW : (∑ j ∈ t, Q j - ∑ j ∈ t', Q j)† = ∑ j ∈ t, Q j - ∑ j ∈ t', Q j :=
    isSelfAdjoint_iff'.1 ((IsStarProjection.sum (fun j _ ↦ hQ j)
      (hQo.set_pairwise _)).isSelfAdjoint.sub (IsStarProjection.sum (fun j _ ↦ hQ j)
      (hQo.set_pairwise _)).isSelfAdjoint)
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

/-- Two finite off-diagonal Schur sums of `A` differ by at most `2 C` times the errors of the
compressions of `A` and of `A†` by the partial sums of the projections. -/
private theorem schattenGauge_sum_sum_ite_ne_smul_comp_comp_sub_le
    {q : ℝ≥0∞} {m : ℝ → ℂ} {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : 1 ≤ q) (hm : ContinuousOn m {0}ᶜ) (hP : ∀ i, IsStarProjection (P i))
    (hPo : Pairwise ((· ⋆⟂ ·) on P)) (hQ : ∀ j, IsStarProjection (Q j))
    (hQo : Pairwise ((· ⋆⟂ ·) on Q)) (a : ι → ℝ) (b : κ → ℝ) {A : K →L[ℂ] H}
    (hA : schattenGauge p A < ∞) (st st' : Finset ι × Finset κ) :
    schattenGauge p
        ((∑ i ∈ st.1, ∑ j ∈ st.2, if a i ≠ b j then m (a i - b j) • P i ∘L A ∘L Q j else 0) -
          ∑ i ∈ st'.1, ∑ j ∈ st'.2, if a i ≠ b j then m (a i - b j) • P i ∘L A ∘L Q j else 0) ≤
      2 * C * (schattenGauge p ((∑ i ∈ st.1, P i - ∑ i ∈ st'.1, P i) ∘L A) +
        schattenGauge p ((∑ j ∈ st.2, Q j - ∑ j ∈ st'.2, Q j) ∘L A†)) := by
  classical
  -- The finite spectral Schur multipliers.
  let T (st : Finset ι × Finset κ) (X : K →L[ℂ] H) : K →L[ℂ] H :=
    ∑ i ∈ st.1, ∑ j ∈ st.2, if a i ≠ b j then m (a i - b j) • P i ∘L X ∘L Q j else 0
  have hTsub (st : Finset ι × Finset κ) (X Y : K →L[ℂ] H) : T st X - T st Y = T st (X - Y) := by
    simp only [T, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [comp_sub, sub_comp, smul_sub]
  -- Over larger index sets, `T` applied to a compression of `X` gives `T` of `X`.
  have hTres {st uv : Finset ι × Finset κ} (hle : st ≤ uv) (X : K →L[ℂ] H) :
      T uv ((∑ k ∈ st.1, P k) ∘L X ∘L ∑ l ∈ st.2, Q l) = T st X := by
    have h := sum_sum_smul_comp_sum_comp_comp_sum_comp hle.1 hle.2 (fun i _ ↦ hP i)
      (hPo.set_pairwise _) (fun j _ ↦ hQ j) (hQo.set_pairwise _)
      (fun i j ↦ if a i ≠ b j then m (a i - b j) else 0) X
    simp only [ite_smul, zero_smul] at h
    exact h
  -- The difference of the two compressions of `A` lies in `S_p`.
  let D : K →L[ℂ] H := (∑ k ∈ st.1, P k) ∘L A ∘L (∑ l ∈ st.2, Q l) -
    (∑ k ∈ st'.1, P k) ∘L A ∘L (∑ l ∈ st'.2, Q l)
  have hmem : A ∈ (schattenOperatorGauge p K H).finiteSubmodule := by
    rwa [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]
  have hD : schattenGauge p D < ∞ := by
    have h := Submodule.sub_mem _
      (comp_comp_mem_finiteSubmodule_schattenOperatorGauge p (∑ k ∈ st.1, P k) hmem
        (∑ l ∈ st.2, Q l))
      (comp_comp_mem_finiteSubmodule_schattenOperatorGauge p (∑ k ∈ st'.1, P k) hmem
        (∑ l ∈ st'.2, Q l))
    rwa [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply] at h
  -- Both sums are Schur sums over `st ⊔ st'` of compressions of `A`.
  have hdiff : T st A - T st' A = T (st ⊔ st') D := by
    rw [← hTsub, hTres le_sup_left, hTres le_sup_right]
  have hbound : schattenGauge p (T (st ⊔ st') D) ≤
      2 * C * (schattenGauge p ((∑ i ∈ st.1, P i - ∑ i ∈ st'.1, P i) ∘L A) +
        schattenGauge p ((∑ j ∈ st.2, Q j - ∑ j ∈ st'.2, Q j) ∘L A†)) :=
    (h.schattenGauge_sum_sum_ite_ne_smul_comp_comp_le (fun i _ ↦ hP i) (hPo.set_pairwise _)
      (fun j _ ↦ hQ j) (hQo.set_pairwise _) hq hm a b hD).trans
      (mul_le_mul_of_nonneg_left (schattenGauge_sum_comp_comp_sum_sub_le hP hPo hQ hQo A _ _ _ _)
        zero_le)
  rw [← hdiff] at hbound
  exact hbound

namespace FourierMultiplierBound

/-- **Spectral Schur multipliers of infinite families.** Let `m` be continuous off zero and satisfy
a Fourier multiplier bound with constant `C` on `L^q(ℝ; S_p(K, H))`, `1 ≤ q ≤ ∞`. Let `Pᵢ` and `Qⱼ`
be pairwise orthogonal projections, indexed by arbitrary types, with real labels `aᵢ` and `bⱼ`,
and let `‖A‖_p < ∞`. Then the finite partial sums of `∑_{aᵢ ≠ bⱼ} m(aᵢ - bⱼ) Pᵢ A Qⱼ` converge in
`‖·‖_p` as the two finite sets of indices increase independently, to an operator `B` with
`‖B‖_p ≤ 2 C ‖A‖_p`. -/
theorem exists_schattenGauge_le_and_tendsto_schattenGauge_sum_sum_ite_ne_smul_comp_comp_sub
    {q : ℝ≥0∞} {m : ℝ → ℂ} {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : 1 ≤ q) (hm : ContinuousOn m {0}ᶜ) (hP : ∀ i, IsStarProjection (P i))
    (hPo : Pairwise ((· ⋆⟂ ·) on P)) (hQ : ∀ j, IsStarProjection (Q j))
    (hQo : Pairwise ((· ⋆⟂ ·) on Q)) (a : ι → ℝ) (b : κ → ℝ) {A : K →L[ℂ] H}
    (hA : schattenGauge p A < ∞) :
    ∃ B : K →L[ℂ] H, schattenGauge p B ≤ 2 * C * schattenGauge p A ∧
      Tendsto (fun st : Finset ι × Finset κ ↦ schattenGauge p
        ((∑ i ∈ st.1, ∑ j ∈ st.2, if a i ≠ b j then m (a i - b j) • P i ∘L A ∘L Q j else 0) - B))
        atTop (𝓝 0) := by
  classical
  let T (st : Finset ι × Finset κ) : K →L[ℂ] H :=
    ∑ i ∈ st.1, ∑ j ∈ st.2, if a i ≠ b j then m (a i - b j) • P i ∘L A ∘L Q j else 0
  have hT (st : Finset ι × Finset κ) : schattenGauge p (T st) ≤ 2 * C * schattenGauge p A :=
    h.schattenGauge_sum_sum_ite_ne_smul_comp_comp_le (fun i _ ↦ hP i) (hPo.set_pairwise _)
      (fun j _ ↦ hQ j) (hQo.set_pairwise _) hq hm a b hA
  -- Compressions by partial sums of the projections are Cauchy, on both sides of `A`.
  have hA' : schattenGauge p (A†) < ∞ := by rwa [schattenGauge_adjoint]
  have hg₁ := tendsto_schattenGauge_sum_sub_sum_comp p hP hPo hA
  have hg₂ := tendsto_schattenGauge_sum_sub_sum_comp p hQ hQo hA'
  -- The finite Schur sums form a Cauchy net in `S_p`.
  have hTlt (st : Finset ι × Finset κ) : schattenGauge p (T st) < ∞ :=
    (hT st).trans_lt (ENNReal.mul_lt_top (by finiteness) hA)
  let y (st : Finset ι × Finset κ) : SchattenClass ℂ p K H :=
    ⟨T st, by rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]; exact hTlt st⟩
  have hfst : Tendsto (fun n : (Finset ι × Finset κ) × (Finset ι × Finset κ) ↦ (n.1.1, n.2.1))
      atTop (atTop ×ˢ atTop) :=
    ((monotone_fst.comp monotone_fst).tendsto_atTop_atTop fun s ↦ ⟨((s, ∅), (∅, ∅)), le_rfl⟩).prodMk
      ((monotone_fst.comp monotone_snd).tendsto_atTop_atTop fun s ↦ ⟨((∅, ∅), (s, ∅)), le_rfl⟩)
  have hsnd : Tendsto (fun n : (Finset ι × Finset κ) × (Finset ι × Finset κ) ↦ (n.1.2, n.2.2))
      atTop (atTop ×ˢ atTop) :=
    ((monotone_snd.comp monotone_fst).tendsto_atTop_atTop fun t ↦ ⟨((∅, t), (∅, ∅)), le_rfl⟩).prodMk
      ((monotone_snd.comp monotone_snd).tendsto_atTop_atTop fun t ↦ ⟨((∅, ∅), (∅, t)), le_rfl⟩)
  have hG := ENNReal.Tendsto.const_mul ((hg₁.comp hfst).add (hg₂.comp hsnd))
    (Or.inr (by finiteness) : (0 + 0 : ℝ≥0∞) ≠ 0 ∨ 2 * (C : ℝ≥0∞) ≠ ∞)
  rw [add_zero, mul_zero] at hG
  have hy : CauchySeq y := by
    rw [cauchySeq_iff_tendsto, uniformity_basis_edist.tendsto_right_iff]
    intro ε hε
    filter_upwards [(tendsto_order.1 hG).2 ε hε] with n hn
    rw [Prod.map_fst, Prod.map_snd, eDist_eq_eNorm_sub, SchattenClass.enorm_eq_schattenGauge,
      OperatorGauge.Carrier.toContinuousLinearMap_sub]
    exact (schattenGauge_sum_sum_ite_ne_smul_comp_comp_sub_le h hq hm hP hPo hQ hQo a b hA
      n.1 n.2).trans_lt hn
  -- Its limit is the Schur multiplier of `A`.
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete hy
  refine ⟨B.toContinuousLinearMap, ?_, ?_⟩
  · rw [← SchattenClass.enorm_eq_schattenGauge]
    exact le_of_tendsto' ((continuous_eNorm.tendsto B).comp hB) fun st ↦ by
      rw [Function.comp_apply, SchattenClass.enorm_eq_schattenGauge]
      exact hT st
  · have hB0 := hB.sub_const B
    rw [sub_self] at hB0
    have h0 := (continuous_eNorm.tendsto (0 : SchattenClass ℂ p K H)).comp hB0
    rw [eNorm_zero] at h0
    refine h0.congr fun st ↦ ?_
    rw [Function.comp_apply, SchattenClass.enorm_eq_schattenGauge,
      OperatorGauge.Carrier.toContinuousLinearMap_sub]

end FourierMultiplierBound

end Infinite

end TauCeti

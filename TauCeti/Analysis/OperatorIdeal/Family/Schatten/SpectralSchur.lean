/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Pinching
public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Fourier.Multiplier.TrigonometricSum
import TauCeti.MeasureTheory.Integral.Average.Tendsto

/-!
# Spectral Schur multipliers from Fourier multipliers on Schatten classes

Let `Pᵢ` be pairwise orthogonal projections on a Hilbert space `H`, labelled by spectral values
`aᵢ` in a finite-dimensional real inner product space `V`, and `Qⱼ` pairwise orthogonal
projections on a Hilbert space `K`, labelled by `bⱼ ∈ V`. For `V = ℝ` these are the spectral
projections of self-adjoint operators with discrete spectrum; for `V = ℝᵈ`, joint spectral
projections of commuting families. A function `m : V → ℂ` acts on the blocks of an operator
`A : K → H` by the *spectral Schur multiplier* `A ↦ ∑ᵢ ∑ⱼ m(aᵢ - bⱼ) Pᵢ A Qⱼ`. This file bounds
it in the extended Schatten gauge `‖·‖_p` (`TauCeti.schattenGauge`) by the norm of the Fourier
multiplier with symbol `m` on the Bochner space `L^q(V; S_p(K, H))`, for every time exponent
`1 ≤ q ≤ ∞`.

The proof is transference. With the unitary groups `U_y = ∑ᵢ 𝐞⟪aᵢ, y⟫ Pᵢ` and
`V_y = ∑ⱼ 𝐞(-⟪bⱼ, y⟫) Qⱼ` (completed by the identity off the ranges) and the compression
`A' = (∑ᵢ Pᵢ) A (∑ⱼ Qⱼ)`, the function
`y ↦ U_y A' V_y = ∑ᵢ ∑ⱼ 𝐞⟪aᵢ - bⱼ, y⟫ Pᵢ A Qⱼ` is a trigonometric sum with values in `S_p` and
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
multiplier of two spectral resolutions with countably many spectral values is a well-defined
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

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι κ V H K : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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

/-- **Unitary orbits.** Multiplying the blocks `wᵢⱼ Pᵢ A Qⱼ` by the phases `𝐞⟪aᵢ - bⱼ, y⟫` does not
change the extended Schatten gauge: the new operator is `U A' V` with the unitaries
`U = ∑ᵢ 𝐞⟪aᵢ, y⟫ Pᵢ` and `V = ∑ⱼ 𝐞(-⟪bⱼ, y⟫) Qⱼ` on the ranges. -/
theorem schattenGauge_sum_sum_fourierChar_mul_smul_comp_comp (a : ι → V) (b : κ → V) (y : V)
    (w : ι → κ → ℂ) (A : K →L[ℂ] H) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, ((𝐞 ⟪a i - b j, y⟫ : ℂ) * w i j) • P i ∘L A ∘L Q j) =
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t, w i j • P i ∘L A ∘L Q j) := by
  -- Phase contraction by the unimodular factors `𝐞 (c i)` and `𝐞 (d j)`, in both directions.
  have hle (c : ι → ℝ) (d : κ → ℝ) (w : ι → κ → ℂ) :
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
          ((𝐞 (c i) : ℂ) * (𝐞 (d j) : ℂ) * w i j) • P i ∘L A ∘L Q j) ≤
        schattenGauge p (∑ i ∈ s, ∑ j ∈ t, w i j • P i ∘L A ∘L Q j) := by
    simpa using schattenGauge_sum_sum_mul_smul_comp_comp_le p hP hPo hQ hQo (M := 1) (N := 1)
      (fun i _ ↦ (Circle.norm_coe _).le) (fun j _ ↦ (Circle.norm_coe _).le) w A
  have hsplit (i : ι) (j : κ) (z : ℂ) : (𝐞 ⟪a i - b j, y⟫ : ℂ) * z =
      (𝐞 ⟪a i, y⟫ : ℂ) * (𝐞 (-⟪b j, y⟫) : ℂ) * z := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_left, sub_eq_add_neg]
  have hinv (i : ι) (j : κ) (z : ℂ) :
      (𝐞 (-⟪a i, y⟫) : ℂ) * (𝐞 ⟪b j, y⟫ : ℂ) * ((𝐞 ⟪a i - b j, y⟫ : ℂ) * z) = z := by
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, inner_sub_left,
      show -⟪a i, y⟫ + ⟪b j, y⟫ + (⟪a i, y⟫ - ⟪b j, y⟫) = 0 by ring,
      AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
  refine le_antisymm ?_ ?_
  · simpa only [hsplit] using hle (fun i ↦ ⟪a i, y⟫) (fun j ↦ -⟪b j, y⟫) w
  · simpa only [hinv] using
      hle (fun i ↦ -⟪a i, y⟫) (fun j ↦ ⟪b j, y⟫) fun i j ↦ (𝐞 ⟪a i - b j, y⟫ : ℂ) * w i j

variable {p} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Transference of Fourier multipliers to spectral Schur multipliers.** Let `m` satisfy a
Fourier multiplier bound with constant `C` on `L^q(V; S_p(K, H))`, `1 ≤ q ≤ ∞`. Let `Pᵢ` and `Qⱼ`
be pairwise orthogonal projections with labels `aᵢ, bⱼ ∈ V`, and let `wᵢⱼ` be weights such
that `aᵢ - bⱼ` is a Lebesgue point of `m` whenever `wᵢⱼ ≠ 0`. Then for every `A ∈ S_p(K, H)`,
`‖∑ᵢ ∑ⱼ m(aᵢ - bⱼ) wᵢⱼ Pᵢ A Qⱼ‖_p ≤ C ‖∑ᵢ ∑ⱼ wᵢⱼ Pᵢ A Qⱼ‖_p`. -/
theorem FourierMultiplierBound.schattenGauge_sum_sum_mul_smul_comp_comp_le {q : ℝ≥0∞}
    {m : V → ℂ} {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : 1 ≤ q) (a : ι → V) (b : κ → V) (w : ι → κ → ℂ)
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
  let ν : ι × κ → V := fun k ↦ a k.1 - b k.2
  -- Both trigonometric sums have constant norm, by the invariance of the gauge on unitary orbits.
  have horbit (g : ι → κ → ℂ) (y : V) :
      ‖∑ k ∈ s ×ˢ t, (𝐞 ⟪ν k, y⟫ : ℂ) • (g k.1 k.2 • SchattenClass.compCompₗ (P k.1) (Q k.2) A')‖ =
        ‖∑ k ∈ s ×ˢ t, g k.1 k.2 • SchattenClass.compCompₗ (P k.1) (Q k.2) A'‖ := by
    rw [← toReal_eNorm, ← toReal_eNorm]
    congr 1
    simp only [smul_smul]
    rw [enorm_sum_smul_compCompₗ (g := fun i j ↦ (𝐞 ⟪a i - b j, y⟫ : ℂ) * g i j),
      enorm_sum_smul_compCompₗ]
    exact schattenGauge_sum_sum_fourierChar_mul_smul_comp_comp p hP hPo hQ hQo a b y g A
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
Fourier multiplier bound with constant `C` on `L^q(V; S_p(K, H))`, `1 ≤ q ≤ ∞`. For pairwise
orthogonal projections `Pᵢ` and `Qⱼ` with labels `aᵢ, bⱼ ∈ V` and every `A ∈ S_p(K, H)`,
`‖∑_{aᵢ ≠ bⱼ} m(aᵢ - bⱼ) Pᵢ A Qⱼ‖_p ≤ 2 C ‖A‖_p`. -/
theorem FourierMultiplierBound.schattenGauge_sum_sum_ite_ne_smul_comp_comp_le {q : ℝ≥0∞}
    [DecidableEq V] {m : V → ℂ} {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : 1 ≤ q) (hm : ContinuousOn m {0}ᶜ) (a : ι → V) (b : κ → V) {A : K →L[ℂ] H}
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

variable {p} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

namespace FourierMultiplierBound

/-- **Spectral Schur multipliers of infinite families.** Let `m` be continuous off zero and satisfy
a Fourier multiplier bound with constant `C` on `L^q(V; S_p(K, H))`, `1 ≤ q ≤ ∞`. Let `Pᵢ` and `Qⱼ`
be pairwise orthogonal projections, indexed by arbitrary types, with labels `aᵢ, bⱼ ∈ V`,
and let `‖A‖_p < ∞`. Then the finite partial sums of `∑_{aᵢ ≠ bⱼ} m(aᵢ - bⱼ) Pᵢ A Qⱼ` converge in
`‖·‖_p` as the two finite sets of indices increase independently, to an operator `B` with
`‖B‖_p ≤ 2 C ‖A‖_p`. -/
theorem exists_schattenGauge_le_and_tendsto_schattenGauge_sum_sum_ite_ne_smul_comp_comp_sub
    [DecidableEq V] {q : ℝ≥0∞} {m : V → ℂ} {C : ℝ≥0}
    (h : FourierMultiplierBound q
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) C)
    (hq : 1 ≤ q) (hm : ContinuousOn m {0}ᶜ) (hP : ∀ i, IsStarProjection (P i))
    (hPo : Pairwise ((· ⋆⟂ ·) on P)) (hQ : ∀ j, IsStarProjection (Q j))
    (hQo : Pairwise ((· ⋆⟂ ·) on Q)) (a : ι → V) (b : κ → V) {A : K →L[ℂ] H}
    (hA : schattenGauge p A < ∞) :
    ∃ B : K →L[ℂ] H, schattenGauge p B ≤ 2 * C * schattenGauge p A ∧
      Tendsto (fun st : Finset ι × Finset κ ↦ schattenGauge p
        ((∑ i ∈ st.1, ∑ j ∈ st.2, if a i ≠ b j then m (a i - b j) • P i ∘L A ∘L Q j else 0) - B))
        atTop (𝓝 0) := by
  -- The finite bound holds uniformly in the finite sets of indices.
  obtain ⟨B, hB, hlim⟩ :=
    exists_schattenGauge_le_and_tendsto_schattenGauge_sum_sum_smul_comp_comp_sub p hP hPo hQ hQo
      (w := fun i j ↦ if a i ≠ b j then m (a i - b j) else 0) (M := 2 * C)
    (fun s t X hX ↦ by
      simpa only [ite_smul, zero_smul, ENNReal.coe_mul, ENNReal.coe_ofNat] using
        h.schattenGauge_sum_sum_ite_ne_smul_comp_comp_le (fun i _ ↦ hP i) (hPo.set_pairwise s)
          (fun j _ ↦ hQ j) (hQo.set_pairwise t) hq hm a b hX) hA
  exact ⟨B, by simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using hB,
    by simpa only [ite_smul, zero_smul] using hlim⟩

end FourierMultiplierBound

end Infinite

end TauCeti

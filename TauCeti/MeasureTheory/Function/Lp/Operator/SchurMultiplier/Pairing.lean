/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.CompletelyBounded
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Duality
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace
import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Transpose
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The pairing formula, lower semicontinuity and trace duality for Schur multipliers

Let `μ` and `ν` be σ-finite measures, `M ∈ L^∞(μ ⊗ ν)` a symbol and `S_M` its Schur multiplier on
the Hilbert–Schmidt operators `L²(ν) → L²(μ)`. Its trace pairing with Hilbert–Schmidt operators `A`
and `B` is an integral of kernels (`TauCeti.trace_schurMultiplierOperator_comp`),

`Tr (S_M(A) B) = ∫ M (x, y) k_A (x, y) k_B (y, x) d(μ ⊗ ν)`.

Let `1 ≤ p, q ≤ ∞` be conjugate exponents, `1/p + 1/q = 1`.

* **Pairing formula** (`MeasureTheory.Lp.schurMultiplierNorm_eq_iSup_trace_comp_finiteRange`):
  `‖S_M‖_p = sup { |Tr (S_M(A) B)| : A, B of finite rank, ‖A‖_p ≤ 1, ‖B‖_q ≤ 1 }`.
* **Lower semicontinuity** (`TauCeti.schurMultiplierNorm_le_liminf`,
  `TauCeti.schurMultiplierCbNorm_le_liminf`): if `M_k → M` almost everywhere, for any choice of
  representatives of the `M_k`, and the `M_k` are uniformly bounded in `L^∞`, then
  `‖S_M‖_p ≤ liminf ‖S_{M_k}‖_p`, and the same for the completely bounded norms. By the pairing
  formula it is enough that the pairings `Tr (S_{M_k}(A) B)` converge
  (`TauCeti.tendsto_trace_schurMultiplierOperator_comp`), which is dominated convergence.
* **Trace duality** (`TauCeti.trace_schurMultiplierOperator_comp_eq_trace_comp_swapKernel`):
  `Tr (S_M(A) B) = Tr (A S_{Mᵗ}(B))` with `Mᵗ (y, x) = M (x, y)`. Hence `‖S_M‖_p = ‖S_{Mᵗ}‖_q`
  (`TauCeti.schurMultiplierNorm_eq_schurMultiplierNorm_swapKernel_of_holderConjugate`) and
  `‖S_M‖_{cb,p} = ‖S_{Mᵗ}‖_{cb,q}`
  (`TauCeti.schurMultiplierCbNorm_eq_schurMultiplierCbNorm_swapKernel_of_holderConjugate`), and, as
  `Mᵗ` and `M` have the same `S_q` norm, `‖S_M‖_p = ‖S_M‖_q` and, level by level,
  `‖S_M‖_{cb,p} = ‖S_M‖_{cb,q}` (`TauCeti.schurMultiplierNorm_eq_of_holderConjugate`,
  `TauCeti.schurMultiplierCbNorm_eq_of_holderConjugate`).

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116; arXiv 1004.2327v3, Section 1.4,
  for the pairing formula (proof of Lemma 1.11) and lower semicontinuity (proof of Lemma 1.13), and
  Remark 1.3 for duality.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp
open scoped ENNReal Topology

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

/-! ### The trace pairing -/

/-- **The trace pairing of a Schur multiplier**:
`Tr (S_M(A) B) = ∫ M (x, y) k_A (x, y) k_B (y, x) d(μ ⊗ ν)`. -/
theorem trace_schurMultiplierOperator_comp (M : Lp 𝕜 ∞ (μ.prod ν))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) (B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)) :
    ((schurMultiplierOperator M A).toContinuousLinearMap ∘L B.toContinuousLinearMap).trace =
      ∫ z, M z * (A.kernel z * B.kernel z.swap) ∂μ.prod ν := by
  conv_lhs => rw [← SchattenClass.integralOperatorL2_kernel (schurMultiplierOperator M A),
    ← SchattenClass.integralOperatorL2_kernel B, trace_integralOperatorL2_comp]
  refine integral_congr_ae ?_
  filter_upwards [SchattenClass.kernel_schurMultiplierOperator_ae M A] with z hz
  rw [hz, mul_assoc]

/-- **Trace duality for Schur multipliers**: `Tr (S_M(A) B) = Tr (A S_{Mᵗ}(B))`, where
`Mᵗ (y, x) = M (x, y)`. -/
theorem trace_schurMultiplierOperator_comp_eq_trace_comp_swapKernel (M : Lp 𝕜 ∞ (μ.prod ν))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) (B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)) :
    ((schurMultiplierOperator M A).toContinuousLinearMap ∘L B.toContinuousLinearMap).trace =
      (A.toContinuousLinearMap ∘L
        (schurMultiplierOperator (swapKernel M) B).toContinuousLinearMap).trace := by
  rw [trace_schurMultiplierOperator_comp, SchattenClass.trace_comp_comm,
    trace_schurMultiplierOperator_comp, ← integral_prod_swap (μ := μ) (ν := ν)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_swapKernel M] with z hz
  rw [hz, Prod.swap_swap, mul_comm (A.kernel z.swap)]

/-- **Convergence of the trace pairings.** If `M_i → N` almost everywhere, with the `M_i` eventually
uniformly bounded in `L^∞`, then `Tr (S_{M_i}(A) B) → Tr (S_N(A) B)` for all Hilbert–Schmidt `A`
and `B`. The symbols `M_i` enter through functions `f i` which represent them eventually along the
filter, and whose choice may depend on `i`. -/
theorem tendsto_trace_schurMultiplierOperator_comp {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {M : ι → Lp 𝕜 ∞ (μ.prod ν)} {N : Lp 𝕜 ∞ (μ.prod ν)}
    {f : ι → α × β → 𝕜} (hf : ∀ᶠ i in l, M i =ᵐ[μ.prod ν] f i) {C : ℝ} (hC : ∀ᶠ i in l, ‖M i‖ ≤ C)
    (hMN : ∀ᵐ z ∂μ.prod ν, Tendsto (fun i ↦ f i z) l (𝓝 (N z)))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) (B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)) :
    Tendsto (fun i ↦ ((schurMultiplierOperator (M i) A).toContinuousLinearMap ∘L
        B.toContinuousLinearMap).trace) l
      (𝓝 ((schurMultiplierOperator N A).toContinuousLinearMap ∘L
        B.toContinuousLinearMap).trace) := by
  have hint := integrable_mul_comp_swap A.kernel B.kernel
  simp_rw [trace_schurMultiplierOperator_comp]
  have hcongr : (fun i ↦ ∫ z, f i z • (A.kernel z * B.kernel z.swap) ∂μ.prod ν) =ᶠ[l]
      fun i ↦ ∫ z, M i z * (A.kernel z * B.kernel z.swap) ∂μ.prod ν :=
    hf.mono fun i hi ↦ integral_congr_ae (hi.mono fun z hz ↦ by simp only [hz, smul_eq_mul])
  refine Tendsto.congr' hcongr ?_
  simp_rw [← smul_eq_mul (a := (N _ : 𝕜))]
  refine tendsto_integral_smul_of_tendsto_ae (K := C) hint
    (hf.mono fun i hi ↦ (Lp.aestronglyMeasurable (M i)).congr hi) ?_ hMN
  filter_upwards [hf, hC] with i hi hCi
  filter_upwards [hi, Lp.ae_norm_le_norm_top (M i)] with z hz hM
  exact hz ▸ hM.trans hCi

/-! ### The pairing formula -/

section Conjugate

variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- **The pairing formula.** For conjugate exponents `p` and `q`,
`‖S_M‖_p = sup { |Tr (S_M(A) B)| : A, B of finite rank, ‖A‖_p ≤ 1, ‖B‖_q ≤ 1 }`. -/
theorem _root_.MeasureTheory.Lp.schurMultiplierNorm_eq_iSup_trace_comp_finiteRange
    (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p M =
      ⨆ (A : ContinuousLinearMap.finiteRange 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ))
        (_ : schattenGauge p A.val ≤ 1)
        (B : ContinuousLinearMap.finiteRange 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν))
        (_ : schattenGauge q B.val ≤ 1),
        ‖((schurMultiplierOperator M (finiteRankToSchatten 2 A)).toContinuousLinearMap ∘L
          B.val).trace‖ₑ :=
  (schurMultiplierNorm_def p M).trans
    ((schurMultiplierOperator M).schattenMapNorm_eq_iSup_trace_comp_finiteRange p q)

/-! ### Trace duality of the norms -/

/-- **Trace duality.** `‖S_M‖_p = ‖S_{Mᵗ}‖_q` for conjugate exponents `p` and `q`, where
`Mᵗ (y, x) = M (x, y)`. -/
theorem schurMultiplierNorm_eq_schurMultiplierNorm_swapKernel_of_holderConjugate
    (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p M = schurMultiplierNorm q (swapKernel M) := by
  rw [schurMultiplierNorm_def, schurMultiplierNorm_def]
  exact schattenMapNorm_eq_of_trace_comp_eq p q
    (trace_schurMultiplierOperator_comp_eq_trace_comp_swapKernel M)

/-- **Trace duality for the completely bounded norms.** `‖S_M‖_{cb,p} = ‖S_{Mᵗ}‖_{cb,q}` for
conjugate exponents `p` and `q`, where `Mᵗ (y, x) = M (x, y)`. -/
theorem schurMultiplierCbNorm_eq_schurMultiplierCbNorm_swapKernel_of_holderConjugate
    (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p M = schurMultiplierCbNorm q (swapKernel M) := by
  rw [schurMultiplierCbNorm_eq_schattenMapCbNorm, schurMultiplierCbNorm_eq_schattenMapCbNorm]
  exact schattenMapCbNorm_eq_of_trace_comp_eq p q
    (trace_schurMultiplierOperator_comp_eq_trace_comp_swapKernel M)

/-- **The norms at conjugate exponents agree**: `‖S_M‖_p = ‖S_M‖_q` when `1/p + 1/q = 1`. -/
theorem schurMultiplierNorm_eq_of_holderConjugate (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p M = schurMultiplierNorm q M := by
  rw [schurMultiplierNorm_eq_schurMultiplierNorm_swapKernel_of_holderConjugate p q,
    schurMultiplierNorm_swapKernel]

/-- **The completely bounded norms at conjugate exponents agree**: `‖S_M‖_{cb,p} = ‖S_M‖_{cb,q}`
when `1/p + 1/q = 1`. -/
theorem schurMultiplierCbNorm_eq_of_holderConjugate (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p M = schurMultiplierCbNorm q M := by
  rw [schurMultiplierCbNorm_def, schurMultiplierCbNorm_def]
  exact iSup_congr fun m ↦ schurMultiplierNorm_eq_of_holderConjugate p q _

end Conjugate

/-! ### Lower semicontinuity -/

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {M : ι → Lp 𝕜 ∞ (μ.prod ν)} {N : Lp 𝕜 ∞ (μ.prod ν)} {C : ℝ}

/-- **Lower semicontinuity of the `S_p` norm.** If `M_i → N` almost everywhere, with the symbols
`M_i` eventually uniformly bounded in `L^∞`, then `‖S_N‖_p ≤ liminf ‖S_{M_i}‖_p`. The symbols `M_i`
enter through functions `f i` which represent them eventually along the filter, and whose choice may
depend on `i`; with `.of_forall fun _ ↦ .rfl` for `hf` they are the chosen representatives of the
classes. -/
theorem schurMultiplierNorm_le_liminf {f : ι → α × β → 𝕜} (hf : ∀ᶠ i in l, M i =ᵐ[μ.prod ν] f i)
    (hC : ∀ᶠ i in l, ‖M i‖ ≤ C) (hMN : ∀ᵐ z ∂μ.prod ν, Tendsto (fun i ↦ f i z) l (𝓝 (N z))) :
    schurMultiplierNorm p N ≤ liminf (fun i ↦ schurMultiplierNorm p (M i)) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  let q := p.conjExponent
  have : p.HolderConjugate q := .conjExponent Fact.out
  have : q.HolderConjugate p := .symm
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  rw [schurMultiplierNorm_eq_iSup_trace_comp_finiteRange p q N]
  refine iSup₂_le fun A hA ↦ iSup₂_le fun B hB ↦ ?_
  have h := (tendsto_trace_schurMultiplierOperator_comp hf hC hMN (finiteRankToSchatten 2 A)
    (finiteRankToSchatten 2 B)).eNorm
  rw [toContinuousLinearMap_finiteRankToSchatten] at h
  rw [← h.liminf_eq]
  refine liminf_le_liminf (.of_forall fun i ↦ ?_)
  rw [schurMultiplierNorm_eq_iSup_trace_comp_finiteRange p q (M i)]
  exact le_iSup₂_of_le A hA (le_iSup₂_of_le B hB le_rfl)

/-- **Lower semicontinuity of the completely bounded norm.** If `M_i → N` almost everywhere, with
the symbols `M_i` eventually uniformly bounded in `L^∞`, then
`‖S_N‖_{cb,p} ≤ liminf ‖S_{M_i}‖_{cb,p}`. The symbols `M_i` enter through representatives `f i`, as
in `TauCeti.schurMultiplierNorm_le_liminf`. -/
theorem schurMultiplierCbNorm_le_liminf {f : ι → α × β → 𝕜} (hf : ∀ᶠ i in l, M i =ᵐ[μ.prod ν] f i)
    (hC : ∀ᶠ i in l, ‖M i‖ ≤ C) (hMN : ∀ᵐ z ∂μ.prod ν, Tendsto (fun i ↦ f i z) l (𝓝 (N z))) :
    schurMultiplierCbNorm p N ≤ liminf (fun i ↦ schurMultiplierCbNorm p (M i)) l := by
  refine schurMultiplierCbNorm_le_iff.2 fun m ↦ ?_
  have hqmp := Measure.quasiMeasurePreserving_prodMap_fst_fst μ ν
    (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m))
  refine (schurMultiplierNorm_le_liminf p
    (hf.mono fun i hi ↦ (coeFn_amplifySymbol _ _ (M i)).trans (hqmp.ae_eq_comp hi))
    (hC.mono fun i hi ↦ (norm_amplifySymbol_le _ _ (M i)).trans hi) ?_).trans
    (liminf_le_liminf (.of_forall fun i ↦
      schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm (M i) m))
  filter_upwards [coeFn_amplifySymbol (Measure.count : Measure (Fin m))
    (Measure.count : Measure (Fin m)) N, hqmp.ae hMN] with z hz h
  rw [hz]
  exact h

end TauCeti

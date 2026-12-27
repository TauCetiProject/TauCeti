/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.CompletelyBounded
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.HilbertSchmidt
public import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Kernels of block operators on `L²(μ ⊗ count)`

Let `μ` and `ν` be σ-finite measures on `α` and `β`, and let `ι` be a finite type with counting
measure. The unitary `L²(μ ⊗ count) ≅ L²(μ)^ι`, `f ↦ (x ↦ f(x, i))ᵢ`
(`MeasureTheory.Lp.prodCountEquiv`), turns a Hilbert–Schmidt operator
`A : L²(ν ⊗ count) → L²(μ ⊗ count)` into the `ι × ι` block matrix

`Φ(A) = U_μ A U_ν⁻¹ : L²(ν)^ι → L²(μ)^ι`

(`TauCeti.SchattenClass.prodCountCompCompₗ`,
`TauCeti.SchattenClass.toContinuousLinearMap_prodCountCompCompₗ`), with inverse
`B ↦ U_μ⁻¹ B U_ν` (`TauCeti.SchattenClass.compCompₗ_symm_prodCountCompCompₗ`,
`TauCeti.SchattenClass.prodCountCompCompₗ_compCompₗ_symm`). It preserves every Schatten gauge
(`TauCeti.SchattenClass.schattenGauge_prodCountCompCompₗ`).

The `(i, j)` block of `Φ(A)` is the integral operator whose kernel is the `(i, j)` slice of the
kernel of `A`: `k_{Φ(A)_{ij}}(x, y) = k_A((x, i), (y, j))` almost everywhere
(`TauCeti.SchattenClass.kernel_block_prodCountCompCompₗ`). Indeed, `U_ν⁻¹` sends `g` in the
`j`-th coordinate to the function `(y, j') ↦ g(y)` if `j' = j` and `0` otherwise, and the
integral against `ν ⊗ count` restricted to `β × {j}` is the integral against `ν` in `y`.

This is the identification under which the Schur multiplier of an amplified symbol becomes the
amplification of a Schur multiplier, as used for completely bounded Schur multipliers.

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116, proof of Lemma 1.5.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal

namespace TauCeti

namespace SchattenClass

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
  (ι : Type*) [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The unitary change of variables `A ↦ U_μ A U_ν⁻¹` from Hilbert–Schmidt operators
`L²(ν ⊗ count) → L²(μ ⊗ count)` to block operators `L²(ν)^ι → L²(μ)^ι`, where
`U_μ : L²(μ ⊗ count) ≅ L²(μ)^ι` is `MeasureTheory.Lp.prodCountEquiv`. -/
def prodCountCompCompₗ :
    SchattenClass 𝕜 2 (Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)))
        (Lp 𝕜 2 (μ.prod (Measure.count : Measure ι))) →ₗ[𝕜]
      SchattenClass 𝕜 2 (PiLp 2 fun _ : ι ↦ Lp 𝕜 2 ν) (PiLp 2 fun _ : ι ↦ Lp 𝕜 2 μ) :=
  compCompₗ
    (prodCountEquiv (p := 2) 𝕜 𝕜 μ ι :
      Lp 𝕜 2 (μ.prod (Measure.count : Measure ι)) →L[𝕜] PiLp 2 fun _ : ι ↦ Lp 𝕜 2 μ)
    ((prodCountEquiv (p := 2) 𝕜 𝕜 ν ι).symm :
      (PiLp 2 fun _ : ι ↦ Lp 𝕜 2 ν) →L[𝕜] Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)))

theorem prodCountCompCompₗ_def :
    (prodCountCompCompₗ μ ν ι :
      SchattenClass 𝕜 2 (Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)))
        (Lp 𝕜 2 (μ.prod (Measure.count : Measure ι))) →ₗ[𝕜] _) =
      compCompₗ
        (prodCountEquiv (p := 2) 𝕜 𝕜 μ ι :
          Lp 𝕜 2 (μ.prod (Measure.count : Measure ι)) →L[𝕜] PiLp 2 fun _ : ι ↦ Lp 𝕜 2 μ)
        ((prodCountEquiv (p := 2) 𝕜 𝕜 ν ι).symm :
          (PiLp 2 fun _ : ι ↦ Lp 𝕜 2 ν) →L[𝕜] Lp 𝕜 2 (ν.prod (Measure.count : Measure ι))) :=
  (rfl)

/-- The operator underlying `TauCeti.SchattenClass.prodCountCompCompₗ A` is `U_μ A U_ν⁻¹`. -/
@[simp]
theorem toContinuousLinearMap_prodCountCompCompₗ
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)))
      (Lp 𝕜 2 (μ.prod (Measure.count : Measure ι)))) :
    (prodCountCompCompₗ μ ν ι A).toContinuousLinearMap =
      (prodCountEquiv (p := 2) 𝕜 𝕜 μ ι :
          Lp 𝕜 2 (μ.prod (Measure.count : Measure ι)) →L[𝕜] PiLp 2 fun _ : ι ↦ Lp 𝕜 2 μ) ∘L
        A.toContinuousLinearMap ∘L
        ((prodCountEquiv (p := 2) 𝕜 𝕜 ν ι).symm :
          (PiLp 2 fun _ : ι ↦ Lp 𝕜 2 ν) →L[𝕜] Lp 𝕜 2 (ν.prod (Measure.count : Measure ι))) :=
  toContinuousLinearMap_compCompₗ _ _ A

/-- The change of variables `B ↦ U_μ⁻¹ B U_ν` undoes `TauCeti.SchattenClass.prodCountCompCompₗ`. -/
@[simp]
theorem compCompₗ_symm_prodCountCompCompₗ
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)))
      (Lp 𝕜 2 (μ.prod (Measure.count : Measure ι)))) :
    compCompₗ
      ((prodCountEquiv (p := 2) 𝕜 𝕜 μ ι).toContinuousLinearEquiv.symm :
        (PiLp 2 fun _ : ι ↦ Lp 𝕜 2 μ) →L[𝕜] Lp 𝕜 2 (μ.prod (Measure.count : Measure ι)))
      (prodCountEquiv (p := 2) 𝕜 𝕜 ν ι :
        Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)) →L[𝕜] PiLp 2 fun _ : ι ↦ Lp 𝕜 2 ν)
      (prodCountCompCompₗ μ ν ι A) = A :=
  OperatorGauge.Carrier.ext <| by ext x; simp [prodCountCompCompₗ]

/-- `TauCeti.SchattenClass.prodCountCompCompₗ` undoes the change of variables `B ↦ U_μ⁻¹ B U_ν`. -/
@[simp]
theorem prodCountCompCompₗ_compCompₗ_symm
    (B : SchattenClass 𝕜 2 (PiLp 2 fun _ : ι ↦ Lp 𝕜 2 ν) (PiLp 2 fun _ : ι ↦ Lp 𝕜 2 μ)) :
    prodCountCompCompₗ μ ν ι (compCompₗ
      ((prodCountEquiv (p := 2) 𝕜 𝕜 μ ι).toContinuousLinearEquiv.symm :
        (PiLp 2 fun _ : ι ↦ Lp 𝕜 2 μ) →L[𝕜] Lp 𝕜 2 (μ.prod (Measure.count : Measure ι)))
      (prodCountEquiv (p := 2) 𝕜 𝕜 ν ι :
        Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)) →L[𝕜] PiLp 2 fun _ : ι ↦ Lp 𝕜 2 ν) B) = B :=
  OperatorGauge.Carrier.ext <| by ext x; simp [prodCountCompCompₗ]

/-- The unitary change of variables `A ↦ U_μ A U_ν⁻¹` preserves the Schatten gauge. -/
theorem schattenGauge_prodCountCompCompₗ (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)))
      (Lp 𝕜 2 (μ.prod (Measure.count : Measure ι)))) :
    schattenGauge p (prodCountCompCompₗ μ ν ι A).toContinuousLinearMap =
      schattenGauge p A.toContinuousLinearMap := by
  rw [toContinuousLinearMap_prodCountCompCompₗ, schattenGauge_linearIsometryEquiv_comp_comp_symm]

variable {μ ν ι} [DecidableEq ι]

/-- **The kernel of a block.** The `(i, j)` block of `U_μ A U_ν⁻¹` has kernel
`(x, y) ↦ k_A((x, i), (y, j))`. -/
theorem kernel_block_prodCountCompCompₗ
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)))
      (Lp 𝕜 2 (μ.prod (Measure.count : Measure ι)))) (i j : ι) :
    kernel (block i j (prodCountCompCompₗ μ ν ι A)) =ᵐ[μ.prod ν]
      fun q ↦ kernel A ((q.1, i), (q.2, j)) := by
  set Uμ := prodCountEquiv (p := 2) 𝕜 𝕜 μ ι
  set Uν := prodCountEquiv (p := 2) 𝕜 𝕜 ν ι
  have hle : (μ.prod ν).map (Prod.map (fun x ↦ (x, i)) fun y ↦ (y, j)) ≤
      (μ.prod (Measure.count : Measure ι)).prod (ν.prod (Measure.count : Measure ι)) := by
    rw [← Measure.map_prod_map μ ν measurable_prodMk_right measurable_prodMk_right]
    exact Measure.prod_mono (Measure.map_prodMk_right_le_prod_count μ i)
      (Measure.map_prodMk_right_le_prod_count ν j)
  have hmem : MemLp (fun q : α × β ↦ kernel A ((q.1, i), (q.2, j))) 2 (μ.prod ν) :=
    ((measurableEmbedding_prod_mk_right i).prodMap
      (measurableEmbedding_prod_mk_right j)).memLp_map_measure_iff.1
      ((Lp.memLp (kernel A)).mono_measure hle)
  refine kernel_ae_eq_of_isKernelOperatorL2 hmem <| isKernelOperatorL2_def.2 fun g ↦ ?_
  set h := Uν.symm (PiLp.single 2 j g)
  have hh : (h : β × ι → 𝕜) =ᵐ[ν.prod Measure.count] fun w ↦ if w.2 = j then g w.1 else 0 := by
    refine (coeFn_prodCountEquiv_symm _).trans (ae_prod_count_iff.2 fun j' ↦ ?_)
    rcases eq_or_ne j' j with rfl | hj
    · simp
    · filter_upwards [Lp.coeFn_zero 𝕜 2 ν] with y hy
      simpa [hj] using hy
  have hint (x : α) : ∫ w, kernel A ((x, i), w) * h w ∂(ν.prod Measure.count) =
      ∫ y, kernel A ((x, i), (y, j)) * g y ∂ν := by
    have hs : MeasurableSet (Set.univ ×ˢ {j} : Set (β × ι)) :=
      MeasurableSet.univ.prod (measurableSet_singleton j)
    have hind : (fun w ↦ kernel A ((x, i), w) * if w.2 = j then g w.1 else 0) =
        (Set.univ ×ˢ {j}).indicator fun w ↦ kernel A ((x, i), w) * g w.1 := by
      ext w
      by_cases hwj : w.2 = j <;> simp [hwj]
    rw [integral_congr_ae (hh.mono fun w hw ↦ by rw [hw]), hind, integral_indicator hs,
      Measure.restrict_prod_count_univ_prod_singleton,
      (measurableEmbedding_prod_mk_right j).integral_map]
  have hblock : (block i j (prodCountCompCompₗ μ ν ι A)).toContinuousLinearMap g =
      Uμ (A.toContinuousLinearMap h) i := by
    simp [prodCountCompCompₗ, ContinuousLinearMap.piLpEntry_apply, h, Uμ, Uν]
  rw [hblock]
  filter_upwards [coeFn_prodCountEquiv_apply (𝕜 := 𝕜) (A.toContinuousLinearMap h) i,
    (quasiMeasurePreserving_prodMk_right_count μ i).ae_eq_comp
      (isKernelOperatorL2_def.1 (isKernelOperatorL2_kernel A) h)]
    with x h₁ h₂
  rw [h₁, ← hint]
  exact h₂

end SchattenClass

end TauCeti

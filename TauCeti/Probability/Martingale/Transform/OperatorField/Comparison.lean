/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
import TauCeti.Probability.Martingale.OnCover.Stopping
import TauCeti.Probability.Martingale.Transform.Boundedness
import TauCeti.Probability.Martingale.Transform.Maximal.ConjugateFactor
import TauCeti.Probability.Martingale.Transform.OperatorField.FiniteTestDuality

/-!
# Comparison of strong transform bounds through adjoints

Let `ℱ` be a filtration indexed by `ℤ` with σ-finite levels, and let `T` be the operator-valued
martingale transform `T f = z (f a) + ∑_{a < j ≤ b} v j (f j - f (j - 1))`
(`TauCeti.martingaleTransform`), with the orbits of `z` measurable for the tail σ-algebra and
those of each `v j` at time `j - 1`. Suppose that `T` satisfies the strong bound
`‖T g‖_q ≤ K ‖g b'‖_q` on every finite test `g` on a window `[a', b']`, for one exponent
`1 < q < ∞`. This file bounds `T` at every other exponent `1 < p < ∞`, for every martingale on a
cover `f` that is almost everywhere constant up to the starting time, with `f b ∈ Lᵖ`, by the
smaller of two factors:

* the direct factor `113 p (1 + p / q) p'`, where `p' = p / (p - 1)`: the strong bound is a weak
  Hardy bound, which extrapolates to the maximal transform at `p` by
  `MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_eLpNorm_terminal_of_weak_hardy`;
* the same factor at the conjugate exponents `p', q'`, obtained from the transform `T*` with the
  pointwise adjoint coefficients `ℓ ↦ ℓ ∘ z` and `ℓ ↦ ℓ ∘ v j`. The bound passes to `T*` at `q'`
  (`TauCeti.eLpNorm_martingaleTransform_adjoint_le_of_finiteTest_bound`), extrapolates to `p'`,
  and returns to `T` at `p` by duality
  (`TauCeti.eLpNorm_martingaleTransform_le_of_adjoint_finiteTest_bound`).

The second route needs the adjoint coefficients to be predictable, on each functional, and the
orbits of the coefficients to obey essential bounds. The minimum of the two factors is at most
`226 p p'` (`TauCeti.min_extrapolation_constants_le`), which bounds the `Lᵖ` operator norm of `T`
by `226 p p'` times its `L^q` operator norm, uniformly in the window and the Banach spaces.

On finite binary filtrations the coefficients can be replaced by ones with predictable adjoints,
and the binary estimate gives the factor `8 (3 e + 1) (p / q + p' / q')` instead
(`TauCeti.BinaryFiltrationThrough.eLpNorm_martingaleTransform_le`).

## Main results

* `TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le_min_of_predictable_adjoint`: the bound
  at `p` by the minimum of the direct and the adjoint factors.
* `TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le_of_predictable_adjoint`: the bound at
  `p` with the factor `226 p p'`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 3.5.4, pp. 223–226 and 232–234.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {K : ℝ≥0}

/-- **The direct factor.** A strong bound `K` at `1 ≤ q < ∞` on finite tests gives
`‖T f‖_p ≤ 113 p (1 + p / q) p' K ‖f b‖_p` for every martingale on a cover `f` almost everywhere
constant up to time `a ≤ b`, with `f b ∈ Lᵖ`, `1 < p < ∞`. -/
private theorem MartingaleOnCover.eLpNorm_martingaleTransform_le_of_finiteTest_bound
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x) {q : ℝ} (hq : 1 ≤ q)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal q) μ →
      eLpNorm (martingaleTransform z v a g b) (.ofReal q) μ ≤ K * eLpNorm (g b) (.ofReal q) μ)
    {p : ℝ} (hp : 1 < p) {a b : ℤ} (hab : a ≤ b) {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) (hfp : MemLp (f b) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v a f b) (.ofReal p) μ ≤
      ENNReal.ofReal (113 * p * (1 + p / q) * (p / (p - 1))) * K *
        eLpNorm (f b) (.ofReal p) μ := by
  -- The strong bound is a weak Hardy bound.
  have hweak : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal q) μ →
      eLorentzNorm (martingaleTransform z v a g b) (.ofReal q) ∞ μ ≤
        K * eLpNorm (runningMax g b) (.ofReal q) μ := fun a b hab g hg hga hgb hgq ↦
    eLorentzNorm_top_le_eLpNorm.trans ((hK hab hg hga hgb hgq).trans (by
      gcongr
      exact eLpNorm_le_eLpNorm_runningMax le_rfl hgq.aestronglyMeasurable))
  -- Stop `f` at time `b`, which does not change its transform up to time `b`.
  have hf' := hf.min_const b
  have h := (hf'.eLpNorm_martingaleTransform_le_eLpNorm_iSup hz hv hab _).trans
    (hf'.eLpNorm_iSup_eNorm_martingaleTransform_le_eLpNorm_terminal_of_weak_hardy
      (ENNReal.one_le_ofReal.2 hq) ENNReal.ofReal_ne_top hp hz hv hweak hab
      (fun j hj ↦ by simpa [min_eq_left (hj.trans hab), min_eq_left hab] using hfa j hj)
      (fun j hj ↦ .of_eq (by simp [min_eq_right hj])) (by simpa using hfp))
  have heq : martingaleTransform z v a (fun n ↦ f (min n b)) b =ᵐ[μ]
      martingaleTransform z v a f b :=
    martingaleTransform_congr_ae (.of_eq (by simp [min_eq_left hab]))
      fun j hj ↦ .of_eq (by simp [min_eq_left (mem_Ioc.1 hj).2])
  simpa [eLpNorm_congr_ae heq, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using h

/-- **The adjoint factor.** If the coefficients have predictable adjoints and essentially bounded
orbits, a strong bound `K` at `1 < q < ∞` on finite tests gives
`‖T f‖_p ≤ 113 p' (1 + p' / q') p K ‖f b‖_p` for every martingale on a cover `f` almost
everywhere constant up to time `a ≤ b`, with `f b ∈ Lᵖ`, `1 < p < ∞`. -/
private theorem MartingaleOnCover.eLpNorm_martingaleTransform_le_of_finiteTest_bound_adjoint
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hz' : ∀ l : StrongDual ℝ Y, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ l.comp (z ω))
    (hv' : ∀ j (l : StrongDual ℝ Y), StronglyMeasurable[ℱ (j - 1)] fun ω ↦ l.comp (v j ω))
    {q : ℝ} (hq : 1 < q)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal q) μ →
      eLpNorm (martingaleTransform z v a g b) (.ofReal q) μ ≤ K * eLpNorm (g b) (.ofReal q) μ)
    {p : ℝ} (hp : 1 < p) {a b : ℤ} (hab : a ≤ b) {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) (hfp : MemLp (f b) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v a f b) (.ofReal p) μ ≤
      ENNReal.ofReal (113 * (p / (p - 1)) * (1 + (p / (p - 1)) / (q / (q - 1))) * p) * K *
        eLpNorm (f b) (.ofReal p) μ := by
  have hpc : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqc : q.HolderConjugate (q / (q - 1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have := hpc.ennrealOfReal
  have := hqc.ennrealOfReal
  -- The strong bound `K` passes to the adjoint transform at `q'` ...
  have hK' : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) →
      MemLp (g b) (.ofReal (q / (q - 1))) μ →
      eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) (.ofReal (q / (q - 1))) μ ≤
        K * eLpNorm (g b) (.ofReal (q / (q - 1))) μ := fun a' b' hab' g hg hga _ hgq ↦
    eLpNorm_martingaleTransform_adjoint_le_of_finiteTest_bound (ENNReal.one_lt_ofReal.2 hq)
      ENNReal.ofReal_ne_top hz hzC hv hvC (fun l ↦ (hz' l).mono (iInf_le _ a'))
      (fun j _ l ↦ (hv' j l).mono (ℱ.mono (by omega))) hK hg hab' (fun j hj ↦ .of_eq (hga j hj))
      hgq
  -- ... which extrapolates to `p'` ...
  set c := 113 * (p / (p - 1)) * (1 + (p / (p - 1)) / (q / (q - 1))) * p
  have hp' : 1 < p / (p - 1) := hpc.symm.lt
  have hconj : p / (p - 1) / (p / (p - 1) - 1) = p := by
    have : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hK'' : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) →
      MemLp (g b) (.ofReal (p / (p - 1))) μ →
      eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) (.ofReal (p / (p - 1))) μ ≤
        (c.toNNReal * K : ℝ≥0) * eLpNorm (g b) (.ofReal (p / (p - 1))) μ :=
    fun a' b' hab' g hg hga _ hgp ↦ by
      have h := hg.eLpNorm_martingaleTransform_le_of_finiteTest_bound hz' (fun j l ↦ hv' j l)
        hqc.symm.lt.le hK' hp' hab' (fun j hj ↦ .of_eq (hga j hj)) hgp
      rwa [hconj] at h
  -- ... and returns to `p` by duality.
  have h := eLpNorm_martingaleTransform_le_of_adjoint_finiteTest_bound (p := .ofReal p)
    (q := .ofReal (p / (p - 1))) (ENNReal.one_lt_ofReal.2 hp') ENNReal.ofReal_ne_top hz hzC hv
    hvC hK'' hf hab hfa hfp
  rwa [ENNReal.coe_mul] at h

/-- **Comparison of strong transform bounds, minimum form.** Let the orbits of `z` be measurable
for the tail σ-algebra and those of each `v j` at time `j - 1`, with essential bounds
`‖z ω x‖ ≤ C ‖x‖` and `‖v j ω x‖ ≤ C_j ‖x‖`, and let the pointwise adjoint coefficients
`ℓ ↦ ℓ ∘ z` and `ℓ ↦ ℓ ∘ v j` have orbits measurable for the tail σ-algebra and at time `j - 1`.
Let `1 < p, q < ∞`. If the transform satisfies the strong bound `‖T g‖_q ≤ K ‖g b'‖_q` on every
finite test `g` on a window `[a', b']`, then every martingale on a cover `f` almost everywhere
constant up to a time `a`, with `f b ∈ Lᵖ`, satisfies `‖T f‖_p ≤ c K ‖f b‖_p` for the
transform `T f = z (f a) + ∑_{a < j ≤ b} v j (f j - f (j - 1))`, where `c` is the minimum of the
direct factor `113 p (1 + p / q) p'` and the same factor at the conjugate exponents
`p' = p / (p - 1)` and `q' = q / (q - 1)`, whose Doob factor is `p'' = p`. -/
theorem MartingaleOnCover.eLpNorm_martingaleTransform_le_min_of_predictable_adjoint
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hz' : ∀ l : StrongDual ℝ Y, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ l.comp (z ω))
    (hv' : ∀ j (l : StrongDual ℝ Y), StronglyMeasurable[ℱ (j - 1)] fun ω ↦ l.comp (v j ω))
    {q : ℝ} (hq : 1 < q)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal q) μ →
      eLpNorm (martingaleTransform z v a g b) (.ofReal q) μ ≤ K * eLpNorm (g b) (.ofReal q) μ)
    {p : ℝ} (hp : 1 < p) {a b : ℤ} {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) (hfp : MemLp (f b) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v a f b) (.ofReal p) μ ≤
      ENNReal.ofReal (min (113 * p * (1 + p / q) * (p / (p - 1)))
        (113 * (p / (p - 1)) * (1 + (p / (p - 1)) / (q / (q - 1))) * p)) * K *
        eLpNorm (f b) (.ofReal p) μ := by
  -- The transform at time `b < a` is `z (f a) = z (f b)`, so the start can be moved to `min a b`.
  have heq : martingaleTransform z v a f b =ᵐ[μ] martingaleTransform z v (min a b) f b := by
    rcases le_total a b with hab | hba
    · exact .of_eq (by rw [min_eq_left hab])
    filter_upwards [hfa b hba] with ω hω
    simp [martingaleTransform_apply, Ioc_eq_empty_of_le hba, min_eq_right hba, hω]
  have hfa' (j : ℤ) (hj : j ≤ min a b) : f j =ᵐ[μ] f (min a b) :=
    (hfa j (hj.trans (min_le_left a b))).trans (hfa _ (min_le_left a b)).symm
  rw [eLpNorm_congr_ae heq]
  exact min_rec' (fun c ↦ eLpNorm (martingaleTransform z v (min a b) f b) (.ofReal p) μ ≤
      ENNReal.ofReal c * K * eLpNorm (f b) (.ofReal p) μ)
    (hf.eLpNorm_martingaleTransform_le_of_finiteTest_bound hz hv hq.le hK hp (min_le_right a b) hfa'
      hfp)
    (hf.eLpNorm_martingaleTransform_le_of_finiteTest_bound_adjoint hz hzC hv hvC hz' hv' hq hK hp
      (min_le_right a b) hfa' hfp)

/-- **Comparison of strong transform bounds through adjoints.** Let the orbits of `z` be
measurable for the tail σ-algebra and those of each `v j` at time `j - 1`, with essential bounds
`‖z ω x‖ ≤ C ‖x‖` and `‖v j ω x‖ ≤ C_j ‖x‖`, and let the pointwise adjoint coefficients
`ℓ ↦ ℓ ∘ z` and `ℓ ↦ ℓ ∘ v j` have orbits measurable for the tail σ-algebra and at time `j - 1`.
Let `1 < p, q < ∞`. If the transform satisfies the strong bound `‖T g‖_q ≤ K ‖g b'‖_q` on every
finite test `g` on a window `[a', b']`, then every martingale on a cover `f` almost everywhere
constant up to a time `a`, with `f b ∈ Lᵖ`, satisfies `‖T f‖_p ≤ 226 p p' K ‖f b‖_p` for the
transform `T f = z (f a) + ∑_{a < j ≤ b} v j (f j - f (j - 1))`, where `p' = p / (p - 1)`. The
coefficient `226` does not depend on `p`, `q`, the window, the filtration or the Banach spaces. -/
theorem MartingaleOnCover.eLpNorm_martingaleTransform_le_of_predictable_adjoint
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hz' : ∀ l : StrongDual ℝ Y, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ l.comp (z ω))
    (hv' : ∀ j (l : StrongDual ℝ Y), StronglyMeasurable[ℱ (j - 1)] fun ω ↦ l.comp (v j ω))
    {q : ℝ} (hq : 1 < q)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal q) μ →
      eLpNorm (martingaleTransform z v a g b) (.ofReal q) μ ≤ K * eLpNorm (g b) (.ofReal q) μ)
    {p : ℝ} (hp : 1 < p) {a b : ℤ} {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) (hfp : MemLp (f b) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v a f b) (.ofReal p) μ ≤
      ENNReal.ofReal (226 * p * (p / (p - 1))) * K * eLpNorm (f b) (.ofReal p) μ :=
  (hf.eLpNorm_martingaleTransform_le_min_of_predictable_adjoint hz hzC hv hvC hz' hv' hq hK hp hfa
    hfp).trans <| by
    gcongr
    exact min_extrapolation_constants_le hp hq

end TauCeti

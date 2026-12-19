/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.HalfAngle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign

/-!
# Cotlar's identity and the doubling of exponents for the periodic Hilbert transform

For a mean-zero trigonometric polynomial `f`, the polynomial `f + i H f` has only positive
frequencies, and products of such polynomials again have only positive frequencies. For
mean-zero `f` and `g` this gives **Cotlar's identity**

`B (H f) (H g) = B f g + H (B (H f) g + B f (H g))`

for every continuous sesquilinear pairing `B`
(`ContinuousLinearMap.apply_periodicHilbertSum_eq_add_periodicHilbertSum`). On frequencies it
is the symbol identity `σ m σ n = 1 + σ (m + n) (σ m + σ n)` for `m, n ≠ 0`
(`Int.periodicHilbertSymbol_mul_periodicHilbertSymbol`).

Suppose `‖B x y‖ ≤ ‖x‖ ‖y‖` and `‖x‖² ≤ ‖B x x‖`. Taking `g = f`, Hölder's inequality turns
the identity into `‖H f‖₂ₚ² ≤ ‖f‖₂ₚ² + 2 h ‖f‖₂ₚ ‖H f‖₂ₚ`, where `h` bounds the Hilbert
transform on mean-zero `Z`-valued polynomials in `Lᵖ`. Solving the quadratic inequality gives
the bound `h + √(h² + 1)` on mean-zero `X`-valued polynomials in `L²ᵖ`
(`ContinuousLinearMap.eLpNorm_periodicHilbertSum_two_mul_le`). This is Cotlar's doubling
recursion. Both conditions hold for the inner product of a Hilbert space, with values in `ℂ`,
and, by Hölder's inequality for Schatten norms, for `(x, y) ↦ x⋆ y` from `S²ᵖ` to `Sᵖ`.

With the inner product the recursion starts at `L²`, where the transform is an isometry on
mean-zero polynomials (`TauCeti.eLpNorm_periodicHilbertSum_two_eq`). Since
`cot (x / 2) = cot x + √(cot² x + 1)`, it yields the bound `cot (π / 2ⁿ⁺¹)` on mean-zero
polynomials with values in a complex inner product space, in `L^{2ⁿ}`
(`TauCeti.eLpNorm_periodicHilbertSum_two_pow_le_cot`). Pichorides showed that `cot (π / 2p)`
is the optimal constant on scalar `Lᵖ` for `p ≥ 2`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.4.
* M. Cotlar, *A unified theory of Hilbert transforms and ergodic theorems*,
  Rev. Mat. Cuyana 1 (1955), 105–167.
* S. K. Pichorides, *On the best values of the constants in the theorems of M. Riesz,
  Zygmund and Kolmogorov*, Studia Math. 44 (1972), 165–179.
-/

public noncomputable section

open MeasureTheory
open AddCircle (haarAddCircle)
open Int (periodicHilbertSymbol)
open Finset (periodicHilbertSum periodicHilbertSum_def)
open scoped ENNReal NNReal Pointwise

namespace Int

/-- The symbol form of **Cotlar's identity**: for nonzero frequencies,
`σ m σ n = 1 + σ (m + n) (σ m + σ n)` for the periodic Hilbert symbol `σ`. -/
theorem periodicHilbertSymbol_mul_periodicHilbertSymbol {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    periodicHilbertSymbol m * periodicHilbertSymbol n =
      1 + periodicHilbertSymbol (m + n) * (periodicHilbertSymbol m + periodicHilbertSymbol n) := by
  rcases hm.lt_or_gt with hm | hm <;> rcases hn.lt_or_gt with hn | hn <;>
    rcases lt_trichotomy (m + n) 0 with hmn | hmn | hmn <;>
    first
    | omega
    | simp [periodicHilbertSymbol_of_neg, periodicHilbertSymbol_of_pos, hm, hn, hmn,
        Complex.ext_iff]

end Int

namespace TauCeti

variable {Z : Type*} [AddCommMonoid Z] [Module ℂ Z]

/-- A double sum weighted by frequency differences, regrouped by frequency. -/
private theorem sum_sum_smul_eq_sum_sub (s t : Finset ℤ) (c : ℤ → ℂ) (w : ℤ → ℤ → Z) :
    ∑ m ∈ s, ∑ n ∈ t, c (n - m) • w m n =
      ∑ k ∈ t - s, c k • ∑ m ∈ s, ∑ n ∈ t, if n - m = k then w m n else 0 := by
  symm
  simp_rw [Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.sum_ite_eq, ite_eq_left_iff.2 fun h ↦ (h (Finset.sub_mem_sub hn hm)).elim]

end TauCeti

namespace ContinuousLinearMap

variable {T : ℝ} {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A sesquilinear pairing of two trigonometric polynomials, expanded as a double sum over
frequency differences. -/
private theorem apply_sum_fourier_smul (B : X →L⋆[ℂ] Y →L[ℂ] Z) (s t : Finset ℤ)
    (a : ℤ → X) (b : ℤ → Y) (x : AddCircle T) :
    B (∑ m ∈ s, AddCircle.fourier m x • a m) (∑ n ∈ t, AddCircle.fourier n x • b n) =
      ∑ m ∈ s, ∑ n ∈ t, AddCircle.fourier (n - m) x • B (a m) (b n) := by
  simp only [map_sum, sum_apply, map_smulₛₗ, smul_apply, Finset.smul_sum, smul_smul,
    RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sub_eq_neg_add, AddCircle.fourier_add, AddCircle.fourier_neg, mul_comm]

/-- The Fourier coefficients of `B (H f) g + B f (H g)`, indexed by the frequency
differences. -/
private def cotlarCoeff (B : X →L⋆[ℂ] Y →L[ℂ] Z) (s t : Finset ℤ) (a : ℤ → X) (b : ℤ → Y)
    (k : ℤ) : Z :=
  ∑ m ∈ s, ∑ n ∈ t, if n - m = k then
    (periodicHilbertSymbol n - periodicHilbertSymbol m) • B (a m) (b n) else 0

/-- The product `B (H f) g + B f (H g)` is the trigonometric polynomial with coefficients
`cotlarCoeff`. -/
private theorem apply_periodicHilbertSum_add_apply_periodicHilbertSum
    (B : X →L⋆[ℂ] Y →L[ℂ] Z) (s t : Finset ℤ) (a : ℤ → X) (b : ℤ → Y) (x : AddCircle T) :
    B (periodicHilbertSum s a x) (∑ n ∈ t, AddCircle.fourier n x • b n) +
        B (∑ m ∈ s, AddCircle.fourier m x • a m) (periodicHilbertSum t b x) =
      ∑ k ∈ t - s, AddCircle.fourier k x • cotlarCoeff B s t a b k := by
  simp only [cotlarCoeff]
  rw [← TauCeti.sum_sum_smul_eq_sum_sub, periodicHilbertSum_def, periodicHilbertSum_def]
  simp only [apply_sum_fourier_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [map_smulₛₗ, smul_apply, Int.conj_periodicHilbertSymbol, RingHom.id_apply]
  module

/-- The paired polynomial `B (H f) g + B f (H g)` has mean zero. -/
private theorem cotlarCoeff_zero (B : X →L⋆[ℂ] Y →L[ℂ] Z) (s t : Finset ℤ) (a : ℤ → X)
    (b : ℤ → Y) : cotlarCoeff B s t a b 0 = 0 := by
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
  split_ifs with h
  · rw [sub_eq_zero.mp h, sub_self, zero_smul]
  · rfl

/-- Cotlar's identity with the product polynomial given by its coefficients `cotlarCoeff`. -/
private theorem apply_periodicHilbertSum_eq_add_periodicHilbertSum_cotlarCoeff
    (B : X →L⋆[ℂ] Y →L[ℂ] Z) (s t : Finset ℤ) {a : ℤ → X} {b : ℤ → Y} (ha : a 0 = 0)
    (hb : b 0 = 0) (x : AddCircle T) :
    B (periodicHilbertSum s a x) (periodicHilbertSum t b x) =
      B (∑ m ∈ s, AddCircle.fourier m x • a m) (∑ n ∈ t, AddCircle.fourier n x • b n) +
        periodicHilbertSum (t - s) (cotlarCoeff B s t a b) x := by
  have hH : periodicHilbertSum (t - s) (cotlarCoeff B s t a b) x =
      ∑ m ∈ s, ∑ n ∈ t, (AddCircle.fourier (n - m) x * periodicHilbertSymbol (n - m)) •
        (periodicHilbertSymbol n - periodicHilbertSymbol m) • B (a m) (b n) := by
    rw [TauCeti.sum_sum_smul_eq_sum_sub s t
      (fun k ↦ AddCircle.fourier k x * periodicHilbertSymbol k)
      (fun m n ↦ (periodicHilbertSymbol n - periodicHilbertSymbol m) • B (a m) (b n)),
      periodicHilbertSum_def]
    simp only [smul_smul, cotlarCoeff]
  rw [hH, periodicHilbertSum_def, periodicHilbertSum_def]
  simp only [apply_sum_fourier_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp [ha]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hb]
  have hσ := Int.periodicHilbertSymbol_mul_periodicHilbertSymbol (neg_ne_zero.2 hm) hn
  simp only [Int.periodicHilbertSymbol_neg, neg_add_eq_sub] at hσ
  simp only [map_smulₛₗ, smul_apply, Int.conj_periodicHilbertSymbol, smul_smul,
    RingHom.id_apply]
  rw [← add_smul]
  congr 1
  linear_combination AddCircle.fourier (n - m) x * hσ

/-- **Cotlar's identity** for a sesquilinear pairing `B` of two mean-zero trigonometric
polynomials `f = ∑ a m e_m` and `g = ∑ b n e_n`:
`B (H f) (H g) = B f g + H (B (H f) g + B f (H g))`, where `H` is the periodic Hilbert
transform. The product polynomial on the right is synthesized from its Fourier coefficients on
the frequency differences `t - s`. -/
theorem apply_periodicHilbertSum_eq_add_periodicHilbertSum [Fact (0 < T)] [CompleteSpace Z]
    (B : X →L⋆[ℂ] Y →L[ℂ] Z) (s t : Finset ℤ) {a : ℤ → X} {b : ℤ → Y} (ha : a 0 = 0)
    (hb : b 0 = 0) (x : AddCircle T) :
    B (periodicHilbertSum s a x) (periodicHilbertSum t b x) =
      B (∑ m ∈ s, AddCircle.fourier m x • a m) (∑ n ∈ t, AddCircle.fourier n x • b n) +
        periodicHilbertSum (t - s) (AddCircle.fourierCoeff fun y : AddCircle T ↦
          B (periodicHilbertSum s a y) (∑ n ∈ t, AddCircle.fourier n y • b n) +
            B (∑ m ∈ s, AddCircle.fourier m y • a m) (periodicHilbertSum t b y)) x := by
  have hcoeff : AddCircle.fourierCoeff (fun y : AddCircle T ↦
      B (periodicHilbertSum s a y) (∑ n ∈ t, AddCircle.fourier n y • b n) +
        B (∑ m ∈ s, AddCircle.fourier m y • a m) (periodicHilbertSum t b y)) =
      (↑(t - s) : Set ℤ).indicator (cotlarCoeff B s t a b) := by
    simp only [apply_periodicHilbertSum_add_apply_periodicHilbertSum]
    exact TauCeti.fourierCoeff_sum_fourier_smul _ _
  rw [apply_periodicHilbertSum_eq_add_periodicHilbertSum_cotlarCoeff B s t ha hb x, hcoeff,
    periodicHilbertSum_def, periodicHilbertSum_def]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by rw [Set.indicator_of_mem (Finset.mem_coe.2 hk)]

section Doubling

variable [Fact (0 < T)]

/-- Hölder's inequality for a contractive sesquilinear pairing of continuous functions, from
`L²ᵖ × L²ᵖ` to `Lᵖ`. -/
private theorem eLpNorm_apply_le (B : X →L⋆[ℂ] Y →L[ℂ] Z) (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖)
    (p : ℝ≥0∞) {u : AddCircle T → X} {v : AddCircle T → Y} (hu : Continuous u)
    (hv : Continuous v) :
    eLpNorm (fun y ↦ B (u y) (v y)) p haarAddCircle ≤
      eLpNorm u (2 * p) haarAddCircle * eLpNorm v (2 * p) haarAddCircle := by
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  simpa only [one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun x y ↦ B x y) 1
    (fun _ _ ↦ ((B.continuous.comp hu).clm_apply hv).aestronglyMeasurable)
    hu.aestronglyMeasurable hv.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [one_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hB _ _))

/-- The quadratic inequality behind Cotlar's doubling: with `F` a mean-zero polynomial and
`G = H F`, `‖G‖₂ₚ² ≤ ‖F‖₂ₚ² + 2 h ‖F‖₂ₚ ‖G‖₂ₚ`. -/
private theorem sq_eLpNorm_periodicHilbertSum_le (B : X →L⋆[ℂ] X →L[ℂ] Z)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (hBsq : ∀ x, ‖x‖ ^ 2 ≤ ‖B x x‖) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {h : ℝ≥0}
    (hZ : ∀ (s : Finset ℤ) (c : ℤ → Z), c 0 = 0 →
      eLpNorm (periodicHilbertSum (T := T) s c) p haarAddCircle ≤
        h * eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) p haarAddCircle)
    {s : Finset ℤ} {c : ℤ → X} (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 * p) haarAddCircle ^ 2 ≤
      eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 * p)
          haarAddCircle ^ 2 +
        2 * h * eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 * p)
          haarAddCircle * eLpNorm (periodicHilbertSum (T := T) s c) (2 * p) haarAddCircle := by
  set F : AddCircle T → X := fun x ↦ ∑ n ∈ s, AddCircle.fourier n x • c n
  set G := periodicHilbertSum (T := T) s c
  have hF : Continuous F := TauCeti.continuous_sum_fourier_smul s c
  have hG : Continuous G := Finset.continuous_periodicHilbertSum s c
  -- The product `B G F + B F G` is a mean-zero polynomial with coefficients `cotlarCoeff`.
  have hHg := hZ (s - s) (cotlarCoeff B s s c c) (cotlarCoeff_zero B s s c c)
  rw [show (fun y : AddCircle T ↦ ∑ k ∈ s - s, AddCircle.fourier k y • cotlarCoeff B s s c c k) =
      fun y ↦ B (G y) (F y) + B (F y) (G y) from
    funext fun y ↦ (apply_periodicHilbertSum_add_apply_periodicHilbertSum B s s c c y).symm]
    at hHg
  have hcot (y : AddCircle T) : B (G y) (G y) = B (F y) (F y) +
      periodicHilbertSum (s - s) (cotlarCoeff B s s c c) y :=
    apply_periodicHilbertSum_eq_add_periodicHilbertSum_cotlarCoeff B s s hc hc y
  calc eLpNorm G (2 * p) haarAddCircle ^ 2
      = eLpNorm (fun y ↦ ‖G y‖ ^ 2) p haarAddCircle := by
        have := eLpNorm_norm_rpow (p := p) (μ := haarAddCircle) G hG.aestronglyMeasurable two_pos
        simp only [Real.rpow_two, ENNReal.rpow_two, ENNReal.ofReal_ofNat] at this
        rw [this, mul_comm]
    _ ≤ eLpNorm (fun y ↦ B (G y) (G y)) p haarAddCircle :=
        eLpNorm_mono (by fun_prop) fun y ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact hBsq _
    _ ≤ eLpNorm (fun y ↦ B (F y) (F y)) p haarAddCircle +
          eLpNorm (periodicHilbertSum (s - s) (cotlarCoeff B s s c c)) p haarAddCircle := by
        simp only [hcot]
        exact eLpNorm_add_le (f := fun y ↦ B (F y) (F y))
          (g := periodicHilbertSum (s - s) (cotlarCoeff B s s c c)) hp
    _ ≤ eLpNorm F (2 * p) haarAddCircle * eLpNorm F (2 * p) haarAddCircle +
          h * (eLpNorm G (2 * p) haarAddCircle * eLpNorm F (2 * p) haarAddCircle +
            eLpNorm F (2 * p) haarAddCircle * eLpNorm G (2 * p) haarAddCircle) := by
        gcongr
        · exact eLpNorm_apply_le B hB p hF hF
        · refine hHg.trans (mul_le_mul_right ((eLpNorm_add_le (f := fun y ↦ B (G y) (F y))
            (g := fun y ↦ B (F y) (G y)) hp).trans ?_) _)
          exact add_le_add (eLpNorm_apply_le B hB p hG hF) (eLpNorm_apply_le B hB p hF hG)
    _ = _ := by ring

/-- **Cotlar's doubling recursion.** Let `B` be a sesquilinear pairing with
`‖B x y‖ ≤ ‖x‖ ‖y‖` and `‖x‖² ≤ ‖B x x‖`. If the periodic Hilbert transform is bounded by `h`
on mean-zero `Z`-valued trigonometric polynomials in `Lᵖ`, then it is bounded by
`h + √(h² + 1)` on mean-zero `X`-valued trigonometric polynomials in `L²ᵖ`. -/
theorem eLpNorm_periodicHilbertSum_two_mul_le (B : X →L⋆[ℂ] X →L[ℂ] Z)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (hBsq : ∀ x, ‖x‖ ^ 2 ≤ ‖B x x‖) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {h : ℝ≥0}
    (hZ : ∀ (s : Finset ℤ) (c : ℤ → Z), c 0 = 0 →
      eLpNorm (periodicHilbertSum (T := T) s c) p haarAddCircle ≤
        h * eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) p haarAddCircle)
    {s : Finset ℤ} {c : ℤ → X} (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 * p) haarAddCircle ≤
      (h + NNReal.sqrt (h ^ 2 + 1) : ℝ≥0) *
        eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 * p)
          haarAddCircle := by
  have hq := sq_eLpNorm_periodicHilbertSum_le B hB hBsq hp hZ (s := s) hc
  have hx : eLpNorm (periodicHilbertSum (T := T) s c) (2 * p) haarAddCircle ≠ ∞ :=
    ((Finset.continuous_periodicHilbertSum s c).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
  generalize eLpNorm (periodicHilbertSum (T := T) s c) (2 * p) haarAddCircle = x at hq hx ⊢
  generalize eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 * p)
    haarAddCircle = a at hq ⊢
  rcases eq_or_ne a ∞ with ha | ha
  · rw [ha, ENNReal.mul_top (by simp [NNReal.sqrt_eq_zero])]
    exact le_top
  lift x to ℝ≥0 using hx
  lift a to ℝ≥0 using ha
  norm_cast at hq ⊢
  rw [← NNReal.coe_le_coe] at hq ⊢
  push_cast at hq ⊢
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ h ^ 2 + 1 by positivity)
  have hs0 := Real.sqrt_nonneg ((h : ℝ) ^ 2 + 1)
  refine le_of_not_gt fun hlt ↦ ?_
  nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < (x : ℝ) - (h - √((h : ℝ) ^ 2 + 1)) * a by
    nlinarith [a.coe_nonneg])]

end Doubling

end ContinuousLinearMap

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On mean-zero trigonometric polynomials with values in a complex inner product space, the
periodic Hilbert transform is an `L²` isometry. -/
theorem eLpNorm_periodicHilbertSum_two_eq {s : Finset ℤ} {c : ℤ → E} (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) 2 haarAddCircle =
      eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) 2 haarAddCircle := by
  set F : AddCircle T → E := fun x ↦ ∑ n ∈ s, AddCircle.fourier n x • c n
  set G := periodicHilbertSum (T := T) s c
  have hF : Continuous F := continuous_sum_fourier_smul s c
  have hG : Continuous G := Finset.continuous_periodicHilbertSum s c
  have hint {u : AddCircle T → ℂ} (hu : Continuous u) : Integrable u haarAddCircle :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Integrating Cotlar's identity for the inner product removes the Hilbert transform term.
  have hcot := (innerSL ℂ (E := E)).apply_periodicHilbertSum_eq_add_periodicHilbertSum (T := T)
    s s hc hc
  simp only [innerSL_apply_apply] at hcot
  have hn (v : E) : ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsq : ∫ y, ‖G y‖ ^ 2 ∂haarAddCircle = ∫ y, ‖F y‖ ^ 2 ∂haarAddCircle := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    have h0 (d : ℤ → ℂ) : ∫ y, periodicHilbertSum (T := T) (s - s) d y ∂haarAddCircle = 0 := by
      rw [← fourierCoeff_zero_eq_integral, Finset.fourierCoeff_periodicHilbertSum]
      simp
    simp only [hn, G, F, hcot]
    rw [integral_add (hint (by fun_prop)) (hint (Finset.continuous_periodicHilbertSum _ _)), h0,
      add_zero]
  have hmem {u : AddCircle T → E} (hu : Continuous u) : MemLp u 2 haarAddCircle :=
    hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [(hmem hG).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    (hmem hF).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hsq]

/-- One step of Cotlar's recursion for inner product spaces: the scalar bound
`cot (π / 2ᵐ⁺¹)` in `L^{2ᵐ}` gives the bound `cot (π / 2ᵐ⁺²)` in `L^{2ᵐ⁺¹}`. -/
private theorem eLpNorm_periodicHilbertSum_two_pow_succ_le {m : ℕ} (hm : 1 ≤ m)
    (hZ : ∀ (s : Finset ℤ) (c : ℤ → ℂ), c 0 = 0 →
      eLpNorm (periodicHilbertSum (T := T) s c) (2 ^ m) haarAddCircle ≤
        ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (m + 1))) *
          eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 ^ m)
            haarAddCircle)
    {s : Finset ℤ} {c : ℤ → E} (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 ^ (m + 1)) haarAddCircle ≤
      ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (m + 2))) *
        eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 ^ (m + 1))
          haarAddCircle := by
  have hθ₀ : 0 < Real.pi / 2 ^ (m + 1) := by positivity
  have hθ : Real.pi / 2 ^ (m + 1) < Real.pi / 2 := by
    gcongr
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ < 2 ^ (m + 1) := pow_lt_pow_right₀ one_lt_two (by omega)
  have hcot : 0 ≤ Real.cot (Real.pi / 2 ^ (m + 1)) :=
    ((Real.cot_pos_iff_of_mem_Ioo ⟨hθ₀, hθ.trans (half_lt_self Real.pi_pos)⟩).2 hθ).le
  have hstep := (innerSL ℂ (E := E)).eLpNorm_periodicHilbertSum_two_mul_le
    (fun x y ↦ by simpa using norm_inner_le_norm x y)
    (fun x ↦ by simp [inner_self_eq_norm_sq_to_K]) (p := 2 ^ m) (one_le_pow₀ one_le_two)
    (h := (Real.cot (Real.pi / 2 ^ (m + 1))).toNNReal)
    (by simpa only [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hcot] using hZ) (s := s) hc
  rw [← pow_succ'] at hstep
  refine hstep.trans_eq ?_
  rw [show Real.pi / 2 ^ (m + 2) = Real.pi / 2 ^ (m + 1) / 2 by ring,
    Real.cot_half_eq_cot_add_sqrt hθ₀ (hθ.trans (half_lt_self Real.pi_pos)),
    ENNReal.coe_nnreal_eq]
  congr 2
  push_cast [Real.coe_toNNReal _ hcot]
  -- The two sides differ only in the instance path to addition on `ℝ`.
  rfl

/-- The start of Cotlar's recursion: `cot (π / 4) = 1` bounds the transform in `L²`. -/
private theorem eLpNorm_periodicHilbertSum_two_pow_one_le {s : Finset ℤ} {c : ℤ → E}
    (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 ^ 1) haarAddCircle ≤
      ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (1 + 1))) *
        eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 ^ 1)
          haarAddCircle := by
  have h4 : Real.cot (Real.pi / 2 ^ (1 + 1)) = 1 := by
    rw [Real.cot_eq_cos_div_sin, show Real.pi / 2 ^ (1 + 1) = Real.pi / 4 by norm_num,
      Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
  simp [h4, eLpNorm_periodicHilbertSum_two_eq hc]

/-- Cotlar's dyadic bound for the scalar periodic Hilbert transform. Each step of the recursion
for a general inner product space uses this scalar bound, at a different universe level, so the
scalar chain is proved first. -/
private theorem eLpNorm_periodicHilbertSum_two_pow_le_cot_complex {n : ℕ} (hn : 1 ≤ n)
    (s : Finset ℤ) (c : ℤ → ℂ) (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 ^ n) haarAddCircle ≤
      ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (n + 1))) *
        eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 ^ n)
          haarAddCircle := by
  induction n, hn using Nat.le_induction generalizing s c with
  | base => exact eLpNorm_periodicHilbertSum_two_pow_one_le hc
  | succ m hm ih => exact eLpNorm_periodicHilbertSum_two_pow_succ_le hm ih hc

/-- **Cotlar's dyadic bound.** For `n ≥ 1`, the periodic Hilbert transform of a mean-zero
trigonometric polynomial with values in a complex inner product space satisfies
`‖H f‖_{2ⁿ} ≤ cot (π / 2ⁿ⁺¹) ‖f‖_{2ⁿ}`. -/
theorem eLpNorm_periodicHilbertSum_two_pow_le_cot {n : ℕ} (hn : 1 ≤ n) {s : Finset ℤ}
    {c : ℤ → E} (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 ^ n) haarAddCircle ≤
      ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (n + 1))) *
        eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 ^ n)
          haarAddCircle := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases eq_or_ne m 0 with rfl | hm
  · exact eLpNorm_periodicHilbertSum_two_pow_one_le hc
  exact eLpNorm_periodicHilbertSum_two_pow_succ_le (Nat.one_le_iff_ne_zero.2 hm)
    (fun s c hc ↦ eLpNorm_periodicHilbertSum_two_pow_le_cot_complex
      (Nat.one_le_iff_ne_zero.2 hm) s c hc) hc

end TauCeti

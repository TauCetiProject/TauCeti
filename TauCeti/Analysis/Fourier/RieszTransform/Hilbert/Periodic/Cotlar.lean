/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Basic
import TauCeti.Algebra.BigOperators.Finset.Fiber.DoubleSum
import TauCeti.Analysis.Fourier.AddCircle.Pairing
import TauCeti.Analysis.Real.Inequalities
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.HalfAngle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cotlar's identity and the doubling of exponents for the periodic Hilbert transform

For a mean-zero trigonometric polynomial `f`, the polynomial `f + i H f` has only positive
frequencies, and bilinear products of such polynomials again have only positive frequencies.
This gives **Cotlar's identity**

`B (H f) (H g) = B f g + H (B (H f) g + B f (H g))`

for every continuous bilinear pairing `B` with values in a complete space `Z`, with the product
on the frequency sums `s + t`
(`ContinuousLinearMap.apply_periodicHilbertSum_eq_add_periodicHilbertSum`). On frequencies it
is the symbol identity `σ m σ n = 1 + σ (m + n) (σ m + σ n)` for `n ≠ 0`
(`Int.periodicHilbertSymbol_mul_periodicHilbertSymbol`), so only `g` needs mean zero. A
sesquilinear pairing `B` is conjugate-linear in its first argument, which reverses the
frequencies of that argument:
`conj e_m = e_{-m}`, and `conj (σ m) = σ (-m)` since the symbol is odd and purely imaginary.
The symbol identity at `-m` then gives the same identity for every continuous sesquilinear
pairing `B` with values in a complete space `Z`, with the product on the frequency differences
`t - s` (`ContinuousLinearMap.apply_periodicHilbertSum_eq_add_periodicHilbertSumₛₗ`).

Suppose a sesquilinear `B` satisfies `‖B x y‖ ≤ ‖x‖ ‖y‖` and `‖x‖² ≤ ‖B x x‖`. Taking
`g = f`, Hölder's inequality turns the identity into
`‖H f‖₂ₚ² ≤ ‖f‖₂ₚ² + 2 h ‖f‖₂ₚ ‖H f‖₂ₚ`, where `h` bounds the Hilbert transform on mean-zero
`Z`-valued polynomials in `Lᵖ`. Solving the quadratic inequality
(`Real.le_add_sqrt_sq_add_one_mul_of_sq_le`) gives the bound `h + √(h² + 1)` on mean-zero
`X`-valued polynomials in `L²ᵖ` (`ContinuousLinearMap.eLpNorm_periodicHilbertSum_two_mul_le`).
This is Cotlar's doubling recursion. Since `cot (x / 2) = cot x + √(cot² x + 1)` whenever
`sin x > 0`, a bound `cot θ` with `0 < θ ≤ π / 2` becomes `cot (θ / 2)`
(`ContinuousLinearMap.eLpNorm_periodicHilbertSum_two_mul_le_cot_mul`). Both conditions hold for
the inner product of a Hilbert space, with values in `ℂ`, and, by Hölder's inequality for Schatten
norms, for `(x, y) ↦ x⋆ y` from `S²ᵖ` to `Sᵖ`.

With the inner product the recursion starts at `L²`, where the transform is an isometry on
mean-zero polynomials (`TauCeti.eLpNorm_periodicHilbertSum_two_eq`), and it yields the bound
`cot (π / 2ⁿ⁺¹)` on mean-zero polynomials with values in a complex inner product space, in
`L^{2ⁿ}` (`TauCeti.eLpNorm_periodicHilbertSum_two_pow_le_cot_mul`). Pichorides showed that
`cot (π / 2p)` is the optimal constant on scalar `Lᵖ` for `p ≥ 2`.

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

namespace ContinuousLinearMap

variable {T : ℝ} {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {σ : ℂ →+* ℂ} {φ : ℤ → ℤ}

/-- The Fourier coefficients of `B (H f) g + B f (H g)`, for a pairing `B` that sends the
frequency `m` of its first argument to `φ m`. -/
private def cotlarCoeff (B : X →SL[σ] Y →L[ℂ] Z) (φ : ℤ → ℤ) (s t : Finset ℤ) (a : ℤ → X)
    (b : ℤ → Y) (k : ℤ) : Z :=
  ∑ m ∈ s, ∑ n ∈ t, if φ m + n = k then
    (periodicHilbertSymbol (φ m) + periodicHilbertSymbol n) • B (a m) (b n) else 0

/-- The product `B (H f) g + B f (H g)` is the trigonometric polynomial with coefficients
`cotlarCoeff`, on any set `u` of frequencies containing the sums `φ m + n`. -/
private theorem apply_periodicHilbertSum_add_apply_periodicHilbertSum
    (hφ : ∀ m (x : AddCircle T), σ (AddCircle.fourier m x) = AddCircle.fourier (φ m) x)
    (hσ : ∀ m, σ (periodicHilbertSymbol m) = periodicHilbertSymbol (φ m))
    (B : X →SL[σ] Y →L[ℂ] Z) {s t u : Finset ℤ} (hu : ∀ m ∈ s, ∀ n ∈ t, φ m + n ∈ u)
    (a : ℤ → X) (b : ℤ → Y) (x : AddCircle T) :
    B (periodicHilbertSum s a x) (∑ n ∈ t, AddCircle.fourier n x • b n) +
        B (∑ m ∈ s, AddCircle.fourier m x • a m) (periodicHilbertSum t b x) =
      ∑ k ∈ u, AddCircle.fourier k x • cotlarCoeff B φ s t a b k := by
  simp only [cotlarCoeff]
  rw [← TauCeti.sum_sum_smul_eq_sum_smul_sum_sum_ite hu, periodicHilbertSum_def,
    periodicHilbertSum_def]
  simp only [B.apply_sum_fourier_smul hφ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [map_smulₛₗ, smul_apply, hσ, RingHom.id_apply]
  module

/-- The paired polynomial `B (H f) g + B f (H g)` has mean zero. -/
private theorem cotlarCoeff_zero (B : X →SL[σ] Y →L[ℂ] Z) (φ : ℤ → ℤ) (s t : Finset ℤ)
    (a : ℤ → X) (b : ℤ → Y) : cotlarCoeff B φ s t a b 0 = 0 := by
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
  split_ifs with h
  · rw [eq_neg_of_add_eq_zero_right h, Int.periodicHilbertSymbol_neg, add_neg_cancel, zero_smul]
  · rfl

/-- With the first frequency reversed, the frequencies of a sesquilinear product lie in the
differences `t - s`. -/
private theorem neg_add_mem_sub {s t : Finset ℤ} : ∀ m ∈ s, ∀ n ∈ t, -m + n ∈ t - s :=
  fun _ hm _ hn ↦ by simpa only [neg_add_eq_sub] using Finset.sub_mem_sub hn hm

/-- Cotlar's identity with the product polynomial given by its coefficients `cotlarCoeff`. -/
private theorem apply_periodicHilbertSum_eq_add_periodicHilbertSum_cotlarCoeff
    (hφ : ∀ m (x : AddCircle T), σ (AddCircle.fourier m x) = AddCircle.fourier (φ m) x)
    (hσ : ∀ m, σ (periodicHilbertSymbol m) = periodicHilbertSymbol (φ m))
    (B : X →SL[σ] Y →L[ℂ] Z) {s t u : Finset ℤ} (hu : ∀ m ∈ s, ∀ n ∈ t, φ m + n ∈ u)
    {a : ℤ → X} {b : ℤ → Y} (hb : b 0 = 0) (x : AddCircle T) :
    B (periodicHilbertSum s a x) (periodicHilbertSum t b x) =
      B (∑ m ∈ s, AddCircle.fourier m x • a m) (∑ n ∈ t, AddCircle.fourier n x • b n) +
        periodicHilbertSum u (cotlarCoeff B φ s t a b) x := by
  have hH : periodicHilbertSum u (cotlarCoeff B φ s t a b) x =
      ∑ m ∈ s, ∑ n ∈ t, (AddCircle.fourier (φ m + n) x * periodicHilbertSymbol (φ m + n)) •
        (periodicHilbertSymbol (φ m) + periodicHilbertSymbol n) • B (a m) (b n) := by
    rw [TauCeti.sum_sum_smul_eq_sum_smul_sum_sum_ite hu
      (fun k ↦ AddCircle.fourier k x * periodicHilbertSymbol k)
      (fun m n ↦ (periodicHilbertSymbol (φ m) + periodicHilbertSymbol n) • B (a m) (b n)),
      periodicHilbertSum_def]
    simp only [smul_smul, cotlarCoeff]
  rw [hH, periodicHilbertSum_def, periodicHilbertSum_def]
  simp only [B.apply_sum_fourier_smul hφ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hb]
  have hσmn := Int.periodicHilbertSymbol_mul_periodicHilbertSymbol (φ m) hn
  simp only [map_smulₛₗ, smul_apply, hσ, smul_smul, RingHom.id_apply]
  rw [← add_smul]
  congr 1
  linear_combination AddCircle.fourier (φ m + n) x * hσmn

/-- Cotlar's identity for a pairing `B` that sends the frequency `m` of its first argument to
`φ m`, with the product polynomial on any set `u` of frequencies containing the sums
`φ m + n`. -/
private theorem apply_periodicHilbertSum_eq_add_periodicHilbertSum_of_mapsTo [Fact (0 < T)]
    [CompleteSpace Z]
    (hφ : ∀ m (x : AddCircle T), σ (AddCircle.fourier m x) = AddCircle.fourier (φ m) x)
    (hσ : ∀ m, σ (periodicHilbertSymbol m) = periodicHilbertSymbol (φ m))
    (B : X →SL[σ] Y →L[ℂ] Z) {s t u : Finset ℤ} (hu : ∀ m ∈ s, ∀ n ∈ t, φ m + n ∈ u)
    {a : ℤ → X} {b : ℤ → Y} (hb : b 0 = 0) (x : AddCircle T) :
    B (periodicHilbertSum s a x) (periodicHilbertSum t b x) =
      B (∑ m ∈ s, AddCircle.fourier m x • a m) (∑ n ∈ t, AddCircle.fourier n x • b n) +
        periodicHilbertSum u (AddCircle.fourierCoeff fun y : AddCircle T ↦
          B (periodicHilbertSum s a y) (∑ n ∈ t, AddCircle.fourier n y • b n) +
            B (∑ m ∈ s, AddCircle.fourier m y • a m) (periodicHilbertSum t b y)) x := by
  have hcoeff : AddCircle.fourierCoeff (fun y : AddCircle T ↦
      B (periodicHilbertSum s a y) (∑ n ∈ t, AddCircle.fourier n y • b n) +
        B (∑ m ∈ s, AddCircle.fourier m y • a m) (periodicHilbertSum t b y)) =
      (↑u : Set ℤ).indicator (cotlarCoeff B φ s t a b) := by
    simp only [apply_periodicHilbertSum_add_apply_periodicHilbertSum hφ hσ B hu]
    exact TauCeti.fourierCoeff_sum_fourier_smul _ _
  rw [apply_periodicHilbertSum_eq_add_periodicHilbertSum_cotlarCoeff hφ hσ B hu hb x,
    hcoeff, periodicHilbertSum_def, periodicHilbertSum_def]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by rw [Set.indicator_of_mem (Finset.mem_coe.2 hk)]

/-- **Cotlar's identity** for a bilinear pairing `B`, with values in a complete space `Z`, of a
trigonometric polynomial `f = ∑ a m e_m` and a mean-zero trigonometric polynomial `g = ∑ b n e_n`:
`B (H f) (H g) = B f g + H (B (H f) g + B f (H g))`, where `H` is the periodic Hilbert
transform. The product polynomial on the right is synthesized from its Fourier coefficients on
the frequency sums `s + t`. -/
theorem apply_periodicHilbertSum_eq_add_periodicHilbertSum [Fact (0 < T)] [CompleteSpace Z]
    (B : X →L[ℂ] Y →L[ℂ] Z) (s t : Finset ℤ) {a : ℤ → X} {b : ℤ → Y} (hb : b 0 = 0)
    (x : AddCircle T) :
    B (periodicHilbertSum s a x) (periodicHilbertSum t b x) =
      B (∑ m ∈ s, AddCircle.fourier m x • a m) (∑ n ∈ t, AddCircle.fourier n x • b n) +
        periodicHilbertSum (s + t) (AddCircle.fourierCoeff fun y : AddCircle T ↦
          B (periodicHilbertSum s a y) (∑ n ∈ t, AddCircle.fourier n y • b n) +
            B (∑ m ∈ s, AddCircle.fourier m y • a m) (periodicHilbertSum t b y)) x :=
  apply_periodicHilbertSum_eq_add_periodicHilbertSum_of_mapsTo (φ := id) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) B (fun _ hm _ hn ↦ Finset.add_mem_add hm hn) hb x

/-- **Cotlar's identity** for a sesquilinear pairing `B`, with values in a complete space `Z`,
of a trigonometric polynomial `f = ∑ a m e_m` and a mean-zero trigonometric polynomial
`g = ∑ b n e_n`:
`B (H f) (H g) = B f g + H (B (H f) g + B f (H g))`, where `H` is the periodic Hilbert
transform. The product polynomial on the right is synthesized from its Fourier coefficients on
the frequency differences `t - s`. -/
theorem apply_periodicHilbertSum_eq_add_periodicHilbertSumₛₗ [Fact (0 < T)] [CompleteSpace Z]
    (B : X →L⋆[ℂ] Y →L[ℂ] Z) (s t : Finset ℤ) {a : ℤ → X} {b : ℤ → Y} (hb : b 0 = 0)
    (x : AddCircle T) :
    B (periodicHilbertSum s a x) (periodicHilbertSum t b x) =
      B (∑ m ∈ s, AddCircle.fourier m x • a m) (∑ n ∈ t, AddCircle.fourier n x • b n) +
        periodicHilbertSum (t - s) (AddCircle.fourierCoeff fun y : AddCircle T ↦
          B (periodicHilbertSum s a y) (∑ n ∈ t, AddCircle.fourier n y • b n) +
            B (∑ m ∈ s, AddCircle.fourier m y • a m) (periodicHilbertSum t b y)) x :=
  apply_periodicHilbertSum_eq_add_periodicHilbertSum_of_mapsTo (φ := Neg.neg)
    (fun _ _ ↦ AddCircle.fourier_neg.symm) (fun _ ↦ by simp) B neg_add_mem_sub hb x

section Doubling

variable [Fact (0 < T)]

/-- The first stage of Cotlar's doubling: with `F` a mean-zero polynomial and `G = H F`,
Cotlar's identity and `‖x‖² ≤ ‖B x x‖` give `‖G‖₂ₚ² ≤ ‖B F F‖ₚ + h ‖B G F + B F G‖ₚ`. -/
private theorem sq_eLpNorm_periodicHilbertSum_le_add (B : X →L⋆[ℂ] X →L[ℂ] Z)
    (hBsq : ∀ x, ‖x‖ ^ 2 ≤ ‖B x x‖) {p : ℝ≥0∞} (hp : 1 ≤ p) {h : ℝ≥0}
    (hZ : ∀ (s : Finset ℤ) (c : ℤ → Z), c 0 = 0 →
      eLpNorm (periodicHilbertSum (T := T) s c) p haarAddCircle ≤
        h * eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) p haarAddCircle)
    {s : Finset ℤ} {c : ℤ → X} (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 * p) haarAddCircle ^ 2 ≤
      eLpNorm (fun y : AddCircle T ↦ B (∑ n ∈ s, AddCircle.fourier n y • c n)
          (∑ n ∈ s, AddCircle.fourier n y • c n)) p haarAddCircle +
        h * eLpNorm (fun y : AddCircle T ↦ B (periodicHilbertSum s c y)
            (∑ n ∈ s, AddCircle.fourier n y • c n) +
          B (∑ n ∈ s, AddCircle.fourier n y • c n) (periodicHilbertSum s c y)) p
            haarAddCircle := by
  set F : AddCircle T → X := fun x ↦ ∑ n ∈ s, AddCircle.fourier n x • c n
  set G := periodicHilbertSum (T := T) s c
  have hG : Continuous G := Finset.continuous_periodicHilbertSum s c
  -- The product `B G F + B F G` is a mean-zero polynomial with coefficients `cotlarCoeff`.
  have hHg := hZ (s - s) (cotlarCoeff B Neg.neg s s c c) (cotlarCoeff_zero B Neg.neg s s c c)
  -- `hZ` bounds the synthesized polynomial as a function inside `eLpNorm`, so the pointwise
  -- product identity is lifted to an equality of functions before rewriting.
  have hprod : (fun y : AddCircle T ↦
      ∑ k ∈ s - s, AddCircle.fourier k y • cotlarCoeff B Neg.neg s s c c k) =
      fun y ↦ B (G y) (F y) + B (F y) (G y) :=
    funext fun y ↦ (apply_periodicHilbertSum_add_apply_periodicHilbertSum (φ := Neg.neg)
      (fun _ _ ↦ AddCircle.fourier_neg.symm) (fun _ ↦ by simp) B neg_add_mem_sub c c y).symm
  rw [hprod] at hHg
  have hcot (y : AddCircle T) : B (G y) (G y) = B (F y) (F y) +
      periodicHilbertSum (s - s) (cotlarCoeff B Neg.neg s s c c) y :=
    apply_periodicHilbertSum_eq_add_periodicHilbertSum_cotlarCoeff (φ := Neg.neg)
      (fun _ _ ↦ AddCircle.fourier_neg.symm) (fun _ ↦ by simp) B neg_add_mem_sub hc y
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
          eLpNorm (periodicHilbertSum (s - s) (cotlarCoeff B Neg.neg s s c c)) p
            haarAddCircle := by
        simp only [hcot]
        exact eLpNorm_add_le (f := fun y ↦ B (F y) (F y))
          (g := periodicHilbertSum (s - s) (cotlarCoeff B Neg.neg s s c c)) hp
    _ ≤ _ := by gcongr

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
  -- Hölder's inequality for the contractive pairing `B`, from `L²ᵖ × L²ᵖ` to `Lᵖ`.
  have hexp : ((2 * p)⁻¹ + (2 * p)⁻¹)⁻¹ = p := by
    rw [← two_mul, mul_comm 2 p, ENNReal.inv_mul_inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := by
    have h := ENNReal.HolderTriple.of (2 * p) (2 * p)
    rwa [hexp] at h
  have hHolder {u v : AddCircle T → X} (hu : Continuous u) (hv : Continuous v) :
      eLpNorm (fun y ↦ B (u y) (v y)) p haarAddCircle ≤
        eLpNorm u (2 * p) haarAddCircle * eLpNorm v (2 * p) haarAddCircle := by
    have hm : AEStronglyMeasurable (fun y ↦ B (u y) (v y)) haarAddCircle :=
      ((B.continuous.comp hu).clm_apply hv).aestronglyMeasurable
    simpa only [one_mul] using
      hm.eLpNorm_le_mul_eLpNorm_mul_eLpNorm_of_ae_eNorm_le (c := 1) (ae_of_all _ fun y ↦ by
        simpa [← ofReal_norm, ← ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal (hB _ _))
  calc eLpNorm G (2 * p) haarAddCircle ^ 2
      ≤ eLpNorm (fun y ↦ B (F y) (F y)) p haarAddCircle +
          h * eLpNorm (fun y ↦ B (G y) (F y) + B (F y) (G y)) p haarAddCircle :=
        sq_eLpNorm_periodicHilbertSum_le_add B hBsq hp hZ hc
    _ ≤ eLpNorm F (2 * p) haarAddCircle * eLpNorm F (2 * p) haarAddCircle +
          h * (eLpNorm G (2 * p) haarAddCircle * eLpNorm F (2 * p) haarAddCircle +
            eLpNorm F (2 * p) haarAddCircle * eLpNorm G (2 * p) haarAddCircle) := by
        gcongr
        · exact hHolder hF hF
        · exact (eLpNorm_add_le (f := fun y ↦ B (G y) (F y)) (g := fun y ↦ B (F y) (G y))
            hp).trans (add_le_add (hHolder hG hF) (hHolder hF hG))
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
  exact Real.le_add_sqrt_sq_add_one_mul_of_sq_le a.coe_nonneg (by linarith)

/-- **Cotlar's doubling recursion with cotangent constants.** Let `B` be a sesquilinear pairing
with `‖B x y‖ ≤ ‖x‖ ‖y‖` and `‖x‖² ≤ ‖B x x‖`, and let `0 < θ ≤ π / 2`. If the periodic Hilbert
transform is bounded by `cot θ` on mean-zero `Z`-valued trigonometric polynomials in `Lᵖ`, then
it is bounded by `cot (θ / 2)` on mean-zero `X`-valued trigonometric polynomials in `L²ᵖ`. -/
theorem eLpNorm_periodicHilbertSum_two_mul_le_cot_mul (B : X →L⋆[ℂ] X →L[ℂ] Z)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (hBsq : ∀ x, ‖x‖ ^ 2 ≤ ‖B x x‖) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ Real.pi / 2)
    (hZ : ∀ (s : Finset ℤ) (c : ℤ → Z), c 0 = 0 →
      eLpNorm (periodicHilbertSum (T := T) s c) p haarAddCircle ≤
        ENNReal.ofReal (Real.cot θ) *
          eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) p haarAddCircle)
    {s : Finset ℤ} {c : ℤ → X} (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 * p) haarAddCircle ≤
      ENNReal.ofReal (Real.cot (θ / 2)) *
        eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 * p)
          haarAddCircle := by
  have hθπ : θ < Real.pi := hθ.trans_lt (half_lt_self Real.pi_pos)
  have hcot : 0 ≤ Real.cot θ := le_of_not_gt fun h ↦
    hθ.not_gt ((Real.cot_neg_iff_of_mem_Ioo ⟨hθ₀, hθπ⟩).1 h)
  have hstep := B.eLpNorm_periodicHilbertSum_two_mul_le hB hBsq hp (h := (Real.cot θ).toNNReal)
    (by simpa only [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hcot] using hZ) (s := s) hc
  -- The new constant is the cotangent at half the angle.
  have hconst : (((Real.cot θ).toNNReal + NNReal.sqrt ((Real.cot θ).toNNReal ^ 2 + 1) : ℝ≥0) :
      ℝ≥0∞) = ENNReal.ofReal (Real.cot (θ / 2)) := by
    rw [Real.cot_half_eq_cot_add_sqrt (Real.sin_pos_of_pos_of_lt_pi hθ₀ hθπ),
      ENNReal.coe_nnreal_eq]
    simp [Real.coe_toNNReal _ hcot]
  rwa [hconst] at hstep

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
  have hcot := (innerSL ℂ (E := E)).apply_periodicHilbertSum_eq_add_periodicHilbertSumₛₗ (T := T)
    s s (a := c) hc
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
  rw [(hmem hG).eLpNorm_two_eq_ofReal_sqrt_integral, (hmem hF).eLpNorm_two_eq_ofReal_sqrt_integral,
    hsq]

/-- One step of Cotlar's recursion for inner product spaces: the scalar bound
`cot (π / 2ᵐ⁺¹)` in `L^{2ᵐ}` gives the bound `cot (π / 2ᵐ⁺²)` in `L^{2ᵐ⁺¹}`. -/
private theorem eLpNorm_periodicHilbertSum_two_pow_succ_le {m : ℕ}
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
  have hstep := (innerSL ℂ (E := E)).eLpNorm_periodicHilbertSum_two_mul_le_cot_mul
    (fun x y ↦ by simpa using norm_inner_le_norm x y)
    (fun x ↦ by simp [inner_self_eq_norm_sq_to_K]) (p := 2 ^ m) (one_le_pow₀ one_le_two)
    (by positivity) (by gcongr; exact le_self_pow₀ one_le_two (by omega)) hZ (s := s) hc
  rwa [← pow_succ', div_div, ← pow_succ] at hstep

/-- The start of Cotlar's recursion: `cot (π / 4) = 1` bounds the transform in `L²`. -/
private theorem eLpNorm_periodicHilbertSum_two_pow_one_le {s : Finset ℤ} {c : ℤ → E}
    (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 ^ 1) haarAddCircle ≤
      ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (1 + 1))) *
        eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 ^ 1)
          haarAddCircle := by
  have hangle : Real.pi / 2 ^ (1 + 1) = Real.pi / 4 := by norm_num
  have h4 : Real.cot (Real.pi / 4) = 1 := by
    rw [← Real.tan_inv_eq_cot, Real.tan_pi_div_four, inv_one]
  simp [hangle, h4, eLpNorm_periodicHilbertSum_two_eq hc]

/-- Cotlar's dyadic bound for the scalar periodic Hilbert transform. Each step of the recursion
for a general inner product space uses this scalar bound, at a different universe level, so the
scalar chain is proved first. -/
private theorem eLpNorm_periodicHilbertSum_two_pow_le_cot_mul_complex {n : ℕ} (hn : 1 ≤ n)
    (s : Finset ℤ) (c : ℤ → ℂ) (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 ^ n) haarAddCircle ≤
      ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (n + 1))) *
        eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 ^ n)
          haarAddCircle := by
  induction n, hn using Nat.le_induction generalizing s c with
  | base => exact eLpNorm_periodicHilbertSum_two_pow_one_le hc
  | succ m _ ih => exact eLpNorm_periodicHilbertSum_two_pow_succ_le ih hc

/-- **Cotlar's dyadic bound.** For `n ≥ 1`, the periodic Hilbert transform of a mean-zero
trigonometric polynomial with values in a complex inner product space satisfies
`‖H f‖_{2ⁿ} ≤ cot (π / 2ⁿ⁺¹) ‖f‖_{2ⁿ}`. -/
theorem eLpNorm_periodicHilbertSum_two_pow_le_cot_mul {n : ℕ} (hn : 1 ≤ n) {s : Finset ℤ}
    {c : ℤ → E} (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 ^ n) haarAddCircle ≤
      ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (n + 1))) *
        eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 ^ n)
          haarAddCircle := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases eq_or_ne m 0 with rfl | hm
  · exact eLpNorm_periodicHilbertSum_two_pow_one_le hc
  exact eLpNorm_periodicHilbertSum_two_pow_succ_le
    (fun s c hc ↦ eLpNorm_periodicHilbertSum_two_pow_le_cot_mul_complex
      (Nat.one_le_iff_ne_zero.2 hm) s c hc) hc

end TauCeti

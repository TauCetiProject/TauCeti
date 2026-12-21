/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Integral.Dilation
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Nontangential
-- Proof-only: `integrable_one_add_norm` and `integrable_rpow_neg_one_add_norm_sq`.
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
-- Proof-only: `LowerSemicontinuous.measurable` and `lowerSemicontinuous_iSup`.
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
-- Proof-only: dilation covariance, `L¹` convergence, and continuity of convolutions.
import TauCeti.Analysis.Convolution.Convergence
import TauCeti.Analysis.Convolution.Dilation
-- Proof-only: divergence of `∫⁻_{t ≥ b} a * t⁻¹ dt`.
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
-- Proof-only: 1D Euclidean coordinate projection preserves Lebesgue volume.
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Real Hardy space maximal functions

On a finite-dimensional real normed space `E` of dimension `n` with an additive Haar measure `μ`,
this file defines the maximal functions characterizing the real Hardy space `H¹(ℝⁿ)`:

* the **smooth (radial) maximal function** for any kernel `φ : E → ℂ`,
  `M_φ f x = ⨆ t > 0, ‖(φ_t ⋆ f) x‖ₑ` (`TauCeti.smoothMaximalFunction`),
* the **nontangential smooth maximal function** of aperture `α` for any kernel `φ : E → ℂ`,
  `M^*_{α, φ} f x = ⨆ t > 0, ⨆ dist y x < α * t, ‖(φ_t ⋆ f) y‖ₑ`
  (`TauCeti.nontangentialSmoothMaximalFunction`),
* the **grand maximal function** of order `N`,
  `𝓜_N f x = ⨆ φ ∈ 𝔉_N, M^*_{1, φ} f x` (`TauCeti.grandMaximalFunction`), where
  `𝔉_N = TauCeti.schwartzUnitBall E N` is the unit ball of Schwartz seminorms of order `≤ N`,
* on `EuclideanSpace ℝ (Fin n)`, the **Poisson maximal function** `P^* f`
  (`TauCeti.poissonMaximalFunction`) and its nontangential version
  (`TauCeti.nontangentialPoissonMaximalFunction`), defined as specializations of
  `TauCeti.smoothMaximalFunction` and `TauCeti.nontangentialSmoothMaximalFunction` to
  `TauCeti.euclideanPoissonKernel n`.

We establish their supremum characterization API, algebraic properties (zero, homogeneity,
monotonicity), pointwise domination `M_φ f ≤ C(φ, N) 𝓜_N f`
(`TauCeti.smoothMaximalFunction_le_mul_grandMaximalFunction`), domination by the
Hardy–Littlewood maximal function
(`TauCeti.exists_nontangentialSmoothMaximalFunction_le_mul_maximalFunction`,
`TauCeti.exists_nontangentialPoissonMaximalFunction_le_mul_maximalFunction`), invariance of the
`L¹` norm under `L¹`-normalized dilations `f_s x = s⁻ⁿ f (s⁻¹ • x)`
(`TauCeti.lintegral_smoothMaximalFunction_dilationKernel`,
`TauCeti.lintegral_grandMaximalFunction_dilationKernel`), lower semicontinuity and measurability
(`TauCeti.lowerSemicontinuous_smoothMaximalFunction`,
`TauCeti.lowerSemicontinuous_nontangentialSmoothMaximalFunction`,
`TauCeti.lowerSemicontinuous_grandMaximalFunction`), `L¹` lower semicontinuity under `L¹`
convergence via Fatou's lemma (`TauCeti.lintegral_smoothMaximalFunction_le_liminf`,
`TauCeti.lintegral_grandMaximalFunction_le_liminf`,
`TauCeti.lintegral_poissonMaximalFunction_le_liminf`), and the non-integrability check
`∫⁻ P^*(1_{[0, 1]}) = ∞` on `ℝ` (`TauCeti.lintegral_poissonMaximalFunction_indicator_Icc_eq_top`).

## References

* C. Fefferman and E. M. Stein, *`Hᵖ` spaces of several variables*, Acta Math. 129 (1972),
  137–193.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III.
-/

public noncomputable section

open MeasureTheory Metric Set Filter Topology Module ContinuousLinearMap
open scoped ENNReal Convolution SchwartzMap

namespace TauCeti

section SmoothAndGrandDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E}

/-- The **smooth (radial) maximal function** `M_φ f x = ⨆ t > 0, ‖(φ_t ⋆ f) x‖ₑ` associated
to a kernel `φ : E → ℂ`. -/
def smoothMaximalFunction (μ : Measure E) (φ : E → ℂ) (f : E → ℂ) (x : E) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t}, ‖(dilationKernel t.val φ ⋆[lsmul ℂ ℂ, μ] f) x‖ₑ

/-- Definition of `smoothMaximalFunction`. -/
theorem smoothMaximalFunction_def (μ : Measure E) (φ : E → ℂ) (f : E → ℂ) (x : E) :
    smoothMaximalFunction μ φ f x =
      ⨆ t : {t : ℝ // 0 < t}, ‖(dilationKernel t.val φ ⋆[lsmul ℂ ℂ, μ] f) x‖ₑ := (rfl)

/-- Every admissible dilated convolution at `x` is bounded by `smoothMaximalFunction`. -/
theorem eNorm_convolution_dilationKernel_le_smoothMaximalFunction (φ f : E → ℂ) {t : ℝ}
    (ht : 0 < t) (x : E) :
    ‖(dilationKernel t φ ⋆[lsmul ℂ ℂ, μ] f) x‖ₑ ≤ smoothMaximalFunction μ φ f x :=
  le_iSup_of_le ⟨t, ht⟩ le_rfl

/-- Upper-bound characterization of `smoothMaximalFunction`. -/
theorem smoothMaximalFunction_le_iff {φ f : E → ℂ} {x : E} {C : ℝ≥0∞} :
    smoothMaximalFunction μ φ f x ≤ C ↔
      ∀ t : ℝ, 0 < t → ‖(dilationKernel t φ ⋆[lsmul ℂ ℂ, μ] f) x‖ₑ ≤ C :=
  ⟨fun h _ ht => (eNorm_convolution_dilationKernel_le_smoothMaximalFunction φ f ht x).trans h,
    fun h => iSup_le fun t => h t.val t.property⟩

/-- The **nontangential smooth maximal function** of aperture `α` associated to a kernel
`φ : E → ℂ`: `M^*_{α, φ} f x = ⨆ t > 0, ⨆ dist y x < α * t, ‖(φ_t ⋆ f) y‖ₑ`. -/
def nontangentialSmoothMaximalFunction (μ : Measure E) (α : ℝ) (φ : E → ℂ)
    (f : E → ℂ) (x : E) : ℝ≥0∞ :=
  ⨆ (t : {t : ℝ // 0 < t}) (y : {y : E // dist y x < α * t.val}),
    ‖(dilationKernel t.val φ ⋆[lsmul ℂ ℂ, μ] f) y.val‖ₑ

/-- Definition of `nontangentialSmoothMaximalFunction`. -/
theorem nontangentialSmoothMaximalFunction_def (μ : Measure E) (α : ℝ) (φ : E → ℂ)
    (f : E → ℂ) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x =
      ⨆ (t : {t : ℝ // 0 < t}) (y : {y : E // dist y x < α * t.val}),
        ‖(dilationKernel t.val φ ⋆[lsmul ℂ ℂ, μ] f) y.val‖ₑ := (rfl)

/-- Every admissible cone term is bounded by `nontangentialSmoothMaximalFunction`. -/
theorem eNorm_convolution_dilationKernel_le_nontangentialSmoothMaximalFunction {α : ℝ}
    (φ f : E → ℂ) {t : ℝ} (ht : 0 < t) {x y : E} (hy : dist y x < α * t) :
    ‖(dilationKernel t φ ⋆[lsmul ℂ ℂ, μ] f) y‖ₑ ≤
      nontangentialSmoothMaximalFunction μ α φ f x :=
  le_iSup₂_of_le ⟨t, ht⟩ ⟨y, hy⟩ le_rfl

/-- Upper-bound characterization of `nontangentialSmoothMaximalFunction`. -/
theorem nontangentialSmoothMaximalFunction_le_iff {α : ℝ} {φ f : E → ℂ} {x : E} {C : ℝ≥0∞} :
    nontangentialSmoothMaximalFunction μ α φ f x ≤ C ↔
      ∀ t : ℝ, 0 < t → ∀ y : E, dist y x < α * t →
        ‖(dilationKernel t φ ⋆[lsmul ℂ ℂ, μ] f) y‖ₑ ≤ C :=
  ⟨fun h _ ht _ hy =>
      (eNorm_convolution_dilationKernel_le_nontangentialSmoothMaximalFunction φ f ht hy).trans h,
    fun h => iSup₂_le fun t y => h t.val t.property y.val y.property⟩

/-- The unit ball `𝔉_N` of Schwartz functions whose seminorms `SchwartzMap.seminorm ℝ k m` for
`k ≤ N` and `m ≤ N` are all at most `1`. -/
def schwartzUnitBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) :
    Set 𝓢(E, ℂ) :=
  {φ | ∀ k ≤ N, ∀ m ≤ N, SchwartzMap.seminorm ℝ k m φ ≤ 1}

omit [MeasurableSpace E] in
/-- Membership in `schwartzUnitBall`. -/
@[simp]
theorem mem_schwartzUnitBall {N : ℕ} {φ : 𝓢(E, ℂ)} :
    φ ∈ schwartzUnitBall E N ↔ ∀ k ≤ N, ∀ m ≤ N, SchwartzMap.seminorm ℝ k m φ ≤ 1 := Iff.rfl

/-- The **grand maximal function** of order `N`:
`𝓜_N f x = ⨆ φ ∈ 𝔉_N, M^*_{1, φ} f x`. -/
def grandMaximalFunction (μ : Measure E) (N : ℕ) (f : E → ℂ) (x : E) : ℝ≥0∞ :=
  ⨆ φ ∈ schwartzUnitBall E N, nontangentialSmoothMaximalFunction μ 1 φ f x

/-- Definition of `grandMaximalFunction`. -/
theorem grandMaximalFunction_def (μ : Measure E) (N : ℕ) (f : E → ℂ) (x : E) :
    grandMaximalFunction μ N f x =
      ⨆ φ ∈ schwartzUnitBall E N, nontangentialSmoothMaximalFunction μ 1 φ f x := (rfl)

/-- Every normalized Schwartz kernel `φ ∈ 𝔉_N` is bounded by `grandMaximalFunction`. -/
theorem nontangentialSmoothMaximalFunction_le_grandMaximalFunction {N : ℕ} {φ : 𝓢(E, ℂ)}
    (hφ : φ ∈ schwartzUnitBall E N) (f : E → ℂ) (x : E) :
    nontangentialSmoothMaximalFunction μ 1 φ f x ≤ grandMaximalFunction μ N f x :=
  le_biSup (fun ψ : 𝓢(E, ℂ) => nontangentialSmoothMaximalFunction μ 1 ψ f x) hφ

/-- Upper-bound characterization of `grandMaximalFunction`. -/
theorem grandMaximalFunction_le_iff {N : ℕ} {f : E → ℂ} {x : E} {C : ℝ≥0∞} :
    grandMaximalFunction μ N f x ≤ C ↔
      ∀ φ ∈ schwartzUnitBall E N, nontangentialSmoothMaximalFunction μ 1 φ f x ≤ C :=
  ⟨fun h _ hφ => (nontangentialSmoothMaximalFunction_le_grandMaximalFunction hφ f x).trans h,
    fun h => iSup₂_le h⟩

/-- The smooth maximal function of `0` is `0`. -/
@[simp]
theorem smoothMaximalFunction_zero (φ : E → ℂ) (x : E) :
    smoothMaximalFunction μ φ 0 x = 0 := by
  simp [smoothMaximalFunction]

/-- The nontangential smooth maximal function of `0` is `0`. -/
@[simp]
theorem nontangentialSmoothMaximalFunction_zero (α : ℝ) (φ : E → ℂ) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ 0 x = 0 := by
  simp [nontangentialSmoothMaximalFunction]

/-- The grand maximal function of `0` is `0`. -/
@[simp]
theorem grandMaximalFunction_zero (N : ℕ) (x : E) :
    grandMaximalFunction μ N 0 x = 0 := by
  simp [grandMaximalFunction]

/-- Positive homogeneity of `smoothMaximalFunction`. -/
@[simp]
theorem smoothMaximalFunction_smul (φ : E → ℂ) (c : ℂ) (f : E → ℂ) (x : E) :
    smoothMaximalFunction μ φ (c • f) x = ‖c‖ₑ * smoothMaximalFunction μ φ f x := by
  simp only [smoothMaximalFunction, convolution_smul, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]

/-- Positive homogeneity of `nontangentialSmoothMaximalFunction`. -/
@[simp]
theorem nontangentialSmoothMaximalFunction_smul (α : ℝ) (φ : E → ℂ) (c : ℂ) (f : E → ℂ)
    (x : E) :
    nontangentialSmoothMaximalFunction μ α φ (c • f) x =
      ‖c‖ₑ * nontangentialSmoothMaximalFunction μ α φ f x := by
  simp only [nontangentialSmoothMaximalFunction, convolution_smul, Pi.smul_apply, eNorm_smul,
    ENNReal.mul_iSup]

/-- Positive homogeneity of `grandMaximalFunction`. -/
@[simp]
theorem grandMaximalFunction_smul (N : ℕ) (c : ℂ) (f : E → ℂ) (x : E) :
    grandMaximalFunction μ N (c • f) x = ‖c‖ₑ * grandMaximalFunction μ N f x := by
  simp only [grandMaximalFunction, nontangentialSmoothMaximalFunction_smul, ENNReal.mul_iSup]

/-- The radial smooth maximal function is bounded by the nontangential smooth maximal function
for every positive aperture `α > 0`. -/
theorem smoothMaximalFunction_le_nontangential {α : ℝ} (hα : 0 < α) (φ : E → ℂ)
    (f : E → ℂ) (x : E) :
    smoothMaximalFunction μ φ f x ≤ nontangentialSmoothMaximalFunction μ α φ f x :=
  iSup_mono fun t => le_iSup_of_le ⟨x, by rw [dist_self]; exact mul_pos hα t.property⟩ le_rfl

/-- Monotonicity of `nontangentialSmoothMaximalFunction` in the aperture `α`. -/
theorem nontangentialSmoothMaximalFunction_mono {α β : ℝ} (hαβ : α ≤ β) (φ : E → ℂ)
    (f : E → ℂ) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x ≤ nontangentialSmoothMaximalFunction μ β φ f x :=
  iSup_mono fun t => iSup_le fun y =>
    le_iSup_of_le ⟨y.val, y.property.trans_le (mul_le_mul_of_nonneg_right hαβ t.property.le)⟩ le_rfl

/-- The grand maximal function is antitone in the Schwartz order `N`. -/
theorem grandMaximalFunction_antitone {M N : ℕ} (hMN : M ≤ N) (f : E → ℂ) (x : E) :
    grandMaximalFunction μ N f x ≤ grandMaximalFunction μ M f x :=
  biSup_mono fun _ hφ k hk m hm => hφ k (hk.trans hMN) m (hm.trans hMN)

/-- `nontangentialSmoothMaximalFunction` is lower semicontinuous for every kernel `φ` and
every function `f`, because the supremum over an open cone is a supremum of indicator-like
open-ball functions. -/
theorem lowerSemicontinuous_nontangentialSmoothMaximalFunction (α : ℝ) (φ f : E → ℂ) :
    LowerSemicontinuous (nontangentialSmoothMaximalFunction μ α φ f) := by
  refine lowerSemicontinuous_iSup fun t => ?_
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  have hpre : (fun x : E => ⨆ y : {y : E // dist y x < α * t.val},
      ‖(dilationKernel t.val φ ⋆[lsmul ℂ ℂ, μ] f) y.val‖ₑ) ⁻¹' Ioi c =
      ⋃ (y : E) (_ : c < ‖(dilationKernel t.val φ ⋆[lsmul ℂ ℂ, μ] f) y‖ₑ),
        ball y (α * t.val) := by
    ext x
    simp only [mem_preimage, mem_Ioi, lt_iSup_iff, Subtype.exists, mem_iUnion, mem_ball]
    exact ⟨fun ⟨y, hy, hc⟩ => ⟨y, hc, by rwa [dist_comm]⟩,
      fun ⟨y, hc, hy⟩ => ⟨y, by rwa [dist_comm], hc⟩⟩
  rw [hpre]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

/-- `nontangentialSmoothMaximalFunction` is Borel measurable for every kernel `φ` and
every function `f`. -/
theorem measurable_nontangentialSmoothMaximalFunction [OpensMeasurableSpace E]
    (α : ℝ) (φ f : E → ℂ) :
    Measurable (nontangentialSmoothMaximalFunction μ α φ f) :=
  (lowerSemicontinuous_nontangentialSmoothMaximalFunction α φ f).measurable

/-- `grandMaximalFunction` is lower semicontinuous for every function `f`. -/
theorem lowerSemicontinuous_grandMaximalFunction (N : ℕ) (f : E → ℂ) :
    LowerSemicontinuous (grandMaximalFunction μ N f) :=
  lowerSemicontinuous_iSup fun φ => lowerSemicontinuous_iSup fun _ =>
    lowerSemicontinuous_nontangentialSmoothMaximalFunction 1 φ f

/-- `grandMaximalFunction` is Borel measurable for every function `f`. -/
theorem measurable_grandMaximalFunction [OpensMeasurableSpace E] (N : ℕ) (f : E → ℂ) :
    Measurable (grandMaximalFunction μ N f) :=
  (lowerSemicontinuous_grandMaximalFunction N f).measurable

/-- **Pointwise comparison (2 ⇒ 3) for nontangential maximal functions.** For any Schwartz function
`φ` and order `N`, `M^*_{1, φ} f ≤ C(φ, N) * 𝓜_N f` where `C(φ, N)` is the maximum of
`SchwartzMap.seminorm ℝ k m φ` over `k, m ≤ N`. -/
theorem nontangentialSmoothMaximalFunction_le_mul_grandMaximalFunction (N : ℕ) (φ : 𝓢(E, ℂ))
    (f : E → ℂ) (x : E) :
    nontangentialSmoothMaximalFunction μ 1 φ f x ≤
      ENNReal.ofReal ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).sup'
        (Finset.Nonempty.product ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
          ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩)
        (fun p => SchwartzMap.seminorm ℝ p.1 p.2 φ)) *
        grandMaximalFunction μ N f x := by
  set S : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hS : S.Nonempty := Finset.Nonempty.product ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  set C : ℝ := S.sup' hS (fun p => SchwartzMap.seminorm ℝ p.1 p.2 φ)
  have hC0 : 0 ≤ C := by
    have h00 : (0, 0) ∈ S := Finset.mem_product.2
      ⟨Finset.mem_range.2 (Nat.succ_pos N), Finset.mem_range.2 (Nat.succ_pos N)⟩
    exact (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) φ).trans
      (Finset.le_sup' (f := fun p : ℕ × ℕ => SchwartzMap.seminorm ℝ p.1 p.2 φ) h00)
  rcases eq_or_lt_of_le hC0 with hCzero | hCpos
  · -- If `C = 0`, then the `(0, 0)` seminorm is `0`, hence `φ = 0`.
    have h00 : (0, 0) ∈ S := Finset.mem_product.2
      ⟨Finset.mem_range.2 (Nat.succ_pos N), Finset.mem_range.2 (Nat.succ_pos N)⟩
    have hs0 : SchwartzMap.seminorm ℝ 0 0 φ = 0 :=
      le_antisymm
        ((Finset.le_sup' (f := fun p : ℕ × ℕ => SchwartzMap.seminorm ℝ p.1 p.2 φ) h00).trans
        hCzero.symm.le) (apply_nonneg _ _)
    have hφ0 : (φ : E → ℂ) = 0 := by
      ext z
      have hz := SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 0 z
      rw [hs0, pow_zero, one_mul] at hz
      exact norm_le_zero_iff.1 hz
    simp [nontangentialSmoothMaximalFunction, hφ0]
  · -- Normalize `ψ = C⁻¹ • φ ∈ schwartzUnitBall E N`.
    let ψ : 𝓢(E, ℂ) := C⁻¹ • φ
    have hψ : ψ ∈ schwartzUnitBall E N := by
      intro k hk m hm
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hCpos.le)]
      have hkm_mem : (k, m) ∈ S := Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk), Finset.mem_range.2 (Nat.lt_succ_of_le hm)⟩
      have hkm : SchwartzMap.seminorm ℝ k m φ ≤ C :=
        Finset.le_sup' (f := fun p : ℕ × ℕ => SchwartzMap.seminorm ℝ p.1 p.2 φ) hkm_mem
      exact (mul_le_mul_of_nonneg_left hkm (inv_nonneg.2 hCpos.le)).trans_eq
        (inv_mul_cancel₀ hCpos.ne')
    have hφ_eq : (φ : E → ℂ) = (C : ℂ) • (ψ : E → ℂ) := by
      ext z
      simp only [ψ, Pi.smul_apply, smul_eq_mul, smul_apply, Complex.real_smul,
        ← mul_assoc]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hCpos.ne', Complex.ofReal_one, one_mul]
    have hC_eNorm : ‖(C : ℂ)‖ₑ = ENNReal.ofReal C := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hCpos.le]
    have hnt : nontangentialSmoothMaximalFunction μ 1 φ f x =
        ENNReal.ofReal C * nontangentialSmoothMaximalFunction μ 1 ψ f x := by
      simp only [nontangentialSmoothMaximalFunction, hφ_eq, dilationKernel_smul, smul_convolution,
        Pi.smul_apply, eNorm_smul, hC_eNorm, ENNReal.mul_iSup]
    rw [hnt]
    exact mul_le_mul_right
      (nontangentialSmoothMaximalFunction_le_grandMaximalFunction hψ f x) _

/-- **Pointwise comparison (2 ⇒ 3) for the radial smooth maximal function.** -/
theorem smoothMaximalFunction_le_mul_grandMaximalFunction (N : ℕ) (φ : 𝓢(E, ℂ))
    (f : E → ℂ) (x : E) :
    smoothMaximalFunction μ φ f x ≤
      ENNReal.ofReal ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).sup'
        (Finset.Nonempty.product ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
          ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩)
        (fun p => SchwartzMap.seminorm ℝ p.1 p.2 φ)) *
        grandMaximalFunction μ N f x :=
  (smoothMaximalFunction_le_nontangential zero_lt_one φ f x).trans
    (nontangentialSmoothMaximalFunction_le_mul_grandMaximalFunction N φ f x)

end SmoothAndGrandDefs

section SmoothAndGrandHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Hardy–Littlewood majorization for Schwartz kernels.** Every Schwartz function `φ` has a
finite constant `C` such that `M^*_{α, φ} f ≤ C * M f` for all a.e. strongly measurable `f`. -/
theorem exists_nontangentialSmoothMaximalFunction_le_mul_maximalFunction (α : ℝ) (φ : 𝓢(E, ℂ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f : E → ℂ}, AEStronglyMeasurable f μ → ∀ x : E,
      nontangentialSmoothMaximalFunction μ α φ f x ≤ C * maximalFunction μ f x := by
  set n : ℕ := finrank ℝ E
  set A : ℝ := 2 ^ (n + 1) *
    (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ (n + 1) 0 φ)
  have hA0 : 0 ≤ A := by
    have _ := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) φ
    have _ := apply_nonneg (SchwartzMap.seminorm ℝ (n + 1) 0) φ
    positivity
  let ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (A * (1 + r) ^ (-(n + 1 : ℝ)))
  have hρ_anti : AntitoneOn ρ (Ici 0) := by
    intro a ha b _ hab
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hA0)
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.1 ha]) (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  -- Pointwise majorization `‖φ z‖ₑ ≤ ρ ‖z‖` via the `(0, 0)` and `(n + 1, 0)` seminorms.
  have hρ_bound : ∀ z : E, ‖φ z‖ₑ ≤ ρ ‖z‖ := fun z => by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1pos : (0 : ℝ) < 1 + ‖z‖ := by positivity
    have hcast : (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [Real.rpow_neg h1pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1pos _),
      hcast, Real.rpow_natCast]
    have h2 : (1 + ‖z‖) ^ (n + 1) ≤ 2 ^ (n + 1) * (1 + ‖z‖ ^ (n + 1)) := by
      rcases le_total ‖z‖ 1 with hle | hle
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖z‖ ≤ 2) _).trans (by
          nlinarith [pow_nonneg (norm_nonneg z) (n + 1), pow_pos (two_pos : (0 : ℝ) < 2) (n + 1)])
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖z‖ ≤ 2 * ‖z‖) _).trans (by
          rw [mul_pow]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (n + 1)])
    have hs0 : ‖φ z‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
      simpa only [pow_zero, one_mul] using SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 0 z
    have hsn := SchwartzMap.norm_pow_mul_le_seminorm ℝ φ (n + 1) z
    calc ‖φ z‖ * (1 + ‖z‖) ^ (n + 1)
        ≤ ‖φ z‖ * (2 ^ (n + 1) * (1 + ‖z‖ ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = 2 ^ (n + 1) * (‖φ z‖ + ‖z‖ ^ (n + 1) * ‖φ z‖) := by ring
      _ ≤ A := by dsimp only [A]; gcongr
  -- Integrability of `(1 + ‖z‖)^{-(n + 1)}` gives finite mass for `ρ`, hence for its shift.
  have hmass : ∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞ := by
    have hint : Integrable (fun z : E => A * (1 + ‖z‖) ^ (-(n + 1 : ℝ))) μ :=
      (integrable_one_add_norm (μ := μ) (r := (n + 1 : ℝ)) (by simp [n])).const_mul A
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
      mul_nonneg hA0 (Real.rpow_nonneg (by positivity) _))).1 hint.hasFiniteIntegral |>.ne
  refine ⟨∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ,
    lintegral_comp_max_sub_zero_ne_top hρ_anti ENNReal.ofReal_ne_top hmass α,
    fun hf x => ?_⟩
  have hdk (t : ℝ) : dilationKernel t (φ : E → ℂ) =
      fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z) := funext (dilationKernel_def t φ)
  simpa only [nontangentialSmoothMaximalFunction, hdk] using
    iSup_eNorm_convolution_dilation_le_of_dist_lt hρ_anti
      (Eventually.of_forall hρ_bound) hf x α

/-- **Dilation covariance of `smoothMaximalFunction`.** -/
theorem smoothMaximalFunction_dilationKernel (φ f : E → ℂ) {s : ℝ} (hs : 0 < s) (x : E) :
    smoothMaximalFunction μ φ (dilationKernel s f) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * smoothMaximalFunction μ φ f (s⁻¹ • x) := by
  have hs_pow : 0 < (s ^ finrank ℝ E)⁻¹ := by positivity
  apply le_antisymm
  · refine iSup_le fun t => ?_
    rw [convolution_dilationKernel_dilationKernel φ f hs x, eNorm_smul,
      ← ofReal_norm, Real.norm_of_nonneg hs_pow.le]
    exact mul_le_mul_right
      (eNorm_convolution_dilationKernel_le_smoothMaximalFunction φ f (div_pos t.property hs) _) _
  · rw [smoothMaximalFunction, ENNReal.mul_iSup]
    refine iSup_le fun u => ?_
    have hus : 0 < u.val * s := mul_pos u.property hs
    have heq : (dilationKernel (u.val * s) φ ⋆[lsmul ℂ ℂ, μ] dilationKernel s f) x =
        ((s ^ finrank ℝ E)⁻¹ : ℝ) •
          (dilationKernel u.val φ ⋆[lsmul ℂ ℂ, μ] f) (s⁻¹ • x) := by
      rw [convolution_dilationKernel_dilationKernel φ f hs x, mul_div_cancel_right₀ _ hs.ne']
    have hnorm : ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ *
        ‖(dilationKernel u.val φ ⋆[lsmul ℂ ℂ, μ] f) (s⁻¹ • x)‖ₑ =
        ‖(dilationKernel (u.val * s) φ ⋆[lsmul ℂ ℂ, μ] dilationKernel s f) x‖ₑ := by
      rw [heq, eNorm_smul, Real.eNorm_of_nonneg hs_pow.le]
    rw [hnorm]
    exact eNorm_convolution_dilationKernel_le_smoothMaximalFunction φ (dilationKernel s f) hus x

/-- **Dilation covariance of `nontangentialSmoothMaximalFunction`.** -/
theorem nontangentialSmoothMaximalFunction_dilationKernel (α : ℝ) (φ f : E → ℂ) {s : ℝ}
    (hs : 0 < s) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ (dilationKernel s f) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ *
        nontangentialSmoothMaximalFunction μ α φ f (s⁻¹ • x) := by
  have hs_pow : 0 < (s ^ finrank ℝ E)⁻¹ := by positivity
  apply le_antisymm
  · refine iSup₂_le fun t y => ?_
    rw [convolution_dilationKernel_dilationKernel φ f hs y.val, eNorm_smul,
      ← ofReal_norm, Real.norm_of_nonneg hs_pow.le]
    have hdist : dist (s⁻¹ • y.val) (s⁻¹ • x) < α * (t.val / s) := by
      rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
        show α * (t.val / s) = s⁻¹ * (α * t.val) by ring]
      exact mul_lt_mul_of_pos_left y.property (inv_pos.2 hs)
    exact mul_le_mul_right
      (eNorm_convolution_dilationKernel_le_nontangentialSmoothMaximalFunction φ f
        (div_pos t.property hs) hdist) _
  · rw [nontangentialSmoothMaximalFunction, ENNReal.mul_iSup]
    refine iSup_le fun u => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun w => ?_
    have hus : 0 < u.val * s := mul_pos u.property hs
    have hdist : dist (s • w.val) x < α * (u.val * s) := by
      have h1 : dist (s • w.val) x = s * dist w.val (s⁻¹ • x) := by
        calc dist (s • w.val) x = dist (s • w.val) (s • (s⁻¹ • x)) := by
              rw [smul_inv_smul₀ hs.ne']
          _ = s * dist w.val (s⁻¹ • x) := by rw [dist_smul₀, Real.norm_of_nonneg hs.le]
      rw [h1, show α * (u.val * s) = s * (α * u.val) by ring]
      exact mul_lt_mul_of_pos_left w.property hs
    have heq : (dilationKernel (u.val * s) φ ⋆[lsmul ℂ ℂ, μ] dilationKernel s f) (s • w.val) =
        ((s ^ finrank ℝ E)⁻¹ : ℝ) •
          (dilationKernel u.val φ ⋆[lsmul ℂ ℂ, μ] f) w.val := by
      rw [convolution_dilationKernel_dilationKernel φ f hs (s • w.val),
        mul_div_cancel_right₀ _ hs.ne', inv_smul_smul₀ hs.ne']
    have hnorm : ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ *
        ‖(dilationKernel u.val φ ⋆[lsmul ℂ ℂ, μ] f) w.val‖ₑ =
        ‖(dilationKernel (u.val * s) φ ⋆[lsmul ℂ ℂ, μ] dilationKernel s f) (s • w.val)‖ₑ := by
      rw [heq, eNorm_smul, Real.eNorm_of_nonneg hs_pow.le]
    rw [hnorm]
    exact eNorm_convolution_dilationKernel_le_nontangentialSmoothMaximalFunction φ
      (dilationKernel s f) hus hdist

/-- **Dilation covariance of `grandMaximalFunction`.** -/
theorem grandMaximalFunction_dilationKernel (N : ℕ) (f : E → ℂ) {s : ℝ} (hs : 0 < s) (x : E) :
    grandMaximalFunction μ N (dilationKernel s f) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * grandMaximalFunction μ N f (s⁻¹ • x) := by
  simp only [grandMaximalFunction, nontangentialSmoothMaximalFunction_dilationKernel 1 _ f hs x,
    ENNReal.mul_iSup]

/-- **`L¹`-dilation invariance of `smoothMaximalFunction`.** -/
theorem lintegral_smoothMaximalFunction_dilationKernel (φ f : E → ℂ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, smoothMaximalFunction μ φ (dilationKernel s f) x ∂μ =
      ∫⁻ x, smoothMaximalFunction μ φ f x ∂μ := by
  simp_rw [smoothMaximalFunction_dilationKernel φ f hs]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_inv_smul μ (smoothMaximalFunction μ φ f) hs.ne', ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- **`L¹`-dilation invariance of `grandMaximalFunction`.** -/
theorem lintegral_grandMaximalFunction_dilationKernel (N : ℕ) (f : E → ℂ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, grandMaximalFunction μ N (dilationKernel s f) x ∂μ =
      ∫⁻ x, grandMaximalFunction μ N f x ∂μ := by
  simp_rw [grandMaximalFunction_dilationKernel N f hs]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_inv_smul μ (grandMaximalFunction μ N f) hs.ne', ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- `smoothMaximalFunction` is lower semicontinuous for a continuous bounded kernel `φ` and
an integrable function `f`. -/
theorem lowerSemicontinuous_smoothMaximalFunction {φ : E → ℂ} {M : ℝ} (hφ_cont : Continuous φ)
    (hφ_bd : ∀ z, ‖φ z‖ ≤ M) {f : E → ℂ} (hf : Integrable f μ) :
    LowerSemicontinuous (smoothMaximalFunction μ φ f) := by
  refine lowerSemicontinuous_iSup fun t => ?_
  have htpos := t.property
  have hcont : Continuous (dilationKernel t.val φ) := by
    rw [show dilationKernel t.val φ = fun z => (t.val ^ finrank ℝ E)⁻¹ • φ (t.val⁻¹ • z) from
      funext (dilationKernel_def t.val φ)]
    exact (hφ_cont.comp (continuous_const_smul t.val⁻¹)).const_smul ((t.val ^ finrank ℝ E)⁻¹ : ℝ)
  have hbd : ∀ z, ‖dilationKernel t.val φ z‖ ≤ (t.val ^ finrank ℝ E)⁻¹ * M := fun z => by
    rw [dilationKernel_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg htpos.le _))]
    exact mul_le_mul_of_nonneg_left (hφ_bd _) (by positivity)
  exact (continuous_eNorm.comp
    (continuous_convolution_of_continuous_norm_le_of_integrable (lsmul ℂ ℂ) hcont hbd hf))
    |>.lowerSemicontinuous

/-- `smoothMaximalFunction` is Borel measurable for a continuous bounded kernel `φ` and
an integrable function `f`. -/
theorem measurable_smoothMaximalFunction {φ : E → ℂ} {M : ℝ} (hφ_cont : Continuous φ)
    (hφ_bd : ∀ z, ‖φ z‖ ≤ M) {f : E → ℂ} (hf : Integrable f μ) :
    Measurable (smoothMaximalFunction μ φ f) :=
  (lowerSemicontinuous_smoothMaximalFunction hφ_cont hφ_bd hf).measurable

/-- **Pointwise lower semicontinuity of `smoothMaximalFunction`** under `L¹` convergence for
any essentially bounded kernel `φ`. -/
theorem smoothMaximalFunction_le_liminf {φ : E → ℂ} {M : ℝ}
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bd : ∀ᵐ z ∂μ, ‖φ z‖ ≤ M)
    {f : ℕ → E → ℂ} {g : E → ℂ} (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂μ) atTop (nhds 0)) (x : E) :
    smoothMaximalFunction μ φ g x ≤ liminf (fun j => smoothMaximalFunction μ φ (f j) x) atTop := by
  refine iSup_le fun t => ?_
  have ht := tendsto_eNorm_convolution_dilationKernel hφ_meas hφ_bd t.property
    (Eventually.of_forall hf) hg htend x
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun j =>
    eNorm_convolution_dilationKernel_le_smoothMaximalFunction φ (f j) t.property x)

/-- **Pointwise lower semicontinuity of `nontangentialSmoothMaximalFunction`** under `L¹`
convergence for any essentially bounded kernel `φ`. -/
theorem nontangentialSmoothMaximalFunction_le_liminf (α : ℝ) {φ : E → ℂ} {M : ℝ}
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bd : ∀ᵐ z ∂μ, ‖φ z‖ ≤ M)
    {f : ℕ → E → ℂ} {g : E → ℂ} (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂μ) atTop (nhds 0)) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ g x ≤
      liminf (fun j => nontangentialSmoothMaximalFunction μ α φ (f j) x) atTop := by
  refine iSup₂_le fun t y => ?_
  have ht := tendsto_eNorm_convolution_dilationKernel hφ_meas hφ_bd t.property
    (Eventually.of_forall hf) hg htend y.val
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun j =>
    eNorm_convolution_dilationKernel_le_nontangentialSmoothMaximalFunction φ (f j)
      t.property y.property)

/-- **Pointwise lower semicontinuity of `grandMaximalFunction`** under `L¹` convergence. -/
theorem grandMaximalFunction_le_liminf (N : ℕ) {f : ℕ → E → ℂ} {g : E → ℂ}
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂μ) atTop (nhds 0)) (x : E) :
    grandMaximalFunction μ N g x ≤ liminf (fun j => grandMaximalFunction μ N (f j) x) atTop :=
  iSup₂_le fun φ hφ => by
    have hbd : ∀ᵐ z ∂μ, ‖φ z‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := Eventually.of_forall fun z => by
      simpa only [pow_zero, one_mul] using SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 0 z
    exact (nontangentialSmoothMaximalFunction_le_liminf 1 φ.continuous.aestronglyMeasurable hbd
      hf hg htend x).trans (liminf_le_liminf (Eventually.of_forall fun j =>
        nontangentialSmoothMaximalFunction_le_grandMaximalFunction hφ (f j) x))

/-- **`L¹` lower semicontinuity of `smoothMaximalFunction`** via Fatou's lemma. -/
theorem lintegral_smoothMaximalFunction_le_liminf {φ : E → ℂ} {M : ℝ} (hφ_cont : Continuous φ)
    (hφ_bd : ∀ z, ‖φ z‖ ≤ M) {f : ℕ → E → ℂ} {g : E → ℂ}
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂μ) atTop (nhds 0)) :
    ∫⁻ x, smoothMaximalFunction μ φ g x ∂μ ≤
      liminf (fun j => ∫⁻ x, smoothMaximalFunction μ φ (f j) x ∂μ) atTop :=
  (lintegral_mono fun x =>
    smoothMaximalFunction_le_liminf hφ_cont.aestronglyMeasurable (Eventually.of_forall hφ_bd)
      hf hg htend x).trans
    (lintegral_liminf_le' fun j =>
      (measurable_smoothMaximalFunction hφ_cont hφ_bd (hf j)).aemeasurable)

/-- **`L¹` lower semicontinuity of `grandMaximalFunction`** via Fatou's lemma. -/
theorem lintegral_grandMaximalFunction_le_liminf (N : ℕ) {f : ℕ → E → ℂ} {g : E → ℂ}
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂μ) atTop (nhds 0)) :
    ∫⁻ x, grandMaximalFunction μ N g x ∂μ ≤
      liminf (fun j => ∫⁻ x, grandMaximalFunction μ N (f j) x ∂μ) atTop :=
  (lintegral_mono fun x => grandMaximalFunction_le_liminf N hf hg htend x).trans
    (lintegral_liminf_le' fun j => (measurable_grandMaximalFunction N (f j)).aemeasurable)

end SmoothAndGrandHaar

section Poisson

variable {n : ℕ}

/-- The Euclidean Poisson kernel `P(x) = c_n (1 + ‖x‖²)^{-(n+1)/2}` on `EuclideanSpace ℝ (Fin n)`,
where `c_n = 2 / ((n + 1) ω_{n+1})`. -/
def euclideanPoissonKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * ((n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹ *
    (1 + ‖x‖ ^ 2) ^ (-((n + 1 : ℝ) / 2)) : ℝ) : ℂ)

/-- Definition of `euclideanPoissonKernel`. -/
theorem euclideanPoissonKernel_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel n x =
      ((2 * ((n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹ *
        (1 + ‖x‖ ^ 2) ^ (-((n + 1 : ℝ) / 2)) : ℝ) : ℂ) := (rfl)

/-- The Euclidean Poisson kernel is continuous. -/
theorem continuous_euclideanPoissonKernel (n : ℕ) : Continuous (euclideanPoissonKernel n) := by
  refine Complex.continuous_ofReal.comp (continuous_const.mul ?_)
  exact (continuous_const.add (continuous_norm.pow 2)).rpow_const fun z =>
    Or.inl (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'

/-- The Euclidean Poisson kernel is uniformly bounded by its value at `0`. -/
theorem norm_euclideanPoissonKernel_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖euclideanPoissonKernel n x‖ ≤
      2 * ((n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹ := by
  rw [euclideanPoissonKernel_def, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))]
  have hle : (1 + ‖x‖ ^ 2) ^ (-((n + 1 : ℝ) / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖])
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  nlinarith [show (0 : ℝ) ≤ 2 * ((n + 1 : ℝ) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹ by positivity]

/-- The **Poisson maximal function** `P^* f x = ⨆ t > 0, ‖(P_t ⋆ f) x‖ₑ` on
`EuclideanSpace ℝ (Fin n)`. -/
def poissonMaximalFunction (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  smoothMaximalFunction volume (euclideanPoissonKernel n) f x

/-- `poissonMaximalFunction` is `smoothMaximalFunction` specialized to
`euclideanPoissonKernel n`. -/
theorem poissonMaximalFunction_def (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    poissonMaximalFunction f x =
      smoothMaximalFunction volume (euclideanPoissonKernel n) f x := (rfl)

/-- Every admissible Poisson convolution is bounded by `poissonMaximalFunction`. -/
theorem eNorm_convolution_dilationKernel_le_poissonMaximalFunction
    (f : EuclideanSpace ℝ (Fin n) → ℂ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(dilationKernel t (euclideanPoissonKernel n) ⋆[lsmul ℂ ℂ, volume] f) x‖ₑ ≤
      poissonMaximalFunction f x :=
  eNorm_convolution_dilationKernel_le_smoothMaximalFunction (euclideanPoissonKernel n) f ht x

/-- Upper-bound characterization of `poissonMaximalFunction`. -/
theorem poissonMaximalFunction_le_iff {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} {C : ℝ≥0∞} :
    poissonMaximalFunction f x ≤ C ↔
      ∀ t : ℝ, 0 < t →
        ‖(dilationKernel t (euclideanPoissonKernel n) ⋆[lsmul ℂ ℂ, volume] f) x‖ₑ ≤ C :=
  smoothMaximalFunction_le_iff

/-- The **nontangential Poisson maximal function** of aperture `α` on
`EuclideanSpace ℝ (Fin n)`. -/
def nontangentialPoissonMaximalFunction (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  nontangentialSmoothMaximalFunction volume α (euclideanPoissonKernel n) f x

/-- `nontangentialPoissonMaximalFunction` is `nontangentialSmoothMaximalFunction` specialized
to `euclideanPoissonKernel n`. -/
theorem nontangentialPoissonMaximalFunction_def (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nontangentialPoissonMaximalFunction α f x =
      nontangentialSmoothMaximalFunction volume α (euclideanPoissonKernel n) f x := (rfl)

/-- Every admissible nontangential Poisson convolution is bounded by
`nontangentialPoissonMaximalFunction`. -/
theorem eNorm_convolution_dilationKernel_le_nontangentialPoissonMaximalFunction {α : ℝ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) {t : ℝ} (ht : 0 < t)
    {x y : EuclideanSpace ℝ (Fin n)} (hy : dist y x < α * t) :
    ‖(dilationKernel t (euclideanPoissonKernel n) ⋆[lsmul ℂ ℂ, volume] f) y‖ₑ ≤
      nontangentialPoissonMaximalFunction α f x :=
  eNorm_convolution_dilationKernel_le_nontangentialSmoothMaximalFunction
    (euclideanPoissonKernel n) f ht hy

/-- Upper-bound characterization of `nontangentialPoissonMaximalFunction`. -/
theorem nontangentialPoissonMaximalFunction_le_iff {α : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} {C : ℝ≥0∞} :
    nontangentialPoissonMaximalFunction α f x ≤ C ↔
      ∀ t : ℝ, 0 < t → ∀ y : EuclideanSpace ℝ (Fin n), dist y x < α * t →
        ‖(dilationKernel t (euclideanPoissonKernel n) ⋆[lsmul ℂ ℂ, volume] f) y‖ₑ ≤ C :=
  nontangentialSmoothMaximalFunction_le_iff

/-- `poissonMaximalFunction` is lower semicontinuous for any integrable `f`. -/
theorem lowerSemicontinuous_poissonMaximalFunction {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f volume) :
    LowerSemicontinuous (poissonMaximalFunction f) :=
  lowerSemicontinuous_smoothMaximalFunction (continuous_euclideanPoissonKernel n)
    (norm_euclideanPoissonKernel_le n) hf

/-- `poissonMaximalFunction` is Borel measurable for any integrable `f`. -/
theorem measurable_poissonMaximalFunction {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f volume) :
    Measurable (poissonMaximalFunction f) :=
  (lowerSemicontinuous_poissonMaximalFunction hf).measurable

/-- **Hardy–Littlewood majorization for the nontangential Poisson maximal function.** -/
theorem exists_nontangentialPoissonMaximalFunction_le_mul_maximalFunction (n : ℕ) (α : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f : EuclideanSpace ℝ (Fin n) → ℂ},
      AEStronglyMeasurable f volume → ∀ x : EuclideanSpace ℝ (Fin n),
        nontangentialPoissonMaximalFunction α f x ≤ C * maximalFunction volume f x := by
  set c : ℝ := 2 * ((n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹
  have hc0 : 0 ≤ c := by positivity
  let ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (c * (1 + r ^ 2) ^ (-((n + 1 : ℝ) / 2)))
  have hρ_anti : AntitoneOn ρ (Ici 0) := by
    intro a ha b _ hab
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc0)
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (Set.mem_Ici.1 ha) hab 2
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hρ_bound : ∀ z : EuclideanSpace ℝ (Fin n), ‖euclideanPoissonKernel n z‖ₑ ≤ ρ ‖z‖ := by
    intro z
    rw [euclideanPoissonKernel_def, ← eNorm_norm, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hc0 (Real.rpow_nonneg (by positivity) _)),
      Real.eNorm_of_nonneg (mul_nonneg hc0 (Real.rpow_nonneg (by positivity) _))]
  have hmass : ∫⁻ z : EuclideanSpace ℝ (Fin n), ρ ‖z‖ ∂volume ≠ ∞ := by
    have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (n + 1 : ℝ) := by
      rw [finrank_euclideanSpace_fin]; linarith
    have hint : Integrable
        (fun z : EuclideanSpace ℝ (Fin n) => c * (1 + ‖z‖ ^ 2) ^ (-((n + 1 : ℝ) / 2))) volume := by
      have hraw := (integrable_rpow_neg_one_add_norm_sq (μ := volume)
        (r := (n + 1 : ℝ)) hfin).const_mul c
      simpa only [neg_div] using hraw
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
      mul_nonneg hc0 (Real.rpow_nonneg (by positivity) _))).1 hint.hasFiniteIntegral |>.ne
  refine ⟨∫⁻ z : EuclideanSpace ℝ (Fin n), ρ (max (‖z‖ - α) 0) ∂volume,
    lintegral_comp_max_sub_zero_ne_top hρ_anti ENNReal.ofReal_ne_top hmass α,
    fun hf x => ?_⟩
  have hdk (t : ℝ) : dilationKernel t (euclideanPoissonKernel n) =
      fun z => (t ^ finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ •
        euclideanPoissonKernel n (t⁻¹ • z) := funext (dilationKernel_def t _)
  simpa only [nontangentialPoissonMaximalFunction_def, nontangentialSmoothMaximalFunction,
    hdk] using
    iSup_eNorm_convolution_dilation_le_of_dist_lt hρ_anti
      (Eventually.of_forall hρ_bound) hf x α

/-- **`L¹` lower semicontinuity of `poissonMaximalFunction`** via Fatou's lemma. -/
theorem lintegral_poissonMaximalFunction_le_liminf {f : ℕ → EuclideanSpace ℝ (Fin n) → ℂ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ∀ j, Integrable (f j) volume)
    (hg : Integrable g volume)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂volume) atTop (nhds 0)) :
    ∫⁻ x, poissonMaximalFunction g x ∂volume ≤
      liminf (fun j => ∫⁻ x, poissonMaximalFunction (f j) x ∂volume) atTop :=
  lintegral_smoothMaximalFunction_le_liminf (continuous_euclideanPoissonKernel n)
    (norm_euclideanPoissonKernel_le n) hf hg htend

/-- Rewrite the 1D Poisson convolution `(P_{x 0} ⋆ 1_{[0, 1]}) x` as a real set integral over
`S = {z | z 0 ∈ [x 0 - 1, x 0]}`. -/
private theorem convolution_euclideanPoissonKernel_indicator_Icc_eq
    (x : EuclideanSpace ℝ (Fin 1)) :
    (dilationKernel (x 0) (euclideanPoissonKernel 1) ⋆[lsmul ℂ ℂ, volume]
      Set.indicator {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1}
        (fun _ => (1 : ℂ))) x =
      ((∫ z in EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Icc (x 0 - 1) (x 0),
        (x 0)⁻¹ * (2 * ((1 + 1 : ℝ) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ *
          (1 + ‖(x 0)⁻¹ • z‖ ^ 2) ^ (-(1 : ℝ))) ∂volume : ℝ) : ℂ) := by
  set f : EuclideanSpace ℝ (Fin 1) → ℂ :=
    Set.indicator {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1} (fun _ => (1 : ℂ))
  set S : Set (EuclideanSpace ℝ (Fin 1)) :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Icc (x 0 - 1) (x 0)
  set c : ℝ := 2 * ((1 + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z =>
    (x 0)⁻¹ * (c * (1 + ‖(x 0)⁻¹ • z‖ ^ 2) ^ (-(1 : ℝ)))
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hS_iff : ∀ z : EuclideanSpace ℝ (Fin 1), z ∈ S ↔ (x - z) 0 ∈ Icc (0 : ℝ) 1 := fun z => by
    simp only [S, mem_preimage, PiLp.proj_apply, mem_Icc, PiLp.sub_apply]
    exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩⟩
  rw [convolution_def, ← integral_indicator hS_meas]
  trans (∫ z, ((S.indicator g z : ℝ) : ℂ) ∂volume)
  swap
  · exact integral_ofReal
  congr 1; ext z
  by_cases hz : z ∈ S
  · have hf1 : f (x - z) = 1 :=
      Set.indicator_of_mem (s := {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1})
        ((hS_iff z).1 hz) _
    rw [Set.indicator_of_mem hz, lsmul_apply, hf1, smul_eq_mul, mul_one, dilationKernel_def,
      euclideanPoissonKernel_def, finrank_euclideanSpace_fin, pow_one,
      Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    simp only [g, c]
    norm_num
  · have hf0 : f (x - z) = 0 :=
      Set.indicator_of_notMem (s := {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1})
        (mt (hS_iff z).2 hz) _
    simp [Set.indicator_of_notMem hz, hf0]

/-- Lower bound `P^*(1_{[0, 1]})(x) ≥ (c_1 / 2) * (x 0)⁻¹` for `x 0 ≥ 1` on `ℝ¹`. -/
private theorem poissonMaximalFunction_indicator_Icc_ge {x : EuclideanSpace ℝ (Fin 1)}
    (hx : 1 ≤ x 0) :
    ENNReal.ofReal
      (2 * ((1 + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ / 2 *
        (x 0)⁻¹) ≤
      poissonMaximalFunction
        (Set.indicator {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1}
          (fun _ => (1 : ℂ))) x := by
  set S : Set (EuclideanSpace ℝ (Fin 1)) :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Icc (x 0 - 1) (x 0)
  set c : ℝ := 2 * ((1 + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z =>
    (x 0)⁻¹ * (c * (1 + ‖(x 0)⁻¹ • z‖ ^ 2) ^ (-(1 : ℝ)))
  have hc0 : 0 ≤ c := by positivity
  have hxpos : 0 < x 0 := lt_of_lt_of_le zero_lt_one hx
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hS_vol : volume S = 1 := by
    rw [(volume_preserving_euclideanSpace_proj (ι := Fin 1) 0).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]; simp
  refine le_trans ?_ (eNorm_convolution_dilationKernel_le_poissonMaximalFunction _ hxpos x)
  rw [convolution_euclideanPoissonKernel_indicator_Icc_eq x, ← ofReal_norm, Complex.norm_real]
  -- On `S`, `0 ≤ z 0 ≤ x 0`, so `‖(x 0)⁻¹ • z‖ ≤ 1` and `g z ≥ c / 2 * (x 0)⁻¹`.
  have hg_ge : ∀ z ∈ S, c / 2 * (x 0)⁻¹ ≤ g z := fun z (hz : z 0 ∈ Icc (x 0 - 1) (x 0)) => by
    have hznorm : ‖z‖ ≤ x 0 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [hz.1] : 0 ≤ z 0)]
      exact hz.2
    have hscaled : ‖(x 0)⁻¹ • z‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le)]
      exact (mul_le_mul_of_nonneg_left hznorm (inv_nonneg.2 hxpos.le)).trans_eq
        (inv_mul_cancel₀ hxpos.ne')
    have hinv : (2 : ℝ)⁻¹ ≤ (1 + ‖(x 0)⁻¹ • z‖ ^ 2) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      exact inv_anti₀ (by positivity) (by nlinarith [norm_nonneg ((x 0)⁻¹ • z)])
    calc c / 2 * (x 0)⁻¹ = (x 0)⁻¹ * (c * (2 : ℝ)⁻¹) := by ring
      _ ≤ g z :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hc0) (inv_nonneg.2 hxpos.le)
  have hg_int : IntegrableOn g S volume :=
    Integrable.mono' (integrableOn_const (C := (x 0)⁻¹ * c) (by rw [hS_vol]; simp))
      ((continuous_const.mul (continuous_const.mul
        ((continuous_const.add ((continuous_const_smul (x 0)⁻¹).norm.pow 2)).rpow_const
          fun z => Or.inl (by positivity : (0 : ℝ) < 1 + ‖(x 0)⁻¹ • z‖ ^ 2).ne')))
        |>.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hxpos.le)
          (mul_nonneg hc0 (Real.rpow_nonneg (by positivity) _)))]
        have hle : (1 + ‖(x 0)⁻¹ • z‖ ^ 2) ^ (-(1 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖(x 0)⁻¹ • z‖]) (by norm_num)
        exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.2 hxpos.le))
  have hint_ge : c / 2 * (x 0)⁻¹ ≤ ∫ z in S, g z ∂volume := by
    calc c / 2 * (x 0)⁻¹ = ∫ _ in S, (c / 2 * (x 0)⁻¹) ∂volume := by
          rw [setIntegral_const, Measure.real, hS_vol, ENNReal.toReal_one, smul_eq_mul, one_mul]
      _ ≤ ∫ z in S, g z ∂volume :=
          setIntegral_mono_on (integrableOn_const (by rw [hS_vol]; simp)) hg_int hS_meas hg_ge
  exact ENNReal.ofReal_le_ofReal (by rwa [Real.norm_of_nonneg (le_trans (by positivity) hint_ge)])

/-- On `ℝ¹`, the indicator `1_{[0, 1]}` has non-integrable Poisson maximal
function, `∫⁻ P^*(1_{[0, 1]}) = ∞`, witnessing `1_{[0, 1]} ∉ H¹(ℝ)` despite `1_{[0, 1]} ∈ L¹(ℝ)`. -/
theorem lintegral_poissonMaximalFunction_indicator_Icc_eq_top :
    ∫⁻ x : EuclideanSpace ℝ (Fin 1),
      poissonMaximalFunction (Set.indicator {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1}
        (fun _ => (1 : ℂ))) x ∂volume = ∞ := by
  set c : ℝ := 2 * ((1 + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹
  have hc_pos : 0 < c := by
    have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
        isBounded_ball.measure_lt_top.ne
    positivity
  let π : EuclideanSpace ℝ (Fin 1) → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hge : ∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (c / 2 * t⁻¹) ∂volume ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin 1),
        poissonMaximalFunction (Set.indicator {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1}
          (fun _ => (1 : ℂ))) x ∂volume := by
    calc ∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (c / 2 * t⁻¹) ∂volume
        = ∫⁻ x in π ⁻¹' Ici (1 : ℝ), ENNReal.ofReal (c / 2 * (π x)⁻¹) ∂volume :=
          ((volume_preserving_euclideanSpace_proj (ι := Fin 1) 0).setLIntegral_comp_preimage_emb
            (measurableEmbedding_euclideanSpace_proj 0) _ _).symm
      _ ≤ ∫⁻ x in π ⁻¹' Ici (1 : ℝ), poissonMaximalFunction
            (Set.indicator {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1}
              (fun _ => (1 : ℂ))) x ∂volume :=
          setLIntegral_mono' (measurableSet_Ici.preimage
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable) fun x hx =>
            poissonMaximalFunction_indicator_Icc_ge hx
      _ ≤ _ := setLIntegral_le_lintegral _ _
  exact top_unique ((lintegral_Ici_mul_inv_eq_top (half_pos hc_pos) zero_lt_one) ▸ hge)

end Poisson

end TauCeti

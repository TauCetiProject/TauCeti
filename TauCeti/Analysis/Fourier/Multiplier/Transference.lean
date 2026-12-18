/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Norm
public import TauCeti.Analysis.Fourier.Torus.Projection
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Multiplier.Density
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.MeasureTheory.Integral.LatticeRiemannSum

/-!
# Euclidean Fourier multipliers from uniformly bounded torus multipliers

Let `d ≥ 1`, let `m : ℝᵈ → 𝓛(X, Y)` be strongly continuous off the origin, and let `εₙ → 0⁺`.
Suppose that for all large `n` the lattice symbol `k ↦ m (εₙ k)` acts on mean-zero trigonometric
polynomials on the torus `𝕋ᵈ` with the uniform bound `C` on Bochner `Lᵖ`, `1 < p < ∞`:

`‖∑_{k ∈ s} eₖ • m (εₙ k) cₖ‖_{Lᵖ(𝕋ᵈ; Y)} ≤ C ‖∑_{k ∈ s} eₖ • cₖ‖_{Lᵖ(𝕋ᵈ; X)}` for `0 ∉ s`.

Then `m` is a Fourier multiplier on `Lᵖ(ℝᵈ)` with the same bound
(`TauCeti.fourierMultiplierBound_of_forall_eLpNorm_sum_mFourier_smul_le`), and the multiplier
norm is at most the `liminf` of the torus bounds
(`TauCeti.fourierMultiplierNorm_le_liminf_of_forall_eLpNorm_sum_mFourier_smul_le`). No bound
on the symbol is assumed: testing single modes bounds `‖m ξ‖` by `C` off the origin.

For a smooth compactly supported input `φ` and a small mesh `ε`, read `φ (ε⁻¹ •)` on the torus
through the centred cube of side one. Its Fourier coefficients are, up to unimodular phases, the
samples `εᵈ 𝓕 φ (ε k)`, and its `Lᵖ` norm is `ε^(d/p) ‖φ‖ₚ`. Truncating its Fourier series off
the zero mode and off a finite set of small tail mass gives a mean-zero trigonometric polynomial
to which the torus bound applies. Reading the output at the points `ε x + c` of the torus, the
output polynomial is a truncated Riemann sum for `𝓕⁻ (m · 𝓕 φ) (x)` over the lattice `ε ℤᵈ`
(`TauCeti.tendsto_pow_smul_tsum_comp_smul_latticePoint`); its `Lᵖ` norm on the cube of side
`ε⁻¹` is `ε^(-d/p)` times its torus norm. Fatou's lemma then bounds `‖𝓕⁻ (m · 𝓕 φ)‖ₚ` by
`C ‖φ‖ₚ`, the zero mode costing `ε^(d - d/p) ‖φ‖₁ → 0` because `p > 1`. Joint density of
test functions extends the estimate to the whole inverse Fourier core.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.7.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set Module UnitAddTorus TauCeti.UnitAddTorus
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace ContDiff SchwartzMap

namespace TauCeti

variable {d : Type*} [Fintype d] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- The centre of the unit cube, at which the torus is cut open. -/
private abbrev cubeCentre : EuclideanSpace ℝ d := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- **Single modes bound the symbol.** If the lattice symbols `k ↦ m (εₙ k)`, `εₙ → 0⁺`, act on
mean-zero trigonometric polynomials with bound `C`, a symbol strongly continuous off the origin
has norm at most `C` there. -/
private theorem norm_le_of_forall_eLpNorm_sum_mFourier_smul_le {m : EuclideanSpace ℝ d → X →L[ℂ] Y}
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0)) {C : ℝ≥0}
    (hC : ∀ᶠ n in atTop, ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X), 0 ∉ s →
      eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • m (ε n • latticePoint k) (c k)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume)
    {ξ : EuclideanSpace ℝ d} (hξ : ξ ≠ 0) : ‖m ξ‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg fun x ↦ ?_
  -- The lattice points `εₙ ⌊εₙ⁻¹ ξ⌋` approach `ξ`, and are eventually nonzero.
  set k : ℕ → d → ℤ := fun n i ↦ ⌊(ε n)⁻¹ * ξ i⌋
  have hk : Tendsto (fun n ↦ ε n • latticePoint (k n)) atTop (𝓝 ξ) :=
    (tendsto_inv_smul_latticePoint_floor (tendsto_inv_nhdsGT_zero.comp hε) ξ).congr
      fun n ↦ by simp only [Function.comp_apply, inv_inv, k]
  refine le_of_tendsto ((hm x).continuousAt (isOpen_compl_singleton.mem_nhds hξ)
    |>.tendsto.comp hk).norm ?_
  filter_upwards [hk.eventually_ne hξ, hC] with n hn hCn
  have hk0 : k n ≠ 0 := fun h ↦ hn (by rw [h, show latticePoint (0 : d → ℤ) = 0 by ext; simp,
    smul_zero])
  have h := hCn {k n} (fun _ ↦ x) (by simpa [eq_comm] using hk0)
  simp only [Finset.sum_singleton] at h
  -- A single mode `t ↦ e_k(t) • y` has `Lᵖ` norm `‖y‖` on the torus.
  have hconst (t : UnitAddTorus d) : ‖mFourier (k n) t‖ₑ = 1 := by
    rw [← ofReal_norm, norm_mFourier_apply, ENNReal.ofReal_one]
  rw [eLpNorm_congr_eNorm_ae (f := fun t ↦ mFourier (k n) t • m (ε n • latticePoint (k n)) x)
      (g := fun _ : UnitAddTorus d ↦ m (ε n • latticePoint (k n)) x) (by fun_prop)
      aestronglyMeasurable_const (.of_forall fun t ↦ by rw [eNorm_smul, hconst, one_mul]),
    eLpNorm_congr_eNorm_ae (f := fun t ↦ mFourier (k n) t • x) (g := fun _ : UnitAddTorus d ↦ x)
      (by fun_prop) aestronglyMeasurable_const
      (.of_forall fun t ↦ by rw [eNorm_smul, hconst, one_mul]),
    eLpNorm_const _ hp0 (NeZero.ne volume), eLpNorm_const _ hp0 (NeZero.ne volume), measure_univ,
    ENNReal.one_rpow, mul_one, mul_one] at h
  have h' := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) h
  simpa [ENNReal.toReal_mul, toReal_eNorm] using h'

/-- The phase `𝐞 (-⟪c, k⟫)` of the cube centre `c` at the lattice point `k`. -/
private abbrev cubePhase (k : d → ℤ) : ℂ := (𝐞 (-⟪cubeCentre, latticePoint k⟫) : ℂ)

/-- The samples `εᵈ 𝓕 φ (ε k)` of the Fourier transform of `φ` on the lattice `ε ℤᵈ`. -/
private abbrev sampledFourier (φ : EuclideanSpace ℝ d → X) (ε : ℝ) (k : d → ℤ) : X :=
  ε ^ Fintype.card d • 𝓕 φ (ε • latticePoint k)

/-- The centred cube `[-R/2, R/2]ᵈ`. -/
private abbrev centredCube (R : ℝ) : Set (EuclideanSpace ℝ d) :=
  {y | ∀ i, y i ∈ Icc (-(R / 2)) (R / 2)}

private theorem norm_cubePhase (k : d → ℤ) : ‖cubePhase k‖ = 1 := Circle.norm_coe _

omit [CompleteSpace X] in
private theorem summable_norm_sampledFourier {φ : EuclideanSpace ℝ d → X} {s K : ℝ}
    (hs : (Fintype.card d : ℝ) < s) (ha : ∀ ξ, ‖𝓕 φ ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-s)) {ε : ℝ}
    (hε : 0 < ε) : Summable fun k ↦ ‖sampledFourier φ ε k‖ := by
  refine ((summable_norm_comp_smul_latticePoint hs ha hε).mul_left (ε ^ Fintype.card d)).congr
    fun k ↦ ?_
  simp [norm_smul, abs_of_pos hε]

omit [CompleteSpace X] in
/-- The Fourier transform of a smooth compactly supported function decays faster than
`(1 + ‖ξ‖) ^ (-(d + 1))`. -/
private theorem exists_norm_fourier_le_of_hasCompactSupport {φ : EuclideanSpace ℝ d → X}
    (hφd : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ K : ℝ, ∀ ξ, ‖𝓕 φ ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-((Fintype.card d : ℝ) + 1)) := by
  set ψ : 𝓢(EuclideanSpace ℝ d, X) := hφc.toSchwartzMap hφd
  have hψφ : ⇑ψ = φ := funext (hφc.toSchwartzMap_toFun hφd)
  obtain ⟨K, -, hK⟩ := SchwartzMap.exists_norm_le_mul_one_add_norm_pow_inv
    (E' := EuclideanSpace ℝ d) (𝓕 ψ : 𝓢(EuclideanSpace ℝ d, X)) (Fintype.card d + 1)
  refine ⟨K, fun ξ ↦ ?_⟩
  have h := hK 1 ξ ξ (by rw [one_mul])
  rw [SchwartzMap.fourier_coe, hψφ, one_pow, mul_one] at h
  rwa [Real.rpow_neg (by positivity), ← Nat.cast_succ, Real.rpow_natCast]

/-- **The torus picture of a dilated input.** Let `φ` be continuous, vanish outside the ball of
radius `ρ`, and have Fourier transform with polynomial decay of order `s > d`. For `0 < ε` with
`2 ε ρ ≤ 1`, the Fourier series on the torus with coefficients `εᵈ 𝓕 φ (ε k)`, twisted by the
phases of the cube centre, has `Lᵖ` norm `ε^(d/p) ‖φ‖ₚ`: it is `φ (ε⁻¹ •)` read through the
centred cube of side one. -/
private theorem eLpNorm_tsum_mFourier_smul_sampledFourier {φ : EuclideanSpace ℝ d → X}
    (hφ : Continuous φ) {ρ : ℝ} (hsupp : ∀ v, ρ < ‖v‖ → φ v = 0) {s K : ℝ}
    (hs : (Fintype.card d : ℝ) < s) (ha : ∀ ξ, ‖𝓕 φ ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-s)) {ε : ℝ}
    (hε : 0 < ε) (hερ : 2 * ε * ρ ≤ 1) (p : ℝ≥0∞) :
    eLpNorm (fun t ↦ ∑' k, mFourier k t • (cubePhase k • sampledFourier φ ε k)) p volume =
      ENNReal.ofReal (ε ^ Fintype.card d) ^ (1 / p).toReal * eLpNorm φ p volume := by
  have hR : 0 < ε⁻¹ := inv_pos.2 hε
  set T : UnitAddTorus d → X := fun t ↦ φ (ε⁻¹ • (toEuclideanSpaceIoc t - cubeCentre))
  -- `φ` lives in the centred cube of side `ε⁻¹`.
  have hcube : (centredCube ε⁻¹).indicator φ = φ := by
    refine indicator_eq_self.2 fun v hv ↦ ?_
    have hv : ‖v‖ ≤ ρ := not_lt.1 fun h ↦ hv (hsupp v h)
    have hρ : ρ ≤ ε⁻¹ / 2 := by
      calc ρ = 2 * ε * ρ * (ε⁻¹ / 2) := by field_simp
        _ ≤ 1 * (ε⁻¹ / 2) := by gcongr
        _ = ε⁻¹ / 2 := one_mul _
    exact fun i ↦ abs_le.1 (((PiLp.norm_apply_le v i).trans hv).trans hρ |>.trans_eq' (by simp))
  have hcoef (k : d → ℤ) : mFourierCoeff T k = cubePhase k • sampledFourier φ ε k := by
    rw [mFourierCoeff_comp_smul_toEuclideanSpaceIoc_sub hφ.aestronglyMeasurable hR, hcube, inv_inv,
      inv_pow, inv_inv, smul_comm]
  have hsum : Summable fun k ↦ ‖cubePhase k • sampledFourier φ ε k‖ := by
    simpa [norm_smul, norm_cubePhase] using summable_norm_sampledFourier hs ha hε
  have hS : Integrable fun t ↦ ∑' k, mFourier k t • (cubePhase k • sampledFourier φ ε k) :=
    (continuous_tsum (fun k ↦ by fun_prop) hsum fun k t ↦ by
      rw [norm_smul, norm_mFourier_apply, one_mul]).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  obtain ⟨B, hB⟩ := hφ.bounded_above_of_compact_support (HasCompactSupport.intro
    (isCompact_closedBall 0 ρ) fun v hv ↦ hsupp v (by simpa using hv))
  have hT : Integrable T :=
    .of_bound (hφ.comp_aestronglyMeasurable
      (measurable_smul_toEuclideanSpaceIoc_sub ε⁻¹).aestronglyMeasurable) B
      (.of_forall fun t ↦ hB _)
  have hae := hS.ae_eq_of_forall_mFourierCoeff_eq hT fun k ↦ by
    rw [mFourierCoeff_tsum_mFourier_smul hsum, hcoef]
  rw [eLpNorm_congr_ae hae, eLpNorm_comp_smul_toEuclideanSpaceIoc_sub hφ.aestronglyMeasurable hR,
    eLpNorm_restrict_eq_of_support_subset hφ.aestronglyMeasurable
      (hcube ▸ Set.support_indicator_subset), inv_pow, inv_inv]

omit [NormedSpace ℂ Y] [CompleteSpace Y] in
/-- **Rescaling the torus.** Read at the points `ε x + c` of the torus, with `x` in the cube of
side `ε⁻¹`, a continuous torus function has `Lᵖ` norm `ε^(-d/p)` times its torus norm. -/
private theorem eLpNorm_eq_mul_eLpNorm_indicator_comp_proj {F : UnitAddTorus d → Y}
    (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) (p : ℝ≥0∞) :
    eLpNorm F p volume = ENNReal.ofReal (ε ^ Fintype.card d) ^ (1 / p).toReal *
      eLpNorm ((centredCube ε⁻¹).indicator fun x ↦ F (proj (ε • x + cubeCentre))) p volume := by
  have h := eLpNorm_comp_smul_toEuclideanSpaceIoc_sub (p := p)
    (f := fun x ↦ F (proj (ε • x + cubeCentre)))
    (by fun_prop : Continuous fun x ↦ F (proj (ε • x + cubeCentre))).aestronglyMeasurable
    (inv_pos.2 hε)
  have hfun : (fun t ↦ F (proj (ε • ε⁻¹ • (toEuclideanSpaceIoc t - cubeCentre) +
      cubeCentre))) = F := funext fun t ↦ by
    rw [smul_inv_smul₀ hε.ne', sub_add_cancel, proj_toEuclideanSpaceIoc]
  rw [hfun, inv_pow, inv_inv] at h
  rw [h, eLpNorm_indicator_eq_eLpNorm_restrict
    (PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Icc).nullMeasurableSet]

/-- **The input polynomial.** Cutting the torus picture of `φ (ε⁻¹ •)` down to the modes of a finite
set `s ∋ 0` with tail mass `τ`, and then removing the zero mode, costs at most the mass `τ` and
the zero mode `εᵈ ‖𝓕 φ 0‖`. -/
private theorem eLpNorm_sum_erase_zero_mFourier_smul_le {φ : EuclideanSpace ℝ d → X}
    (hφ : Continuous φ) {ρ : ℝ} (hsupp : ∀ v, ρ < ‖v‖ → φ v = 0) {s K : ℝ}
    (hs : (Fintype.card d : ℝ) < s) (ha : ∀ ξ, ‖𝓕 φ ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-s)) {ε : ℝ}
    (hε : 0 < ε) (hερ : 2 * ε * ρ ≤ 1) {s₁ : Finset (d → ℤ)} (h0 : 0 ∈ s₁) {τ : ℝ}
    (htail : ∑' k : ↑((s₁ : Set (d → ℤ))ᶜ), ‖sampledFourier φ ε k‖ ≤ τ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun t ↦ ∑ k ∈ s₁.erase 0, mFourier k t • (cubePhase k • sampledFourier φ ε k)) p
        volume ≤
      ENNReal.ofReal (ε ^ Fintype.card d) ^ (1 / p).toReal * eLpNorm φ p volume +
        ENNReal.ofReal (ε ^ Fintype.card d * ‖𝓕 φ 0‖ + τ) := by
  set P : UnitAddTorus d → X := fun t ↦
    ∑ k ∈ s₁, mFourier k t • (cubePhase k • sampledFourier φ ε k)
  set S : UnitAddTorus d → X := fun t ↦ ∑' k, mFourier k t • (cubePhase k • sampledFourier φ ε k)
  have hsum := summable_norm_sampledFourier hs ha hε
  have hnorm (k : d → ℤ) (t : UnitAddTorus d) :
      ‖mFourier k t • (cubePhase k • sampledFourier φ ε k)‖ = ‖sampledFourier φ ε k‖ := by
    rw [norm_smul, norm_mFourier_apply, one_mul, norm_smul, norm_cubePhase, one_mul]
  have hSc : Continuous S := continuous_tsum (fun k ↦ by fun_prop) hsum fun k t ↦ (hnorm k t).le
  -- The tail of the Fourier series has sup norm at most `τ`.
  have hPS : eLpNorm (P - S) p volume ≤ ENNReal.ofReal τ := by
    have hb (t : UnitAddTorus d) : ‖(P - S) t‖ ≤ τ := by
      have hsum' : Summable fun k ↦ ‖mFourier k t • (cubePhase k • sampledFourier φ ε k)‖ := by
        simpa [hnorm] using hsum
      rw [Pi.sub_apply, norm_sub_rev]
      dsimp only [P, S]
      rw [← hsum'.of_norm.sum_add_tsum_compl (s := s₁), add_sub_cancel_left]
      exact (norm_tsum_le_tsum_norm (hsum'.subtype _)).trans (by simpa [hnorm])
    simpa using eLpNorm_le_of_ae_bound (p := p) (μ := volume)
      ((by fun_prop : Continuous P).sub hSc).aestronglyMeasurable (.of_forall hb)
  have hzero : ‖cubePhase (0 : d → ℤ) • sampledFourier φ ε 0‖ₑ =
      ENNReal.ofReal (ε ^ Fintype.card d * ‖𝓕 φ 0‖) := by
    have hl : latticePoint (0 : d → ℤ) = 0 := by ext; simp
    rw [← ofReal_norm, norm_smul, norm_cubePhase, one_mul]
    simp [norm_smul, abs_of_pos hε, hl]
  have hP : (fun t ↦ ∑ k ∈ s₁.erase 0, mFourier k t • (cubePhase k • sampledFourier φ ε k)) =
      P - fun _ ↦ cubePhase 0 • sampledFourier φ ε 0 := funext fun t ↦ by
    rw [Finset.sum_erase_eq_sub h0, Pi.sub_apply, mFourier_zero, one_apply, one_smul]
  rw [hP]
  calc eLpNorm (P - fun _ ↦ cubePhase 0 • sampledFourier φ ε 0) p volume
      ≤ eLpNorm P p volume +
          eLpNorm (fun _ : UnitAddTorus d ↦ cubePhase 0 • sampledFourier φ ε 0) p volume :=
        eLpNorm_sub_le hp
    _ ≤ (eLpNorm S p volume + eLpNorm (P - S) p volume) +
          ‖cubePhase (0 : d → ℤ) • sampledFourier φ ε 0‖ₑ := by
        gcongr
        · calc eLpNorm P p volume = eLpNorm (S + (P - S)) p volume := by rw [add_sub_cancel]
            _ ≤ _ := eLpNorm_add_le hp
        · rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (NeZero.ne volume), measure_univ,
            ENNReal.one_rpow, mul_one]
    _ ≤ (ENNReal.ofReal (ε ^ Fintype.card d) ^ (1 / p).toReal * eLpNorm φ p volume +
          ENNReal.ofReal τ) + ENNReal.ofReal (ε ^ Fintype.card d * ‖𝓕 φ 0‖) := by
        rw [eLpNorm_tsum_mFourier_smul_sampledFourier hφ hsupp hs ha hε hερ, hzero]
        gcongr
    _ = _ := by
        have hτ : 0 ≤ τ := (tsum_nonneg fun _ ↦ norm_nonneg _).trans htail
        rw [add_assoc, ← ENNReal.ofReal_add hτ (by positivity), add_comm τ]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Read at the points `ε x + c` of the torus, a trigonometric polynomial whose coefficients carry
the phases of the cube centre `c` is a sum of plane waves of the lattice `ε ℤᵈ`. -/
private theorem sum_mFourier_proj_smul_add_cubeCentre (m : EuclideanSpace ℝ d → X →L[ℂ] Y)
    (ε : ℝ) (A : (d → ℤ) → X) (s : Finset (d → ℤ)) (x : EuclideanSpace ℝ d) :
    ∑ k ∈ s, mFourier k (proj (ε • x + cubeCentre)) • m (ε • latticePoint k) (cubePhase k • A k) =
      ∑ k ∈ s, (𝐞 ⟪ε • latticePoint k, x⟫ : ℂ) • m (ε • latticePoint k) (A k) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mFourier_proj, map_smul, smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
    inner_add_left, add_neg_cancel_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm]

omit [CompleteSpace X] in
/-- **The output polynomial is a truncated Riemann sum.** Read at `ε x + c`, the output
polynomial differs from the Riemann sum of `𝐞 ⟪·, x⟫ • m (·) (𝓕 φ ·)` over `ε ℤᵈ` by at most `C`
times the tail mass `τ`, when `m` is bounded by `C` and vanishes at the origin. -/
private theorem dist_pow_smul_tsum_sum_erase_zero_le {m : EuclideanSpace ℝ d → X →L[ℂ] Y}
    {C : ℝ≥0} (hmb : ∀ ξ, ‖m ξ‖ ≤ C) (hm0 : m 0 = 0) {φ : EuclideanSpace ℝ d → X} {s K : ℝ}
    (hs : (Fintype.card d : ℝ) < s) (ha : ∀ ξ, ‖𝓕 φ ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-s)) {ε : ℝ}
    (hε : 0 < ε) {s₁ : Finset (d → ℤ)} {τ : ℝ}
    (htail : ∑' k : ↑((s₁ : Set (d → ℤ))ᶜ), ‖sampledFourier φ ε k‖ ≤ τ)
    (x : EuclideanSpace ℝ d) :
    dist (ε ^ Fintype.card d • ∑' k : d → ℤ,
        (𝐞 ⟪ε • latticePoint k, x⟫ : ℂ) • m (ε • latticePoint k) (𝓕 φ (ε • latticePoint k)))
      (∑ k ∈ s₁.erase 0, mFourier k (proj (ε • x + cubeCentre)) •
        m (ε • latticePoint k) (cubePhase k • sampledFourier φ ε k)) ≤ C * τ := by
  set F : (d → ℤ) → Y := fun k ↦
    (𝐞 ⟪ε • latticePoint k, x⟫ : ℂ) • m (ε • latticePoint k) (sampledFourier φ ε k)
  have hsum := summable_norm_sampledFourier hs ha hε
  have hF (k : d → ℤ) : ‖F k‖ ≤ C * ‖sampledFourier φ ε k‖ := by
    rw [norm_smul, Circle.norm_coe, one_mul]
    exact (m _).le_of_opNorm_le (hmb _) _
  have hFs : Summable fun k ↦ ‖F k‖ :=
    (hsum.mul_left (C : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF
  have hRF : ε ^ Fintype.card d • ∑' k : d → ℤ, (𝐞 ⟪ε • latticePoint k, x⟫ : ℂ) •
      m (ε • latticePoint k) (𝓕 φ (ε • latticePoint k)) = ∑' k, F k := by
    rw [← tsum_const_smul'']
    refine tsum_congr fun k ↦ ?_
    rw [smul_comm, ← ContinuousLinearMap.map_smul_of_tower]
  have h0 : latticePoint (0 : d → ℤ) = 0 := by ext; simp
  rw [sum_mFourier_proj_smul_add_cubeCentre, Finset.sum_erase _ (by simp [h0, hm0]), hRF,
    dist_eq_norm]
  calc ‖∑' k, F k - ∑ k ∈ s₁, F k‖ ≤ ∑' k : ↑((s₁ : Set (d → ℤ))ᶜ), ‖F k‖ := by
        rw [← hFs.of_norm.sum_add_tsum_compl (s := s₁), add_sub_cancel_left]
        exact norm_tsum_le_tsum_norm (hFs.subtype _)
    _ ≤ ∑' k : ↑((s₁ : Set (d → ℤ))ᶜ), C * ‖sampledFourier φ ε k‖ :=
        (hFs.subtype _).tsum_le_tsum (fun k ↦ hF k) ((hsum.mul_left (C : ℝ)).subtype _)
    _ ≤ C * τ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left htail C.coe_nonneg

omit [CompleteSpace X] in
/-- **Riemann sums of the inverse transform.** For a symbol bounded by `C` and strongly continuous
off the origin, the lattice Riemann sums of `𝓕⁻ (m · 𝓕 φ)` at `x` converge as the mesh tends to
zero. -/
private theorem tendsto_pow_smul_tsum_fourierInv [Nonempty d]
    {m : EuclideanSpace ℝ d → X →L[ℂ] Y} (hm : ∀ y, ContinuousOn (fun ξ ↦ m ξ y) {0}ᶜ)
    {C : ℝ≥0} (hmb : ∀ ξ, ‖m ξ‖ ≤ C) {φ : EuclideanSpace ℝ d → X} (hφ : Integrable φ)
    {s K : ℝ} (hs : (Fintype.card d : ℝ) < s) (ha : ∀ ξ, ‖𝓕 φ ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-s))
    (x : EuclideanSpace ℝ d) :
    Tendsto (fun ε : ℝ ↦ ε ^ Fintype.card d • ∑' k : d → ℤ,
        (𝐞 ⟪ε • latticePoint k, x⟫ : ℂ) • m (ε • latticePoint k) (𝓕 φ (ε • latticePoint k)))
      (𝓝[>] 0) (𝓝 (𝓕⁻ (fun ξ ↦ m ξ (𝓕 φ ξ)) x)) := by
  have hmy (ξ : EuclideanSpace ℝ d) (y : X) : ‖m ξ y‖ ≤ C * ‖y‖ := (m ξ).le_of_opNorm_le (hmb ξ) y
  rw [Real.fourierInv_eq]
  refine tendsto_pow_smul_tsum_comp_smul_latticePoint (A := C * K) (s := s)
    (H := fun ξ ↦ (𝐞 ⟪ξ, x⟫ : ℂ) • m ξ (𝓕 φ ξ)) ?_ hs fun ξ ↦ ?_
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : EuclideanSpace ℝ d))] with ξ hξ
    exact (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ d ↦ (𝐞 ⟪ξ, x⟫ : ℂ)).continuousAt.smul
      ((AddMonoidHomClass.continuousOn_apply_of_bound hm (fun ξ _ y ↦ hmy ξ y)
        hφ.continuous_fourier.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hξ))
  · rw [norm_smul, Circle.norm_coe, one_mul, mul_assoc]
    exact (hmy ξ _).trans (mul_le_mul_of_nonneg_left (ha ξ) C.coe_nonneg)

omit [CompleteSpace Y] in
/-- **One mesh.** At a mesh `ε` with `2 ε ρ ≤ 1` where the torus bound holds, the output polynomial
read on the cube of side `ε⁻¹` has `Lᵖ` norm at most `C (‖φ‖ₚ + η)`, where
`η = ε^(-d/p) (εᵈ ‖𝓕 φ 0‖ + τ)` accounts for the zero mode and the tail mass `τ`. -/
private theorem eLpNorm_indicator_sum_erase_zero_le {m : EuclideanSpace ℝ d → X →L[ℂ] Y}
    {φ : EuclideanSpace ℝ d → X} (hφ : Continuous φ) {ρ : ℝ} (hsupp : ∀ v, ρ < ‖v‖ → φ v = 0)
    {s K : ℝ} (hs : (Fintype.card d : ℝ) < s) (ha : ∀ ξ, ‖𝓕 φ ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-s))
    {ε : ℝ} (hε : 0 < ε) (hερ : 2 * ε * ρ ≤ 1) {s₁ : Finset (d → ℤ)} (h0 : 0 ∈ s₁) {τ : ℝ}
    (htail : ∑' k : ↑((s₁ : Set (d → ℤ))ᶜ), ‖sampledFourier φ ε k‖ ≤ τ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {C : ℝ≥0}
    (hC : ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X), 0 ∉ s →
      eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • m (ε • latticePoint k) (c k)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume) :
    eLpNorm ((centredCube ε⁻¹).indicator fun x ↦ ∑ k ∈ s₁.erase 0,
        mFourier k (proj (ε • x + cubeCentre)) •
          m (ε • latticePoint k) (cubePhase k • sampledFourier φ ε k)) p volume ≤
      C * (eLpNorm φ p volume + ENNReal.ofReal (((ε ^ Fintype.card d) ^ (1 / p).toReal)⁻¹ *
        (ε ^ Fintype.card d * ‖𝓕 φ 0‖ + τ))) := by
  set w : ℝ≥0∞ := ENNReal.ofReal (ε ^ Fintype.card d) ^ (1 / p).toReal
  have hw : w = ENNReal.ofReal ((ε ^ Fintype.card d) ^ (1 / p).toReal) :=
    ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg
  have hw0 : w ≠ 0 := by
    rw [hw]
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) _)).ne'
  have hwtop : w ≠ ⊤ := by rw [hw]; exact ENNReal.ofReal_ne_top
  have hQ := eLpNorm_eq_mul_eLpNorm_indicator_comp_proj (p := p) (ε := ε) (F := fun t ↦
    ∑ k ∈ s₁.erase 0, mFourier k t • m (ε • latticePoint k) (cubePhase k • sampledFourier φ ε k))
    (by fun_prop) hε
  have hη : w⁻¹ * ENNReal.ofReal (ε ^ Fintype.card d * ‖𝓕 φ 0‖ + τ) =
      ENNReal.ofReal (((ε ^ Fintype.card d) ^ (1 / p).toReal)⁻¹ *
        (ε ^ Fintype.card d * ‖𝓕 φ 0‖ + τ)) := by
    rw [hw, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (by positivity) _),
      ← ENNReal.ofReal_mul (by positivity)]
  calc _ = w⁻¹ * (w * eLpNorm ((centredCube ε⁻¹).indicator fun x ↦ ∑ k ∈ s₁.erase 0,
        mFourier k (proj (ε • x + cubeCentre)) •
          m (ε • latticePoint k) (cubePhase k • sampledFourier φ ε k)) p volume) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hw0 hwtop, one_mul]
    _ ≤ w⁻¹ * (C * (w * eLpNorm φ p volume +
          ENNReal.ofReal (ε ^ Fintype.card d * ‖𝓕 φ 0‖ + τ))) := by
        rw [← hQ]
        gcongr
        exact (hC _ _ (Finset.notMem_erase 0 _)).trans (by
          gcongr
          exact eLpNorm_sum_erase_zero_mFourier_smul_le hφ hsupp hs ha hε hερ h0 htail hp)
    _ = _ := by
        rw [← hη, mul_left_comm, mul_add, ← mul_assoc w⁻¹, ENNReal.inv_mul_cancel hw0 hwtop,
          one_mul]

/-- The error `(εₙᴺ)^(-1/p) (εₙᴺ B + εₙᴺ)` from the zero mode and the tail tends to zero as
`εₙ → 0⁺` when `p > 1`. -/
private theorem tendsto_rpow_inv_mul_pow_mul {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0))
    {N : ℕ} (hN : N ≠ 0) {p : ℝ≥0∞} (hp : 1 < p) (B : ℝ) :
    Tendsto (fun n ↦ ((ε n ^ N) ^ (1 / p).toReal)⁻¹ * (ε n ^ N * B + ε n ^ N)) atTop (𝓝 0) := by
  have hr : (1 / p).toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top
      (by simpa using ENNReal.inv_lt_one.2 hp : 1 / p < 1)
  set r := (1 / p).toReal
  have h0 : Tendsto (fun n ↦ ε n ^ N) atTop (𝓝 0) := by
    simpa [zero_pow hN] using (tendsto_nhds_of_tendsto_nhdsWithin hε).pow N
  have h1 := ((Real.continuousAt_rpow_const 0 (1 - r) (Or.inr (by linarith))).tendsto.comp
    h0).mul_const (B + 1)
  rw [Real.zero_rpow (by linarith), zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [hε self_mem_nhdsWithin] with n (hn : 0 < ε n)
  simp only [Function.comp_apply, Real.rpow_sub (pow_pos hn N), Real.rpow_one]
  field_simp

omit [CompleteSpace X] in
/-- At a positive mesh `ε`, a finite set of lattice points containing `0` carries all but `εᵈ` of
the mass of the samples `εᵈ 𝓕 φ (ε k)`. -/
private theorem exists_finset_tsum_compl_norm_sampledFourier_le {φ : EuclideanSpace ℝ d → X}
    {s K : ℝ} (hs : (Fintype.card d : ℝ) < s) (ha : ∀ ξ, ‖𝓕 φ ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-s))
    (ε : ℝ) : ∃ s₁ : Finset (d → ℤ), 0 ∈ s₁ ∧ (0 < ε →
      ∑' k : ↑((s₁ : Set (d → ℤ))ᶜ), ‖sampledFourier φ ε k‖ ≤ ε ^ Fintype.card d) := by
  by_cases hε : 0 < ε
  · obtain ⟨s₀, hs₀⟩ := (summable_norm_sampledFourier hs ha hε).tsum_vanishing
      (Iio_mem_nhds (pow_pos hε _))
    exact ⟨insert 0 s₀, Finset.mem_insert_self _ _, fun _ ↦
      (hs₀ _ (disjoint_compl_left.mono_right (by simp))).le⟩
  · exact ⟨{0}, Finset.mem_singleton_self _, fun h ↦ absurd h hε⟩

/-- **The transference estimate on test functions.** Under the torus bounds, a symbol bounded by
`C`, strongly continuous off the origin and vanishing there satisfies the multiplier estimate
with constant `C` on smooth compactly supported inputs. -/
private theorem eLpNorm_fourierInv_apply_fourier_le [Nonempty d]
    {m : EuclideanSpace ℝ d → X →L[ℂ] Y} (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ)
    {C : ℝ≥0} (hmb : ∀ ξ, ‖m ξ‖ ≤ C) (hm0 : m 0 = 0) {p : ℝ≥0∞} (hp : 1 < p)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0))
    (hC : ∀ᶠ n in atTop, ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X), 0 ∉ s →
      eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • m (ε n • latticePoint k) (c k)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume)
    {φ : EuclideanSpace ℝ d → X} (hφd : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    eLpNorm (𝓕⁻ fun ξ ↦ m ξ (𝓕 φ ξ)) p volume ≤ C * eLpNorm φ p volume := by
  obtain ⟨K, ha⟩ := exists_norm_fourier_le_of_hasCompactSupport hφd hφc
  have hs : (Fintype.card d : ℝ) < Fintype.card d + 1 := lt_add_one _
  obtain ⟨ρ, -, hρ⟩ := hφc.exists_pos_le_norm
  replace hρ (v : EuclideanSpace ℝ d) (hv : ρ < ‖v‖) : φ v = 0 := hρ v hv.le
  -- At each mesh, a finite set `s₁ n ∋ 0` carries all but `ε nᵈ` of the mass of the samples.
  have hsel (n : ℕ) := exists_finset_tsum_compl_norm_sampledFourier_le hs ha (ε n)
  choose s₁ hs₁0 hs₁ using hsel
  -- The output polynomials, read on the cubes of side `(ε n)⁻¹`.
  set g : ℕ → EuclideanSpace ℝ d → Y := fun n ↦
    (centredCube (ε n)⁻¹).indicator fun x ↦ ∑ k ∈ (s₁ n).erase 0,
      mFourier k (proj (ε n • x + cubeCentre)) •
        m (ε n • latticePoint k) (cubePhase k • sampledFourier φ (ε n) k)
  have hgm (n : ℕ) : AEStronglyMeasurable (g n) volume :=
    ((by fun_prop : Continuous fun x ↦ ∑ k ∈ (s₁ n).erase 0,
      mFourier k (proj (ε n • x + cubeCentre)) •
        m (ε n • latticePoint k) (cubePhase k • sampledFourier φ (ε n) k)).aestronglyMeasurable
      ).indicator (PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Icc)
  -- The output polynomials converge to `𝓕⁻ (m · 𝓕 φ)` pointwise.
  have hlim (x : EuclideanSpace ℝ d) :
      Tendsto (fun n ↦ g n x) atTop (𝓝 (𝓕⁻ (fun ξ ↦ m ξ (𝓕 φ ξ)) x)) := by
    have hC0 : Tendsto (fun n ↦ (C : ℝ) * ε n ^ Fintype.card d) atTop (𝓝 0) := by
      simpa [zero_pow Fintype.card_ne_zero] using
        ((tendsto_nhds_of_tendsto_nhdsWithin hε).pow (Fintype.card d)).const_mul (C : ℝ)
    refine ((tendsto_pow_smul_tsum_fourierInv hm hmb
      (hφd.continuous.integrable_of_hasCompactSupport hφc) hs ha x).comp hε).congr_dist
      (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ hC0)
    filter_upwards [hε self_mem_nhdsWithin, (tendsto_inv_nhdsGT_zero.comp hε).eventually_ge_atTop
      (2 * ‖x‖)] with n (hn : 0 < ε n) (hx : 2 * ‖x‖ ≤ (ε n)⁻¹)
    have hxcube : x ∈ centredCube (ε n)⁻¹ := fun i ↦ abs_le.1 <|
      ((PiLp.norm_apply_le x i).trans (by linarith)).trans_eq' (Real.norm_eq_abs _).symm
    rw [Function.comp_apply]
    dsimp only [g]
    rw [indicator_of_mem hxcube]
    exact dist_pow_smul_tsum_sum_erase_zero_le hmb hm0 hs ha hn (hs₁ n hn) x
  -- Fatou's lemma, with the per-mesh bounds.
  have hbound : ∀ᶠ n in atTop, eLpNorm (g n) p volume ≤ C * (eLpNorm φ p volume +
      ENNReal.ofReal (((ε n ^ Fintype.card d) ^ (1 / p).toReal)⁻¹ *
        (ε n ^ Fintype.card d * ‖𝓕 φ 0‖ + ε n ^ Fintype.card d))) := by
    filter_upwards [hC, hε self_mem_nhdsWithin, hε (inter_mem_nhdsWithin _ (Iio_mem_nhds
      (show (0 : ℝ) < 1 / (2 * (|ρ| + 1)) by positivity)))] with n hCn (hn : 0 < ε n) hρn
    have h : ε n < 1 / (2 * (|ρ| + 1)) := hρn.2
    rw [lt_div_iff₀ (by positivity)] at h
    exact eLpNorm_indicator_sum_erase_zero_le hφd.continuous hρ hs ha hn
      (by nlinarith [le_abs_self ρ]) (hs₁0 n) (hs₁ n hn) hp.le hCn
  have hgoal := ENNReal.Tendsto.const_mul ((tendsto_const_nhds (x := eLpNorm φ p volume)).add
    (ENNReal.tendsto_ofReal
      (tendsto_rpow_inv_mul_pow_mul hε (Fintype.card_ne_zero (α := d)) hp ‖𝓕 φ 0‖)))
    (Or.inr (ENNReal.coe_ne_top (r := C)))
  rw [ENNReal.ofReal_zero, add_zero] at hgoal
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm hgm _
    (aestronglyMeasurable_of_tendsto_ae _ hgm (.of_forall hlim)) (.of_forall hlim)).trans
      ((liminf_le_liminf hbound).trans_eq hgoal.liminf_eq)

/-- **Euclidean multipliers from uniformly bounded torus multipliers.** Let `d ≥ 1`, let
`m : ℝᵈ → 𝓛(X, Y)` be strongly continuous off the origin, `1 < p < ∞` and `εₙ → 0⁺`. If for all
large `n` the lattice symbol `k ↦ m (εₙ k)` acts on mean-zero trigonometric polynomials on `𝕋ᵈ`
with the bound `C`, then `m` is a Fourier multiplier on `Lᵖ(ℝᵈ)` with the bound `C`. -/
theorem fourierMultiplierBound_of_forall_eLpNorm_sum_mFourier_smul_le [Nonempty d]
    {m : EuclideanSpace ℝ d → X →L[ℂ] Y} (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ)
    {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ⊤) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0))
    {C : ℝ≥0}
    (hC : ∀ᶠ n in atTop, ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X), 0 ∉ s →
      eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • m (ε n • latticePoint k) (c k)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume) :
    FourierMultiplierBound p m C := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  -- Make the symbol vanish at the origin, a null set.
  set m₀ : EuclideanSpace ℝ d → X →L[ℂ] Y := fun ξ ↦ if ξ = 0 then 0 else m ξ
  have h0 : ∀ᵐ ξ : EuclideanSpace ℝ d, ξ ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  refine FourierMultiplierBound.congr ?_ (h0.mono fun ξ hξ ↦ by simp [m₀, hξ] : m₀ =ᵐ[volume] m)
  have hm₀ (x : X) : ContinuousOn (fun ξ ↦ m₀ ξ x) {0}ᶜ :=
    (hm x).congr fun ξ hξ ↦ by simp [m₀, mem_compl_singleton_iff.1 hξ]
  have hb (ξ : EuclideanSpace ℝ d) : ‖m₀ ξ‖ ≤ C := by
    by_cases h : ξ = 0
    · simp [m₀, h]
    · simpa [m₀, h] using norm_le_of_forall_eLpNorm_sum_mFourier_smul_le hm hp0 hε hC h
  have hC₀ : ∀ᶠ n in atTop, ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X), 0 ∉ s →
      eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • m₀ (ε n • latticePoint k) (c k)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume := by
    filter_upwards [hε self_mem_nhdsWithin, hC] with n (hn : 0 < ε n) hCn s c hs
    refine le_of_eq_of_le (congrArg (eLpNorm · p volume) (funext fun t ↦
      Finset.sum_congr rfl fun k hk ↦ ?_)) (hCn s c hs)
    have hk : latticePoint k ≠ 0 := fun h ↦ hs <| by
      rwa [show k = 0 from funext fun i ↦ by
        simpa using congrArg (fun v : EuclideanSpace ℝ d ↦ v i) h] at hk
    simp [m₀, smul_ne_zero hn.ne' hk]
  have hsym : IsFourierSymbol volume m₀ := by
    refine isFourierSymbol_iff.2 ⟨⟨C, .of_forall hb⟩, fun x ↦ ?_⟩
    have h := (hm₀ x).aestronglyMeasurable (μ := volume) isOpen_compl_singleton.measurableSet
    rwa [restrict_compl_singleton] at h
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  exact FourierMultiplierBound.of_eLpNorm_le hp0 hsym fun v hv hvp ↦
    eLpNorm_fourierInv_clm_apply_le_of_forall_hasCompactSupport hp' hsym
      (fun φ hφd hφc ↦ eLpNorm_fourierInv_apply_fourier_le hm₀ hb (by simp [m₀]) hp hε hC₀ hφd hφc)
      hv hvp

/-- **The multiplier norm is at most the `liminf` of the torus bounds.** Let `d ≥ 1`, let `m` be
strongly continuous off the origin, `1 < p < ∞` and `εₙ → 0⁺`. If for all large `n` the lattice
symbol `k ↦ m (εₙ k)` acts on mean-zero trigonometric polynomials on `𝕋ᵈ` with the bound `Cₙ`,
then the Fourier multiplier norm of `m` on `Lᵖ(ℝᵈ)` is at most `liminf Cₙ`. -/
theorem fourierMultiplierNorm_le_liminf_of_forall_eLpNorm_sum_mFourier_smul_le [Nonempty d]
    {m : EuclideanSpace ℝ d → X →L[ℂ] Y} (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ)
    {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ⊤) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0))
    {C : ℕ → ℝ≥0}
    (hC : ∀ᶠ n in atTop, ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X), 0 ∉ s →
      eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • m (ε n • latticePoint k) (c k)) p volume ≤
        C n * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume) :
    fourierMultiplierNorm p m ≤ liminf (fun n ↦ (C n : ℝ≥0∞)) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rcases eq_or_ne b ⊤ with rfl | hbt
  · exact le_top
  -- Along a subsequence the torus bounds stay below `b`.
  obtain ⟨φ, hφ, hφb⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt
    (by isBoundedDefault) hb)
  have h := fourierMultiplierBound_of_forall_eLpNorm_sum_mFourier_smul_le hm hp hp'
    (hε.comp hφ.tendsto_atTop) (C := b.toNNReal) <| (hφ.tendsto_atTop.eventually hC).mono
      fun n hn s c hs ↦ (hn s c hs).trans (by
        gcongr
        exact ENNReal.le_toNNReal_of_coe_le (hφb n).le hbt)
  simpa [ENNReal.coe_toNNReal hbt] using h.norm_le

end TauCeti

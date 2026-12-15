/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus
import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.SumSqBounds
import TauCeti.Analysis.Fourier.LittlewoodPaley.Kernel
import TauCeti.Analysis.Fourier.Torus.SchwartzMultiplier
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Continuous
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# The Besov regularity of the periodic Dirac mass

Let `φ` be a smooth bump function on `EuclideanSpace ℝ d`. The Dirac mass `δ` at the origin of the
torus `𝕋ᵈ = UnitAddTorus d` is the periodic distribution all of whose Fourier coefficients equal
`1`: in the periodic Besov spaces `TauCeti.UnitAddTorus.MemBesov`, which live on formal Fourier
series, it is the constant sequence `1 : ℤᵈ → ℂ`. Its Littlewood–Paley blocks are the
trigonometric polynomials `Δⱼ δ = ∑ₙ ψⱼ(n) eₙ`, and their `Lᵖ` norms are of order `2^{jd/p'}`,
where `1/p + 1/p' = 1`:

* **Upper bound.** By Poisson summation `Δⱼ δ` is the periodization of the kernel `𝓕⁻ ψⱼ` on `ℝᵈ`,
  so `‖Δⱼ δ‖₁ ≤ ‖𝓕⁻ ψⱼ‖_{L¹(ℝᵈ)}`, which is bounded uniformly in `j`. Bernstein's inequality from
  `L¹` to `Lᵖ` then gives `‖Δⱼ δ‖_p ≤ C 2^{jd/p'}`.
* **Lower bound.** The value of `Δⱼ δ` at the origin is `∑ₙ ψⱼ(n)`. For a bump function whose
  pieces are nonnegative and equal to `1` on dyadic annuli of thickness proportional to their
  radius, this sum is at least the number of lattice points in such an annulus, of order
  `2^{jd}`. Bernstein's inequality from `Lᵖ` to `L^∞` costs the factor `2^{jd/p}`, so
  `‖Δⱼ δ‖_p ≥ c 2^{jd/p'}` for large `j`. Membership in a periodic Besov space does not depend on
  the bump function (`TauCeti.UnitAddTorus.MemBesov.of_bump`), so one such bump function suffices.

The weighted block norms `2^{js} ‖Δⱼ δ‖_p` are therefore comparable to the geometric sequence
`2^{j (s + d/p')}`. This gives the exact Besov regularity of `δ`: for `d ≥ 1`, `1 ≤ p ≤ ∞` and
`q ≠ 0`,

`δ ∈ B^s_{p,q}(𝕋ᵈ)` if and only if `s < -d/p'`, or `s = -d/p'` and `q = ∞`.

In particular `δ ∈ B^{-d/p'}_{p,∞}(𝕋ᵈ)`, and `δ` lies in the Hölder–Zygmund space `𝒞^{-d}(𝕋ᵈ)`,
the case `p = ∞`. The negative regularity of a point mass is exactly `-d/p'`, not `0`. This is the
periodic counterpart of `TemperedDistribution.memBesov_delta_zero_iff` on `ℝⁿ`.

## Main declarations

* `TauCeti.UnitAddTorus.exists_norm_littlewoodPaleyBlockLp_one_le`: the upper bound
  `‖Δⱼ δ‖_p ≤ C 2^{jd/p'}`, uniformly in `j` and `p`.
* `TauCeti.UnitAddTorus.memBesov_one_iff`: the exact Besov regularity of `δ`.
* `TauCeti.UnitAddTorus.memBesov_one`: `δ ∈ B^{-d/p'}_{p,∞}(𝕋ᵈ)`, in every dimension.

## References

* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3 (periodic distributions and the periodic Besov spaces).
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.7.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

open scoped TauCeti.UnitAddTorus.Haar

/-- The continuous block `Δⱼ δ` of the periodic Dirac mass is the periodic kernel `∑ₙ ψⱼ(n) eₙ`
of the Schwartz function `ψⱼ`. -/
private theorem littlewoodPaleyBlockContinuousMap_one_eq_periodicKernel
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (j : ℕ) :
    littlewoodPaleyBlockContinuousMap φ j 1 =
      (φ.inhomogeneousLittlewoodPaleySchwartz j).periodicKernel := by
  ext z
  rw [coe_littlewoodPaleyBlockContinuousMap, SchwartzMap.periodicKernel_apply]
  simp

/-- **The blocks of the periodic Dirac mass are bounded above.** There is `C ≥ 0`, depending only
on `φ`, such that the block `Δⱼ δ = ∑ₙ ψⱼ(n) eₙ` of the periodic Dirac mass, the formal Fourier
series with all coefficients `1`, satisfies `‖Δⱼ δ‖_p ≤ C 2^{j d (1 - 1/p)}` for every
`1 ≤ p ≤ ∞` and every `j`, where `d` is the dimension of the torus and `1/∞ = 0`. -/
theorem exists_norm_littlewoodPaleyBlockLp_one_le (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ),
      ‖littlewoodPaleyBlockLp φ p j 1‖ ≤
        C * 2 ^ (Fintype.card d * (1 - p.toReal⁻¹) * j) := by
  obtain ⟨K, hK⟩ :=
    φ.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le 0
  obtain ⟨B, hB0, hB⟩ := exists_norm_littlewoodPaleyBlockLp_le_of_le φ
  refine ⟨B * K, by positivity, fun p _ j ↦ ?_⟩
  -- In `L¹` the block is the periodic kernel of `ψⱼ`, of norm at most `‖𝓕⁻ ψⱼ‖₁ ≤ K`.
  have h1 : ‖littlewoodPaleyBlockLp φ 1 j 1‖ ≤ K := by
    have hker := (φ.inhomogeneousLittlewoodPaleySchwartz j).eLpNorm_periodicKernel_le
    -- `hker` is stated for Mathlib's volume on the torus; `volume_eq_pi_haarAddCircle` rewrites it
    -- to the product of the Haar probability measures, which is by definition the volume of the
    -- `TauCeti.UnitAddTorus.Haar` scope used here.
    rw [volume_eq_pi_haarAddCircle] at hker
    have hae : littlewoodPaleyBlockLp φ 1 j 1 =ᵐ[volume]
        (φ.inhomogeneousLittlewoodPaleySchwartz j).periodicKernel := by
      refine (coeFn_littlewoodPaleyBlockLp_ae_eq 1 ∞ j 1).trans ?_
      rw [littlewoodPaleyBlockLp_top_eq_toLp,
        littlewoodPaleyBlockContinuousMap_one_eq_periodicKernel]
      exact ContinuousMap.coeFn_toLp (𝕜 := ℂ) volume _
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    refine ENNReal.toReal_le_of_le_ofReal K.coe_nonneg (hker.trans ?_)
    gcongr
    simpa [ContDiffBump.coe_inhomogeneousLittlewoodPaleySchwartz] using hK j
  -- Bernstein's inequality from `L¹` to `Lᵖ`.
  calc ‖littlewoodPaleyBlockLp φ p j 1‖
      ≤ B * 2 ^ (Fintype.card d * ((1 : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹) * j) *
          ‖littlewoodPaleyBlockLp φ 1 j 1‖ := hB 1 p Fact.out j 1
    _ ≤ B * 2 ^ (Fintype.card d * ((1 : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹) * j) * K := by gcongr
    _ = B * K * 2 ^ (Fintype.card d * (1 - p.toReal⁻¹) * j) := by
        rw [ENNReal.toReal_one, inv_one]
        ring

/-- If the pieces `ψⱼ` are nonnegative on the lattice and equal to `1` on a finite set `s` of
frequencies, then the block `Δⱼ δ` has `L^∞` norm at least the number of elements of `s`: its value
at the origin is `∑ₙ ψⱼ(n)`. -/
private theorem card_le_norm_littlewoodPaleyBlockLp_top_one
    {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {j : ℕ} {s : Finset (d → ℤ)}
    (h0 : ∀ n, 0 ≤ φ.inhomogeneousLittlewoodPaley j (latticePoint n))
    (h1 : ∀ n ∈ s, φ.inhomogeneousLittlewoodPaley j (latticePoint n) = 1) :
    (s.card : ℝ) ≤ ‖littlewoodPaleyBlockLp φ ∞ j 1‖ := by
  have hsum : Summable fun n : d → ℤ ↦ φ.inhomogeneousLittlewoodPaley j (latticePoint n) :=
    summable_of_ne_finset_zero fun _ hn ↦ inhomogeneousLittlewoodPaley_eq_zero_of_notMem j hn
  have hzero : littlewoodPaleyBlockContinuousMap φ j 1 0 =
      ((∑' n : d → ℤ, φ.inhomogeneousLittlewoodPaley j (latticePoint n) : ℝ) : ℂ) := by
    rw [coe_littlewoodPaleyBlockContinuousMap, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    simp [mFourier]
  rw [norm_littlewoodPaleyBlockLp_top]
  refine le_trans ?_ ((littlewoodPaleyBlockContinuousMap φ j 1).norm_coe_le_norm 0)
  rw [hzero, Complex.norm_real, Real.norm_eq_abs]
  calc (s.card : ℝ) = ∑ n ∈ s, φ.inhomogeneousLittlewoodPaley j (latticePoint n) := by
        rw [Finset.sum_congr rfl h1]
        simp
    _ ≤ ∑' n : d → ℤ, φ.inhomogeneousLittlewoodPaley j (latticePoint n) :=
        hsum.sum_le_tsum s fun n _ ↦ h0 n
    _ ≤ _ := le_abs_self _

/-- A box of lattice points in a thick annulus. If `d ≥ 1` is the dimension and `R ≥ 8 √d`, there
are at least `(R / (8 √d))^d` integer points `n` with `3R/4 ≤ ‖n‖ ≤ R`: those whose coordinates all
lie in `[3t/4, t]`, `t = R / √d`. -/
private theorem exists_finset_card_le_of_forall_norm_latticePoint_mem [Nonempty d] {R : ℝ}
    (hR : 8 * √(Fintype.card d : ℝ) ≤ R) :
    ∃ s : Finset (d → ℤ), (R / (8 * √(Fintype.card d : ℝ))) ^ Fintype.card d ≤ s.card ∧
      ∀ n ∈ s, 3 / 4 * R ≤ ‖latticePoint n‖ ∧ ‖latticePoint n‖ ≤ R := by
  classical
  set K : ℕ := Fintype.card d
  have hK : (0 : ℝ) < K := by exact_mod_cast Fintype.card_pos
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hK
  set t : ℝ := R / √K
  have ht : 8 ≤ t := by rw [le_div_iff₀ hsK]; linarith
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  set α : ℤ := ⌈3 / 4 * t⌉
  set β : ℤ := ⌊t⌋
  -- `K t² = R²`.
  have hKt : (K : ℝ) * t ^ 2 = R ^ 2 := by
    rw [div_pow, Real.sq_sqrt hK.le]
    field_simp
  refine ⟨Fintype.piFinset fun _ ↦ Finset.Icc α β, ?_, fun n hn ↦ ?_⟩
  · -- The box has `(β + 1 - α)^K` points, and `β + 1 - α > t/4 - 1 ≥ t/8`.
    have hαβ : t / 8 ≤ ((β + 1 - α : ℤ) : ℝ) := by
      have h₁ := Int.lt_floor_add_one t
      have h₂ := Int.ceil_lt_add_one (3 / 4 * t)
      push_cast
      linarith
    have hcard : ((Fintype.piFinset fun _ : d ↦ Finset.Icc α β).card : ℝ) =
        ((β + 1 - α : ℤ) : ℝ) ^ K := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
        Nat.cast_pow, ← Int.cast_natCast, Int.toNat_of_nonneg (by
          have := (by positivity : (0 : ℝ) < t / 8).trans_le hαβ
          exact_mod_cast this.le)]
    rw [hcard, mul_comm, ← div_div]
    gcongr
  · have hn' : ∀ i, (3 / 4 * t) ≤ (n i : ℝ) ∧ (n i : ℝ) ≤ t := fun i ↦ by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hn i)
      exact ⟨(Int.le_ceil _).trans (by exact_mod_cast h₁),
        (by exact_mod_cast h₂ : (n i : ℝ) ≤ β).trans (Int.floor_le t)⟩
    have hnorm : ‖latticePoint n‖ = √(∑ i, (n i : ℝ) ^ 2) := by
      simp [EuclideanSpace.norm_eq, latticePoint_apply]
    have hlo : (3 / 4 * R) ^ 2 ≤ ∑ i, (n i : ℝ) ^ 2 := by
      calc (3 / 4 * R) ^ 2 = ∑ _i : d, (3 / 4 * t) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, ← hKt]
            ring
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (by positivity) (hn' i).1 2
    have hhi : ∑ i, (n i : ℝ) ^ 2 ≤ R ^ 2 := by
      calc ∑ i, (n i : ℝ) ^ 2 ≤ ∑ _i : d, t ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ ((by positivity : (0 : ℝ) ≤ 3 / 4 * t).trans (hn' i).1) (hn' i).2 2
        _ = R ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hKt]
    rw [hnorm]
    exact ⟨Real.le_sqrt_of_sq_le hlo, Real.sqrt_le_iff.2 ⟨hR0, hhi⟩⟩

/-- The bump function equal to `1` on the unit ball and to `0` outside the ball of radius `3/2`. Its
Littlewood–Paley pieces are nonnegative, and `ψ_{j+1}` equals `1` on the annulus
`2^j (3/2) ≤ ‖ξ‖ ≤ 2^{j+1}`. -/
private def thickBump (d : Type*) : ContDiffBump (0 : EuclideanSpace ℝ d) :=
  ⟨1, 3 / 2, one_pos, by norm_num⟩

private theorem inhomogeneousLittlewoodPaley_thickBump_nonneg (j : ℕ) (ξ : EuclideanSpace ℝ d) :
    0 ≤ (thickBump d).inhomogeneousLittlewoodPaley j ξ := by
  rcases j with _ | j
  · rw [ContDiffBump.inhomogeneousLittlewoodPaley_zero]
    exact (thickBump d).nonneg
  · rw [ContDiffBump.inhomogeneousLittlewoodPaley_succ]
    exact (thickBump d).littlewoodPaley_nonneg (by norm_num [thickBump]) _ _

/-- **The blocks of the periodic Dirac mass are bounded below.** For the bump function `thickBump`
there are `c > 0` and `j₀` with `c 2^{j d (1 - 1/p)} ≤ ‖Δⱼ δ‖_p` for every `1 ≤ p ≤ ∞` and every
`j ≥ j₀`. The value of `Δⱼ δ` at the origin is `∑ₙ ψⱼ(n)`, at least the number `≈ 2^{jd}` of lattice
points of the annulus on which `ψⱼ = 1`; Bernstein's inequality from `Lᵖ` to `L^∞` costs the factor
`2^{jd/p}`. -/
private theorem exists_le_norm_littlewoodPaleyBlockLp_thickBump_one [Nonempty d] :
    ∃ c : ℝ, 0 < c ∧ ∃ j₀ : ℕ, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ), j₀ ≤ j →
      c * 2 ^ (Fintype.card d * (1 - p.toReal⁻¹) * j) ≤
        ‖littlewoodPaleyBlockLp (thickBump d) p j 1‖ := by
  set K : ℕ := Fintype.card d
  set a : ℝ := 8 * √(K : ℝ)
  have ha : 0 < a := by
    have : (0 : ℝ) < K := by exact_mod_cast Fintype.card_pos
    positivity
  obtain ⟨B, hB0, hB⟩ := exists_norm_littlewoodPaleyBlockLp_le_of_le (thickBump d)
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt a (one_lt_two (α := ℝ))
  refine ⟨(a ^ K)⁻¹ / (B + 1), div_pos (inv_pos.2 (pow_pos ha K)) (by positivity), j₀ + 1,
    fun p _ j hj ↦ ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := Nat.exists_eq_add_one.2 (by omega)
  -- The lattice points of the annulus `3/4 · 2^{i+1} ≤ ‖n‖ ≤ 2^{i+1}`, where `ψ_{i+1} = 1`.
  have hR : a ≤ 2 ^ (i + 1) :=
    hj₀.le.trans (pow_le_pow_right₀ one_le_two (by omega))
  obtain ⟨s, hs, hsn⟩ := exists_finset_card_le_of_forall_norm_latticePoint_mem (d := d) hR
  have hone : ∀ n ∈ s,
      (thickBump d).inhomogeneousLittlewoodPaley (i + 1) (latticePoint n) = 1 :=
    fun n hn ↦ (thickBump d).inhomogeneousLittlewoodPaley_succ_eq_one_of_le_norm_of_norm_le
      ((le_of_eq (by simp only [thickBump]; ring)).trans (hsn n hn).1)
      ((hsn n hn).2.trans_eq (by simp [thickBump]))
  have htop := card_le_norm_littlewoodPaleyBlockLp_top_one
    (fun n ↦ inhomogeneousLittlewoodPaley_thickBump_nonneg _ _) hone
  -- Bernstein's inequality from `Lᵖ` to `L^∞`.
  have hbern := hB p ∞ le_top (i + 1) 1
  rw [ENNReal.toReal_top, inv_zero, sub_zero] at hbern
  set E : ℝ := 2 ^ (K * p.toReal⁻¹ * ((i + 1 : ℕ) : ℝ))
  have hE : 0 < E := by positivity
  have hsplit : (2 : ℝ) ^ (K * (1 - p.toReal⁻¹) * ((i + 1 : ℕ) : ℝ)) * E =
      ((2 : ℝ) ^ (i + 1)) ^ K := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    congr 1
    push_cast
    ring
  have hpow : (2 ^ (i + 1) / a) ^ K = (a ^ K)⁻¹ * ((2 : ℝ) ^ (i + 1)) ^ K := by
    rw [div_pow, div_eq_inv_mul]
  refine le_of_mul_le_mul_right ?_ hE
  calc (a ^ K)⁻¹ / (B + 1) * 2 ^ (K * (1 - p.toReal⁻¹) * ((i + 1 : ℕ) : ℝ)) * E
      = (2 ^ (i + 1) / a) ^ K / (B + 1) := by
        rw [hpow, mul_assoc, hsplit]
        ring
    _ ≤ ‖littlewoodPaleyBlockLp (thickBump d) ∞ (i + 1) 1‖ / (B + 1) := by
        gcongr
        exact hs.trans htop
    _ ≤ B * E * ‖littlewoodPaleyBlockLp (thickBump d) p (i + 1) 1‖ / (B + 1) := by
        gcongr
    _ ≤ ‖littlewoodPaleyBlockLp (thickBump d) p (i + 1) 1‖ * E := by
        rw [div_le_iff₀ (by positivity)]
        have : 0 ≤ E * ‖littlewoodPaleyBlockLp (thickBump d) p (i + 1) 1‖ := by positivity
        nlinarith

variable (φ : ContDiffBump (0 : EuclideanSpace ℝ d))

/-- Membership of the periodic Dirac mass in `B^s_{p,q}(𝕋ᵈ)` below the critical order, and at the
critical order for `q = ∞`: the weighted block norms are dominated by a geometric sequence of ratio
`2^{s + d (1 - 1/p)}`. -/
private theorem memBesov_one_of {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq : q ≠ 0)
    (h : s < -(Fintype.card d * (1 - p.toReal⁻¹)) ∨
      s = -(Fintype.card d * (1 - p.toReal⁻¹)) ∧ q = ∞) :
    MemBesov φ s p q 1 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_littlewoodPaleyBlockLp_one_le φ
  set m : ℝ := Fintype.card d * (1 - p.toReal⁻¹)
  set r : ℝ := 2 ^ (s + m)
  have hr : ‖r‖ < 1 ∨ ‖r‖ = 1 ∧ q = ∞ := by
    rw [Real.norm_of_nonneg (by positivity)]
    rcases h with h | ⟨h, hq⟩
    · exact Or.inl (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    · exact Or.inr ⟨by simp only [r, h, neg_add_cancel, Real.rpow_zero], hq⟩
  refine memBesov_def.2 <|
    ((memℓp_const_mul_pow_iff (C := C + 1) (by positivity) hq).2 hr).mono fun j ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  calc (2 : ℝ) ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j 1‖ ≤ 2 ^ (s * j) * (C * 2 ^ (m * j)) := by
        gcongr
        exact hC p j
    _ = C * r ^ j := by
        rw [mul_left_comm, ← Real.rpow_add two_pos, ← add_mul, Real.rpow_mul_natCast zero_le_two]
    _ ≤ (C + 1) * r ^ j := by
        gcongr
        linarith

/-- **The exact Besov regularity of the periodic Dirac mass.** On the torus `𝕋ᵈ` of dimension
`d ≥ 1`, for `1 ≤ p ≤ ∞` with conjugate exponent `p'` and `q ≠ 0`, the periodic Dirac mass, the
formal Fourier series with all coefficients `1`, lies in `B^s_{p,q}(𝕋ᵈ)` exactly when `s < -d/p'`,
or `s = -d/p'` and `q = ∞`. Here `d/p' = d (1 - 1/p)` with `1/∞ = 0`. -/
theorem memBesov_one_iff [Nonempty d] {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq : q ≠ 0) :
    MemBesov φ s p q 1 ↔
      s < -(Fintype.card d * (1 - p.toReal⁻¹)) ∨
        s = -(Fintype.card d * (1 - p.toReal⁻¹)) ∧ q = ∞ := by
  refine ⟨fun hc ↦ ?_, memBesov_one_of φ hq⟩
  obtain ⟨c, hc0, j₀, hlow⟩ := exists_le_norm_littlewoodPaleyBlockLp_thickBump_one (d := d)
  set m : ℝ := Fintype.card d * (1 - p.toReal⁻¹)
  set r : ℝ := 2 ^ (s + m)
  -- From `j₀` on, the weighted block norms of the Dirac mass for `thickBump` dominate the
  -- geometric sequence `c r^{j₀} r^j`, which therefore lies in `ℓ^q`.
  have hg : Memℓp (fun j : ℕ ↦ c * r ^ j₀ * r ^ j) q := by
    refine ((memℓp_nat_add_iff j₀).2 (memBesov_def.1 (hc.of_bump (thickBump d)))).mono fun j ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    calc c * r ^ j₀ * r ^ j
        = 2 ^ (s * ((j + j₀ : ℕ) : ℝ)) * (c * 2 ^ (m * ((j + j₀ : ℕ) : ℝ))) := by
          rw [mul_assoc, ← pow_add, mul_left_comm, ← Real.rpow_add two_pos, ← add_mul,
            Real.rpow_mul_natCast zero_le_two, add_comm j₀]
      _ ≤ _ := by
          gcongr
          exact hlow p (j + j₀) (Nat.le_add_left _ _)
  have hr := (memℓp_const_mul_pow_iff (by positivity) hq).1 hg
  rw [Real.norm_of_nonneg (by positivity)] at hr
  have hlt : r < 1 ↔ s < -m := by
    rw [← Real.rpow_zero 2, Real.rpow_lt_rpow_left_iff one_lt_two, ← lt_neg_iff_add_neg]
  have heq : r = 1 ↔ s = -m := by
    rw [← Real.rpow_zero 2, Real.rpow_right_inj two_pos (by norm_num), ← eq_neg_iff_add_eq_zero]
  rwa [hlt, heq] at hr

/-- **The periodic Dirac mass lies in `B^{-d/p'}_{p,∞}(𝕋ᵈ)`.** On the torus `𝕋ᵈ`, for
`1 ≤ p ≤ ∞` with conjugate exponent `p'`, the formal Fourier series with all coefficients `1` lies
in `B^{-d/p'}_{p,∞}(𝕋ᵈ)`, where `d/p' = d (1 - 1/p)` with `1/∞ = 0`. For `p = ∞` this is
`δ ∈ 𝒞^{-d}(𝕋ᵈ) = B^{-d}_{∞,∞}(𝕋ᵈ)`. -/
theorem memBesov_one (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemBesov φ (-(Fintype.card d * (1 - p.toReal⁻¹))) p ∞ 1 :=
  memBesov_one_of φ ENNReal.top_ne_zero (Or.inr ⟨rfl, rfl⟩)

end TauCeti.UnitAddTorus

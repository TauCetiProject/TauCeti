/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Algebra.UnitizationL1
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import TauCeti.Analysis.Normed.Algebra.Completion
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Topology.Algebra.UniformRing

/-!
# The Gelfand radius: topological nilpotence, idempotents, nonunital elements, power series

The Gelfand radius `gelfandRadius a` of an element of a normed ring is the limit of
`‖a ^ k‖ ^ (1 / k)`. A nonzero idempotent has Gelfand radius one, whatever its norm, since all
of its positive powers coincide with it. The powers of `a` tend to zero exactly when
`gelfandRadius a < 1`, and so, by Gelfand's formula, in a complex Banach algebra exactly when the
spectral radius of `a` is less than one.

In a unital complex Banach algebra, Gelfand's spectral radius formula implies that if
`spectrum ℂ a` lies inside an open extended ball `Metric.eball z₀ r` of radius at most the
convergence radius of a scalar formal power series `p`, then `∑ ‖p.coeff n • (a - z₀)^n‖`
converges.

A nonunital algebra has no powers `a ^ 0`, so its Gelfand radius is computed in the ℓ¹
unitization `WithLp 1 (Unitization ℂ A)`, into which `A` embeds isometrically. Gelfand's formula
holds there: the spectral radius of `a`, the supremum of the moduli of its quasispectrum, is the
Gelfand radius of its image in the unitization. Together these give a lower bound on spectral
radii of elements of nonunital Banach algebras near a nonzero idempotent, which is how
idempotents obstruct the separating spaces of algebra homomorphisms.

Finally, whenever `ENNReal.ofReal (gelfandRadius a) < p.radius`, the power series
`∑ p.coeff k • a ^ k` is absolutely summable in norm, with no completeness assumption on the
ring. In a complex Banach algebra, `∑ p.coeff k • (a - z₀ 1) ^ k` is absolutely summable in norm
whenever `spectrum ℂ a ⊆ Metric.eball z₀ r` for some `r ≤ p.radius`.

## Main results

* `IsIdempotentElem.gelfandRadius_eq_one`: a nonzero idempotent has Gelfand radius one.
* `IsIdempotentElem.one_le_gelfandRadius_mul_norm_inverse`: a lower bound on the Gelfand radius
  of elements of the corner `p R p`.
* `IsNilpotent.gelfandRadius_eq_zero`: a nilpotent element has Gelfand radius zero.
* `IsPowMul.gelfandRadius_eq_norm`: the Gelfand radius for a power-multiplicative norm is the norm.
* `RingHom.IsBounded.gelfandRadius_map_le`: bounded ring homomorphisms do not increase the Gelfand
  radius.
* `IsIdempotentElem.mul_eq_zero_of_isUnit_of_gelfandRadius_eq_zero`: commuting idempotents `f`
  and `g` are orthogonal when an element commuting with both is invertible on the range of `f`
  and quasinilpotent on the range of `g`.
* `TauCeti.spectralRadius_eq_zero_iff_gelfandRadius_eq_zero`: in a complex Banach algebra, the
  spectral radius vanishes exactly when the Gelfand radius does.
* `TauCeti.isTopologicallyNilpotent_iff_gelfandRadius_lt_one`: the powers of `a` tend to zero
  exactly when its Gelfand radius is less than one.
* `TauCeti.isTopologicallyNilpotent_iff_spectralRadius_lt_one`: in a complex Banach algebra, the
  powers of `a` tend to zero exactly when its spectral radius is less than one.
* `TauCeti.eventually_norm_pow_one_div_lt_of_spectralRadius_lt`,
  `TauCeti.eventually_norm_pow_one_div_lt_of_forall_norm_le`: in a complex Banach algebra,
  eventually `‖a ^ m‖ ^ (1 / m) < r` once the spectral radius of `a`, or a bound on the moduli of
  its spectrum, is less than `r`.
* `TauCeti.exists_norm_pow_le_mul_pow_of_forall_norm_lt`: in a complex seminormed algebra, if the
  spectrum of `a` lies in the open disc of radius `s`, then `‖a ^ k‖ ≤ C * r ^ k` for some `r < s`.
* `TauCeti.min_mul_norm_le_gelfandRadius_of_mul_norm_sq_le`: a square bound
  `c * ‖y‖ ^ 2 ≤ ‖y ^ 2‖` gives `min c 1 * ‖x‖ ≤ gelfandRadius x`.
* `TauCeti.isBoundedUnder_rpow_inv_of_le_mul_norm_pow`,
  `TauCeti.limsup_rpow_inv_le_gelfandRadius_of_le_mul_norm_pow`: a nonnegative sequence with
  `u s ≤ M * ‖a ^ s‖` has bounded `s`-th roots, with `limsup` at most `gelfandRadius a`.
* `TauCeti.gelfandRadius_le_of_norm_pow_le_succ_mul`: a bound `‖a ^ n‖ ≤ (n + 1) * C * r ^ n`
  gives `gelfandRadius a ≤ r`.
* `TauCeti.summable_norm_smul_sub_pow_of_le_radius`: absolute convergence of a formal power series
  evaluated at `a - z₀` whenever `spectrum ℂ a` lies in `Metric.eball z₀ r` with `r ≤ p.radius`.
* `TauCeti.spectralRadius_eq_gelfandRadius_toLp_inr`: Gelfand's formula for a nonunital complex
  Banach algebra, through its ℓ¹ unitization.
* `FormalMultilinearSeries.summable_norm_coeff_smul_pow_of_gelfandRadius_lt`: absolute convergence
  of `∑ p.coeff k • a ^ k` when `ENNReal.ofReal (gelfandRadius a) < p.radius`.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

/-- A nonzero idempotent has Gelfand radius one: all its positive powers are equal to it, so
`‖p ^ k‖ ^ (1 / k) = ‖p‖ ^ (1 / k)` tends to one. No normalization of the norm is needed. -/
theorem IsIdempotentElem.gelfandRadius_eq_one {A : Type*} [NormedRing A] {p : A}
    (hp : IsIdempotentElem p) (h0 : p ≠ 0) : gelfandRadius p = 1 := by
  refine tendsto_nhds_unique (tendsto_gelfandRadius p) ?_
  have h : Tendsto (fun k : ℕ ↦ ‖p‖ ^ (k : ℝ)⁻¹) atTop (𝓝 1) :=
    ((Real.continuous_const_rpow (norm_ne_zero_iff.2 h0)).tendsto' 0 1
      (Real.rpow_zero _)).comp tendsto_inv_atTop_nhds_zero_nat
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  rw [hp.pow_eq hk]

/-- Elements of the corner `p R p` of a nonzero idempotent `p` are bounded away from
quasinilpotence near `p`. If `p * y = y = y * p` and `1 - p + y` is a unit, then `y` is
`p * (1 - p + y)`, and the Gelfand radius of `y` is at least `‖(1 - p + y)⁻¹‖⁻¹`. As `y`
tends to `p`, this lower bound tends to `‖1‖⁻¹`. -/
theorem IsIdempotentElem.one_le_gelfandRadius_mul_norm_inverse {R : Type*} [NormedRing R]
    {p y : R} (hp : IsIdempotentElem p) (h0 : p ≠ 0) (hpy : p * y = y) (hyp : y * p = y)
    (hu : IsUnit (1 - p + y)) : 1 ≤ gelfandRadius y * ‖Ring.inverse (1 - p + y)‖ := by
  obtain ⟨w, hw⟩ := hu
  have hyw : y = p * w := by rw [hw, mul_add, mul_sub, mul_one, hp.eq, sub_self, zero_add, hpy]
  have hcomm : Commute y (w⁻¹ : Rˣ) := by
    refine Commute.units_inv_right ?_
    rw [hw]
    exact ((Commute.one_right y).sub_right (hpy.trans hyp.symm).symm).add_right (Commute.refl y)
  rw [← hw, Ring.inverse_unit, ← hp.gelfandRadius_eq_one h0]
  calc gelfandRadius p = gelfandRadius (y * (w⁻¹ : Rˣ)) := by
        rw [hyw, mul_assoc, w.mul_inv, mul_one]
    _ ≤ gelfandRadius y * gelfandRadius ((w⁻¹ : Rˣ) : R) := hcomm.gelfandRadius_mul_le
    _ ≤ gelfandRadius y * ‖((w⁻¹ : Rˣ) : R)‖ := by grw [gelfandRadius_le_norm ((w⁻¹ : Rˣ) : R)]

/-- A nilpotent element has Gelfand radius zero: a positive power of it vanishes, and the Gelfand
radius of `a ^ n` is the `n`-th power of that of `a`. -/
theorem IsNilpotent.gelfandRadius_eq_zero {R : Type*} [SeminormedRing R] {a : R}
    (ha : IsNilpotent a) : gelfandRadius a = 0 := by
  obtain ⟨n, hn⟩ := ha
  cases n with
  | zero => rw [← mul_one a, ← pow_zero a, hn, mul_zero, gelfandRadius_zero]
  | succ n =>
    have h := gelfandRadius_pow_of_ne_zero a n.succ_ne_zero
    rwa [hn, gelfandRadius_zero, eq_comm, pow_eq_zero_iff n.succ_ne_zero] at h

/-- If the norm is power-multiplicative, the Gelfand radius is the norm. -/
theorem IsPowMul.gelfandRadius_eq_norm {A : Type*} [SeminormedRing A]
    (h : IsPowMul (norm : A → ℝ)) (a : A) : gelfandRadius a = ‖a‖ := by
  refine tendsto_nhds_unique (tendsto_gelfandRadius a) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [h a hn, Real.pow_rpow_inv_natCast (norm_nonneg a) (Nat.one_le_iff_ne_zero.mp hn)]

/-- A bounded ring homomorphism does not increase the Gelfand radius, whatever the bound. -/
theorem RingHom.IsBounded.gelfandRadius_map_le {A B : Type*} [SeminormedRing A] [SeminormedRing B]
    {f : A →+* B} (hf : f.IsBounded) (a : A) : gelfandRadius (f a) ≤ gelfandRadius a := by
  obtain ⟨C, -, hC⟩ := hf
  exact gelfandRadius_le_of_norm_pow_le C fun n ↦ by simpa only [map_pow] using hC (a ^ n)

/-- Let `f` and `g` be commuting idempotents commuting with `c`. If `c` is invertible on the range
of `f`, in the sense that `c f + (1 - f)` is a unit, and quasinilpotent on the range of `g`, in the
sense that `c g` has Gelfand radius zero, then `f g = 0`. -/
theorem IsIdempotentElem.mul_eq_zero_of_isUnit_of_gelfandRadius_eq_zero {R : Type*} [NormedRing R]
    {c f g : R} (hf : IsIdempotentElem f) (hg : IsIdempotentElem g) (hfg : Commute f g)
    (hcf : Commute c f) (hcg : Commute c g) (hunit : IsUnit (c * f + (1 - f)))
    (hrad : gelfandRadius (c * g) = 0) : f * g = 0 := by
  obtain ⟨W, hW⟩ := hunit
  have hfW : f * W = c * f := by
    simp [hW, mul_add, mul_sub, hf.eq, ← mul_assoc, ← hcf.eq, hf.mul_mul_self]
  have hcgW : Commute (c * g) (W : R) := by
    have hc : Commute (c * g) c := (Commute.refl c).mul_left hcg.symm
    have hf' : Commute (c * g) f := hcf.mul_left hfg.symm
    rw [hW]
    exact (hc.mul_right hf').add_right ((Commute.one_right _).sub_right hf')
  have hfg_eq : f * g = c * g * (f * ↑W⁻¹) := by
    calc f * g = g * (f * W * ↑W⁻¹) := by rw [mul_assoc, W.mul_inv, mul_one, hfg.eq]
      _ = c * g * (f * ↑W⁻¹) := by
        rw [hfW, mul_assoc, ← mul_assoc g, ← hcg.eq, mul_assoc]
  by_contra h0
  have hle := ((hcf.mul_left hfg.symm).mul_right hcgW.units_inv_right).gelfandRadius_mul_le
  rw [← hfg_eq, (IsIdempotentElem.mul_of_commute hfg hf hg).gelfandRadius_eq_one h0, hrad,
    zero_mul] at hle
  exact one_ne_zero (hle.antisymm zero_le_one)

namespace FormalMultilinearSeries

/-- If `ENNReal.ofReal (gelfandRadius a) < p.radius`, then `∑ p.coeff k • a ^ k` is absolutely
summable in norm, with no completeness assumption on `A`. -/
theorem summable_norm_coeff_smul_pow_of_gelfandRadius_lt {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedRing A] [SMulZeroClass 𝕜 A] [IsBoundedSMul 𝕜 A]
    (p : FormalMultilinearSeries 𝕜 𝕜 𝕜) {a : A}
    (ha : ENNReal.ofReal (gelfandRadius a) < p.radius) :
    Summable fun k : ℕ ↦ ‖p.coeff k • a ^ k‖ := by
  obtain ⟨ρ, hg_lt, hρ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha
  have hρ_gt : gelfandRadius a < (ρ : ℝ) :=
    (ENNReal.ofReal_lt_iff_lt_toReal (gelfandRadius_nonneg a) ENNReal.coe_ne_top).mp hg_lt
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a hρ_gt
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((p.summable_norm_mul_pow hρ_lt).mul_left C)
  calc ‖p.coeff k • a ^ k‖ ≤ ‖p.coeff k‖ * ‖a ^ k‖ := norm_smul_le _ _
    _ = ‖p k‖ * ‖a ^ k‖ := by rw [p.norm_apply_eq_norm_coef]
    _ ≤ ‖p k‖ * (C * (ρ : ℝ) ^ k) := mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)
    _ = C * (‖p k‖ * (ρ : ℝ) ^ k) := by ring

end FormalMultilinearSeries

namespace TauCeti

/-- If `spectrum ℂ a` lies in the open extended ball `Metric.eball z₀ r` and `r` does not exceed
the convergence radius of a formal power series `p : FormalMultilinearSeries ℂ ℂ ℂ`, then
`∑ ‖p.coeff n • (a - z₀)^n‖` converges. -/
theorem summable_norm_smul_sub_pow_of_le_radius {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a : A) {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {z₀ : ℂ} {r : ℝ≥0∞} (ha : spectrum ℂ a ⊆ Metric.eball z₀ r) (hr : r ≤ p.radius) :
    Summable fun n => ‖p.coeff n • (a - algebraMap ℂ A z₀) ^ n‖ := by
  let b := a - algebraMap ℂ A z₀
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact summable_zero.congr fun n => by
      rw [Subsingleton.elim (p.coeff n • b ^ n) 0, norm_zero]
  · obtain ⟨w, hw, hw_eq⟩ := exists_eNorm_spectrum_eq_spectralRadius b
    have hzw : z₀ + w ∈ spectrum ℂ a :=
      (add_comm z₀ w).symm ▸ spectrum.add_mem_iff.mpr (by simpa [b, neg_add_eq_sub] using hw)
    have hw_lt : (‖w‖₊ : ℝ≥0∞) < r := by
      have hmem := ha hzw
      rwa [Metric.mem_eball, eDist_nnDist, nnDist_eq_nnNorm, add_sub_cancel_left] at hmem
    have hspec : spectralRadius ℂ b < r := hw_eq ▸ hw_lt
    obtain ⟨ρ, hρ_gt, hρ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hspec
    rw [spectralRadius_eq_gelfandRadius,
      ENNReal.ofReal_lt_coe_iff (gelfandRadius_nonneg b)] at hρ_gt
    obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt b hρ_gt
    have hpsum : Summable fun n => ‖p.coeff n‖ * (ρ : ℝ) ^ n := by
      simpa only [FormalMultilinearSeries.norm_apply_eq_norm_coef] using
        p.summable_norm_mul_pow (hρ_lt.trans_le hr)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hpsum.mul_left C)
    rw [norm_smul]
    calc ‖p.coeff n‖ * ‖b ^ n‖
        ≤ ‖p.coeff n‖ * (C * (ρ : ℝ) ^ n) := mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
      _ = C * (‖p.coeff n‖ * (ρ : ℝ) ^ n) := by ring

/-- In a complex Banach algebra, an element has spectral radius zero exactly when it has Gelfand
radius zero. -/
theorem spectralRadius_eq_zero_iff_gelfandRadius_eq_zero {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} :
    spectralRadius ℂ a = 0 ↔ gelfandRadius a = 0 := by
  rw [spectralRadius_eq_gelfandRadius, ENNReal.ofReal_eq_zero,
    (gelfandRadius_nonneg a).ge_iff_eq']

/-- In a seminormed ring, the powers of `a` tend to zero exactly when the Gelfand radius of `a`,
the limit of `‖a ^ k‖ ^ (1 / k)`, is less than one. No norm of `a` itself need be below one. -/
theorem isTopologicallyNilpotent_iff_gelfandRadius_lt_one {A : Type*} [SeminormedRing A]
    {a : A} : IsTopologicallyNilpotent a ↔ gelfandRadius a < 1 := by
  rw [IsTopologicallyNilpotent, tendsto_zero_iff_norm_tendsto_zero]
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨n, hn, hn0⟩ :=
      ((ha.eventually (gt_mem_nhds one_pos)).and (eventually_ne_atTop 0)).exists
    exact (gelfandRadius_le_norm_pow a hn0).trans_lt
      (Real.rpow_lt_one (norm_nonneg _) hn (by positivity))
  · obtain ⟨C, -, hC⟩ :=
      norm_pow_le_mul_pow_of_gelfandRadius_lt a (r := (gelfandRadius a + 1) / 2) (by linarith)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hC ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)).const_mul C

/-- In a complex Banach algebra, the powers of `a` tend to zero exactly when its spectral radius
is less than one. -/
theorem isTopologicallyNilpotent_iff_spectralRadius_lt_one {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} :
    IsTopologicallyNilpotent a ↔ spectralRadius ℂ a < 1 := by
  rw [isTopologicallyNilpotent_iff_gelfandRadius_lt_one, spectralRadius_eq_gelfandRadius,
    ENNReal.ofReal_lt_one]

/-- **Gelfand's formula** through a strict upper bound: in a complex Banach algebra, if the
spectral radius of `a` is less than `r`, then eventually `‖a ^ m‖ ^ (1 / m) < r`. -/
theorem eventually_norm_pow_one_div_lt_of_spectralRadius_lt {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) {r : ℝ}
    (hr : spectralRadius ℂ a < ENNReal.ofReal r) :
    ∀ᶠ m : ℕ in atTop, ‖a ^ m‖ ^ (1 / (m : ℝ)) < r :=
  ((pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually
    (gt_mem_nhds hr)).mono fun _ hm ↦ (ENNReal.ofReal_lt_ofReal_iff'.1 hm).1

/-- **Gelfand's formula** through a bound on the spectrum: in a complex Banach algebra, if every
element of the spectrum of `a` has modulus at most `b ≥ 0` and `b < r`, then eventually
`‖a ^ m‖ ^ (1 / m) < r`. -/
theorem eventually_norm_pow_one_div_lt_of_forall_norm_le {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) {b r : ℝ} (hb : 0 ≤ b)
    (h : ∀ z ∈ spectrum ℂ a, ‖z‖ ≤ b) (hbr : b < r) :
    ∀ᶠ m : ℕ in atTop, ‖a ^ m‖ ^ (1 / (m : ℝ)) < r := by
  refine eventually_norm_pow_one_div_lt_of_spectralRadius_lt a (lt_of_le_of_lt ?_
    ((ENNReal.ofReal_lt_ofReal_iff (hb.trans_lt hbr)).2 hbr))
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h z hz)

/-- **Geometric bound on powers**: in a complex seminormed algebra, if every element of the spectrum
of `a` has modulus less than `s > 0`, then the norms of the powers of `a` are bounded by a multiple
of a geometric sequence of ratio less than `s`. They decay if `s ≤ 1`. Completeness is not needed,
because the spectrum of `a` in the completion is contained in the spectrum of `a`. -/
theorem exists_norm_pow_le_mul_pow_of_forall_norm_lt {A : Type*} [SeminormedRing A]
    [NormedAlgebra ℂ A] {a : A} {s : ℝ} (hs : 0 < s)
    (h : ∀ z ∈ spectrum ℂ a, ‖z‖ < s) :
    ∃ C r : ℝ, 0 ≤ r ∧ r < s ∧ ∀ k : ℕ, ‖a ^ k‖ ≤ C * r ^ k := by
  let b : UniformSpace.Completion A := a
  have hρ : gelfandRadius b < s := by
    cases subsingleton_or_nontrivial (UniformSpace.Completion A) with
    | inl _ => rwa [Subsingleton.elim b 0, gelfandRadius_zero]
    | inr _ =>
      have h := spectralRadius_lt_of_forall_mem_spectrum_lt b (r := s.toNNReal) fun z hz ↦ by
        simpa [eNorm_eq_nnNorm, ← NNReal.coe_lt_coe, hs.le] using
          h z (UniformSpace.Completion.spectrum_coe_subset ℂ a hz)
      rw [spectralRadius_eq_gelfandRadius, ENNReal.ofNNReal_toNNReal] at h
      exact (ENNReal.ofReal_lt_ofReal_iff hs).1 h
  obtain ⟨r, hr, hrs⟩ := exists_between hρ
  obtain ⟨C, -, h⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt _ hr
  refine ⟨C, r, (gelfandRadius_nonneg _).trans hr.le, hrs, fun k ↦ ?_⟩
  rw [← UniformSpace.Completion.norm_coe, ← UniformSpace.Completion.coeRingHom_apply, map_pow,
    UniformSpace.Completion.coeRingHom_apply]
  exact h k

/-- Iterating the square bound `c * ‖y‖ ^ 2 ≤ ‖y ^ 2‖` along `x, x ^ 2, x ^ 4, …` gives
`(c * ‖x‖) ^ 2 ^ k ≤ c * ‖x ^ 2 ^ k‖`. -/
private theorem mul_norm_pow_two_pow_le {A : Type*} [SeminormedRing A] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : A, c * ‖y‖ ^ 2 ≤ ‖y ^ 2‖) (x : A) (k : ℕ) :
    (c * ‖x‖) ^ 2 ^ k ≤ c * ‖x ^ 2 ^ k‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (c * ‖x‖) ^ 2 ^ (k + 1) = ((c * ‖x‖) ^ 2 ^ k) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (c * ‖x ^ 2 ^ k‖) ^ 2 := by gcongr
      _ = c * (c * ‖x ^ 2 ^ k‖ ^ 2) := by ring
      _ ≤ c * ‖(x ^ 2 ^ k) ^ 2‖ := by gcongr; exact h _
      _ = c * ‖x ^ 2 ^ (k + 1)‖ := by rw [← pow_mul, ← pow_succ]

/-- A square bound `c * ‖y‖ ^ 2 ≤ ‖y ^ 2‖` bounds the norm by the Gelfand radius:
`min c 1 * ‖x‖ ≤ gelfandRadius x`. The bound is iterated along the powers `x ^ 2 ^ k`, whose
norms compute the Gelfand radius in the limit. -/
theorem min_mul_norm_le_gelfandRadius_of_mul_norm_sq_le {A : Type*} [SeminormedRing A] {c : ℝ}
    (h : ∀ y : A, c * ‖y‖ ^ 2 ≤ ‖y ^ 2‖) (x : A) : min c 1 * ‖x‖ ≤ gelfandRadius x := by
  rcases le_or_gt c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg ((min_le_left c 1).trans hc) (norm_nonneg x)).trans
      (gelfandRadius_nonneg x)
  have hc' : 0 ≤ min c 1 := le_min hc.le zero_le_one
  have h' (y : A) : min c 1 * ‖y‖ ^ 2 ≤ ‖y ^ 2‖ :=
    (mul_le_mul_of_nonneg_right (min_le_left c 1) (by positivity)).trans (h y)
  refine ge_of_tendsto' ((tendsto_gelfandRadius x).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) fun k ↦ ?_
  have hk : 2 ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  calc min c 1 * ‖x‖ = ((min c 1 * ‖x‖) ^ 2 ^ k) ^ ((2 ^ k : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) hk).symm
    _ ≤ ‖x ^ 2 ^ k‖ ^ ((2 ^ k : ℕ) : ℝ)⁻¹ := by
        gcongr
        exact (mul_norm_pow_two_pow_le hc' h' x k).trans
          (mul_le_of_le_one_left (norm_nonneg _) (min_le_right c 1))

/-- If `0 ≤ u s ≤ M * ‖a ^ s‖`, then `u s ^ (1 / s)` is eventually bounded by a sequence that
tends to `gelfandRadius a`. -/
private theorem exists_tendsto_gelfandRadius_of_le_mul_norm_pow {A : Type*} [SeminormedRing A]
    {a : A} {u : ℕ → ℝ} {M : ℝ} (hu0 : ∀ s, 0 ≤ u s) (hu : ∀ s, u s ≤ M * ‖a ^ s‖) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 (gelfandRadius a)) ∧
      ∀ s, u s ^ (s : ℝ)⁻¹ ≤ v s := by
  have hM : 0 < max M 1 := by positivity
  refine ⟨fun s ↦ max M 1 ^ (s : ℝ)⁻¹ * ‖a ^ s‖ ^ (s : ℝ)⁻¹, ?_, fun s ↦ ?_⟩
  · simpa using (((Real.continuous_const_rpow hM.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat).mul (tendsto_gelfandRadius a)
  · dsimp only
    rw [← Real.mul_rpow hM.le (norm_nonneg _)]
    gcongr
    · exact hu0 s
    · exact (hu s).trans (by gcongr; exact le_max_left _ _)

/-- If `0 ≤ u s ≤ M * ‖a ^ s‖` for every `s`, then the `s`-th roots of `u s` are bounded above. -/
theorem isBoundedUnder_rpow_inv_of_le_mul_norm_pow {A : Type*} [SeminormedRing A] {a : A}
    {u : ℕ → ℝ} {M : ℝ} (hu0 : ∀ s, 0 ≤ u s) (hu : ∀ s, u s ≤ M * ‖a ^ s‖) :
    IsBoundedUnder (· ≤ ·) atTop (fun s : ℕ ↦ u s ^ (s : ℝ)⁻¹) := by
  obtain ⟨v, hv, hle⟩ := exists_tendsto_gelfandRadius_of_le_mul_norm_pow hu0 hu
  exact hv.isBoundedUnder_le.mono_le (.of_forall hle)

/-- If `0 ≤ u s ≤ M * ‖a ^ s‖` for every `s`, then the `limsup` of the `s`-th roots of `u s` is at
most the Gelfand radius of `a`. -/
theorem limsup_rpow_inv_le_gelfandRadius_of_le_mul_norm_pow {A : Type*} [SeminormedRing A]
    {a : A} {u : ℕ → ℝ} {M : ℝ} (hu0 : ∀ s, 0 ≤ u s) (hu : ∀ s, u s ≤ M * ‖a ^ s‖) :
    limsup (fun s : ℕ ↦ u s ^ (s : ℝ)⁻¹) atTop ≤ gelfandRadius a := by
  obtain ⟨v, hv, hle⟩ := exists_tendsto_gelfandRadius_of_le_mul_norm_pow hu0 hu
  rw [← hv.limsup_eq]
  exact limsup_le_limsup (.of_forall hle) (isCoboundedUnder_le_of_le atTop fun s ↦
    Real.rpow_nonneg (hu0 s) _) hv.isBoundedUnder_le

/-- **A linear factor does not change the Gelfand radius.** If `‖a ^ n‖ ≤ (n + 1) * C * r ^ n` for
every `n`, then `gelfandRadius a ≤ r`, as in `gelfandRadius_le_of_bound` without the factor
`n + 1`. -/
theorem gelfandRadius_le_of_norm_pow_le_succ_mul {A : Type*} [SeminormedRing A] {a : A}
    {C r : ℝ} (hr : 0 ≤ r) (h : ∀ n : ℕ, ‖a ^ n‖ ≤ (n + 1) * C * r ^ n) :
    gelfandRadius a ≤ r := by
  rcases hr.eq_or_lt with rfl | hr
  · exact (gelfandRadius_le_norm a).trans (by simpa using h 1)
  -- `(gelfandRadius a / r) ^ n ≤ max C 1 * (1 + n)`, so the ratio is at most one
  refine (div_le_one hr).mp (Real.le_one_of_forall_pow_le_mul_rpow (C := max C 1) (s := 1)
    fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [div_pow, div_le_iff₀ (by positivity), Real.rpow_one]
  calc gelfandRadius a ^ n ≤ ‖a ^ n‖ := gelfandRadius_pow_le_norm_pow a hn
    _ ≤ (n + 1) * C * r ^ n := h n
    _ ≤ max C 1 * (1 + n) * r ^ n := by
      rw [mul_comm (n + 1 : ℝ), add_comm (n : ℝ)]
      gcongr
      exact le_max_left _ _

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [CompleteSpace A]

/-- **Gelfand's formula** in a nonunital complex Banach algebra: the spectral radius of `a`,
computed from its quasispectrum, is the Gelfand radius of its image in the ℓ¹ unitization. -/
theorem spectralRadius_eq_gelfandRadius_toLp_inr (a : A) :
    spectralRadius ℂ a = ENNReal.ofReal (gelfandRadius (WithLp.toLp 1 (a : Unitization ℂ A))) := by
  rw [← spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital,
    ← AlgEquiv.spectrum_eq (WithLp.unitizationAlgEquiv (𝕜 := ℂ) (A := A) ℂ),
    WithLp.unitizationAlgEquiv_apply,
    WithLp.ofLp_toLp, ← Unitization.quasispectrum_eq_spectrum_inr, spectralRadius]

end TauCeti

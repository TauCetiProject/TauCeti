/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.DyadicPartition
public import TauCeti.Analysis.Fourier.Torus.LittlewoodPaley
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.Projection
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.SquareFunction
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The Littlewood–Paley square function theorem on the torus

Let `ψ₀, ψ₁, …` be a smooth inhomogeneous dyadic partition of `ℝᵈ = EuclideanSpace ℝ d`
(`TauCeti.IsDyadicPartition`), for instance the partition `χ, χ (2⁻¹ ·) - χ, …` of a smooth
compactly supported cutoff function `χ` equal to `1` near the origin
(`TauCeti.isDyadicPartition_telescope`). On the torus `𝕋ᵈ = UnitAddTorus d` the blocks of a formal
Fourier series `c : ℤᵈ → ℂ` are the trigonometric polynomials

`ψⱼ(D) c = ∑ₙ ψⱼ(n) c(n) eₙ`,

and those of an integrable function `f` are the blocks of its Fourier coefficients. This file proves
that for `1 < p < ∞` the square function `(∑ⱼ |ψⱼ(D) f|²)^{1/2}` has `Lᵖ` norm comparable to that
of `f`, and that it detects `Lᵖ(𝕋ᵈ)` among all formal Fourier series: `c` is the Fourier series of a
function in `Lᵖ(𝕋ᵈ)` exactly when its square function has finite `Lᵖ` norm
(`TauCeti.IsDyadicPartition.exists_mFourierCoeff_eq_iff_eLpNorm_ne_top`). In that case
`∑ⱼ ψⱼ(D) c` converges to the function unconditionally in `Lᵖ(𝕋ᵈ)`.

The blocks are written as series over `ℤᵈ`. Only finitely many terms are nonzero, since `ψⱼ` has
compact support.

## The argument

The direct inequality is transferred from `ℝᵈ` rather than proved again by Calderón–Zygmund theory
on the torus. It holds for every dyadic family, whether or not it sums to `1`.

* **Trigonometric polynomials.** Let `f = ∑_{n ∈ s} f̂(n) eₙ` be a trigonometric polynomial. Its
  lift `F x = ∑_{n ∈ s} f̂(n) 𝐞 ⟪x, n⟫` to `ℝᵈ` is bounded but not in `Lᵖ(ℝᵈ)`, so it is cut off
  to the cube `(-2r, 2r]ᵈ`. The Euclidean blocks are convolutions with the Schwartz kernels
  `𝓕⁻ ψⱼ`, which reproduce characters exactly: `𝓕⁻ ψⱼ ⋆ 𝐞 ⟪·, n⟫ = ψⱼ(n) 𝐞 ⟪·, n⟫`. A point of
  the cube `(-r, r]ᵈ` is at distance at least `r` from the outside of `(-2r, 2r]ᵈ`, so there the
  Euclidean blocks of the cut-off lift are the lifts of the periodic blocks `ψⱼ(D) f`, up to the
  tails `∫_{‖z‖ ≥ r} |𝓕⁻ ψⱼ|` of the kernels. The cube `(-r, r]ᵈ` covers the torus `(2r)ᵈ` times
  when `r` is an integer, so the Euclidean inequality gives
  `‖(∑_{j < J} |ψⱼ(D) f|²)^{1/2}‖_p ≤ 2^{d/p} C ‖f‖_p + error`, and for finitely many blocks the
  error vanishes as `r → ∞`.
* **All of `Lᵖ(𝕋ᵈ)`.** Trigonometric polynomials are dense in `Lᵖ(𝕋ᵈ)`. If `gₖ → f` in `Lᵖ(𝕋ᵈ)`,
  the Fourier coefficients converge, so each block of `gₖ` converges pointwise to that of `f`, and
  Fatou's lemma gives the inequality for the first `J` blocks of `f`. Monotone convergence in `J`
  gives the full square function.
* **The dual inequality.** The multipliers `ψⱼ(D)` are symmetric, so
  `∑_{j ∈ s} ∫ ⟪ψⱼ(D) gⱼ, h⟫ = ∑_{j ∈ s} ∫ ⟪gⱼ, ψⱼ(D) h⟫`. Cauchy–Schwarz in `j`, Hölder's
  inequality and the direct inequality for `h` at the conjugate exponent bound
  `‖∑_{j ∈ s} ψⱼ(D) gⱼ‖_p` by a multiple of `‖(∑_{j ∈ s} |gⱼ|²)^{1/2}‖_p`.
* **The reverse inequality.** A dyadic partition has enlarged cutoffs `Ψⱼ`, a dyadic family with
  `Ψⱼ ψⱼ = ψⱼ`. The dual inequality for `Ψ` and `gⱼ = ψⱼ(D) c` bounds the finite sums of blocks of
  `c` by their square functions. When the square function of `c` has finite `Lᵖ` norm its tails tend
  to zero, so `∑ⱼ ψⱼ(D) c` converges unconditionally in `Lᵖ(𝕋ᵈ)`. Its sum has the Fourier
  coefficients `∑ⱼ ψⱼ(n) c(n) = c(n)`.

As in `TauCeti.Analysis.Fourier.Torus.LittlewoodPaley`, `Lᵖ(𝕋ᵈ)` is taken for the product of the
Haar probability measures on the circle factors.

## Main declarations

For a dyadic family `ψ`:

* `TauCeti.IsDyadicFamily.exists_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow_le`: the square function
  is bounded on `Lᵖ(𝕋ᵈ)`, `1 < p < ∞`.
* `TauCeti.IsDyadicFamily.exists_eLpNorm_sum_tsum_mFourier_le`: the dual inequality.
* `TauCeti.IsDyadicFamily.exists_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow_le_mul`: the square
  function of `ψ` is bounded by that of any dyadic partition, so two partitions have equivalent
  square functions.

For a dyadic partition `ψ`:

* `TauCeti.IsDyadicPartition.exists_mFourierCoeff_eq_and_hasSum_and_eLpNorm_le`: a formal Fourier
  series with finite square function is the Fourier series of a function in `Lᵖ(𝕋ᵈ)`, the sum of its
  blocks.
* `TauCeti.IsDyadicPartition.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow`: the
  reverse inequality, for every integrable function.
* `TauCeti.IsDyadicPartition.exists_mFourierCoeff_eq_iff_eLpNorm_ne_top`: the characterization of
  `Lᵖ(𝕋ᵈ)`.
* `TauCeti.IsDyadicPartition.hasSum_tsum_smul_mFourierLp`: `f = ∑ⱼ ψⱼ(D) f` unconditionally in
  `Lᵖ(𝕋ᵈ)`.

For the partition built from a smooth bump function `φ`, whose blocks are
`TauCeti.UnitAddTorus.littlewoodPaleyBlock` on `L²(𝕋ᵈ)` and
`TauCeti.UnitAddTorus.littlewoodPaleyBlockLp` on formal Fourier series:

* `TauCeti.UnitAddTorus.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow_le` and
  `TauCeti.UnitAddTorus.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow`:
  both inequalities for `f ∈ L²(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le` and
  `TauCeti.UnitAddTorus.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow`:
  both inequalities for `f ∈ Lᵖ(𝕋ᵈ)`.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, Chapter VII, Section 3 (the transference of multipliers from `ℝᵈ` to the
  torus).
* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Section 4.3 (multipliers on the torus and transference) and Section 6.1
  (Littlewood–Paley theory).
-/

public section

noncomputable section

open Filter MeasureTheory Topology Set
open scoped lp ENNReal NNReal FourierTransform SchwartzMap Real InnerProductSpace

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

open scoped TauCeti.UnitAddTorus.Haar

local notation "L²(" α ")" => Lp ℂ 2 (volume : Measure α)

/-! ### Integer cubes cover the torus evenly -/

/-- The cube `(-r, r]ᵈ` of `EuclideanSpace ℝ d`, in coordinates. -/
private def cube (r : ℝ) : Set (EuclideanSpace ℝ d) :=
  WithLp.ofLp ⁻¹' univ.pi fun _ ↦ Ioc (-r) r

omit [Fintype d] in
private theorem measurableSet_cube [Finite d] (r : ℝ) : MeasurableSet (cube (d := d) r) := by
  have := Fintype.ofFinite d
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage
    (PiLp.continuous_ofLp 2 _).measurable

/-- **The cube `(-N, N]ᵈ` covers the torus `(2N)ᵈ` times**: Lebesgue measure on it, pushed to the
torus, is `(2N)ᵈ` times the Haar probability measure. -/
private theorem map_proj_restrict_cube (N : ℕ) :
    (volume.restrict (cube (d := d) N)).map proj =
      ((2 * N : ℝ≥0) ^ Fintype.card d) • (volume : Measure (UnitAddTorus d)) := by
  have h1 : (volume.restrict (cube (d := d) N)).map WithLp.ofLp =
      (volume : Measure (d → ℝ)).restrict (univ.pi fun _ ↦ Ioc (-(N : ℝ)) N) :=
    ((PiLp.volume_preserving_ofLp d).restrict_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)).map_eq
  have h2 : ⇑(proj (d := d)) = (fun (y : d → ℝ) i ↦ (y i : UnitAddCircle)) ∘ WithLp.ofLp :=
    funext proj_eq_coe
  have h3 : Ioc (-(N : ℝ)) N = Ioc (-(N : ℝ)) (-(N : ℝ) + ((2 * N : ℕ) : ℝ)) := by
    push_cast
    ring_nf
  -- The volume on the torus is the product of the volumes on the circle factors, which the local
  -- instance makes the Haar probability measures.
  have hvol : (volume : Measure (UnitAddTorus d)) = Measure.pi fun _ ↦ AddCircle.haarAddCircle :=
    volume_pi
  rw [h2, ← Measure.map_map (by fun_prop) (PiLp.continuous_ofLp 2 _).measurable, h1, h3, hvol]
  exact_mod_cast map_coe_restrict_pi_Ioc (fun _ ↦ -(N : ℝ)) (2 * N)

/-! ### Trigonometric polynomials and their lifts to `ℝᵈ` -/

/-- The lift to `ℝᵈ` of the trigonometric polynomial with coefficients `c` on `s`:
`x ↦ ∑_{n ∈ s} c n 𝐞 ⟪x, n⟫`. -/
private def lift (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (x : EuclideanSpace ℝ d) : ℂ :=
  ∑ n ∈ s, c n * 𝐞 ⟪x, latticePoint n⟫_ℝ

private theorem sum_mul_mFourier_proj (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (x : EuclideanSpace ℝ d) :
    ∑ n ∈ s, c n * mFourier n (proj x) = lift s c x := by
  exact Finset.sum_congr rfl fun n _ ↦ congrArg _ (mFourier_proj n x)

private theorem continuous_lift (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) :
    Continuous (lift s c) := by
  unfold lift
  fun_prop

/-- The lift of a trigonometric polynomial is bounded by the sum of the norms of its
coefficients. -/
private theorem norm_lift_le (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (x : EuclideanSpace ℝ d) :
    ‖lift s c x‖ ≤ ∑ n ∈ s, ‖c n‖ :=
  (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by simp)

/-- Convolution with the kernel `𝓕⁻ σ` multiplies the coefficients of the lift of a
trigonometric polynomial by the values of `σ` at the lattice points. -/
private theorem integral_fourierInv_sub_mul_lift (σ : 𝓢(EuclideanSpace ℝ d, ℂ))
    (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (x : EuclideanSpace ℝ d) :
    ∫ y, 𝓕⁻ σ (x - y) * lift s c y = lift s (fun n ↦ σ (latticePoint n) * c n) x := by
  have hK : Integrable fun y ↦ 𝓕⁻ σ (x - y) := (𝓕⁻ σ).integrable.comp_sub_left x
  simp only [lift, Finset.mul_sum]
  rw [integral_finsetSum _ fun n _ ↦ ?_]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [mul_left_comm _ (c n), integral_const_mul,
      SchwartzMap.integral_fourierInv_sub_mul_fourierChar]
    ring
  · exact hK.mul_bdd (g := fun y ↦ c n * (𝐞 ⟪y, latticePoint n⟫_ℝ : ℂ)) (c := ‖c n‖)
      (by fun_prop) (.of_forall fun y ↦ by simp)

/-! ### Cutting off the lift to a cube -/

/-- The cube `(-r, r]ᵈ` has volume `(2r)ᵈ`. -/
private theorem volume_cube (N : ℕ) :
    volume (cube (d := d) N) = ((2 * N : ℝ≥0) ^ Fintype.card d : ℝ≥0) := by
  have h := congrArg (fun μ : Measure (UnitAddTorus d) ↦ μ univ) (map_proj_restrict_cube (d := d) N)
  simp only [Measure.map_apply (map_continuous proj).measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
    mul_one] at h
  exact h

/-- The `Lᵖ` norm on the cube `(-N, N]ᵈ` of a lifted function `g ∘ proj` is `((2N)ᵈ)^{1/p}` times
the `Lᵖ` norm of `g` on the torus. -/
private theorem eLpNorm_comp_proj_restrict_cube {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {g : UnitAddTorus d → ε} (hg : AEStronglyMeasurable g volume) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (N : ℕ) :
    eLpNorm (g ∘ proj) p (volume.restrict (cube N)) =
      (((2 * N : ℝ≥0) : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * eLpNorm g p volume := by
  have hg' : AEStronglyMeasurable g ((volume.restrict (cube (d := d) N)).map proj) := by
    rw [map_proj_restrict_cube]
    exact hg.smul_measure _
  have hsmul : ((2 * N : ℝ≥0) ^ Fintype.card d • volume : Measure (UnitAddTorus d)) =
      (((2 * N : ℝ≥0) ^ Fintype.card d : ℝ≥0) : ℝ≥0∞) • volume := by
    ext s
    simp [ENNReal.smul_def]
  rw [← eLpNorm_map_measure hg' (map_continuous proj).measurable.aemeasurable,
    map_proj_restrict_cube, hsmul, eLpNorm_smul_measure_of_ne_top hp _ _ hg, smul_eq_mul,
    ENNReal.coe_pow]

/-- A point of `(-r, r]ᵈ` is at distance at least `r` from every point outside
`(-2r, 2r]ᵈ`. -/
private theorem le_norm_sub_of_mem_cube {r : ℝ} {x y : EuclideanSpace ℝ d} (hx : x ∈ cube r)
    (hy : y ∉ cube (2 * r)) : r ≤ ‖x - y‖ := by
  simp only [cube, mem_preimage, mem_univ_pi, mem_Ioc, not_forall] at hx hy
  obtain ⟨i, hi⟩ := hy
  have hxi := hx i
  have h : r ≤ |x i - y i| := by
    rcases not_and_or.1 hi with h | h
    · rw [not_lt] at h
      exact le_abs.2 (Or.inl (by linarith))
    · rw [not_le] at h
      exact le_abs.2 (Or.inr (by linarith))
  exact h.trans (by simpa using PiLp.norm_apply_le (x - y) i)

/-- **The cut-off error.** For `x ∈ (-r, r]ᵈ`, convolving a kernel `K` with a function bounded by
`M` and supported outside `(-2r, 2r]ᵈ` gives at most `M` times the tail `∫_{‖z‖ ≥ r} ‖K‖` of
the kernel. -/
private theorem enorm_integral_mul_indicator_compl_le {K g : EuclideanSpace ℝ d → ℂ}
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hg : ∀ y, ‖g y‖ₑ ≤ M) {r : ℝ}
    {x : EuclideanSpace ℝ d} (hx : x ∈ cube r) :
    ‖∫ y, K (x - y) * (cube (2 * r))ᶜ.indicator g y‖ₑ ≤
      M * ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖K z‖ₑ) z := by
  calc _ ≤ ∫⁻ y, ‖K (x - y) * (cube (2 * r))ᶜ.indicator g y‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, M * {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖K z‖ₑ) (x - y) := by
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ cube (2 * r)
        · simp [hy]
        · have hxy : x - y ∈ {z : EuclideanSpace ℝ d | r ≤ ‖z‖} := le_norm_sub_of_mem_cube hx hy
          rw [indicator_of_mem (mem_compl hy), indicator_of_mem hxy, eNorm_mul, mul_comm]
          gcongr
          exact hg y
    _ = M * ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖K z‖ₑ) z := by
        rw [lintegral_const_mul' _ _ hM, lintegral_sub_left_eq_self]

/-- The tail `∫_{‖z‖ ≥ r} ‖𝓕⁻ σ‖` of the kernel of a Schwartz symbol `σ` tends to zero. -/
private theorem tendsto_lintegral_indicator_enorm_fourierInv (σ : 𝓢(EuclideanSpace ℝ d, ℂ)) :
    Tendsto (fun N : ℕ ↦ ∫⁻ z, {z | (N : ℝ) ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ σ z‖ₑ) z) atTop
      (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := volume) (f := fun _ ↦ 0)
    (F := fun (N : ℕ) z ↦ {z : EuclideanSpace ℝ d | (N : ℝ) ≤ ‖z‖}.indicator
      (fun z ↦ ‖𝓕⁻ σ z‖ₑ) z) (fun z ↦ ‖𝓕⁻ σ z‖ₑ)
    (fun N ↦ (𝓕⁻ σ).continuous.measurable.eNorm.indicator
      (measurableSet_le measurable_const measurable_norm))
    (fun N ↦ .of_forall fun z ↦ indicator_le_self _ _ z)
    (𝓕⁻ σ).integrable.hasFiniteIntegral.ne
    (.of_forall fun z ↦ tendsto_const_nhds.congr' <|
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖z‖).mono fun N hN ↦
        (indicator_of_notMem (by simpa using hN) _).symm)
  simpa using h

/-- **Convolving the cut-off lift.** For `x ∈ (-r, r]ᵈ`, convolving the lift of a trigonometric
polynomial, cut off to `(-2r, 2r]ᵈ`, with the kernel `𝓕⁻ σ` gives the lift with coefficients
multiplied by `σ`, up to `M` times the tail of the kernel, where `M` bounds the coefficients'
`ℓ¹` norm. -/
private theorem enorm_lift_sub_integral_le (σ : 𝓢(EuclideanSpace ℝ d, ℂ)) (s : Finset (d → ℤ))
    (c : (d → ℤ) → ℂ) {r : ℝ} {x : EuclideanSpace ℝ d} (hx : x ∈ cube r) :
    ‖lift s (fun n ↦ σ (latticePoint n) * c n) x -
        ∫ y, 𝓕⁻ σ (x - y) * (cube (2 * r)).indicator (lift s c) y‖ₑ ≤
      (∑ n ∈ s, ‖c n‖ₑ) * ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ σ z‖ₑ) z := by
  have hK : Integrable fun y ↦ 𝓕⁻ σ (x - y) := (𝓕⁻ σ).integrable.comp_sub_left x
  have hb : ∀ y, ‖lift s c y‖ ≤ ∑ n ∈ s, ‖c n‖ := norm_lift_le s c
  have hint : ∀ t : Set (EuclideanSpace ℝ d), MeasurableSet t →
      Integrable fun y ↦ 𝓕⁻ σ (x - y) * t.indicator (lift s c) y := fun t ht ↦
    hK.mul_bdd ((continuous_lift s c).aestronglyMeasurable.indicator ht)
      (.of_forall fun y ↦ (norm_indicator_le_norm_self _ _).trans (hb y))
  have hsplit : ∫ y, 𝓕⁻ σ (x - y) * lift s c y =
      (∫ y, 𝓕⁻ σ (x - y) * (cube (2 * r)).indicator (lift s c) y) +
        ∫ y, 𝓕⁻ σ (x - y) * (cube (2 * r))ᶜ.indicator (lift s c) y := by
    rw [← integral_add (hint _ (measurableSet_cube _)) (hint _ (measurableSet_cube _).compl)]
    congr 1 with y
    rw [← mul_add, indicator_self_add_compl_apply]
  rw [← integral_fourierInv_sub_mul_lift, hsplit, add_sub_cancel_left]
  refine enorm_integral_mul_indicator_compl_le (ENNReal.sum_ne_top.2 fun n _ ↦ eNorm_ne_top)
    (fun y ↦ ?_) hx
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [eNorm_mul]
  simp

/-- **The square function on the cube.** Let `σⱼ` be Schwartz symbols. On `(-r, r]ᵈ`, the square
function of the lifts of the blocks `∑_{n ∈ s} σⱼ(n) c n eₙ`, `j < J`, is at most the square
function of the `L²` multipliers `T_{σⱼ}` applied to the lift cut off to `(-2r, 2r]ᵈ`, plus the
square sum of the cut-off errors. -/
private theorem ae_sum_enorm_lift_sq_rpow_le (σ : ℕ → 𝓢(EuclideanSpace ℝ d, ℂ))
    (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) {r : ℝ}
    (hu : MemLp ((cube (2 * r)).indicator (lift s c)) 2 volume) (J : ℕ) :
    ∀ᵐ x ∂volume.restrict (cube r),
      (∑ j ∈ Finset.range J, ‖lift s (fun n ↦ σ j (latticePoint n) * c n) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤
        (∑' j, ‖Lp.fourierMultiplierCLM ℂ ((σ j).toLp ∞ volume) (hu.toLp _) x‖ₑ ^ 2) ^
            (2⁻¹ : ℝ) +
          (∑ j ∈ Finset.range J, ((∑ n ∈ s, ‖c n‖ₑ) *
            ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ (σ j) z‖ₑ) z) ^ 2) ^ (2⁻¹ : ℝ) := by
  set B := fun j ↦ Lp.fourierMultiplierCLM ℂ ((σ j).toLp ∞ volume) (hu.toLp _)
  have hB : ∀ j, ∀ᵐ x ∂volume,
      B j x = ∫ y, 𝓕⁻ (σ j) (x - y) * (cube (2 * r)).indicator (lift s c) y := fun j ↦ by
    filter_upwards [SchwartzMap.coeFn_fourierMultiplierCLM_toLp (σ j) (hu.toLp _)] with x hx
    rw [hx]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with y hy
    rw [hy, smul_eq_mul]
  filter_upwards [ae_restrict_mem (measurableSet_cube r), ae_restrict_of_ae (ae_all_iff.2 hB)]
    with x hx hBx
  calc (∑ j ∈ Finset.range J, ‖lift s (fun n ↦ σ j (latticePoint n) * c n) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
      ≤ (∑ j ∈ Finset.range J, (‖B j x‖ₑ + (∑ n ∈ s, ‖c n‖ₑ) *
          ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ (σ j) z‖ₑ) z) ^ 2) ^ (2⁻¹ : ℝ) := by
        gcongr with j
        rw [hBx j, ← add_sub_cancel (∫ y, 𝓕⁻ (σ j) (x - y) * (cube (2 * r)).indicator (lift s c) y)
          (lift s (fun n ↦ σ j (latticePoint n) * c n) x)]
        exact (eNorm_add_le _ _).trans (add_le_add le_rfl (enorm_lift_sub_integral_le _ _ _ hx))
    _ ≤ (∑ j ∈ Finset.range J, ‖B j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) + (∑ j ∈ Finset.range J,
          ((∑ n ∈ s, ‖c n‖ₑ) * ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ (σ j) z‖ₑ) z) ^ 2) ^
            (2⁻¹ : ℝ) := by
        simpa only [ENNReal.rpow_two, one_div] using ENNReal.Lp_add_le (Finset.range J)
          (fun j ↦ ‖B j x‖ₑ) (fun j ↦ (∑ n ∈ s, ‖c n‖ₑ) *
            ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ (σ j) z‖ₑ) z) one_le_two
    _ ≤ _ := by
        gcongr
        exact _root_.sum_le_tsum _

/-! ### Transference for trigonometric polynomials -/

/-- The lift of a trigonometric polynomial, cut off to a cube, is square integrable. -/
private theorem memLp_indicator_cube_lift (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (N : ℕ) :
    MemLp ((cube (N : ℝ)).indicator (lift s c)) 2 volume := by
  have : IsFiniteMeasure (volume.restrict (cube (d := d) N)) :=
    isFiniteMeasure_restrict.2 (by rw [volume_cube]; exact ENNReal.coe_ne_top)
  refine (memLp_indicator_iff_restrict (measurableSet_cube _).nullMeasurableSet).2 ?_
  exact MemLp.of_bound (continuous_lift s c).aestronglyMeasurable _ (.of_forall (norm_lift_le s c))

/-- The factor `((4N)ᵈ)^{1/p}` by which the cube `(-2N, 2N]ᵈ` covers the torus is `(2ᵈ)^{1/p}` times
the factor `((2N)ᵈ)^{1/p}` of the cube `(-N, N]ᵈ`. -/
private theorem rpow_two_mul_cube_factor (N : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    (((2 * (2 * N : ℕ) : ℝ≥0) : ℝ≥0∞) ^ Fintype.card d) ^ q =
      ((2 : ℝ≥0∞) ^ Fintype.card d) ^ q * (((2 * N : ℝ≥0) : ℝ≥0∞) ^ Fintype.card d) ^ q := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq, ← mul_pow]
  push_cast
  ring_nf

/-- **Transference on one cube.** Let `σⱼ` be Schwartz symbols whose `L²` multipliers `T_{σⱼ}` have
a square function bounded on `Lᵖ(ℝᵈ)` with constant `C`, and let `N > 0`. For the trigonometric
polynomials `g = ∑_{n ∈ s} c n eₙ` and `gⱼ = ∑_{n ∈ s} σⱼ(n) c n eₙ`,

`‖(∑_{j < J} |gⱼ|²)^{1/2}‖_p ≤ 2^{d/p} C ‖g‖_p + E_N`,

where `E_N` is the square sum over `j < J` of the tails `∫_{‖z‖ ≥ N} |𝓕⁻ σⱼ|`, times the `ℓ¹`
norm of `c`. The lift of `g` is cut off to the cube `(-2N, 2N]ᵈ`; on the cube `(-N, N]ᵈ` its
Euclidean blocks are the lifts of the `gⱼ` up to those tails, and the two cubes cover the torus
`(4N)ᵈ` and `(2N)ᵈ` times. -/
private theorem eLpNorm_sum_sq_rpow_le_add (σ : ℕ → 𝓢(EuclideanSpace ℝ d, ℂ)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ d)),
      eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM ℂ ((σ j).toLp ∞ volume) u x‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume ≤ C * eLpNorm u p volume)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (J : ℕ) {N : ℕ} (hN : 0 < N) :
    eLpNorm (fun z ↦ (∑ j ∈ Finset.range J,
        ‖∑ n ∈ s, σ j (latticePoint n) * c n * mFourier n z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      ((2 : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * C *
          eLpNorm (fun z ↦ ∑ n ∈ s, c n * mFourier n z) p volume +
        (∑ j ∈ Finset.range J, ((∑ n ∈ s, ‖c n‖ₑ) *
          ∫⁻ z, {z | (N : ℝ) ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ (σ j) z‖ₑ) z) ^ 2) ^ (2⁻¹ : ℝ) := by
  set T : UnitAddTorus d → ℝ≥0∞ := fun z ↦ (∑ j ∈ Finset.range J,
    ‖∑ n ∈ s, σ j (latticePoint n) * c n * mFourier n z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  set g : UnitAddTorus d → ℂ := fun z ↦ ∑ n ∈ s, c n * mFourier n z
  set E := (∑ j ∈ Finset.range J, ((∑ n ∈ s, ‖c n‖ₑ) *
    ∫⁻ z, {z | (N : ℝ) ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ (σ j) z‖ₑ) z) ^ 2) ^ (2⁻¹ : ℝ)
  have hTm : Measurable T := by fun_prop
  have hgproj : g ∘ proj = lift s c := funext (sum_mul_mFourier_proj s c)
  have hc2 : cube (d := d) (2 * N) = cube ((2 * N : ℕ) : ℝ) := by push_cast; rfl
  have hu : MemLp ((cube (2 * N : ℝ)).indicator (lift s c)) 2 volume :=
    hc2 ▸ memLp_indicator_cube_lift s c (2 * N)
  set SU : EuclideanSpace ℝ d → ℝ≥0∞ := fun x ↦ (∑' j,
    ‖Lp.fourierMultiplierCLM ℂ ((σ j).toLp ∞ volume) (hu.toLp _) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  -- The cube `(-N, N]ᵈ` covers the torus `(2N)ᵈ` times.
  set a : ℝ≥0∞ := (((2 * N : ℝ≥0) : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal
  have ha0 : a ≠ 0 := by positivity
  have hatop : a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hvol : volume (cube (d := d) N) ^ (1 / p.toReal) = a := by
    rw [volume_cube, one_div, ← ENNReal.toReal_inv, ← one_div, ENNReal.coe_pow]
  refine (ENNReal.mul_le_mul_iff_right ha0 hatop).1 ?_
  calc a * eLpNorm T p volume = eLpNorm (T ∘ proj) p (volume.restrict (cube N)) :=
        (eLpNorm_comp_proj_restrict_cube hTm.aestronglyMeasurable hp_top N).symm
    _ ≤ eLpNorm (fun x ↦ SU x + E) p (volume.restrict (cube N)) := by
        refine eLpNorm_mono_eNorm_ae
          (hTm.comp (map_continuous proj).measurable).aestronglyMeasurable ?_
        filter_upwards [ae_sum_enorm_lift_sq_rpow_le σ s c hu J] with x hx
        simpa only [T, Function.comp_apply, eNorm_eq_self, sum_mul_mFourier_proj] using hx
    _ ≤ eLpNorm SU p (volume.restrict (cube N)) +
          eLpNorm (fun _ ↦ E) p (volume.restrict (cube N)) :=
        eLpNorm_add_le (f := SU) (g := fun _ ↦ E) hp
    _ ≤ C * eLpNorm (hu.toLp _) p volume + E * a := by
        refine add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC _)) ?_
        rw [eLpNorm_const' _ (zero_lt_one.trans_le hp).ne' hp_top, Measure.restrict_apply_univ,
          hvol, eNorm_eq_self]
    _ = a * (((2 : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * C * eLpNorm g p volume + E) := by
        rw [eLpNorm_congr_ae hu.coeFn_toLp,
          eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_cube _).nullMeasurableSet,
          ← hgproj, hc2, eLpNorm_comp_proj_restrict_cube
            (by fun_prop : Continuous g).aestronglyMeasurable hp_top,
          rpow_two_mul_cube_factor N _ ENNReal.toReal_nonneg]
        ring
/-- **Transference for trigonometric polynomials.** Let `σⱼ` be Schwartz symbols whose `L²`
multipliers have a square function bounded on `Lᵖ(ℝᵈ)` with constant `C`. Then for every
trigonometric polynomial `g = ∑_{n ∈ s} c n eₙ` and every `J`,
`‖(∑_{j < J} |∑_{n ∈ s} σⱼ(n) c n eₙ|²)^{1/2}‖_p ≤ 2^{d/p} C ‖g‖_p`: the error of
`eLpNorm_sum_sq_rpow_le_add` vanishes as `N → ∞`. -/
private theorem eLpNorm_sum_sq_rpow_le (σ : ℕ → 𝓢(EuclideanSpace ℝ d, ℂ)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ d)),
      eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM ℂ ((σ j).toLp ∞ volume) u x‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume ≤ C * eLpNorm u p volume)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (J : ℕ) :
    eLpNorm (fun z ↦ (∑ j ∈ Finset.range J,
        ‖∑ n ∈ s, σ j (latticePoint n) * c n * mFourier n z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      ((2 : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * C *
        eLpNorm (fun z ↦ ∑ n ∈ s, c n * mFourier n z) p volume := by
  -- The cut-off errors vanish as the cubes grow.
  have hE := tendsto_finsetSum (Finset.range J) fun j _ ↦ ENNReal.Tendsto.pow (n := 2)
    (ENNReal.Tendsto.const_mul (a := ∑ n ∈ s, ‖c n‖ₑ)
      (tendsto_lintegral_indicator_enorm_fourierInv (σ j))
      (Or.inr (ENNReal.sum_ne_top.2 fun n _ ↦ eNorm_ne_top)))
  replace hE := ((ENNReal.continuous_rpow_const (y := 2⁻¹)).tendsto _).comp
    (hE.comp (tendsto_add_atTop_nat 1))
  refine ge_of_tendsto' (x := atTop) ?_ fun N : ℕ ↦
    eLpNorm_sum_sq_rpow_le_add σ hp hp_top hC s c J (Nat.succ_pos N)
  simpa [Function.comp_def] using tendsto_const_nhds.add hE

/-! ### Multipliers of formal Fourier series with finitely many frequencies -/

section Block

/-- The series `∑ₙ m(n) c(n) eₙ` obtained from the formal Fourier series `c` by multiplying with the
values of `m : ℝᵈ → ℝ` at the lattice points. It is used for `m` with finitely many nonzero values
on the lattice, for which it is a trigonometric polynomial. -/
private abbrev block (m : EuclideanSpace ℝ d → ℝ) (c : (d → ℤ) → ℂ) (z : UnitAddTorus d) : ℂ :=
  ∑' n, (m (latticePoint n) : ℂ) * c n * mFourier n z

variable {m : EuclideanSpace ℝ d → ℝ}

private theorem block_eq_sum {s : Finset (d → ℤ)} (hs : ∀ n ∉ s, m (latticePoint n) = 0)
    (c : (d → ℤ) → ℂ) (z : UnitAddTorus d) :
    block m c z = ∑ n ∈ s, (m (latticePoint n) : ℂ) * c n * mFourier n z :=
  tsum_eq_sum fun n hn ↦ by simp [hs n hn]

/-- The frequencies of a piece of a dyadic family form a finite set. -/
private theorem exists_finset_forall_notMem {ψ : ℕ → EuclideanSpace ℝ d → ℝ}
    (hψ : IsDyadicFamily ψ) (j : ℕ) :
    ∃ s : Finset (d → ℤ), ∀ n ∉ s, ψ j (latticePoint n) = 0 := by
  obtain ⟨a, b, -, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  refine ⟨(finite_setOf_norm_latticePoint_le (2 ^ j * b)).toFinset, fun n hn ↦ ?_⟩
  by_contra h
  exact hn (by simpa using (hab j _ h).1)

variable (hm : ∃ s : Finset (d → ℤ), ∀ n ∉ s, m (latticePoint n) = 0)
include hm

private theorem continuous_block (c : (d → ℤ) → ℂ) : Continuous (block m c) := by
  obtain ⟨s, hs⟩ := hm
  rw [funext (block_eq_sum hs c)]
  fun_prop

private theorem memLp_block (c : (d → ℤ) → ℂ) (p : ℝ≥0∞) : MemLp (block m c) p volume :=
  (continuous_block hm c).memLp_of_hasCompactSupport (.of_compactSpace _)

private theorem mFourierCoeff_block (c : (d → ℤ) → ℂ) :
    mFourierCoeff (block m c) = fun n ↦ (m (latticePoint n) : ℂ) * c n := by
  obtain ⟨s, hs⟩ := hm
  funext n
  rw [funext (block_eq_sum hs c), mFourierCoeff_sum_mul_mFourier]
  split_ifs with hn
  · rfl
  · simp [hs n hn]

private theorem coeFn_tsum_smul_mFourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : (d → ℤ) → ℂ) :
    (∑' n, ((m (latticePoint n) : ℂ) * c n) • mFourierLp p n :
      Lp ℂ p (volume : Measure (UnitAddTorus d))) =ᵐ[volume] block m c := by
  obtain ⟨s, hs⟩ := hm
  rw [tsum_eq_sum (s := s) fun n hn ↦ by simp [hs n hn], funext (block_eq_sum hs c)]
  exact coeFn_sum_smul_mFourierLp p s _

/-- Pairing the multiplied Fourier series of `f` with `g` gives `∑ₙ m(n) conj (f̂(n)) ĝ(n)`. -/
private theorem integral_inner_block_left {g : UnitAddTorus d → ℂ} (hg : Integrable g volume)
    (c : (d → ℤ) → ℂ) :
    ∫ z, ⟪block m c z, g z⟫_ℂ =
      ∑' n, (m (latticePoint n) : ℂ) * (starRingEnd ℂ (c n) * mFourierCoeff g n) := by
  obtain ⟨s, hs⟩ := hm
  have hint (n : d → ℤ) : Integrable (fun z ↦ mFourier (-n) z * g z) volume :=
    hg.bdd_mul (c := 1) (mFourier (-n)).continuous.aestronglyMeasurable
      (.of_forall fun z ↦ (norm_mFourier_apply (-n) z).le)
  rw [tsum_eq_sum (s := s) fun n hn ↦ by simp [hs n hn]]
  have h (z : UnitAddTorus d) : ⟪block m c z, g z⟫_ℂ = ∑ n ∈ s,
      ((m (latticePoint n) : ℂ) * starRingEnd ℂ (c n)) * (mFourier (-n) z * g z) := by
    rw [block_eq_sum hs, RCLike.inner_apply', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, mFourier_neg]
    ring
  simp only [h]
  rw [integral_finsetSum _ fun n _ ↦ (hint n).const_mul _]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul, mFourierCoeff, mul_assoc]
  simp only [smul_eq_mul]

/-- **Multipliers with a real symbol are symmetric**: `∫ ⟪m(D) f, g⟫ = ∫ ⟪f, m(D) g⟫` for
integrable `f` and `g`. -/
private theorem integral_inner_block_comm {f g : UnitAddTorus d → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    ∫ z, ⟪block m (mFourierCoeff f) z, g z⟫_ℂ = ∫ z, ⟪f z, block m (mFourierCoeff g) z⟫_ℂ := by
  have h : ∫ z, ⟪f z, block m (mFourierCoeff g) z⟫_ℂ =
      starRingEnd ℂ (∫ z, ⟪block m (mFourierCoeff g) z, f z⟫_ℂ) := by
    rw [← integral_conj]
    simp only [inner_conj_symm]
  rw [h, integral_inner_block_left hm hg, integral_inner_block_left hm hf, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

end Block

/-! ### The square function inequality for a dyadic family -/

section DyadicFamily

variable {ψ : ℕ → EuclideanSpace ℝ d → ℝ} {p : ℝ≥0∞}

/-- **The square function inequality for trigonometric polynomials**, transferred from `ℝᵈ`. -/
private theorem exists_eLpNorm_sum_sum_sq_rpow_le (hψ : IsDyadicFamily ψ) (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ K : ℝ≥0, ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (J : ℕ),
      eLpNorm (fun z ↦ (∑ j ∈ Finset.range J,
        ‖∑ n ∈ s, (ψ j (latticePoint n) : ℂ) * c n * mFourier n z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      K * eLpNorm (fun z ↦ ∑ n ∈ s, c n * mFourier n z) p volume := by
  obtain ⟨a, b, -, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  obtain ⟨M, hM⟩ := hψ.exists_sum_norm_iteratedFDeriv_le 0
  simp only [norm_iteratedFDeriv_zero] at hM
  -- At each point the sum of the squares is at most the square of the sum of the absolute values.
  have hsq (t : Finset ℕ) (ξ : EuclideanSpace ℝ d) : ∑ j ∈ t, ψ j ξ ^ 2 ≤ (⌈M ^ 2⌉₊ : ℕ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    calc ∑ j ∈ t, ψ j ξ ^ 2 = ∑ j ∈ t, ‖ψ j ξ‖ ^ 2 := by simp
      _ ≤ (∑ j ∈ t, ‖ψ j ξ‖) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (hM t ξ) 2
  obtain ⟨C, hC⟩ := exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le_of_dyadic (F := ℂ)
    (ψ := ψ) (a := Nat.cast) Nat.cast_injective hψ.contDiff (R := b + 1)
    (fun j ξ hξ ↦ (hab j ξ hξ).1.trans_lt (by rw [zpow_natCast]; gcongr; exact lt_add_one b))
    (fun k ↦ by simpa only [zpow_natCast] using hψ.exists_nonneg_and_norm_iteratedFDeriv_le k)
    ⟨_, hsq⟩ hp hp_top
  -- The pieces are Schwartz functions.
  set σ : ℕ → 𝓢(EuclideanSpace ℝ d, ℂ) := fun j ↦
    ((hψ.hasCompactSupport j).comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hψ.contDiff j))
  have hσ (j : ℕ) (ξ : EuclideanSpace ℝ d) : σ j ξ = ψ j ξ :=
    HasCompactSupport.toSchwartzMap_toFun _ _ ξ
  have hC' := hC (fun j ↦ (σ j).toLp ∞ volume) fun j ↦
    ((σ j).coeFn_toLp ENNReal.top_ne_zero volume).trans (.of_forall (hσ j))
  have hK : ((2 : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * C ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (by simp))
      ENNReal.coe_ne_top
  refine ⟨(((2 : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * C).toNNReal, fun s c J ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK]
  simpa only [hσ] using eLpNorm_sum_sq_rpow_le σ hp.le hp_top hC' s c J

/-- The truncated square function inequality on `Lᵖ(𝕋ᵈ)`. Trigonometric polynomials are dense, and
when `gₖ → f` in `Lᵖ(𝕋ᵈ)` every block of `gₖ` converges pointwise to that of `f`, since it only
involves finitely many Fourier coefficients, so Fatou's lemma applies. -/
private theorem exists_eLpNorm_sum_block_sq_rpow_le (hψ : IsDyadicFamily ψ) (hp : 1 < p)
    (hp_top : p ≠ ∞) [Fact (1 ≤ p)] :
    ∃ K : ℝ≥0, ∀ (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) (J : ℕ),
      eLpNorm (fun z ↦ (∑ j ∈ Finset.range J, ‖block (ψ j) (mFourierCoeff f) z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume ≤ K * eLpNorm f p volume := by
  obtain ⟨K, hK⟩ := exists_eLpNorm_sum_sum_sq_rpow_le hψ hp hp_top
  have hfin := exists_finset_forall_notMem hψ
  refine ⟨K, fun f J ↦ ?_⟩
  have hf : f ∈ closure (Submodule.span ℂ (range (mFourierLp (d := d) p)) : Set _) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourierLp_closure_eq_top hp_top]
    trivial
  obtain ⟨g, hg, hgf⟩ := mem_closure_iff_seq_limit.1 hf
  -- The inequality for the trigonometric polynomials `g k`.
  have hgK (k : ℕ) : eLpNorm (fun z ↦ (∑ j ∈ Finset.range J,
      ‖block (ψ j) (mFourierCoeff (g k)) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤ K * ‖g k‖ₑ := by
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (hg k)
    have hgc : g k =ᵐ[volume] fun z ↦ ∑ n ∈ c.support, c n * mFourier n z := by
      rw [← hc]
      exact coeFn_sum_smul_mFourierLp p c.support c
    have hcoeff : mFourierCoeff (g k) = c := by
      funext n
      rw [mFourierCoeff_congr_ae hgc, mFourierCoeff_sum_mul_mFourier]
      simp +contextual [eq_comm]
    have hblock (j : ℕ) (z : UnitAddTorus d) : block (ψ j) c z =
        ∑ n ∈ c.support, (ψ j (latticePoint n) : ℂ) * c n * mFourier n z :=
      tsum_eq_sum fun n hn ↦ by simp [Finsupp.notMem_support_iff.1 hn]
    rw [Lp.eNorm_def, eLpNorm_congr_ae hgc, hcoeff]
    simpa only [hblock] using hK c.support c J
  have hlim (j : ℕ) (z : UnitAddTorus d) :
      Tendsto (fun k ↦ block (ψ j) (mFourierCoeff (g k)) z) atTop
        (𝓝 (block (ψ j) (mFourierCoeff f) z)) := by
    obtain ⟨s, hs⟩ := hfin j
    have hcoeff (n : d → ℤ) :
        Tendsto (fun k ↦ mFourierCoeff (g k) n) atTop (𝓝 (mFourierCoeff f n)) := by
      simpa [Function.comp_def] using ((mFourierCoeffCLM p n).continuous.tendsto f).comp hgf
    simp only [block_eq_sum hs]
    exact tendsto_finsetSum _ fun n _ ↦ ((hcoeff n).const_mul _).mul_const _
  refine (eLpNorm_le_liminf_eLpNorm_of_ae_tendsto (fun k ↦ ?_) (.of_forall fun z ↦
    ((ENNReal.continuous_rpow_const (y := 2⁻¹)).tendsto _).comp (tendsto_finsetSum _ fun j _ ↦
      ENNReal.Tendsto.pow ((continuous_eNorm.tendsto _).comp (hlim j z))))).trans ?_
  · exact (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (continuous_block (hfin j) _).aestronglyMeasurable.eNorm.pow_const 2).pow_const _
  · refine (liminf_le_liminf (.of_forall hgK)).trans_eq ?_
    rw [← Lp.eNorm_def]
    exact (ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto f).comp hgf)
      (Or.inr ENNReal.coe_ne_top)).liminf_eq

/-- **The Littlewood–Paley square function inequality on the torus.** Let `ψ₀, ψ₁, …` be a smooth
dyadic family on `ℝᵈ`, which need not sum to `1`, and let `1 < p < ∞`. There is a constant `C` such
that for every `f : 𝕋ᵈ → ℂ`, with `ψⱼ(D) f = ∑ₙ ψⱼ(n) f̂(n) eₙ`, a trigonometric polynomial,

`‖(∑ⱼ |ψⱼ(D) f|²)^{1/2}‖_p ≤ C ‖f‖_p`.

The right-hand side is not assumed finite. -/
theorem _root_.TauCeti.IsDyadicFamily.exists_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow_le
    (hψ : IsDyadicFamily ψ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : UnitAddTorus d → ℂ,
      eLpNorm (fun z ↦ (∑' j, ‖∑' n, (ψ j (latticePoint n) : ℂ) * mFourierCoeff f n *
        mFourier n z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤ C * eLpNorm f p volume := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨K, hK⟩ := exists_eLpNorm_sum_block_sq_rpow_le hψ hp hp_top
  refine ⟨K + 1, fun f ↦ ?_⟩
  by_cases hf : MemLp f p volume
  · rw [eLpNorm_tsum_enorm_sq_rpow_eq_iSup fun j ↦ (continuous_block
      (exists_finset_forall_notMem hψ j) _).aestronglyMeasurable]
    refine iSup_le fun J ↦ ?_
    have h := hK (hf.toLp f) J
    rw [mFourierCoeff_congr_ae hf.coeFn_toLp, eLpNorm_congr_ae hf.coeFn_toLp] at h
    exact h.trans (by gcongr; exact_mod_cast le_self_add)
  · have h : eLpNorm f p volume = ∞ := by
      by_contra h
      exact hf ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2 (lt_top_iff_ne_top.2 h))
    rw [h, ENNReal.mul_top (by simp)]
    exact le_top

/-- **The dual square function inequality on the torus.** Let `ψ₀, ψ₁, …` be a smooth dyadic family
on `ℝᵈ` and let `1 < p < ∞`. There is a constant `C` such that for every finite set `s` of indices
and all `gⱼ ∈ Lᵖ(𝕋ᵈ)`, `j ∈ s`, with `ψⱼ(D) gⱼ = ∑ₙ ψⱼ(n) ĝⱼ(n) eₙ`,

`‖∑_{j ∈ s} ψⱼ(D) gⱼ‖_p ≤ C ‖(∑_{j ∈ s} |gⱼ|²)^{1/2}‖_p`.

It is dual to the square function inequality
`TauCeti.IsDyadicFamily.exists_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow_le` at the conjugate
exponent, since the multipliers `ψⱼ(D)` are symmetric. -/
theorem _root_.TauCeti.IsDyadicFamily.exists_eLpNorm_sum_tsum_mFourier_le
    (hψ : IsDyadicFamily ψ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (s : Finset ℕ) (g : ℕ → UnitAddTorus d → ℂ), (∀ j ∈ s, MemLp (g j) p volume) →
      eLpNorm (fun z ↦ ∑ j ∈ s, ∑' n, (ψ j (latticePoint n) : ℂ) * mFourierCoeff (g j) n *
        mFourier n z) p volume ≤
      C * eLpNorm (fun z ↦ (∑ j ∈ s, ‖g j z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  -- The conjugate exponent `q = (1 - p⁻¹)⁻¹` also lies in `(1, ∞)`.
  set q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp.le
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ (∞ : ℝ≥0∞) := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, hC⟩ := hψ.exists_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow_le hq hq_top
  have hfin := exists_finset_forall_notMem hψ
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := isProbabilityMeasure_volume
  refine ⟨C, fun s g hg ↦ ?_⟩
  have hS : AEMeasurable (fun z ↦ (∑ j ∈ s, ‖g j z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
    (Finset.aemeasurable_fun_sum _ fun j hj ↦
      (hg j hj).aestronglyMeasurable.eNorm.pow_const 2).pow_const _
  refine (memLp_finsetSum s fun j _ ↦ memLp_block (hfin j) (mFourierCoeff (g j))
    p).eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top (𝕜 := ℂ) (q' := q) hp_top
    fun h hh ↦ ?_
  -- Move each multiplier to the test function `h`.
  have hpair : ∫ z, ⟪∑ j ∈ s, block (ψ j) (mFourierCoeff (g j)) z, h z⟫_ℂ =
      ∑ j ∈ s, ∫ z, ⟪g j z, block (ψ j) (mFourierCoeff h) z⟫_ℂ := by
    simp only [sum_inner]
    rw [integral_finsetSum _ fun j _ ↦ ?_]
    · exact Finset.sum_congr rfl fun j hj ↦
        integral_inner_block_comm (hfin j) ((hg j hj).integrable hp.le) hh
    · exact (memLp_block (hfin j) _ ∞).integrable_inner_of_holderConjugate (q' := 1)
        (memLp_one_iff_integrable.2 hh)
  rw [hpair]
  calc _ ≤ ∫⁻ z, (∑ j ∈ s, ‖g j z‖ₑ ^ 2) ^ (2⁻¹ : ℝ) *
          (∑' j, ‖block (ψ j) (mFourierCoeff h) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ) :=
        (enorm_sum_integral_inner_le_lintegral_sum_enorm_sq_rpow_mul
          (fun j hj ↦ (hg j hj).aestronglyMeasurable)
          fun j _ ↦ (continuous_block (hfin j) _).aestronglyMeasurable).trans
            (lintegral_mono fun z ↦ by gcongr; exact _root_.sum_le_tsum s)
    _ ≤ eLpNorm (fun z ↦ (∑ j ∈ s, ‖g j z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume *
          (C * eLpNorm h q volume) :=
        (lintegral_mul_le_eLpNorm_mul_eLpNorm hS ((AEMeasurable.tsum fun j ↦ (continuous_block
          (hfin j) _).aestronglyMeasurable.eNorm.pow_const 2).pow_const _)).trans
            (by gcongr; exact hC h)
    _ = _ := by ring

end DyadicFamily

/-! ### Littlewood–Paley characterization of `Lᵖ(𝕋ᵈ)` by a dyadic partition -/

section DyadicPartition

variable {ψ ψ' : ℕ → EuclideanSpace ℝ d → ℝ} {p : ℝ≥0∞}

/-- **Functions from their Littlewood–Paley blocks.** Let `ψ₀, ψ₁, …` be a smooth dyadic partition
of `ℝᵈ` and let `1 < p < ∞`. There is a constant `C` such that every formal Fourier series
`c : ℤᵈ → ℂ` whose square function, built from the trigonometric polynomials
`ψⱼ(D) c = ∑ₙ ψⱼ(n) c(n) eₙ`, has finite `Lᵖ` norm is the Fourier series of some `f ∈ Lᵖ(𝕋ᵈ)`. The
series `f = ∑ⱼ ψⱼ(D) c` converges unconditionally in `Lᵖ(𝕋ᵈ)`, and

`‖f‖_p ≤ C ‖(∑ⱼ |ψⱼ(D) c|²)^{1/2}‖_p`. -/
theorem _root_.TauCeti.IsDyadicPartition.exists_mFourierCoeff_eq_and_hasSum_and_eLpNorm_le
    (hψ : IsDyadicPartition ψ) (hp : 1 < p) (hp_top : p ≠ ∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ≥0, ∀ c : (d → ℤ) → ℂ,
      eLpNorm (fun z ↦ (∑' j, ‖∑' n, (ψ j (latticePoint n) : ℂ) * c n * mFourier n z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume ≠ ∞ →
      ∃ f : Lp ℂ p (volume : Measure (UnitAddTorus d)), mFourierCoeff f = c ∧
        HasSum (fun j ↦ ∑' n, ((ψ j (latticePoint n) : ℂ) * c n) • mFourierLp p n) f ∧
        eLpNorm f p volume ≤ C * eLpNorm (fun z ↦ (∑' j, ‖∑' n, (ψ j (latticePoint n) : ℂ) * c n *
          mFourier n z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  -- The enlarged cutoffs `Ψⱼ = 1` on the support of `ψⱼ` reproduce the blocks.
  obtain ⟨Ψ, hΨ, hΨψ⟩ := hψ.exists_isDyadicFamily_mul_eq
  obtain ⟨C, hC⟩ := hΨ.exists_eLpNorm_sum_tsum_mFourier_le hp hp_top
  have hfin := exists_finset_forall_notMem hψ.toIsDyadicFamily
  refine ⟨C, fun c hc ↦ ?_⟩
  set B : ℕ → Lp ℂ p (volume : Measure (UnitAddTorus d)) := fun j ↦
    ∑' n, ((ψ j (latticePoint n) : ℂ) * c n) • mFourierLp p n
  have hB (j : ℕ) : B j =ᵐ[volume] block (ψ j) c := coeFn_tsum_smul_mFourierLp (hfin j) p c
  have hBcoeff (j : ℕ) : mFourierCoeff (B j) = fun n ↦ (ψ j (latticePoint n) : ℂ) * c n := by
    rw [mFourierCoeff_congr_ae (hB j), mFourierCoeff_block (hfin j)]
  have hsq : (fun z ↦ (∑' j, ‖B j z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[volume]
      fun z ↦ (∑' j, ‖block (ψ j) c z‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    filter_upwards [ae_all_iff.2 hB] with z hz
    simp only [hz]
  have hBC (t : Finset ℕ) : eLpNorm (∑ j ∈ t, B j : Lp ℂ p volume) p volume ≤
      C * eLpNorm (fun z ↦ (∑ j ∈ t, ‖B j z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
    refine (eLpNorm_congr_ae ?_).trans_le (hC t (fun j ↦ B j) fun j _ ↦ Lp.memLp _)
    filter_upwards [Lp.coeFn_finsetSum t B, ae_all_iff.2 hB] with z hz hz'
    rw [hz, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hz', hBcoeff, ← mul_assoc, ← Complex.ofReal_mul, hΨψ]
  rw [← eLpNorm_congr_ae hsq] at hc ⊢
  obtain ⟨f, hf⟩ :=
    summable_of_forall_eLpNorm_sum_le_mul_eLpNorm_sum_enorm_sq_rpow hp_top hBC hc
  refine ⟨f, funext fun n ↦ ?_, hf, ?_⟩
  · have h := hf.mapL (mFourierCoeffCLM p n)
    simp only [mFourierCoeffCLM_apply, hBcoeff] at h
    have h' := (Complex.hasSum_ofReal.2 (hψ.hasSum (latticePoint n))).mul_right (c n)
    simpa using h.unique h'
  · rw [← Lp.eNorm_def]
    refine le_of_tendsto' ((continuous_eNorm.tendsto f).comp hf) fun t ↦ ?_
    rw [Function.comp_apply, Lp.eNorm_def]
    refine (hBC t).trans ?_
    gcongr
    refine eLpNorm_mono_eNorm_ae ((Finset.aemeasurable_fun_sum _ fun j _ ↦
      (Lp.aestronglyMeasurable (B j)).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
    simp only [eNorm_eq_self]
    gcongr
    exact _root_.sum_le_tsum t

/-- **The reverse Littlewood–Paley inequality on the torus.** Let `ψ₀, ψ₁, …` be a smooth dyadic
partition of `ℝᵈ` and let `1 < p < ∞`. There is a constant `C` such that for every integrable
`f : 𝕋ᵈ → ℂ`, with `ψⱼ(D) f = ∑ₙ ψⱼ(n) f̂(n) eₙ`,

`‖f‖_p ≤ C ‖(∑ⱼ |ψⱼ(D) f|²)^{1/2}‖_p`.

Neither side is assumed finite, so together with the direct inequality
`TauCeti.IsDyadicFamily.exists_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow_le` an integrable function
lies in `Lᵖ(𝕋ᵈ)` exactly when its square function does. -/
theorem
    _root_.TauCeti.IsDyadicPartition.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow
    (hψ : IsDyadicPartition ψ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : UnitAddTorus d → ℂ, Integrable f volume →
      eLpNorm f p volume ≤ C * eLpNorm (fun z ↦ (∑' j, ‖∑' n, (ψ j (latticePoint n) : ℂ) *
        mFourierCoeff f n * mFourier n z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, hC⟩ := hψ.exists_mFourierCoeff_eq_and_hasSum_and_eLpNorm_le (d := d) hp hp_top
  refine ⟨C + 1, fun f hf ↦ ?_⟩
  by_cases h : eLpNorm (fun z ↦ (∑' j, ‖∑' n, (ψ j (latticePoint n) : ℂ) *
      mFourierCoeff f n * mFourier n z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume = ∞
  · rw [h, ENNReal.mul_top (by simp)]
    exact le_top
  · obtain ⟨g, hg, -, hgC⟩ := hC _ h
    -- `f` and `g` are integrable with the same Fourier coefficients. The uniqueness theorem is
    -- stated for Mathlib's volume on the torus, the product of the Haar probability measures used
    -- here.
    have hae := Integrable.ae_eq_of_forall_mFourierCoeff_eq (f := f) (g := g)
      (by rwa [volume_eq_pi_haarAddCircle])
      (by rw [volume_eq_pi_haarAddCircle]; exact (Lp.memLp g).integrable Fact.out)
      (congrFun hg.symm)
    rw [volume_eq_pi_haarAddCircle] at hae
    exact (eLpNorm_congr_ae hae).trans_le (hgC.trans (by gcongr; exact_mod_cast le_self_add))

/-- **Littlewood–Paley characterization of `Lᵖ(𝕋ᵈ)`.** Let `ψ₀, ψ₁, …` be a smooth dyadic partition
of `ℝᵈ` and let `1 < p < ∞`. A formal Fourier series `c : ℤᵈ → ℂ` is the Fourier series of a
function in `Lᵖ(𝕋ᵈ)` exactly when its square function `(∑ⱼ |∑ₙ ψⱼ(n) c(n) eₙ|²)^{1/2}` has finite
`Lᵖ` norm. -/
theorem _root_.TauCeti.IsDyadicPartition.exists_mFourierCoeff_eq_iff_eLpNorm_ne_top
    (hψ : IsDyadicPartition ψ) (hp : 1 < p) (hp_top : p ≠ ∞) {c : (d → ℤ) → ℂ} :
    (∃ f : Lp ℂ p (volume : Measure (UnitAddTorus d)), mFourierCoeff f = c) ↔
      eLpNorm (fun z ↦ (∑' j, ‖∑' n, (ψ j (latticePoint n) : ℂ) * c n * mFourier n z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume ≠ ∞ := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨C, hC⟩ :=
      hψ.toIsDyadicFamily.exists_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow_le (d := d) hp hp_top
    exact ((hC f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top f))).ne
  · intro h
    obtain ⟨C, hC⟩ := hψ.exists_mFourierCoeff_eq_and_hasSum_and_eLpNorm_le (d := d) hp hp_top
    obtain ⟨f, hf, -⟩ := hC c h
    exact ⟨f, hf⟩

/-- **Littlewood–Paley reconstruction in `Lᵖ(𝕋ᵈ)`.** Let `ψ₀, ψ₁, …` be a smooth dyadic partition of
`ℝᵈ` and let `1 < p < ∞`. For every `f ∈ Lᵖ(𝕋ᵈ)` the series `f = ∑ⱼ ψⱼ(D) f` of the trigonometric
polynomials `ψⱼ(D) f = ∑ₙ ψⱼ(n) f̂(n) eₙ` converges unconditionally in `Lᵖ(𝕋ᵈ)`. -/
theorem _root_.TauCeti.IsDyadicPartition.hasSum_tsum_smul_mFourierLp
    (hψ : IsDyadicPartition ψ) (hp : 1 < p) (hp_top : p ≠ ∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) :
    HasSum (fun j ↦ ∑' n, ((ψ j (latticePoint n) : ℂ) * mFourierCoeff f n) • mFourierLp p n) f := by
  obtain ⟨C, hC⟩ := hψ.exists_mFourierCoeff_eq_and_hasSum_and_eLpNorm_le (d := d) hp hp_top
  obtain ⟨g, hg, hsum, -⟩ :=
    hC _ ((hψ.exists_mFourierCoeff_eq_iff_eLpNorm_ne_top hp hp_top).1 ⟨f, rfl⟩)
  rwa [eq_of_mFourierCoeff_eq hg] at hsum

/-- **The square functions of two partitions are comparable.** Let `1 < p < ∞`, let `ψ₀, ψ₁, …` be a
smooth dyadic family and `ψ'₀, ψ'₁, …` a smooth dyadic partition of `ℝᵈ`. There is a constant `C`
such that for every formal Fourier series `c : ℤᵈ → ℂ`, with `ψⱼ(D) c = ∑ₙ ψⱼ(n) c(n) eₙ`,

`‖(∑ⱼ |ψⱼ(D) c|²)^{1/2}‖_p ≤ C ‖(∑ⱼ |ψ'ⱼ(D) c|²)^{1/2}‖_p`.

So the square functions built from two partitions, for instance from two cutoff functions, have
equivalent `Lᵖ` norms. Neither side is assumed finite. -/
theorem _root_.TauCeti.IsDyadicFamily.exists_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow_le_mul
    (hψ : IsDyadicFamily ψ) (hψ' : IsDyadicPartition ψ') (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ c : (d → ℤ) → ℂ,
      eLpNorm (fun z ↦ (∑' j, ‖∑' n, (ψ j (latticePoint n) : ℂ) * c n * mFourier n z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume ≤
      C * eLpNorm (fun z ↦ (∑' j, ‖∑' n, (ψ' j (latticePoint n) : ℂ) * c n * mFourier n z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C₁, hC₁⟩ :=
    hψ.exists_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow_le (d := d) hp hp_top
  obtain ⟨C₂, hC₂⟩ := hψ'.exists_mFourierCoeff_eq_and_hasSum_and_eLpNorm_le (d := d) hp hp_top
  refine ⟨C₁ * C₂ + 1, fun c ↦ ?_⟩
  by_cases h : eLpNorm (fun z ↦ (∑' j, ‖∑' n, (ψ' j (latticePoint n) : ℂ) * c n *
      mFourier n z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume = ∞
  · rw [h, ENNReal.mul_top (by simp)]
    exact le_top
  · obtain ⟨f, rfl, -, hf⟩ := hC₂ c h
    refine (hC₁ f).trans ((mul_le_mul_right hf _).trans ?_)
    rw [← mul_assoc]
    gcongr
    exact_mod_cast le_self_add

end DyadicPartition

/-! ### The blocks of a bump function -/

section Bump

variable (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) {p : ℝ≥0∞}

private theorem coeFn_littlewoodPaleyBlockLp_ae_eq_block [Fact (1 ≤ p)] (j : ℕ)
    (c : (d → ℤ) → ℂ) :
    littlewoodPaleyBlockLp φ p j c =ᵐ[volume] block (φ.inhomogeneousLittlewoodPaley j) c := by
  obtain ⟨s, hs⟩ := exists_finset_forall_notMem
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily j
  rw [funext (block_eq_sum hs c)]
  exact coeFn_littlewoodPaleyBlockLp hs c

/-- The square function of the blocks `littlewoodPaleyBlockLp` is that of the partition built from
`φ`. -/
private theorem eLpNorm_tsum_littlewoodPaleyBlockLp_eq [Fact (1 ≤ p)] (c : (d → ℤ) → ℂ)
    (r : ℝ≥0∞) :
    eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlockLp φ p j c z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) r volume =
      eLpNorm (fun z ↦ (∑' j, ‖block (φ.inhomogeneousLittlewoodPaley j) c z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) r volume := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [
    ae_all_iff.2 fun j ↦ coeFn_littlewoodPaleyBlockLp_ae_eq_block (p := p) φ j c] with z hz
  simp only [hz]

/-- **The Littlewood–Paley square function inequality on the torus.** Let `φ` be a smooth bump
function on `ℝᵈ`, let `Δⱼ` be the periodic Littlewood–Paley blocks on `L²(𝕋ᵈ)`, the Fourier
multipliers with the pieces `ψⱼ` of the inhomogeneous partition built from `φ` sampled on `ℤᵈ`, and
let `1 < p < ∞`. There is a constant `C` such that for every `f ∈ L²(𝕋ᵈ)`,

`‖(∑ⱼ |Δⱼ f|²)^{1/2}‖_p ≤ C ‖f‖_p`.

Neither side is assumed finite. -/
theorem exists_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow_le (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : L²(UnitAddTorus d),
      eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlock φ j f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily
    |>.exists_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow_le hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  simp only [← littlewoodPaleyBlockLp_mFourierCoeff]
  rw [eLpNorm_tsum_littlewoodPaleyBlockLp_eq]
  exact hC f

/-- **The reverse Littlewood–Paley inequality on the torus.** With the notation of
`TauCeti.UnitAddTorus.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow_le`, for
`1 < p < ∞` there is a constant `C` such that for every `f ∈ L²(𝕋ᵈ)`,

`‖f‖_p ≤ C ‖(∑ⱼ |Δⱼ f|²)^{1/2}‖_p`.

Neither side is assumed finite, so together with the direct inequality, `f ∈ Lᵖ(𝕋ᵈ)` exactly when
its square function is. -/
theorem exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : L²(UnitAddTorus d),
      eLpNorm f p volume ≤
        C * eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlock φ j f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley
    |>.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  simp only [← littlewoodPaleyBlockLp_mFourierCoeff]
  rw [eLpNorm_tsum_littlewoodPaleyBlockLp_eq]
  exact hC f ((Lp.memLp f).integrable one_le_two)

variable [Fact (1 ≤ p)]

/-- **The Littlewood–Paley square function inequality on `Lᵖ(𝕋ᵈ)`.** Let `φ` be a smooth bump
function on `ℝᵈ` and `1 < p < ∞`. There is a constant `C` such that for every `f ∈ Lᵖ(𝕋ᵈ)`, with
`Δⱼ f` the periodic Littlewood–Paley blocks of its Fourier coefficients,

`‖(∑ⱼ |Δⱼ f|²)^{1/2}‖_p ≤ C ‖f‖_p`.

For `f ∈ L²(𝕋ᵈ)` this is
`TauCeti.UnitAddTorus.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow_le`; for `p < 2` the
functions in `Lᵖ(𝕋ᵈ)` need not lie in `L²(𝕋ᵈ)`. -/
theorem exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ p (volume : Measure (UnitAddTorus d)),
      eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff f) z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily
    |>.exists_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow_le hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  rw [eLpNorm_tsum_littlewoodPaleyBlockLp_eq]
  exact hC f

/-- **The reverse Littlewood–Paley inequality on `Lᵖ(𝕋ᵈ)`.** With the notation of
`TauCeti.UnitAddTorus.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le`, for
`1 < p < ∞` there is a constant `C` such that for every `f ∈ Lᵖ(𝕋ᵈ)`,

`‖f‖_p ≤ C ‖(∑ⱼ |Δⱼ f|²)^{1/2}‖_p`.

With the direct inequality, the `Lᵖ` norm of the square function of `f` is comparable to that of
`f`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ p (volume : Measure (UnitAddTorus d)),
      eLpNorm f p volume ≤ C * eLpNorm (fun z ↦
        (∑' j, ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff f) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley
    |>.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_tsum_mFourier_sq_rpow hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  rw [eLpNorm_tsum_littlewoodPaleyBlockLp_eq]
  exact hC f ((Lp.memLp f).integrable Fact.out)

end Bump

end TauCeti.UnitAddTorus

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Double power series in two complex variables

A double power series `∑_{m,n} c_{m,n} xᵐ yⁿ` whose coefficients satisfy
`∑ ‖c_{m,n}‖ r₁ᵐ r₂ⁿ < ∞` is analytic on the open polydisc `‖x‖ < r₁`, `‖y‖ < r₂`. The sum is
continuous there and holomorphic in each variable separately, by the Weierstrass test, so it is
analytic by Osgood's lemma. In the first variable it may be differentiated term by term.

On an open set `D ⊆ ℂ × ℂ` at every point of which the series converges absolutely, the Euler
operators `ϑₓ = x ∂ₓ` and `ϑᵧ = y ∂ᵧ` act termwise, multiplying `c_{m,n}` by `m` and by `n`.
A coefficient recurrence `(m + 1) c_{m+1,n} = (α + β m + γ n) d_{m,n}` then turns into the
identity `ϑₓ f = x (α + β ϑₓ + γ ϑᵧ) g` between the sums `f` of `c` and `g` of `d`, and likewise
in the second variable. A two-term recurrence
`(m + 1)(γ₀ + γ₁ m + γ₂ n) c_{m+1,n} = (α₀ + α₁ m + α₂ n)(β₀ + β₁ m + β₂ n) c_{m,n}` turns into a
second-order partial differential equation for the sum of `c`. This is how the differential
systems of hypergeometric double series are obtained from their coefficients; the approach
follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMFMathlib/Analysis/Complex/BivariateDerivatives.lean`, where the partial differential equations
are `Complex.bivariateSeries_pde_x_of_coeff_recurrence` and
`Complex.bivariateSeries_pde_y_of_coeff_recurrence`, for a convergent dominating series.

## Main results

* `Complex.analyticOnNhd_tsum_mul_pow_mul_pow`: analyticity of a double power series on a
  polydisc of absolute convergence.
* `Complex.analyticOnNhd_tsum_mul_pow_mul_pow_of_norm_le`: joint analyticity in a parameter and
  the two variables, when the coefficients are holomorphic in the parameter and dominated by
  constants with a summable double series.
* `Complex.analyticOnNhd_tsum_mul_pow_mul_pow_of_geometric_bound`: joint analyticity on an open
  domain closed under coordinatewise norms, by comparison with an absolutely convergent series.
* `Complex.analyticOnNhd_tsum_mul_pow_mul_pow_div`: the criterion in quotient form, with
  summability of the norms at real radii `r₁`, `r₂`.
* `Complex.tsum_mul_pow_mul_pow_div_zero_zero`: evaluation at the origin.
* `Complex.hasDerivAt_tsum_mul_pow_mul_pow_left`: termwise differentiation in the first variable,
  `∂ₓ ∑ c_{m,n} xᵐ yⁿ = ∑ (m + 1) c_{m+1,n} xᵐ yⁿ`.
* `IsOpen.analyticOnNhd_uncurry_of_eq_tsum`: a function that is the sum of an absolutely
  convergent double power series on an open set is analytic there.
* `IsOpen.hasDerivAt_fst_of_eq_tsum`, `IsOpen.summable_norm_add_one_mul_succ_fst`,
  `IsOpen.hasDerivAt_snd_of_eq_tsum`, `IsOpen.summable_norm_add_one_mul_succ_snd`: termwise
  differentiation in either variable on an open set of absolute convergence, and absolute
  convergence of the differentiated series.
* `Complex.mul_deriv_fst_eq_tsum`, `Complex.mul_deriv_snd_eq_tsum`: the Euler operators act
  termwise on an open set of absolute convergence.
* `Complex.eq_tsum_of_eq_affine_mul`: `α + β ϑₓ + γ ϑᵧ` multiplies `c_{m,n}` by `α + β m + γ n`.
* `Complex.mul_deriv_fst_eq_mul_of_succ_fst`, `Complex.mul_deriv_snd_eq_mul_of_succ_snd`: a
  coefficient recurrence in one index gives a first-order Euler-operator identity.
* `IsOpen.pde_fst_of_eq_tsum_of_recurrence`, `IsOpen.pde_snd_of_eq_tsum_of_recurrence`: a two-term
  coefficient recurrence in one index gives a second-order partial differential equation.
-/

public section

open Filter Topology

namespace Complex

/-- A double power series `∑_{m,n} c_{m,n}(v) xᵐ yⁿ` whose coefficients depend holomorphically on
a parameter `v` in an open subset `U` of a finite-dimensional complex space, with
`‖c_{m,n}(v)‖ ≤ d_{m,n}` on `U` and `∑ d_{m,n} r₁ᵐ r₂ⁿ < ∞`, is jointly analytic in
`(v, x, y)` on `U` times the polydisc `‖x‖ < r₁`, `‖y‖ < r₂`. -/
theorem analyticOnNhd_tsum_mul_pow_mul_pow_of_norm_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {c : ℕ × ℕ → V → ℂ} {U : Set V} {d : ℕ × ℕ → ℝ}
    {r₁ r₂ : ℝ} (hU : IsOpen U) (hc : ∀ p, DifferentiableOn ℂ (c p) U)
    (hcd : ∀ p, ∀ v ∈ U, ‖c p v‖ ≤ d p) (h : Summable fun p : ℕ × ℕ => d p * r₁ ^ p.1 * r₂ ^ p.2) :
    AnalyticOnNhd ℂ (fun z : V × ℂ × ℂ => ∑' p : ℕ × ℕ, c p z.1 * z.2.1 ^ p.1 * z.2.2 ^ p.2)
      (U ×ˢ {q | ‖q.1‖ < r₁ ∧ ‖q.2‖ < r₂}) := by
  have hD : IsOpen {q : ℂ × ℂ | ‖q.1‖ < r₁ ∧ ‖q.2‖ < r₂} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  refine TauCeti.analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional h (fun p => ?_)
    (hU.prod hD) fun p z hz => ?_
  · have h1 : DifferentiableOn ℂ (fun z : V × ℂ × ℂ => c p z.1)
        (U ×ˢ {q : ℂ × ℂ | ‖q.1‖ < r₁ ∧ ‖q.2‖ < r₂}) :=
      (hc p).comp differentiableOn_fst fun z hz => (Set.mem_prod.mp hz).1
    exact (h1.mul (by fun_prop)).mul (by fun_prop)
  · have hd := hcd p _ hz.1
    have : 0 ≤ d p := (norm_nonneg _).trans hd
    have : 0 ≤ r₁ := (norm_nonneg _).trans hz.2.1.le
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    gcongr
    exacts [hz.2.1.le, hz.2.2.le]

/-- For real coordinates `(u, v)` in an open set `D`, some `t > 1` keeps
`(t (u + (t - 1)), t (v + (t - 1)))` in `D`. -/
private theorem exists_one_lt_mem {D : Set (ℂ × ℂ)} (hD : IsOpen D) {u v : ℝ}
    (h : ((u : ℂ), (v : ℂ)) ∈ D) :
    ∃ t : ℝ, 1 < t ∧ (((t * (u + (t - 1)) : ℝ) : ℂ), ((t * (v + (t - 1)) : ℝ) : ℂ)) ∈ D := by
  set g : ℝ → ℂ × ℂ := fun t => (((t * (u + (t - 1)) : ℝ) : ℂ), ((t * (v + (t - 1)) : ℝ) : ℂ))
  have hg : Continuous g := by fun_prop
  have h1 : g 1 ∈ D := by simpa [g] using h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hD.preimage hg) 1 h1
  refine ⟨1 + ε / 2, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
  linarith

/-- **Joint analyticity of a parametrised double power series.** Let `D` be an open domain
closed under taking coordinatewise norms, `c p m n` coefficients entire in
the parameter vector `p`, and `d M` comparison coefficients whose double series converges
absolutely on `D`. If for all `M` and `σ > 1`, `‖c p m n‖ ≤ K σ^(m+n) ‖d M m n‖` whenever
`‖p‖ ≤ M`, then `∑ c p m n xᵐ yⁿ` is jointly analytic on the whole parameter space times `D`. -/
theorem analyticOnNhd_tsum_mul_pow_mul_pow_of_geometric_bound {k : ℕ} {D : Set (ℂ × ℂ)}
    (hD : IsOpen D) (hnorm : ∀ x y : ℂ, (x, y) ∈ D → ((‖x‖ : ℂ), (‖y‖ : ℂ)) ∈ D)
    {c : (Fin k → ℂ) → ℕ → ℕ → ℂ} (hc : ∀ m n, Differentiable ℂ fun p => c p m n)
    (d : ℕ → ℕ → ℕ → ℂ)
    (hd : ∀ M : ℕ, ∀ x y : ℂ, (x, y) ∈ D →
      Summable fun q : ℕ × ℕ => ‖d M q.1 q.2 * x ^ q.1 * y ^ q.2‖)
    (hle : ∀ M : ℕ, ∀ σ : ℝ, 1 < σ → ∃ K : ℝ, ∀ p : Fin k → ℂ, ‖p‖ ≤ M → ∀ m n,
      ‖c p m n‖ ≤ K * σ ^ (m + n) * ‖d M m n‖) :
    AnalyticOnNhd ℂ (fun z : (Fin k → ℂ) × ℂ × ℂ =>
      ∑' q : ℕ × ℕ, c z.1 q.1 q.2 * z.2.1 ^ q.1 * z.2.2 ^ q.2) (Set.univ ×ˢ D) := by
  rintro ⟨p₀, x₀, y₀⟩ ⟨-, h⟩
  obtain ⟨t, ht, htD⟩ := exists_one_lt_mem hD (hnorm x₀ y₀ h)
  set r₁ := ‖x₀‖ + (t - 1)
  set r₂ := ‖y₀‖ + (t - 1)
  have : 0 ≤ r₁ := by positivity
  have : 0 ≤ r₂ := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (‖p₀‖ + 1)
  obtain ⟨K, hK⟩ := hle M t ht
  -- the majorant `K t^(m+n) ‖d M m n‖ r₁ᵐ r₂ⁿ` is `K` times the comparison series at
  -- `(t r₁, t r₂)`
  have hsum : Summable fun q : ℕ × ℕ =>
      K * t ^ (q.1 + q.2) * ‖d M q.1 q.2‖ * r₁ ^ q.1 * r₂ ^ q.2 := by
    refine ((hd M _ _ htD).mul_left K).congr fun q => ?_
    simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ t * r₁),
      Real.norm_of_nonneg (by positivity : 0 ≤ t * r₂)]
    rw [mul_pow, mul_pow, pow_add]
    ring
  refine analyticOnNhd_tsum_mul_pow_mul_pow_of_norm_le Metric.isOpen_ball
    (fun q => (hc q.1 q.2).differentiableOn) (fun q p hp => hK p ?_ q.1 q.2) hsum (p₀, x₀, y₀)
    ⟨Metric.mem_ball_self one_pos, lt_add_of_pos_right _ (by linarith),
      lt_add_of_pos_right _ (by linarith)⟩
  have := norm_le_insert' p p₀
  rw [Metric.mem_ball, dist_eq_norm] at hp
  linarith

/-- A double power series `∑_{m,n} c_{m,n} xᵐ yⁿ` with `∑ ‖c_{m,n}‖ r₁ᵐ r₂ⁿ < ∞` is analytic on
the polydisc `‖x‖ < r₁`, `‖y‖ < r₂`. -/
theorem analyticOnNhd_tsum_mul_pow_mul_pow {c : ℕ × ℕ → ℂ} {r₁ r₂ : ℝ}
    (h : Summable fun p : ℕ × ℕ => ‖c p‖ * r₁ ^ p.1 * r₂ ^ p.2) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2)
      {q | ‖q.1‖ < r₁ ∧ ‖q.2‖ < r₂} := fun q hq =>
  -- the case of constant coefficients, with the parameter space `ℂ`
  (analyticOnNhd_tsum_mul_pow_mul_pow_of_norm_le (c := fun p (_ : ℂ) => c p) isOpen_univ
    (fun _ => differentiableOn_const _) (fun _ _ _ => le_rfl) h (0, q) ⟨trivial, hq⟩).comp
      (analyticAt_const.prod analyticAt_id)

/-- At the origin only the constant term of the double series survives. -/
theorem tsum_mul_pow_mul_pow_div_zero_zero (c d : ℕ × ℕ → ℂ) :
    (∑' p : ℕ × ℕ, c p * (0 : ℂ) ^ p.1 * (0 : ℂ) ^ p.2 / d p) =
      c (0, 0) / d (0, 0) := by
  rw [tsum_eq_single (0, 0)]
  · simp
  · rintro ⟨m, n⟩ hp
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hn : n ≠ 0 := fun hn => hp (by rw [hn])
      simp [zero_pow hn]
    · simp [zero_pow hm.ne']

/-- A double power series in quotient form is analytic on a polydisc if its terms have
summable norms at the real radii. -/
theorem analyticOnNhd_tsum_mul_pow_mul_pow_div {c d : ℕ × ℕ → ℂ} {r₁ r₂ : ℝ}
    (h : Summable fun p : ℕ × ℕ => ‖c p * (r₁ : ℂ) ^ p.1 * (r₂ : ℂ) ^ p.2 / d p‖) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2 / d p)
      {q | ‖q.1‖ < r₁ ∧ ‖q.2‖ < r₂} := by
  -- the radii enter `h` only through `|r₁|` and `|r₂|`, which bound the polydisc from outside
  have hc := analyticOnNhd_tsum_mul_pow_mul_pow (c := fun p => c p / d p)
    (r₁ := |r₁|) (r₂ := |r₂|)
    (h.congr fun p => by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      ring)
  have he : (fun q : ℂ × ℂ => ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2 / d p) =
      fun q : ℂ × ℂ => ∑' p : ℕ × ℕ, c p / d p * q.1 ^ p.1 * q.2 ^ p.2 := by
    funext q
    exact tsum_congr fun p => by ring
  rw [he]
  exact hc.mono fun q hq => ⟨hq.1.trans_le (le_abs_self _), hq.2.trans_le (le_abs_self _)⟩

/-- Termwise differentiation of a double power series in its first variable: if
`∑ ‖c_{m,n} zᵐ yⁿ‖ < ∞` and `‖x‖ < ‖z‖`, then `s ↦ ∑_{m,n} c_{m,n} sᵐ yⁿ` has derivative
`∑_{m,n} (m + 1) c_{m+1,n} xᵐ yⁿ` at `x`. -/
theorem hasDerivAt_tsum_mul_pow_mul_pow_left {c : ℕ × ℕ → ℂ} {x y z : ℂ}
    (h : Summable fun p : ℕ × ℕ => ‖c p * z ^ p.1 * y ^ p.2‖) (hx : ‖x‖ < ‖z‖) :
    HasDerivAt (fun s => ∑' p : ℕ × ℕ, c p * s ^ p.1 * y ^ p.2)
      (∑' p : ℕ × ℕ, (p.1 + 1 : ℂ) * c (p.1 + 1, p.2) * x ^ p.1 * y ^ p.2) x := by
  set F : ℕ × ℕ → ℂ → ℂ := fun p s => c p * s ^ p.1 * y ^ p.2
  have hF' (p : ℕ × ℕ) (s : ℂ) : HasDerivAt (F p) (c p * (p.1 * s ^ (p.1 - 1)) * y ^ p.2) s :=
    ((hasDerivAt_pow p.1 s).const_mul (c p)).mul_const (y ^ p.2)
  have hle (p : ℕ × ℕ) (w : ℂ) (hw : w ∈ Metric.ball 0 ‖z‖) :
      ‖F p w‖ ≤ ‖c p * z ^ p.1 * y ^ p.2‖ := by
    rw [mem_ball_zero_iff] at hw
    simp only [F, norm_mul, norm_pow]
    gcongr
  have hd := hasDerivAt_tsum_of_summable_norm h
    (fun p => fun s _ => (hF' p s).differentiableAt.differentiableWithinAt) Metric.isOpen_ball
    hle (mem_ball_zero_iff.2 hx)
  simp_rw [fun p => (hF' p x).deriv] at hd
  convert hd using 1
  -- the terms with `m = 0` vanish, and the others are indexed by `(m + 1, n)`
  have hinj : Function.Injective fun p : ℕ × ℕ => (p.1 + 1, p.2) := fun p q h => by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  rw [← hinj.tsum_eq (f := fun p : ℕ × ℕ => c p * (p.1 * x ^ (p.1 - 1)) * y ^ p.2)]
  · refine tsum_congr fun p => ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  · rintro ⟨m, n⟩ hp
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 :=
      Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun hm => hp (by simp [hm]))
    exact ⟨(k, n), rfl⟩

/-! ### Euler operators -/

section Euler

variable {D : Set (ℂ × ℂ)} {c d e : ℕ × ℕ → ℂ}

/-- An open subset of `ℂ × ℂ` containing `(x, y)` contains `(t x, y)` for some real `t > 1`. -/
theorem exists_one_lt_ofReal_mul_mem (hD : IsOpen D) {x y : ℂ} (h : (x, y) ∈ D) :
    ∃ t : ℝ, 1 < t ∧ ((t : ℂ) * x, y) ∈ D := by
  have hc : Continuous fun t : ℝ => ((t : ℂ) * x, y) := by fun_prop
  have h1 : (((1 : ℝ) : ℂ) * x, y) ∈ D := by simpa using h
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 1, ((t : ℂ) * x, y) ∈ D :=
    nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (hD.mem_nhds h1))
  exact (hev.and self_mem_nhdsWithin).exists.imp fun t ht => ⟨ht.2, ht.1⟩

/-- A point `(x, y)` of an open subset of `ℂ × ℂ` stays in it when `x` is replaced by a suitable
`z` with `‖x‖ < ‖z‖`. -/
theorem _root_.IsOpen.exists_norm_lt_mk_mem_left (hD : IsOpen D) {x y : ℂ} (h : (x, y) ∈ D) :
    ∃ z : ℂ, ‖x‖ < ‖z‖ ∧ (z, y) ∈ D := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hev : ∀ᶠ z : ℂ in 𝓝[≠] 0, (z, y) ∈ D := nhdsWithin_le_nhds
      ((by fun_prop : Continuous fun z : ℂ => (z, y)).continuousAt.preimage_mem_nhds
        (hD.mem_nhds h))
    obtain ⟨z, hz, hz0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨z, by simpa using hz0, hz⟩
  · obtain ⟨t, ht, htD⟩ := exists_one_lt_ofReal_mul_mem hD h
    refine ⟨t * x, ?_, htD⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht.le)]
    exact lt_mul_left (norm_pos_iff.2 hx) ht

/-- Exchanging the variables of a double power series exchanges the indices of its
coefficients. -/
theorem tsum_mul_pow_mul_pow_swap (c : ℕ × ℕ → ℂ) (x y : ℂ) :
    ∑' p : ℕ × ℕ, c p * x ^ p.1 * y ^ p.2 = ∑' p : ℕ × ℕ, c p.swap * y ^ p.1 * x ^ p.2 := by
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p => mul_right_comm _ _ _

/-- Absolute convergence of a double power series is unchanged by exchanging the variables and
the indices of the coefficients. -/
theorem summable_norm_mul_pow_mul_pow_swap {x y : ℂ} :
    (Summable fun p : ℕ × ℕ => ‖c p * x ^ p.1 * y ^ p.2‖) ↔
      Summable fun p : ℕ × ℕ => ‖c p.swap * y ^ p.1 * x ^ p.2‖ := by
  rw [← (Equiv.prodComm ℕ ℕ).summable_iff]
  exact summable_congr fun p => congrArg norm (mul_right_comm _ _ _)

/-- If `∑ c_{m,n} xᵐ yⁿ` converges absolutely at every point of an open set `D`, so does
`∑ m c_{m,n} xᵐ yⁿ`. -/
theorem summable_norm_natCast_fst_mul (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) :
    ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖(p.1 : ℂ) * c p * q.1 ^ p.1 * q.2 ^ p.2‖ := by
  rintro ⟨x, y⟩ hq
  rcases eq_or_ne x 0 with rfl | hx
  · -- every term vanishes
    convert summable_zero with p
    rcases p with ⟨_ | m, n⟩ <;> simp
  obtain ⟨t, ht, htD⟩ := exists_one_lt_ofReal_mul_mem hD hq
  have ht0 : 0 < t := zero_lt_one.trans ht
  obtain ⟨K, hK⟩ := (tendsto_self_mul_const_pow_of_lt_one (inv_nonneg.2 ht0.le)
    (inv_lt_one_of_one_lt₀ ht)).bddAbove_range
  refine ((hc _ htD).mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  calc ‖(p.1 : ℂ) * c p * x ^ p.1 * y ^ p.2‖
      = p.1 * t⁻¹ ^ p.1 * ‖c p * ((t : ℂ) * x) ^ p.1 * y ^ p.2‖ := by
        simp only [norm_mul, norm_pow, norm_natCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht0, mul_pow, inv_pow]
        field_simp
    _ ≤ K * ‖c p * ((t : ℂ) * x) ^ p.1 * y ^ p.2‖ := by
        gcongr
        exact hK ⟨p.1, rfl⟩

/-- If `∑ c_{m,n} xᵐ yⁿ` converges absolutely at every point of an open set `D`, so does
`∑ n c_{m,n} xᵐ yⁿ`. -/
theorem summable_norm_natCast_snd_mul (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) :
    ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖(p.2 : ℂ) * c p * q.1 ^ p.1 * q.2 ^ p.2‖ := fun q hq =>
  -- `p.swap.2` and `q.swap.1` are `p.1` and `q.2` by definition
  summable_norm_mul_pow_mul_pow_swap.2 <| summable_norm_natCast_fst_mul
    (hD.preimage continuous_swap) (c := fun p => c p.swap)
    (fun q' hq' => summable_norm_mul_pow_mul_pow_swap.1 (hc q'.swap hq')) q.swap hq

/-- Multiplication by `x` raises the first index of a double power series: if `e₀,ₙ = 0` and
`e_{m+1,n} = d_{m,n}`, then `∑ e_{m,n} xᵐ yⁿ = x ∑ d_{m,n} xᵐ yⁿ`. -/
theorem tsum_mul_pow_mul_pow_eq_mul_fst (h0 : ∀ n, e (0, n) = 0)
    (h : ∀ m n, e (m + 1, n) = d (m, n)) (x y : ℂ) :
    ∑' p : ℕ × ℕ, e p * x ^ p.1 * y ^ p.2 = x * ∑' p : ℕ × ℕ, d p * x ^ p.1 * y ^ p.2 := by
  have hg : Function.Injective fun p : ℕ × ℕ => (p.1 + 1, p.2) :=
    Nat.succ_injective.prodMap Function.injective_id
  rw [← tsum_mul_left, ← hg.tsum_eq]
  · exact tsum_congr fun p => by rw [h, pow_succ]; ring
  · rintro ⟨_ | m, n⟩ hp
    · simp [h0] at hp
    · exact ⟨(m, n), rfl⟩

/-- Multiplication by `y` raises the second index of a double power series: if `e_{m,0} = 0`
and `e_{m,n+1} = d_{m,n}`, then `∑ e_{m,n} xᵐ yⁿ = y ∑ d_{m,n} xᵐ yⁿ`. -/
theorem tsum_mul_pow_mul_pow_eq_mul_snd (h0 : ∀ m, e (m, 0) = 0)
    (h : ∀ m n, e (m, n + 1) = d (m, n)) (x y : ℂ) :
    ∑' p : ℕ × ℕ, e p * x ^ p.1 * y ^ p.2 = y * ∑' p : ℕ × ℕ, d p * x ^ p.1 * y ^ p.2 := by
  rw [tsum_mul_pow_mul_pow_swap e, tsum_mul_pow_mul_pow_swap d]
  exact tsum_mul_pow_mul_pow_eq_mul_fst (e := fun p => e p.swap) (d := fun p => d p.swap) h0
    (fun m n => h n m) y x

/-- A function given on an open set `D` by a double power series that converges absolutely at every
point of `D` is jointly analytic on `D`. -/
theorem _root_.IsOpen.analyticOnNhd_uncurry_of_eq_tsum (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) {f : ℂ → ℂ → ℂ}
    (hf : ∀ q ∈ D, f q.1 q.2 = ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2) :
    AnalyticOnNhd ℂ (Function.uncurry f) D := by
  rintro ⟨x, y⟩ hq
  obtain ⟨z, hxz, hz⟩ := hD.exists_norm_lt_mk_mem_left hq
  obtain ⟨w, hyw, hw⟩ := (hD.preimage continuous_swap).exists_norm_lt_mk_mem_left
    (x := y) (y := z) hz
  have hs : Summable fun p : ℕ × ℕ => ‖c p‖ * ‖z‖ ^ p.1 * ‖w‖ ^ p.2 := by
    simpa only [norm_mul, norm_pow] using hc (z, w) hw
  refine (analyticOnNhd_tsum_mul_pow_mul_pow hs (x, y) ⟨hxz, hyw⟩).congr ?_
  filter_upwards [hD.mem_nhds hq] with q hq using (hf q hq).symm

/-- If `∑ c_{m,n} xᵐ yⁿ` converges absolutely at every point of an open set `D`, so does the
series `∑ (m + 1) c_{m+1,n} xᵐ yⁿ` of its termwise derivatives in `x`. -/
theorem _root_.IsOpen.summable_norm_add_one_mul_succ_fst (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) :
    ∀ q ∈ D, Summable fun p : ℕ × ℕ =>
      ‖(p.1 + 1 : ℂ) * c (p.1 + 1, p.2) * q.1 ^ p.1 * q.2 ^ p.2‖ := by
  rintro ⟨x, y⟩ hq
  obtain ⟨z, hxz, hz⟩ := hD.exists_norm_lt_mk_mem_left hq
  have hz0 : 0 < ‖z‖ := (norm_nonneg x).trans_lt hxz
  have hg : Function.Injective fun p : ℕ × ℕ => (p.1 + 1, p.2) :=
    Nat.succ_injective.prodMap Function.injective_id
  -- compare with the series of `m c_{m,n}` at `(z, y)`, divided by `‖z‖`
  refine (((summable_norm_natCast_fst_mul hD hc _ hz).comp_injective hg).mul_left
    ‖z‖⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  calc ‖(p.1 + 1 : ℂ) * c (p.1 + 1, p.2) * x ^ p.1 * y ^ p.2‖
      ≤ ‖(p.1 + 1 : ℂ) * c (p.1 + 1, p.2)‖ * ‖z‖ ^ p.1 * ‖y ^ p.2‖ := by
        simp only [norm_mul _ (y ^ p.2), norm_mul _ (x ^ p.1), norm_pow x]
        gcongr
    _ = ‖z‖⁻¹ * ‖((p.1 + 1 : ℕ) : ℂ) * c (p.1 + 1, p.2) * z ^ (p.1 + 1) * y ^ p.2‖ := by
        rw [norm_mul _ (y ^ p.2), norm_mul _ (z ^ (p.1 + 1)), norm_pow z, pow_succ,
          Nat.cast_add_one]
        field_simp

/-- If `∑ c_{m,n} xᵐ yⁿ` converges absolutely at every point of an open set `D`, so does the
series `∑ (n + 1) c_{m,n+1} xᵐ yⁿ` of its termwise derivatives in `y`. -/
theorem _root_.IsOpen.summable_norm_add_one_mul_succ_snd (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) :
    ∀ q ∈ D, Summable fun p : ℕ × ℕ =>
      ‖(p.2 + 1 : ℂ) * c (p.1, p.2 + 1) * q.1 ^ p.1 * q.2 ^ p.2‖ := by
  intro q hq
  exact summable_norm_mul_pow_mul_pow_swap.2 <|
    (hD.preimage continuous_swap).summable_norm_add_one_mul_succ_fst (c := fun p => c p.swap)
      (fun r hr => summable_norm_mul_pow_mul_pow_swap.1 (hc r.swap hr)) q.swap hq

/-- Termwise differentiation in the first variable: if `f(x, y) = ∑ c_{m,n} xᵐ yⁿ` on an open
set `D` at every point of which the series converges absolutely, then
`∂ₓ f(x, y) = ∑ (m + 1) c_{m+1,n} xᵐ yⁿ` on `D`. -/
theorem _root_.IsOpen.hasDerivAt_fst_of_eq_tsum (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) {f : ℂ → ℂ → ℂ}
    (hf : ∀ q ∈ D, f q.1 q.2 = ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2) {x y : ℂ}
    (hq : (x, y) ∈ D) :
    HasDerivAt (fun s => f s y)
      (∑' p : ℕ × ℕ, (p.1 + 1 : ℂ) * c (p.1 + 1, p.2) * x ^ p.1 * y ^ p.2) x := by
  obtain ⟨z, hxz, hz⟩ := hD.exists_norm_lt_mk_mem_left hq
  refine (hasDerivAt_tsum_mul_pow_mul_pow_left (hc _ hz) hxz).congr_of_eventuallyEq ?_
  filter_upwards [(hD.preimage (by fun_prop : Continuous fun s : ℂ => (s, y))).mem_nhds hq]
    with s hs using hf (s, y) hs

/-- Termwise differentiation in the second variable: if `f(x, y) = ∑ c_{m,n} xᵐ yⁿ` on an open
set `D` at every point of which the series converges absolutely, then
`∂ᵧ f(x, y) = ∑ (n + 1) c_{m,n+1} xᵐ yⁿ` on `D`. -/
theorem _root_.IsOpen.hasDerivAt_snd_of_eq_tsum (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) {f : ℂ → ℂ → ℂ}
    (hf : ∀ q ∈ D, f q.1 q.2 = ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2) {x y : ℂ}
    (hq : (x, y) ∈ D) :
    HasDerivAt (fun t => f x t)
      (∑' p : ℕ × ℕ, (p.2 + 1 : ℂ) * c (p.1, p.2 + 1) * x ^ p.1 * y ^ p.2) y := by
  rw [tsum_mul_pow_mul_pow_swap (fun p => (p.2 + 1 : ℂ) * c (p.1, p.2 + 1))]
  exact (hD.preimage continuous_swap).hasDerivAt_fst_of_eq_tsum (c := fun p => c p.swap)
    (f := fun s t => f t s)
    (fun q hq => summable_norm_mul_pow_mul_pow_swap.1 (hc q.swap hq))
    (fun q hq => (hf q.swap hq).trans (tsum_mul_pow_mul_pow_swap c _ _)) (x := y) (y := x) hq

/-- Termwise differentiation in the first variable: if `f(x, y) = ∑ c_{m,n} xᵐ yⁿ` on an open
set `D` at every point of which the series converges absolutely, then
`x ∂ₓ f(x, y) = ∑ m c_{m,n} xᵐ yⁿ` on `D`. -/
theorem mul_deriv_fst_eq_tsum (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) {f : ℂ → ℂ → ℂ}
    (hf : ∀ q ∈ D, f q.1 q.2 = ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2) {x y : ℂ}
    (hq : (x, y) ∈ D) :
    x * deriv (fun s => f s y) x = ∑' p : ℕ × ℕ, (p.1 : ℂ) * c p * x ^ p.1 * y ^ p.2 := by
  rw [(hD.hasDerivAt_fst_of_eq_tsum hc hf hq).deriv]
  exact (tsum_mul_pow_mul_pow_eq_mul_fst (e := fun p => (p.1 : ℂ) * c p)
    (d := fun p => (p.1 + 1 : ℂ) * c (p.1 + 1, p.2))
    (by simp) (by simp) x y).symm

/-- Termwise differentiation in the second variable: if `f(x, y) = ∑ c_{m,n} xᵐ yⁿ` on an open
set `D` at every point of which the series converges absolutely, then
`y ∂ᵧ f(x, y) = ∑ n c_{m,n} xᵐ yⁿ` on `D`. -/
theorem mul_deriv_snd_eq_tsum (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) {f : ℂ → ℂ → ℂ}
    (hf : ∀ q ∈ D, f q.1 q.2 = ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2) {x y : ℂ}
    (hq : (x, y) ∈ D) :
    y * deriv (fun t => f x t) y = ∑' p : ℕ × ℕ, (p.2 : ℂ) * c p * x ^ p.1 * y ^ p.2 := by
  rw [tsum_mul_pow_mul_pow_swap (fun p => (p.2 : ℂ) * c p)]
  -- `p.swap.2` and `q.swap.1` are `p.1` and `q.2` by definition
  exact mul_deriv_fst_eq_tsum (hD.preimage continuous_swap) (c := fun p => c p.swap)
    (f := fun s t => f t s)
    (fun q hq => summable_norm_mul_pow_mul_pow_swap.1 (hc q.swap hq))
    (fun q hq => (hf q.swap hq).trans (tsum_mul_pow_mul_pow_swap c _ _)) (x := y) (y := x) hq

/-- The operator `α + β ϑₓ + γ ϑᵧ` multiplies the coefficient `c_{m,n}` by `α + β m + γ n`: if
`f(x, y) = ∑ c_{m,n} xᵐ yⁿ` on an open set `D` at every point of which the series converges
absolutely, and `e_{m,n} = (α + β m + γ n) c_{m,n}`, then
`α f + β x ∂ₓ f + γ y ∂ᵧ f = ∑ e_{m,n} xᵐ yⁿ` on `D`. -/
theorem eq_tsum_of_eq_affine_mul (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) {f : ℂ → ℂ → ℂ}
    (hf : ∀ q ∈ D, f q.1 q.2 = ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2) {α β γ : ℂ}
    (he : ∀ p : ℕ × ℕ, e p = (α + β * p.1 + γ * p.2) * c p) {x y : ℂ} (hq : (x, y) ∈ D) :
    α * f x y + β * (x * deriv (fun s => f s y) x) + γ * (y * deriv (fun t => f x t) y) =
      ∑' p : ℕ × ℕ, e p * x ^ p.1 * y ^ p.2 := by
  have hs := (hc _ hq).of_norm
  have hs₁ := (summable_norm_natCast_fst_mul hD hc _ hq).of_norm
  have hs₂ := (summable_norm_natCast_snd_mul hD hc _ hq).of_norm
  rw [hf _ hq, mul_deriv_fst_eq_tsum hD hc hf hq, mul_deriv_snd_eq_tsum hD hc hf hq,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← (hs.mul_left α).tsum_add (hs₁.mul_left β),
    ← ((hs.mul_left α).add (hs₁.mul_left β)).tsum_add (hs₂.mul_left γ)]
  exact tsum_congr fun p => by rw [he]; ring

/-- If `∑ c_{m,n} xᵐ yⁿ` converges absolutely at every point of an open set `D`, so does
`∑ e_{m,n} xᵐ yⁿ` with `e_{m,n} = (α + β m + γ n) c_{m,n}`. -/
theorem summable_norm_of_eq_affine_mul (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) {α β γ : ℂ}
    (he : ∀ p : ℕ × ℕ, e p = (α + β * p.1 + γ * p.2) * c p) :
    ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖e p * q.1 ^ p.1 * q.2 ^ p.2‖ := by
  intro q hq
  have hs := (hc q hq).of_norm.mul_left α
  have hs₁ := (summable_norm_natCast_fst_mul hD hc q hq).of_norm.mul_left β
  have hs₂ := (summable_norm_natCast_snd_mul hD hc q hq).of_norm.mul_left γ
  refine ((hs.add hs₁).add hs₂).norm.congr fun p => ?_
  rw [he]
  congr 1
  ring

/-- A coefficient recurrence in the first index gives an Euler-operator identity. Let
`f = ∑ c_{m,n} xᵐ yⁿ` and `g = ∑ d_{m,n} xᵐ yⁿ` on an open set `D` at every point of which both
series converge absolutely. If `(m + 1) c_{m+1,n} = (α + β m + γ n) d_{m,n}` for all `m, n`, then
`x ∂ₓ f = x (α g + β x ∂ₓ g + γ y ∂ᵧ g)` on `D`. -/
theorem mul_deriv_fst_eq_mul_of_succ_fst (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖)
    (hd : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖d p * q.1 ^ p.1 * q.2 ^ p.2‖) {f g : ℂ → ℂ → ℂ}
    (hf : ∀ q ∈ D, f q.1 q.2 = ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2)
    (hg : ∀ q ∈ D, g q.1 q.2 = ∑' p : ℕ × ℕ, d p * q.1 ^ p.1 * q.2 ^ p.2) {α β γ : ℂ}
    (hrec : ∀ m n : ℕ, (m + 1 : ℂ) * c (m + 1, n) = (α + β * m + γ * n) * d (m, n)) {x y : ℂ}
    (hq : (x, y) ∈ D) :
    x * deriv (fun s => f s y) x = x * (α * g x y + β * (x * deriv (fun s => g s y) x) +
      γ * (y * deriv (fun t => g x t) y)) := by
  rw [mul_deriv_fst_eq_tsum hD hc hf hq,
    eq_tsum_of_eq_affine_mul hD hd hg (α := α) (β := β) (γ := γ) (fun _ => rfl) hq]
  exact tsum_mul_pow_mul_pow_eq_mul_fst (by simp) (fun m n => by rw [← hrec]; push_cast; ring) x y

/-- A coefficient recurrence in the second index gives an Euler-operator identity. Let
`f = ∑ c_{m,n} xᵐ yⁿ` and `g = ∑ d_{m,n} xᵐ yⁿ` on an open set `D` at every point of which both
series converge absolutely. If `(n + 1) c_{m,n+1} = (α + β m + γ n) d_{m,n}` for all `m, n`, then
`y ∂ᵧ f = y (α g + β x ∂ₓ g + γ y ∂ᵧ g)` on `D`. -/
theorem mul_deriv_snd_eq_mul_of_succ_snd (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖)
    (hd : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖d p * q.1 ^ p.1 * q.2 ^ p.2‖) {f g : ℂ → ℂ → ℂ}
    (hf : ∀ q ∈ D, f q.1 q.2 = ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2)
    (hg : ∀ q ∈ D, g q.1 q.2 = ∑' p : ℕ × ℕ, d p * q.1 ^ p.1 * q.2 ^ p.2) {α β γ : ℂ}
    (hrec : ∀ m n : ℕ, (n + 1 : ℂ) * c (m, n + 1) = (α + β * m + γ * n) * d (m, n)) {x y : ℂ}
    (hq : (x, y) ∈ D) :
    y * deriv (fun t => f x t) y = y * (α * g x y + β * (x * deriv (fun s => g s y) x) +
      γ * (y * deriv (fun t => g x t) y)) := by
  rw [mul_deriv_snd_eq_tsum hD hc hf hq,
    eq_tsum_of_eq_affine_mul hD hd hg (α := α) (β := β) (γ := γ) (fun _ => rfl) hq]
  exact tsum_mul_pow_mul_pow_eq_mul_snd (by simp) (fun m n => by rw [← hrec]; push_cast; ring) x y

/-- **The differential equation of a double power series with a two-term recurrence in the first
index.** Let `f = ∑ c_{m,n} xᵐ yⁿ` on an open set `D` at every point of which the series converges
absolutely. If
`(m + 1)(γ₀ + γ₁ m + γ₂ n) c_{m+1,n} = (α₀ + α₁ m + α₂ n)(β₀ + β₁ m + β₂ n) c_{m,n}` for all
`m, n`, then
`(γ₀ + γ₁ ϑₓ + γ₂ ϑᵧ) ∂ₓ f = (α₀ + α₁ ϑₓ + α₂ ϑᵧ)(β₀ + β₁ ϑₓ + β₂ ϑᵧ) f` on `D`, with
`ϑₓ = x ∂ₓ` and `ϑᵧ = y ∂ᵧ`. The conclusion is this equation with the products of the operators
expanded. -/
theorem _root_.IsOpen.pde_fst_of_eq_tsum_of_recurrence (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) {f : ℂ → ℂ → ℂ}
    (hf : ∀ q ∈ D, f q.1 q.2 = ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2)
    {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ γ₂ : ℂ}
    (hrec : ∀ m n : ℕ, (m + 1) * (γ₀ + γ₁ * m + γ₂ * n) * c (m + 1, n) =
      (α₀ + α₁ * m + α₂ * n) * (β₀ + β₁ * m + β₂ * n) * c (m, n)) {x y : ℂ} (hq : (x, y) ∈ D) :
    γ₀ * deriv (fun s => f s y) x + γ₁ * x * deriv (fun s => deriv (fun s' => f s' y) s) x +
        γ₂ * y * deriv (fun s => deriv (fun t => f s t) y) x =
      α₀ * β₀ * f x y + (α₀ * β₁ + α₁ * β₀ + α₁ * β₁) * x * deriv (fun s => f s y) x +
        (α₀ * β₂ + α₂ * β₀ + α₂ * β₂) * y * deriv (fun t => f x t) y +
        α₁ * β₁ * x ^ 2 * deriv (fun s => deriv (fun s' => f s' y) s) x +
        (α₁ * β₂ + α₂ * β₁) * x * y * deriv (fun s => deriv (fun t => f s t) y) x +
        α₂ * β₂ * y ^ 2 * deriv (fun t => deriv (fun t' => f x t') t) y := by
  have hfa := hD.analyticOnNhd_uncurry_of_eq_tsum hc hf (x, y) hq
  have hfc : ContDiffAt ℂ 2 (Function.uncurry f) (x, y) := hfa.contDiffAt
  -- `Function.uncurry f (s, t)` is `f s t` by definition
  have hcomm : deriv (fun s => deriv (fun t => f s t) y) x =
      deriv (fun t => deriv (fun s => f s t) x) y :=
    deriv_deriv_comm (g := Function.uncurry f) hfa.contDiffAt
  -- the partial derivatives of first and second order exist
  have hx' : AnalyticAt ℂ (fun s => f s y) x := hfa.curry_left
  have hy' : AnalyticAt ℂ (fun t => f x t) y := hfa.curry_right
  have hx := hx'.differentiableAt.hasDerivAt
  have hy := hy'.differentiableAt.hasDerivAt
  have hxx := hx'.deriv.differentiableAt.hasDerivAt
  have hyy := hy'.deriv.differentiableAt.hasDerivAt
  have hyx : DifferentiableAt ℂ (fun s => deriv (fun t => f s t) y) x := by
    simpa only [Function.uncurry_apply_pair] using hfc.differentiableAt_deriv_snd
  have hxy : DifferentiableAt ℂ (fun t => deriv (fun s => f s t) x) y := by
    simpa only [Function.uncurry_apply_pair] using (TauCeti.contDiffAt_deriv_slice_left (n := 1)
      (hfc.of_le (by norm_num))).differentiableAt one_ne_zero
  -- the series of `L = (β₀ + β₁ ϑₓ + β₂ ϑᵧ) f` and of `∂ₓ f`
  let L : ℂ → ℂ → ℂ := fun s t =>
    β₀ * f s t + β₁ * (s * deriv (fun s' => f s' t) s) + β₂ * (t * deriv (fun t' => f s t') t)
  have hL : ∀ q ∈ D, L q.1 q.2 = _ := fun q hq =>
    eq_tsum_of_eq_affine_mul hD hc hf (fun _ => rfl) hq
  have hcL := summable_norm_of_eq_affine_mul hD hc (α := β₀) (β := β₁) (γ := β₂) (fun _ => rfl)
  have h₁ := eq_tsum_of_eq_affine_mul hD (hD.summable_norm_add_one_mul_succ_fst hc)
    (f := fun s t => deriv (fun s' => f s' t) s)
    (fun q hq => (hD.hasDerivAt_fst_of_eq_tsum hc hf hq).deriv)
    (α := γ₀) (β := γ₁) (γ := γ₂) (fun _ => rfl) hq
  have h₂ := eq_tsum_of_eq_affine_mul hD hcL hL (α := α₀) (β := α₁) (γ := α₂) (fun _ => rfl) hq
  have key := h₁.trans ((tsum_congr fun p => by
    linear_combination x ^ p.1 * y ^ p.2 * hrec p.1 p.2).trans h₂.symm)
  have hLx := ((hx.const_mul β₀).fun_add (((hasDerivAt_id' x).fun_mul hxx).const_mul β₁)).fun_add
    ((hyx.hasDerivAt.const_mul y).const_mul β₂)
  have hLy := ((hy.const_mul β₀).fun_add ((hxy.hasDerivAt.const_mul x).const_mul β₁)).fun_add
    (((hasDerivAt_id' y).fun_mul hyy).const_mul β₂)
  simp only [L] at key
  rw [hLx.deriv, hLy.deriv, ← hcomm] at key
  linear_combination key

/-- **The differential equation of a double power series with a two-term recurrence in the second
index.** Let `f = ∑ c_{m,n} xᵐ yⁿ` on an open set `D` at every point of which the series converges
absolutely. If
`(n + 1)(γ₀ + γ₁ m + γ₂ n) c_{m,n+1} = (α₀ + α₁ m + α₂ n)(β₀ + β₁ m + β₂ n) c_{m,n}` for all
`m, n`, then
`(γ₀ + γ₁ ϑₓ + γ₂ ϑᵧ) ∂ᵧ f = (α₀ + α₁ ϑₓ + α₂ ϑᵧ)(β₀ + β₁ ϑₓ + β₂ ϑᵧ) f` on `D`, with
`ϑₓ = x ∂ₓ` and `ϑᵧ = y ∂ᵧ`. The conclusion is this equation with the products of the operators
expanded. -/
theorem _root_.IsOpen.pde_snd_of_eq_tsum_of_recurrence (hD : IsOpen D)
    (hc : ∀ q ∈ D, Summable fun p : ℕ × ℕ => ‖c p * q.1 ^ p.1 * q.2 ^ p.2‖) {f : ℂ → ℂ → ℂ}
    (hf : ∀ q ∈ D, f q.1 q.2 = ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2)
    {α₀ α₁ α₂ β₀ β₁ β₂ γ₀ γ₁ γ₂ : ℂ}
    (hrec : ∀ m n : ℕ, (n + 1) * (γ₀ + γ₁ * m + γ₂ * n) * c (m, n + 1) =
      (α₀ + α₁ * m + α₂ * n) * (β₀ + β₁ * m + β₂ * n) * c (m, n)) {x y : ℂ} (hq : (x, y) ∈ D) :
    γ₀ * deriv (fun t => f x t) y + γ₁ * x * deriv (fun s => deriv (fun t => f s t) y) x +
        γ₂ * y * deriv (fun t => deriv (fun t' => f x t') t) y =
      α₀ * β₀ * f x y + (α₀ * β₁ + α₁ * β₀ + α₁ * β₁) * x * deriv (fun s => f s y) x +
        (α₀ * β₂ + α₂ * β₀ + α₂ * β₂) * y * deriv (fun t => f x t) y +
        α₁ * β₁ * x ^ 2 * deriv (fun s => deriv (fun s' => f s' y) s) x +
        (α₁ * β₂ + α₂ * β₁) * x * y * deriv (fun s => deriv (fun t => f s t) y) x +
        α₂ * β₂ * y ^ 2 * deriv (fun t => deriv (fun t' => f x t') t) y := by
  -- `p.swap.2` and `q.swap.1` are `p.1` and `q.2` by definition
  have key := (hD.preimage continuous_swap).pde_fst_of_eq_tsum_of_recurrence
    (c := fun p => c p.swap) (f := fun s t => f t s)
    (fun q hq => summable_norm_mul_pow_mul_pow_swap.1 (hc q.swap hq))
    (fun q hq => (hf q.swap hq).trans (tsum_mul_pow_mul_pow_swap c _ _))
    (α₀ := α₀) (α₁ := α₂) (α₂ := α₁) (β₀ := β₀) (β₁ := β₂) (β₂ := β₁)
    (γ₀ := γ₀) (γ₁ := γ₂) (γ₂ := γ₁)
    (fun m n => by simp only [Prod.swap_prod_mk]; linear_combination hrec n m) (x := y) (y := x) hq
  -- the mixed derivatives agree; `Function.uncurry f (s, t)` is `f s t` by definition
  rw [show deriv (fun s => deriv (fun t => f s t) y) x =
      deriv (fun t => deriv (fun s => f s t) x) y from
    deriv_deriv_comm (g := Function.uncurry f)
      (hD.analyticOnNhd_uncurry_of_eq_tsum hc hf (x, y) hq).contDiffAt]
  linear_combination key

end Euler

end Complex

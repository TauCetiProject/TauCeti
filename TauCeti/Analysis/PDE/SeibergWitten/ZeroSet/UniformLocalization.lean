/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.DecayLocalization
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Limit
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.ModulusLowerBound

/-!
# Zero localization with constants uniform over a family of solutions

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter `r` has normalized spinor `χ = α u₀ + β u₁`, where `u₀` spans the canonical
line and `u₁` its complement, and the length scale is `h = (2 r)^(-1/2)`. Taubes's zero
localization says that for every threshold `σ < 1` there are constants `K` and `r₀` such that, for
`r ≥ r₀`, every point with `|α|² ≤ σ` lies within distance `K h` of a zero of `α`. The constants
depend on the bounds the solutions satisfy, not on the solution: one pair `K`, `r₀` serves every
solution for a compact family of geometric data and forcing. This file proves both steps of the
localization in that uniform form, in a flat chart `V`, for a family of solutions
`(b i, α i 0 u₀ + α i 1 u₁)` at parameters `r i`, indexed by an arbitrary type `I`.

* **The lower bound away from the zeros.** There are `θ > 0` and `r₀` such that for every member
  with `r i ≥ r₀` and every point `x` at which `α i 0` has no zero within distance `ϱ h i`,
  `|α i 0 (x)|² ≥ θ`
  (`TauCeti.SeibergWitten.exists_pos_forall_forall_le_norm_sq_of_forall_mem_ball_ne_zero`).
  Otherwise there are members with `r i → ∞` and points away from their zeros at which
  `|α|² → 0`, which Taubes's blow-up argument excludes
  (`TauCeti.SeibergWitten.exists_pos_eventually_le_norm_sq_of_ne_zero`).
* **Localization at every threshold.** For every `σ < 1` there are `K > 0` and `r₀` such that for
  every member with `r i ≥ r₀`, every point with `|α i 0|² ≤ σ` lies within distance `K h i` of a
  zero of `α i 0`
  (`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le`). The lower bound
  above, at distance `h = (1 / √2) / √r` from the zeros, is the input of the decay of the vacuum
  defect (`TauCeti.SeibergWitten.exists_forall_exists_dist_le_div_sqrt_of_sq_le`), whose constants
  depend only on the bounds and the threshold.
* **The off-zero bound.** The same lower bound feeds the decay of the vacuum defect on every ball
  of radius `R ≥ 2 h i` missing the zeros, which gives Taubes's off-zero bound
  `max (1 - |α i 0 (x)|²) 0 ≤ D / r i + D exp (-c R / h i)` with constants `D`, `c > 0` and `r₀`
  depending only on the bounds of the family
  (`TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp`).
* **Limits of the zero sets.** The off-zero bound is the input of
  `TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Limit`, so along any sequence of members with
  `r i → ∞` whose zero sets converge in the sense of Kuratowski to a closed set `Z₀`:
  `|α i 0|² → 1` uniformly on compact sets disjoint from `Z₀`
  (`TauCeti.SeibergWitten.tendstoUniformlyOn_norm_sq_of_isKuratowskiLimit_setOf_eq_zero`); for
  `0 ≤ σ < 1` the sets `{|α i 0|² ≤ σ}` converge to `Z₀` as well
  (`TauCeti.SeibergWitten.isKuratowskiLimit_setOf_norm_sq_le`); limits of points with
  `|α i 0|² ≤ σ` lie on `Z₀`
  (`TauCeti.SeibergWitten.mem_of_isKuratowskiLimit_setOf_eq_zero_of_tendsto`); and the supports
  of the cutoff currents eventually miss every compact set disjoint from `Z₀`
  (`TauCeti.SeibergWitten.`
  `eventually_disjoint_tsupport_cutoffCurrent_of_isKuratowskiLimit_setOf_eq_zero`).

The uniform hypotheses are those of the two inputs, required of every member and at every point:
the large-parameter equations, a bound on the forcing, bounds on the derivatives of every order of
the fields blown up by `h i` about every centre, Taubes's coarse bounds and the projected
Weitzenböck inequality for `|α|²`, and Taubes's quadratic bound on the defect energy of balls. As in
the other files on the zero set, these analytic inputs are hypotheses here.

## Main results

* `TauCeti.SeibergWitten.exists_pos_forall_forall_le_norm_sq_of_forall_mem_ball_ne_zero`: the
  canonical-line coefficient is bounded below at distance `ϱ h` from its zeros, uniformly.
* `TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le`: Taubes's zero
  localization at every threshold `σ < 1`, with constants uniform over the family.
* `TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp`: Taubes's off-zero
  bound, with constants uniform over the family.
* `TauCeti.SeibergWitten.tendstoUniformlyOn_norm_sq_of_isKuratowskiLimit_setOf_eq_zero`,
  `TauCeti.SeibergWitten.isKuratowskiLimit_setOf_norm_sq_le`: the vacuum on compact sets away from
  the limit `Z₀` of the zero sets, and the convergence of the regions of small modulus to `Z₀`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Propositions 4.2 and 4.4).
-/

public section

open CliffordAlgebra Filter InnerProductSpace Laplacian Metric Module MeasureTheory Set
open scoped Gradient Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance instFiniteDimensionalRealUniformLocalization : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The oriented four-space is nontrivial. -/
local instance instNontrivialUniformLocalization : Nontrivial V :=
  Module.nontrivial_of_finrank_eq_succ (R := ℝ) (Fact.out : finrank ℝ V = 3 + 1)

/-- At the length scale `h = (2 r)^(-1/2)` of the parameter `r`, `h √r √2 = 1`. -/
private theorem mul_sqrt_mul_sqrt_two_eq_one {h r : ℝ} (hh : 0 < h) (hr : h ^ 2 * r = 1 / 2) :
    h * √r * √2 = 1 := by
  have hr₀ : 0 < r := by nlinarith [sq_nonneg h, pow_pos hh 2]
  refine (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hr₀.le, Real.sq_sqrt zero_le_two]
  linarith

/-- At the length scale `h = (2 r)^(-1/2)` of the parameter `r`, a distance `c / √r` is `c √2 h`. -/
private theorem div_sqrt_eq_mul_sqrt_two_mul {h r : ℝ} (hh : 0 < h) (hr : h ^ 2 * r = 1 / 2)
    (c : ℝ) : c / √r = c * √2 * h := by
  have hr₀ : 0 < r := by nlinarith [sq_nonneg h, pow_pos hh 2]
  rw [div_eq_iff (by positivity)]
  linear_combination -c * mul_sqrt_mul_sqrt_two_eq_one hh hr

/-- Along a filter on which `r → ∞`, the length scales `h = (2 r)^(-1/2)` tend to zero. -/
private theorem tendsto_nhds_zero_of_sq_mul_eq {I : Type*} {l : Filter I} {h r : I → ℝ}
    (hh : ∀ i, 0 < h i) (hr : ∀ i, h i ^ 2 * r i = 1 / 2) (hrl : Tendsto r l atTop) :
    Tendsto h l (𝓝 0) := by
  have hsq : Tendsto (fun i ↦ h i ^ 2) l (𝓝 0) := by
    have hlim := (tendsto_inv_atTop_zero.comp hrl).const_mul (1 / 2 : ℝ)
    rw [mul_zero] at hlim
    refine hlim.congr fun i ↦ ?_
    have hri : 0 < r i := pos_of_mul_pos_right (by rw [hr i]; norm_num) (pow_pos (hh i) 2).le
    rw [Function.comp_apply, eq_comm, eq_mul_inv_iff_mul_eq₀ hri.ne', hr i]
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun i ↦ Real.sqrt_sq (hh i).le

/-- Since `max (1 - |α|²) 0 ≤ 1`, Taubes's bound `|β|² ≤ (C / r) max (1 - |α|²) 0 + C / r²` gives
`|β|² ≤ C / r + C / r²`. -/
private theorem sq_le_div_add_div_sq {a b C h r : ℝ} (hh : 0 < h) (hr : h ^ 2 * r = 1 / 2)
    (hC : 0 ≤ C) (hβ : b ^ 2 ≤ C / r * max (1 - a ^ 2) 0 + C / r ^ 2) :
    b ^ 2 ≤ C / r + C / r ^ 2 := by
  have hr₀ : 0 < r := pos_of_mul_pos_right (by rw [hr]; norm_num) (pow_pos hh 2).le
  refine hβ.trans (add_le_add_left (mul_le_of_le_one_right (div_nonneg hC hr₀.le)
    (max_le ?_ zero_le_one)) _)
  linarith [sq_nonneg a]

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {w : Fin 2 → positiveHalfSpinors o ρ}
  (hw : cliffordProjection o ρ J.kahlerForm (w 0) = w 0) (hw₁ : ‖w 0‖ = 1)

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ in
/-- **The canonical-line coefficient is bounded below away from its zeros, uniformly.** Let `e`
be a positively oriented unitary frame of `V`, `J e₀ = e₁` and `J e₂ = e₃`, and let `w 0 = u₀` be a
unit spinor of the canonical line and `w 1 = u₁` any spinor. Let `(b i, ∑ⱼ αᵢⱼ wⱼ)`, `i ∈ I`, be
smooth fields on `V` at parameters `r i`, with `h i > 0` and `h i ^ 2 * r i = 1 / 2`. Suppose that
every member

* solves the large-parameter equations with symplectic form `ω = J.kahlerForm` and forcing `η i`
  everywhere, the forcings being bounded by one constant;
* has its fields blown up by `h i` about every centre `x` bounded in every order on every ball,
  with bounds depending only on the order and the radius;
* satisfies `|α i 1|² ≤ C / r i + C / r i ^ 2`, as Taubes's coarse bound on `β` gives;
* satisfies Taubes's quadratic bound `E_(r i)(B_σ(x)) ≤ C σ²` on the defect energy for
  `c₀ / √(r i) ≤ σ ≤ σ₀`, about every centre `x`.

Then for every `ϱ > 0` there are `θ > 0` and `r₀` such that, whenever `r i ≥ r₀` and `α i 0` has no
zero within distance `ϱ h i` of `x`, `|α i 0 (x)|² ≥ θ`. -/
theorem exists_pos_forall_forall_le_norm_sq_of_forall_mem_ball_ne_zero [MeasurableSpace V]
    [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {I : Type*}
    {h r : I → ℝ} {b : I → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : I → Fin 2 → V → ℂ}
    {η : I → V → ⋀[ℝ]^2 V} {C c₀ σ₀ ϱ : ℝ}
    (hh : ∀ i, 0 < h i) (hr : ∀ i, h i ^ 2 * r i = 1 / 2)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hα : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (α i j))
    (hD : ∀ i y, ∑ k, ∑ j, covariantDeriv (b i) (α i j) y (e k) • ρ (ι Q (e k)) (w j : W) = 0)
    (hF : ∀ i y,
      (alternatingFormEquiv V 2).symm (-extDeriv (b i) y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b i) y)) =
        (r i / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√(r i) : ℝ) : ℂ) • ∑ j, α i j y • w j) : ⋀[ℝ]^2 V) - η i y)
    (hη : ∃ K, ∀ i y, ‖η i y‖ ≤ K)
    (hFb : ∀ m R, ∃ A, ∀ i x, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h i • b i (x + h i • z)) z‖ ≤ A)
    (hcov : ∀ m R, ∃ C, ∀ i j x, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h i • b i (x + h i • z))
        (fun z ↦ α i j (x + h i • z)) m z‖ ≤ C)
    (hβ : ∀ i y, ‖α i 1 y‖ ^ 2 ≤ C / r i + C / r i ^ 2)
    (hC : 0 ≤ C) (hσ₀ : 0 < σ₀)
    (hbound : ∀ i x σ, c₀ / √(r i) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r i) (α i 0) (α i 1) (closedBall x σ) ≤ ENNReal.ofReal (C * σ ^ 2))
    (hϱ : 0 < ϱ) :
    ∃ θ > 0, ∃ r₀, ∀ i, r₀ ≤ r i → ∀ x, (∀ y ∈ ball x (ϱ * h i), α i 0 y ≠ 0) →
      θ ≤ ‖α i 0 x‖ ^ 2 := by
  by_contra! H
  -- For each `n` there is a solution at parameter at least `n` and a point `x n` away from the
  -- zeros of its coefficient at which `|α|² < 1 / (n + 1)`.
  choose i hri x hzero hlt using fun n : ℕ ↦ H (1 / (n + 1)) (by positivity) n
  have hrt : Tendsto (fun n ↦ r (i n)) atTop atTop :=
    tendsto_atTop_mono hri tendsto_natCast_atTop_atTop
  have hr₀ : ∀ᶠ n in atTop, 0 < r (i n) := hrt.eventually_gt_atTop 0
  have hinv : Tendsto (fun n ↦ (r (i n))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hrt
  -- The blown-up forcing `h² η = η / (2 r)` tends to zero, since `η` is bounded.
  obtain ⟨K, hK⟩ := hη
  have hηlim (y : V) :
      Tendsto (fun n ↦ h (i n) ^ 2 • η (i n) (x n + h (i n) • y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((hinv.const_mul (K / 2)).trans (by simp))
    filter_upwards [hr₀] with n hn
    have hh2 : h (i n) ^ 2 = 1 / 2 * (r (i n))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hn.ne', hr]
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), hh2]
    nlinarith [hK (i n) (x n + h (i n) • y), inv_pos.2 hn,
      norm_nonneg (η (i n) (x n + h (i n) • y))]
  -- The bound `|β|² ≤ C / r + C / r²` makes the blown-up `β` tend to zero.
  have hβlim (z : V) : Tendsto (fun n ↦ ‖α (i n) 1 (x n + h (i n) • z)‖) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ √(C / r (i n) + C / r (i n) ^ 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using ((hinv.const_mul C).add ((hinv.pow 2).const_mul C)).sqrt
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ Real.le_sqrt_of_sq_le (hβ (i n) _)) hlim
  obtain ⟨θ, hθ, hev⟩ := exists_pos_eventually_le_norm_sq_of_ne_zero hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁
    (μ := μ) (h := h ∘ i) (r := r ∘ i) (x := x) (b := b ∘ i) (α := α ∘ i) (η := η ∘ i)
    (fun n ↦ hh (i n)) (fun n ↦ hr (i n)) hrt (fun n ↦ hb (i n)) (fun n j ↦ hα (i n) j)
    (fun y ↦ .of_forall fun n ↦ hD (i n) _) (fun y ↦ .of_forall fun n ↦ hF (i n) _) hηlim
    (fun m R ↦ (hFb m R).imp fun _ hA n ↦ hA (i n) (x n))
    (fun m R ↦ (hcov m R).imp fun _ hC n j ↦ hC (i n) j (x n)) hβlim hC hσ₀
    (.of_forall fun n ↦ hbound (i n) (x n)) hϱ (.of_forall hzero)
  -- Along the sequence, `|α (x n)|²` is both at least `θ` and below `1 / (n + 1)`.
  obtain ⟨n, hn, hn'⟩ := (hev.and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hθ))).exists
  exact (hn.trans_lt ((hlt n).trans hn')).false

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ in
/-- **Taubes's zero localization at every threshold, uniformly over a family.** Consider a family
of fields satisfying the hypotheses of
`exists_pos_forall_forall_le_norm_sq_of_forall_mem_ball_ne_zero`, with `C ≥ 1`, together with
functions `da i`, `db i`, `q i` standing for `|∇_a α|`, `|∇β|` and `|∂bar_a α|`, such that at
every point, with `a = |α i 0|` and `b = |α i 1|`:

* the projected Weitzenböck inequality
  `-C a (db + a + b) ≤ -Δ(a²) / 2 + da² + (r / 4)(a² + b² - 1) a²` holds;
* the gradient inequality `2 a² ((1 - ε) da² - (2 + 18 / ε) q²) ≤ |∇(a²)|²` holds for every
  `ε > 0`, as `TauCeti.SeibergWitten.two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq` gives;
* Taubes's coarse bounds `b² ≤ (C / r) max (1 - a²) 0 + C / r²`,
  `da² + r db² ≤ C r max (1 - a²) 0 + C`, `a² ≤ 1 + C / r` and `q² ≤ C` hold.

Then for every `σ < 1` there are `K > 0` and `r₀` such that, whenever `r i ≥ r₀`, every point `x`
with `|α i 0 (x)|² ≤ σ` lies within distance `K h i` of a zero of `α i 0`. -/
theorem exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le [MeasurableSpace V]
    [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {I : Type*}
    {h r : I → ℝ} {b : I → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : I → Fin 2 → V → ℂ}
    {η : I → V → ⋀[ℝ]^2 V} {da db q : I → V → ℝ} {C c₀ σ₀ σ : ℝ}
    (hh : ∀ i, 0 < h i) (hr : ∀ i, h i ^ 2 * r i = 1 / 2)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hα : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (α i j))
    (hD : ∀ i y, ∑ k, ∑ j, covariantDeriv (b i) (α i j) y (e k) • ρ (ι Q (e k)) (w j : W) = 0)
    (hF : ∀ i y,
      (alternatingFormEquiv V 2).symm (-extDeriv (b i) y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b i) y)) =
        (r i / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√(r i) : ℝ) : ℂ) • ∑ j, α i j y • w j) : ⋀[ℝ]^2 V) - η i y)
    (hη : ∃ K, ∀ i y, ‖η i y‖ ≤ K)
    (hFb : ∀ m R, ∃ A, ∀ i x, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h i • b i (x + h i • z)) z‖ ≤ A)
    (hcov : ∀ m R, ∃ C, ∀ i j x, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h i • b i (x + h i • z))
        (fun z ↦ α i j (x + h i • z)) m z‖ ≤ C)
    (hW : ∀ i y, -(C * ‖α i 0 y‖ * (db i y + ‖α i 0 y‖ + ‖α i 1 y‖)) ≤
      -Δ (fun y ↦ ‖α i 0 y‖ ^ 2) y / 2 + da i y ^ 2 +
        r i / 4 * (‖α i 0 y‖ ^ 2 + ‖α i 1 y‖ ^ 2 - 1) * ‖α i 0 y‖ ^ 2)
    (hG : ∀ i y, ∀ ε > 0, 2 * ‖α i 0 y‖ ^ 2 * ((1 - ε) * da i y ^ 2 -
      (2 + 18 / ε) * q i y ^ 2) ≤ ‖∇ (fun y ↦ ‖α i 0 y‖ ^ 2) y‖ ^ 2)
    (hβ : ∀ i y, ‖α i 1 y‖ ^ 2 ≤ C / r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C / r i ^ 2)
    (hgrad : ∀ i y, da i y ^ 2 + r i * db i y ^ 2 ≤ C * r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C)
    (hup : ∀ i y, ‖α i 0 y‖ ^ 2 ≤ 1 + C / r i) (hq : ∀ i y, q i y ^ 2 ≤ C)
    (hC : 1 ≤ C) (hσ₀ : 0 < σ₀)
    (hbound : ∀ i x σ, c₀ / √(r i) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r i) (α i 0) (α i 1) (closedBall x σ) ≤ ENNReal.ofReal (C * σ ^ 2))
    (hσ : σ < 1) :
    ∃ K r₀, 0 < K ∧ ∀ i, r₀ ≤ r i → ∀ x, ‖α i 0 x‖ ^ 2 ≤ σ →
      ∃ z, α i 0 z = 0 ∧ dist x z ≤ K * h i := by
  obtain ⟨θ, hθ, r₁, hlow⟩ := exists_pos_forall_forall_le_norm_sq_of_forall_mem_ball_ne_zero hkl he
    h₀ h₂₃ hQ h₂ hρ hw hw₁ (μ := μ) hh hr hb hα hD hF hη hFb hcov
    (fun i y ↦ sq_le_div_add_div_sq (hh i) (hr i) (zero_le_one.trans hC) (hβ i y))
    (zero_le_one.trans hC) hσ₀ hbound one_pos
  -- The decay of the vacuum defect upgrades the lower bound at the threshold `min θ 1` to
  -- localization at the threshold `σ`, at distance `K / √r`.
  obtain ⟨K, r₂, hK, -, hloc⟩ := exists_forall_exists_dist_le_div_sqrt_of_sq_le (E := V) C
    (min θ 1) (1 / √2) hC (lt_min hθ one_pos) (min_le_right _ _) hσ
  refine ⟨K * √2, max r₁ r₂, by positivity, fun i hi x hx ↦ ?_⟩
  obtain ⟨z, hz, hdist⟩ := hloc (a := fun y ↦ ‖α i 0 y‖) (b := fun y ↦ ‖α i 1 y‖) (da := da i)
    (db := db i) (q := q i) (Z := {z | α i 0 z = 0}) (x := x) (le_of_max_le_right hi)
    (fun y _ hy ↦ (min_le_left _ _).trans (hlow i (le_of_max_le_left hi) y fun y' hy' h0 ↦ by
      have := hy y' h0
      rw [div_sqrt_eq_mul_sqrt_two_mul (hh i) (hr i), div_mul_cancel₀ _ (by positivity),
        dist_comm] at this
      exact (mem_ball.1 hy').not_ge this))
    (fun y _ ↦ ((hα i 0).norm_sq ℝ).contDiffAt.of_le (by simp)) (fun y _ ↦ hW i y)
    (fun y _ ↦ hG i y _ (by positivity)) (fun y _ ↦ hβ i y) (fun y _ ↦ hgrad i y)
    (fun y _ ↦ hup i y) (fun y _ ↦ hq i y) hx
  exact ⟨z, hz, hdist.trans_eq (div_sqrt_eq_mul_sqrt_two_mul (hh i) (hr i) K)⟩

/-! ### The off-zero bound and the limits of the zero sets -/

section OffZero

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {I : Type*}
  {h r : I → ℝ} {b : I → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : I → Fin 2 → V → ℂ}
  {η : I → V → ⋀[ℝ]^2 V} {da db q : I → V → ℝ} {C c₀ σ₀ : ℝ}
  (hh : ∀ i, 0 < h i) (hr : ∀ i, h i ^ 2 * r i = 1 / 2)
  (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hα : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (α i j))
  (hD : ∀ i y, ∑ k, ∑ j, covariantDeriv (b i) (α i j) y (e k) • ρ (ι Q (e k)) (w j : W) = 0)
  (hF : ∀ i y,
    (alternatingFormEquiv V 2).symm (-extDeriv (b i) y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b i) y)) =
      (r i / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
        (((√(r i) : ℝ) : ℂ) • ∑ j, α i j y • w j) : ⋀[ℝ]^2 V) - η i y)
  (hη : ∃ K, ∀ i y, ‖η i y‖ ≤ K)
  (hFb : ∀ m R, ∃ A, ∀ i x, ∀ z ∈ ball (0 : V) R,
    ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h i • b i (x + h i • z)) z‖ ≤ A)
  (hcov : ∀ m R, ∃ C, ∀ i j x, ∀ z ∈ ball (0 : V) R,
    ‖iteratedCovariantDeriv (fun z ↦ h i • b i (x + h i • z))
      (fun z ↦ α i j (x + h i • z)) m z‖ ≤ C)
  (hW : ∀ i y, -(C * ‖α i 0 y‖ * (db i y + ‖α i 0 y‖ + ‖α i 1 y‖)) ≤
    -Δ (fun y ↦ ‖α i 0 y‖ ^ 2) y / 2 + da i y ^ 2 +
      r i / 4 * (‖α i 0 y‖ ^ 2 + ‖α i 1 y‖ ^ 2 - 1) * ‖α i 0 y‖ ^ 2)
  (hG : ∀ i y, ∀ ε > 0, 2 * ‖α i 0 y‖ ^ 2 * ((1 - ε) * da i y ^ 2 -
    (2 + 18 / ε) * q i y ^ 2) ≤ ‖∇ (fun y ↦ ‖α i 0 y‖ ^ 2) y‖ ^ 2)
  (hβ : ∀ i y, ‖α i 1 y‖ ^ 2 ≤ C / r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C / r i ^ 2)
  (hgrad : ∀ i y, da i y ^ 2 + r i * db i y ^ 2 ≤ C * r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C)
  (hup : ∀ i y, ‖α i 0 y‖ ^ 2 ≤ 1 + C / r i) (hq : ∀ i y, q i y ^ 2 ≤ C)
  (hC : 1 ≤ C) (hσ₀ : 0 < σ₀)
  (hbound : ∀ i x σ, c₀ / √(r i) ≤ σ → σ ≤ σ₀ →
    defectMeasure μ (r i) (α i 0) (α i 1) (closedBall x σ) ≤ ENNReal.ofReal (C * σ ^ 2))

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hh hr hb hα hD hF hη hFb hcov hW hG hβ hgrad hup hq hC hσ₀
  hbound

/-- **Taubes's off-zero bound, uniformly over a family.** Under the hypotheses of
`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le`, there are constants
`D ≥ 0`, `c > 0` and `r₀` such that for every member with `r i ≥ r₀`, every point `x` and every
radius `R ≥ 2 h i` such that `α i 0` has no zero within distance less than `R` of `x`,

`max (1 - |α i 0 (x)|²) 0 ≤ D / r i + D exp (-c R / h i)`.

This is the off-zero bound taken as a hypothesis in
`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Localization` and
`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Limit`, without the term `(D / r) max (1 - |α|²) 0`,
with `c₀ = 2` and constants depending only on the bounds of the family. -/
theorem exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp :
    ∃ D c r₀, 0 ≤ D ∧ 0 < c ∧ ∀ i, r₀ ≤ r i → ∀ x R, 2 * h i ≤ R →
      (∀ z, α i 0 z = 0 → R ≤ dist x z) →
      max (1 - ‖α i 0 x‖ ^ 2) 0 ≤ D / r i + D * Real.exp (-(c * R / h i)) := by
  -- The lower bound `|α|² ≥ θ` at distance `h` from the zeros, with `θ ≤ 1`.
  obtain ⟨θ, hθ, r₁, hlow⟩ := exists_pos_forall_forall_le_norm_sq_of_forall_mem_ball_ne_zero hkl he
    h₀ h₂₃ hQ h₂ hρ hw hw₁ (μ := μ) hh hr hb hα hD hF hη hFb hcov
    (fun i y ↦ sq_le_div_add_div_sq (hh i) (hr i) (zero_le_one.trans hC) (hβ i y))
    (zero_le_one.trans hC) hσ₀ hbound one_pos
  set θ' := min θ 1
  have hθ' : 0 < θ' := lt_min hθ one_pos
  have hθ'1 : θ' ≤ 1 := min_le_right _ _
  have hlog : 0 ≤ Real.log θ'⁻¹ := Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hθ', hθ'1⟩)
  set D := 1216 * C ^ 2 / θ' ^ 3 + 2 * Real.log θ'⁻¹ * Real.exp (2 * finrank ℝ V / 3)
  have hD₁ : 0 ≤ 1216 * C ^ 2 / θ' ^ 3 := by positivity
  have hD₂ : 0 ≤ 2 * Real.log θ'⁻¹ * Real.exp (2 * finrank ℝ V / 3) := by positivity
  refine ⟨D, √θ' / (8 * √2), max r₁ 1, add_nonneg hD₁ hD₂, by positivity,
    fun i hi x R hR hZ ↦ ?_⟩
  have hri : 1 ≤ r i := le_of_max_le_right hi
  have hr₀ : 0 < r i := one_pos.trans_le hri
  -- The decay of the vacuum defect on the ball of radius `R` about `x`, which misses the zeros.
  have hoff := one_sub_sq_le_div_add_mul_exp_of_forall_le_dist (a := fun y ↦ ‖α i 0 y‖)
    (b := fun y ↦ ‖α i 1 y‖) (da := da i) (db := db i) (q := q i) (Z := {z | α i 0 z = 0})
    hri (by linarith [hh i]) hR hC hθ' hθ'1 hZ
    (fun y _ hy ↦ (min_le_left _ _).trans (hlow i (le_of_max_le_left hi) y fun y' hy' h0 ↦
      (mem_ball.1 hy').not_ge (by rw [one_mul, dist_comm]; exact hy y' h0)))
    (fun y _ ↦ ((hα i 0).norm_sq ℝ).contDiffAt.of_le (by simp)) (fun y _ ↦ hW i y)
    (fun y _ ↦ hG i y _ (by positivity)) (fun y _ ↦ hβ i y) (fun y _ ↦ hgrad i y)
    (fun y _ ↦ hup i y) (fun y _ ↦ hq i y)
  -- At the length scale `h = (2 r)^(-1/2)`, the rate `√(θ r) R / 8` is `c R / h`.
  have hrate : √(θ' * r i) * R / 8 = √θ' / (8 * √2) * R / h i := by
    have hsr : √(r i) = (h i * √2)⁻¹ := eq_inv_of_mul_eq_one_left (by
      linear_combination mul_sqrt_mul_sqrt_two_eq_one (hh i) (hr i))
    rw [Real.sqrt_mul hθ'.le, hsr]
    ring
  rw [hrate, ← div_div] at hoff
  refine max_le (hoff.trans (add_le_add
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD₂) hr₀.le)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD₁) (Real.exp_pos _).le)))
    (add_nonneg (div_nonneg (add_nonneg hD₁ hD₂) hr₀.le)
      (mul_nonneg (add_nonneg hD₁ hD₂) (Real.exp_pos _).le))

/-- Along a filter on which `r → ∞`, the off-zero bound of
`exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp` eventually holds in the form taken as a
hypothesis in `TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Limit`, with `c₀ = 2`. -/
private theorem exists_eventually_max_one_sub_norm_sq_le {l : Filter I}
    (hrl : Tendsto r l atTop) :
    ∃ D c, 0 < c ∧ ∀ᶠ i in l, ∀ x R, 2 * h i ≤ R → (∀ z ∈ {z | α i 0 z = 0}, R ≤ dist x z) →
      max (1 - ‖α i 0 x‖ ^ 2) 0 ≤
        D / r i * max (1 - ‖α i 0 x‖ ^ 2) 0 + D / r i + D * Real.exp (-(c * R / h i)) := by
  obtain ⟨D, c, r₀, hD, hc, hoff⟩ := exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp hkl he
    h₀ h₂₃ hQ h₂ hρ hw hw₁ hh hr hb hα hD hF hη hFb hcov hW hG hβ hgrad hup hq hC hσ₀ hbound
  refine ⟨D, c, hc, ?_⟩
  filter_upwards [hrl.eventually_ge_atTop (max r₀ 1)] with i hi x R hR hZ
  have hr₀ : 0 < r i := one_pos.trans_le (le_of_max_le_right hi)
  have := hoff i (le_of_max_le_left hi) x R hR hZ
  nlinarith [mul_nonneg (div_nonneg hD hr₀.le) (le_max_right (1 - ‖α i 0 x‖ ^ 2) 0)]

/-- **The vacuum on compact sets away from the limit of the zero sets.** Under the hypotheses of
`exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp`, let `r i → ∞` along a filter `l` and let
the zero sets of `α i 0` converge to `Z₀` in the sense of Kuratowski. Then `|α i 0|² → 1`
uniformly on every compact set `K` disjoint from `Z₀`. -/
theorem tendstoUniformlyOn_norm_sq_of_isKuratowskiLimit_setOf_eq_zero {l : Filter I}
    (hrl : Tendsto r l atTop) {Z₀ : Set V}
    (hZ : IsKuratowskiLimit l (fun i ↦ {z | α i 0 z = 0}) Z₀) {K : Set V} (hK : IsCompact K)
    (hKZ : Disjoint K Z₀) :
    TendstoUniformlyOn (fun i x ↦ ‖α i 0 x‖ ^ 2) (fun _ ↦ 1) l K := by
  obtain ⟨D, c, hc, hoff⟩ := exists_eventually_max_one_sub_norm_sq_le hkl he h₀ h₂₃ hQ h₂ hρ hw
    hw₁ hh hr hb hα hD hF hη hFb hcov hW hG hβ hgrad hup hq hC hσ₀ hbound hrl
  exact tendstoUniformlyOn_of_isKuratowskiLimit D c 2 C hc hrl
    (tendsto_nhds_zero_of_sq_mul_eq hh hr hrl) hZ hK hKZ (.of_forall hh)
    (hoff.mono fun i hi x _ ↦ hi x) (.of_forall fun i x _ ↦ hup i x)

/-- **The regions of small modulus converge to the limit of the zero sets.** Under the hypotheses
of `exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp`, let `r i → ∞` along a filter `l` and let
the zero sets of `α i 0` converge to `Z₀` in the sense of Kuratowski. Then for every
`0 ≤ σ < 1` the sublevel sets `{x | |α i 0 (x)|² ≤ σ}` also converge to `Z₀`. -/
theorem isKuratowskiLimit_setOf_norm_sq_le {l : Filter I} (hrl : Tendsto r l atTop)
    {Z₀ : Set V} (hZ : IsKuratowskiLimit l (fun i ↦ {z | α i 0 z = 0}) Z₀) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) :
    IsKuratowskiLimit l (fun i ↦ {x | ‖α i 0 x‖ ^ 2 ≤ σ}) Z₀ := by
  obtain ⟨D, c, hc, hoff⟩ := exists_eventually_max_one_sub_norm_sq_le hkl he h₀ h₂₃ hQ h₂ hρ hw
    hw₁ hh hr hb hα hD hF hη hFb hcov hW hG hβ hgrad hup hq hC hσ₀ hbound hrl
  refine isKuratowskiLimit_setOf_le D c 2 hc hσ1 hrl (tendsto_nhds_zero_of_sq_mul_eq hh hr hrl) hZ
    (.of_forall hh) (.of_forall fun i z hz ↦ ?_) (hoff.mono fun i hi x _ ↦ hi x)
  have hz : α i 0 z = 0 := hz
  simpa [hz] using hσ0

/-- **Limits of points of small modulus lie on the limit of the zero sets.** Under the hypotheses
of `exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp`, let `r i → ∞` along a nontrivial filter
`l` and let the zero sets of `α i 0` converge to `Z₀` in the sense of Kuratowski. If points
`y i → x` satisfy eventually `|α i 0 (y i)|² ≤ σ` for a fixed `σ < 1`, then `x ∈ Z₀`. -/
theorem mem_of_isKuratowskiLimit_setOf_eq_zero_of_tendsto {l : Filter I} [l.NeBot]
    (hrl : Tendsto r l atTop) {Z₀ : Set V}
    (hZ : IsKuratowskiLimit l (fun i ↦ {z | α i 0 z = 0}) Z₀) {σ : ℝ} (hσ1 : σ < 1) {y : I → V}
    {x : V} (hyx : Tendsto y l (𝓝 x)) (hys : ∀ᶠ i in l, ‖α i 0 (y i)‖ ^ 2 ≤ σ) :
    x ∈ Z₀ := by
  obtain ⟨D, c, hc, hoff⟩ := exists_eventually_max_one_sub_norm_sq_le hkl he h₀ h₂₃ hQ h₂ hρ hw
    hw₁ hh hr hb hα hD hF hη hFb hcov hW hG hβ hgrad hup hq hC hσ₀ hbound hrl
  exact mem_of_isKuratowskiLimit_of_tendsto (s := fun i x ↦ ‖α i 0 x‖ ^ 2) D c 2 hc hσ1 hrl
    (tendsto_nhds_zero_of_sq_mul_eq hh hr hrl) hZ (.of_forall hh) hyx hys
    (hoff.mono fun i hi ↦ hi (y i))

/-- **The cutoff currents concentrate at the limit of the zero sets.** Under the hypotheses of
`exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp`, let `r i → ∞` along a filter `l` and let
the zero sets of `α i 0` converge to `Z₀` in the sense of Kuratowski. For a cutoff `χ` equal to one
above a threshold `0 ≤ σ < 1`, the supports of the cutoff currents
`Θ i = i F_{a i} + d(χ(|α i 0|²) τ i)` eventually miss every compact set disjoint from `Z₀`. -/
theorem eventually_disjoint_tsupport_cutoffCurrent_of_isKuratowskiLimit_setOf_eq_zero
    {l : Filter I} (hrl : Tendsto r l atTop) {Z₀ : Set V}
    (hZ : IsKuratowskiLimit l (fun i ↦ {z | α i 0 z = 0}) Z₀) {χ : ℝ → ℝ} {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) (hχ : EqOn χ 1 (Ioi σ)) {K : Set V} (hK : IsCompact K) (hKZ : Disjoint K Z₀) :
    ∀ᶠ i in l, Disjoint K (tsupport (cutoffCurrent χ (b i) (α i 0))) := by
  obtain ⟨D, c, hc, hoff⟩ := exists_eventually_max_one_sub_norm_sq_le hkl he h₀ h₂₃ hQ h₂ hρ hw
    hw₁ hh hr hb hα hD hF hη hFb hcov hW hG hβ hgrad hup hq hC hσ₀ hbound hrl
  refine eventually_disjoint_tsupport_cutoffCurrent D c 2 hc (fun i ↦ (hα i 0).of_le (by simp))
    hσ0 hσ1 hχ hrl (tendsto_nhds_zero_of_sq_mul_eq hh hr hrl) hZ hK hKZ (.of_forall hh)
    (hoff.mono fun i hi x _ ↦ ?_)
  simpa only [← Complex.sq_norm] using hi x

end OffZero

end TauCeti.SeibergWitten

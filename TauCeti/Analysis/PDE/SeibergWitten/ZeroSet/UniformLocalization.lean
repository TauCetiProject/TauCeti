/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.DecayLocalization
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

/-- At the length scale `h = (2 r)^(-1/2)` of the parameter `r`, a distance `c / √r` is `c √2 h`. -/
private theorem div_sqrt_eq_mul_sqrt_two_mul {h r : ℝ} (hh : 0 < h) (hr : h ^ 2 * r = 1 / 2)
    (c : ℝ) : c / √r = c * √2 * h := by
  have hr₀ : 0 < r := by nlinarith [sq_nonneg h, pow_pos hh 2]
  have hhr : h * √r * √2 = 1 := by
    refine (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hr₀.le, Real.sq_sqrt zero_le_two]
    linarith
  rw [div_eq_iff (by positivity)]
  linear_combination -c * hhr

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
  -- Since `max (1 - |α|²) 0 ≤ 1`, Taubes's bound on `β` gives `|β|² ≤ C / r + C / r²`.
  have hβ' (i : I) (y : V) : ‖α i 1 y‖ ^ 2 ≤ C / r i + C / r i ^ 2 := by
    have hri : 0 < r i := pos_of_mul_pos_right (by rw [hr i]; norm_num) (pow_pos (hh i) 2).le
    refine (hβ i y).trans (add_le_add_left (mul_le_of_le_one_right
      (div_nonneg (zero_le_one.trans hC) hri.le) (max_le ?_ zero_le_one)) _)
    linarith [sq_nonneg ‖α i 0 y‖]
  obtain ⟨θ, hθ, r₁, hlow⟩ := exists_pos_forall_forall_le_norm_sq_of_forall_mem_ball_ne_zero hkl he
    h₀ h₂₃ hQ h₂ hρ hw hw₁ (μ := μ) hh hr hb hα hD hF hη hFb hcov hβ' (zero_le_one.trans hC) hσ₀
    hbound one_pos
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

end TauCeti.SeibergWitten

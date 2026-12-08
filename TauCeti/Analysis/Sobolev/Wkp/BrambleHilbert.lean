/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
public import TauCeti.Analysis.Sobolev.Wkp.Remainder
import TauCeti.Analysis.Convex.Star

/-!
# The Bramble–Hilbert lemma

Let `Ω ⊆ ℝⁿ` be a bounded open set that is star-convex about every point of a ball of radius
`ρ > 0`, with `diam Ω ≤ γ ρ`, and let `Q^m u` be the averaged Taylor polynomial of degree `m` of
`u ∈ W^{m+1,p}(Ω)`, taken against the normalized bump of that ball. For `1 ≤ p ≤ ∞` and every
`j ≤ m`, the **Bramble–Hilbert lemma** bounds the Sobolev seminorms of the error,

`|u - Q^m u|_{j,p} ≤ n^j (4γ)^n / (m+1-j)! · (diam Ω)^{m+1-j} · |u|_{m+1,p}`,

while `|u - Q^m u|_{m+1,p} = |u|_{m+1,p}`
(`TauCeti.Wkp.seminorm_sub_averagedTaylorPolynomialL`). The constant depends only on `n`, `j`,
`m` and the chunkiness bound `γ`, not on `p` or on the size of `Ω`. Summing the seminorms
bounds the full `W^{m+1,p}` norm of the error by a multiple of `|u|_{m+1,p}`.

Each scalar component of the order-`j` weak derivative of `u - Q^m u` along an orthonormal
basis is the order-zero error, for the averaged Taylor polynomial of degree `m - j`, of the
corresponding iterated directional derivative of `u`, because directional derivatives commute
with averaged Taylor polynomials. The order-zero estimate
`TauCeti.Wkp.norm_value_sub_averagedTaylorPolynomialL_ballBump_le` then bounds each component.

## Main results

* `TauCeti.Wkp.seminorm_sub_averagedTaylorPolynomialL_ballBump_le`: the estimate above.
* `TauCeti.Wkp.norm_sub_averagedTaylorPolynomialL_ballBump_le`: the corresponding bound for the
  `W^{m+1,p}` norm of `u - Q^m u`.
* `TauCeti.Wkp.exists_bramble_hilbert`: for a fixed measure and exponent `1 ≤ p ≤ ∞`, a
  polynomial of degree at most `m` approximates `u` in every seminorm of order `j ≤ m + 1`, with a
  constant that, given `m` and `γ`, is the same for every domain, ball and `u`.
* `TauCeti.Wkp.le_mul_seminorm_of_le_mul_norm_of_add_eq`,
  `TauCeti.Wkp.le_opNorm_mul_seminorm`, `TauCeti.Wkp.le_opNorm₂_mul_seminorm_mul_seminorm`: the
  functional forms. A function bounded by a multiple of the norm and invariant under adding
  polynomials of degree at most `m`, in particular the norm of a bounded linear map vanishing on
  those polynomials, is bounded by a multiple of `|u|_{m+1,p}`; a bounded bilinear map vanishing
  on polynomials in each argument is bounded by a multiple of the product of the top seminorms.

## References

* J. H. Bramble and S. R. Hilbert, *Estimation of linear functionals on Sobolev spaces with
  application to Fourier transforms and spline interpolation*, SIAM J. Numer. Anal. 7 (1970),
  112–124.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer (2008), Lemma 4.3.8.
* P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, North-Holland (1978),
  Theorem 4.1.3.
-/

public section

noncomputable section

namespace TauCeti.Wkp

open _root_.MeasureTheory Set Metric TopologicalSpace
open scoped ENNReal Nat

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {x₀ : EuclideanSpace ℝ ι}
  {ρ γ : ℝ}

omit [μ.IsAddHaarMeasure] in
/-- On a nonempty domain star-convex about every point of the ball, the normalized bump of the
ball is supported in the domain. -/
private theorem tsupport_normed_ballBump_subset (hρ : 0 < ρ)
    (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι))) :
    tsupport ((ballBump x₀ hρ).normed μ) ⊆ Ω :=
  (tsupport_normed_ballBump_subset_ball μ x₀ hρ).trans
    (Set.Nonempty.subset_of_forall_starConvex hne hstar)

/-- Differentiating the error of the averaged Taylor polynomial of degree `d + j` along `j`
directions gives the order-zero error of degree `d` of the differentiated function, which the
order-zero estimate bounds by the top seminorm of `u` times the product of the direction norms. -/
private theorem norm_value_iteratedLineDerivL_sub_averagedTaylorPolynomialL_ballBump_le
    [Nonempty ι] (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) {d j : ℕ}
    (h : Fin j → EuclideanSpace ℝ ι) (u : Wkp μ Ω p (d + 1 + j)) :
    ‖value (d + 1) (iteratedLineDerivL (d + 1) j h
      (u - averagedTaylorPolynomialL hb (d + 1 + j) (d + j) ((ballBump x₀ hρ).normed μ)
        ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u))‖ ≤
      (4 * γ) ^ Fintype.card ι / ((d + 1)! : ℝ) * diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (d + 1) *
        ((∏ r, ‖h r‖) * seminorm (d + 1 + j) (d + 1 + j) le_rfl u) := by
  have hγ : 0 ≤ γ := nonneg_of_mul_nonneg_left (diam_nonneg.trans hdiam) hρ
  rw [map_sub, iteratedLineDerivL_averagedTaylorPolynomialL hb
    (ballBump x₀ hρ).hasCompactSupport_normed (tsupport_normed_ballBump_subset hρ hne hstar)
    (d + 1)]
  refine (norm_value_sub_averagedTaylorPolynomialL_ballBump_le hb hρ hstar hdiam _).trans ?_
  gcongr
  rw [← seminorm_succ_self_apply d le_rfl]
  exact seminorm_iteratedLineDerivL_le le_rfl j h u

/-- The Bramble–Hilbert estimate with the degree written as `d + j`. -/
private theorem seminorm_sub_averagedTaylorPolynomialL_ballBump_le_aux [Nonempty ι]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) (d : ℕ) :
    ∀ (j : ℕ) (u : Wkp μ Ω p (d + 1 + j)),
      seminorm (d + 1 + j) j (Nat.le_add_left j (d + 1))
          (u - averagedTaylorPolynomialL hb (d + 1 + j) (d + j) ((ballBump x₀ hρ).normed μ)
            ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u) ≤
        Fintype.card ι ^ j * ((4 * γ) ^ Fintype.card ι / ((d + 1)! : ℝ) *
          diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (d + 1)) *
            seminorm (d + 1 + j) (d + 1 + j) le_rfl u
  | 0, u => by
    -- At `j = 0` the orders `d + 1 + 0` and `d + 0` reduce to `d + 1` and `d` by `Nat.add_zero`,
    -- which holds by definition, so `key` closes the goal without a cast.
    have key := norm_value_iteratedLineDerivL_sub_averagedTaylorPolynomialL_ballBump_le hb hne
      hρ hstar hdiam Fin.elim0 u
    rw [iteratedLineDerivL_zero, ContinuousLinearMap.id_apply, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul] at key
    rw [seminorm_zero_apply, pow_zero, one_mul]
    exact key
  | i + 1, u => by
    set b := EuclideanSpace.basisFun ι ℝ
    set w := u - averagedTaylorPolynomialL hb (d + 1 + (i + 1)) (d + (i + 1))
      ((ballBump x₀ hρ).normed μ) ((ballBump x₀ hρ).contDiff_normed)
      ((ballBump x₀ hρ).hasCompactSupport_normed) u
    rw [seminorm_succ_apply]
    refine (norm_iteratedGradient_le_sum_norm_iteratedLineDerivZeroL i b _).trans ?_
    calc
      _ = ∑ r : Fin (i + 1) → ι,
            ‖value (d + 1) (iteratedLineDerivL (d + 1) (i + 1) (b ∘ r) w)‖ := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [value_iteratedLineDerivL_eq_iteratedLineDerivZeroL]
      _ ≤ ∑ r : Fin (i + 1) → ι, (4 * γ) ^ Fintype.card ι / ((d + 1)! : ℝ) *
            diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (d + 1) *
              ((∏ l, ‖(b ∘ r) l‖) * seminorm (d + 1 + (i + 1)) (d + 1 + (i + 1)) le_rfl u) :=
        Finset.sum_le_sum fun r _ ↦
          norm_value_iteratedLineDerivL_sub_averagedTaylorPolynomialL_ballBump_le hb hne hρ hstar
            hdiam (b ∘ r) u
      _ = _ := by
        simp only [Function.comp_apply, b.orthonormal.1, Finset.prod_const_one, one_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        ring

/-- In dimension zero, the averaged Taylor polynomial against the normalized bump of a ball
reproduces every Sobolev class on a nonempty domain star-convex about the ball, since every
function on a point is constant. -/
private theorem averagedTaylorPolynomialL_ballBump_eq_self_of_isEmpty [IsEmpty ι]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι))) {k m : ℕ}
    (u : Wkp μ Ω p k) :
    averagedTaylorPolynomialL hb k m ((ballBump x₀ hρ).normed μ)
      ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u = u := by
  refine averagedTaylorPolynomialL_eq_self_of_mem_polynomialClasses hb _ _
    (tsupport_normed_ballBump_subset hρ hne hstar) (ballBump x₀ hρ).integral_normed ?_
  obtain ⟨x, -⟩ := hne
  rw [mem_polynomialClasses_iff]
  exact ⟨fun _ ↦ value k u x, const_mem_polynomialsDegLE ι m _,
    ae_of_all _ fun y ↦ congrArg (value k u) (Subsingleton.elim y x)⟩

/-- **The Bramble–Hilbert lemma** (Brenner–Scott, Lemma 4.3.8). Let `Ω ⊆ ℝⁿ` be bounded and
star-convex about every point of a ball of radius `ρ > 0`, with `diam Ω ≤ γ ρ`, and let `Q^m u`
be the averaged Taylor polynomial of degree `m` of `u ∈ W^{m+1,p}(Ω)` against the normalized bump
of that ball, for `1 ≤ p ≤ ∞`. Then for every `j ≤ m`,
`|u - Q^m u|_{j,p} ≤ n^j (4γ)^n / (m+1-j)! · (diam Ω)^{m+1-j} · |u|_{m+1,p}`. -/
theorem seminorm_sub_averagedTaylorPolynomialL_ballBump_le
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) {j m : ℕ} (hj : j ≤ m)
    (u : Wkp μ Ω p (m + 1)) :
    seminorm (m + 1) j (hj.trans m.le_succ)
        (u - averagedTaylorPolynomialL hb (m + 1) m ((ballBump x₀ hρ).normed μ)
          ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u) ≤
      Fintype.card ι ^ j * (4 * γ) ^ Fintype.card ι / ((m + 1 - j)! : ℝ) *
        diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1 - j) * seminorm (m + 1) (m + 1) le_rfl u := by
  have hγ : 0 ≤ γ := nonneg_of_mul_nonneg_left (diam_nonneg.trans hdiam) hρ
  rcases (Ω : Set (EuclideanSpace ℝ ι)).eq_empty_or_nonempty with hempty | hne
  · have := subsingleton_of_eq_empty (mu := μ) (p := p) (m + 1) hempty
    rw [Subsingleton.elim (u - _) 0, map_zero]
    positivity
  cases isEmpty_or_nonempty ι
  · rw [averagedTaylorPolynomialL_ballBump_eq_self_of_isEmpty hb hne hρ hstar, sub_self, map_zero]
    positivity
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hle : d + 1 + j ≤ d + j + 1 := by omega
  have key := seminorm_sub_averagedTaylorPolynomialL_ballBump_le_aux hb hne hρ hstar hdiam d j
    (toOrderL hle u)
  rw [← toOrderL_averagedTaylorPolynomialL, ← map_sub, seminorm_toOrderL, seminorm_toOrderL] at key
  have htop : seminorm (d + j + 1) (d + 1 + j) (le_rfl.trans hle) u =
      seminorm (d + j + 1) (d + j + 1) le_rfl u := by
    congr 2
    omega
  rw [show d + j + 1 - j = d + 1 by omega]
  refine key.trans_eq ?_
  rw [htop]
  ring

/-- **The Bramble–Hilbert lemma for the full norm.** Under the hypotheses of
`TauCeti.Wkp.seminorm_sub_averagedTaylorPolynomialL_ballBump_le`, the `W^{m+1,p}` norm of
`u - Q^m u` is at most `√2 · (1 + ∑_{j ≤ m} c_j²)^{1/2} · |u|_{m+1,p}`, where
`c_j = n^j (4γ)^n / (m+1-j)! · (diam Ω)^{m+1-j}`. -/
theorem norm_sub_averagedTaylorPolynomialL_ballBump_le
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) {m : ℕ} (u : Wkp μ Ω p (m + 1)) :
    ‖u - averagedTaylorPolynomialL hb (m + 1) m ((ballBump x₀ hρ).normed μ)
        ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u‖ ≤
      √2 * √(1 + ∑ j : Fin (m + 1), (Fintype.card ι ^ (j : ℕ) * (4 * γ) ^ Fintype.card ι /
        ((m + 1 - j)! : ℝ) * diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1 - j)) ^ 2) *
        seminorm (m + 1) (m + 1) le_rfl u := by
  set w := u - averagedTaylorPolynomialL hb (m + 1) m ((ballBump x₀ hρ).normed μ)
    ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u
  set t := seminorm (m + 1) (m + 1) le_rfl u
  have hsum : ∑ j : Fin (m + 2), seminorm (m + 1) j j.is_le w ^ 2 ≤
      (1 + ∑ j : Fin (m + 1), (Fintype.card ι ^ (j : ℕ) * (4 * γ) ^ Fintype.card ι /
        ((m + 1 - j)! : ℝ) * diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1 - j)) ^ 2) * t ^ 2 := by
    have htop : seminorm (m + 1) (m + 1) le_rfl w = t :=
      seminorm_sub_averagedTaylorPolynomialL hb m.lt_succ_self le_rfl _ _ _ u
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, htop]
    rw [add_mul, one_mul, add_comm (t ^ 2), Finset.sum_mul]
    gcongr with j
    rw [← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg _ _)
      (seminorm_sub_averagedTaylorPolynomialL_ballBump_le hb hρ hstar hdiam
        (Nat.lt_succ_iff.mp j.isLt) u) 2
  calc
    ‖w‖ ≤ √2 * √(∑ j : Fin (m + 2), seminorm (m + 1) j j.is_le w ^ 2) := norm_le_sqrt_two_mul _ w
    _ ≤ _ := by
      grw [hsum]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (apply_nonneg _ _), mul_assoc]

/-- **Polynomial approximation in `W^{m+1,p}`.** Under the hypotheses of
`TauCeti.Wkp.seminorm_sub_averagedTaylorPolynomialL_ballBump_le`, the distance from `u` to the
polynomial classes of degree at most `m` is at most
`√2 · (1 + ∑_{j ≤ m} c_j²)^{1/2} · |u|_{m+1,p}`, where
`c_j = n^j (4γ)^n / (m+1-j)! · (diam Ω)^{m+1-j}`. -/
theorem infDist_polynomialClasses_le
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) {m : ℕ} (u : Wkp μ Ω p (m + 1)) :
    infDist u ((polynomialClasses (m + 1) m : Submodule ℝ (Wkp μ Ω p (m + 1))) :
      Set (Wkp μ Ω p (m + 1))) ≤
      √2 * √(1 + ∑ j : Fin (m + 1), (Fintype.card ι ^ (j : ℕ) * (4 * γ) ^ Fintype.card ι /
        ((m + 1 - j)! : ℝ) * diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1 - j)) ^ 2) *
        seminorm (m + 1) (m + 1) le_rfl u :=
  (infDist_le_dist_of_mem (averagedTaylorPolynomialL_mem_polynomialClasses hb _ _ _ u)).trans
    ((dist_eq_norm _ _).trans_le
      (norm_sub_averagedTaylorPolynomialL_ballBump_le hb hρ hstar hdiam u))

/-- **The Bramble–Hilbert lemma, uniform form.** Fix an additive Haar measure `μ` and an exponent
`1 ≤ p ≤ ∞`. For a degree `m` and a chunkiness bound `γ` there is a nonnegative constant `C` such
that, on every bounded domain `Ω ⊆ ℝⁿ` star-convex about every point of some ball of radius
`ρ > 0` with
`diam Ω ≤ γ ρ`, every `u ∈ W^{m+1,p}(Ω)` has a polynomial `q` of degree at most `m` with
`|u - q|_{j,p} ≤ C (diam Ω)^{m+1-j} |u|_{m+1,p}` for every `j ≤ m + 1`; `C` does not depend on `Ω`,
the ball or `u`. The explicit constants of
`TauCeti.Wkp.seminorm_sub_averagedTaylorPolynomialL_ballBump_le` depend only on `n`, `m`, `j`
and `γ`. -/
theorem exists_bramble_hilbert (m : ℕ) (γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ ι)) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)) → 0 < ρ →
      (∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι))) →
      diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ →
      ∀ u : Wkp μ Ω p (m + 1), ∃ q ∈ polynomialsDegLE ι m, ∃ w : Wkp μ Ω p (m + 1),
        (value (m + 1) w : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω]
          (fun x ↦ value (m + 1) u x - q x) ∧
        ∀ (j : ℕ) (hj : j ≤ m + 1), seminorm (m + 1) j hj w ≤
          C * diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1 - j) *
            seminorm (m + 1) (m + 1) le_rfl u := by
  refine ⟨max ((Fintype.card ι + 1) ^ m * (4 * γ) ^ Fintype.card ι) 1,
    zero_le_one.trans (le_max_right _ _),
    fun Ω x₀ ρ hb hρ hstar hdiam u ↦ ?_⟩
  have hγ : 0 ≤ γ := nonneg_of_mul_nonneg_left (diam_nonneg.trans hdiam) hρ
  refine ⟨_, (averagedTaylorPolynomialLp (μ.restrict Ω) p m ((ballBump x₀ hρ).normed μ)
    ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed)
    (value (m + 1) u)).property,
    u - averagedTaylorPolynomialL hb (m + 1) m ((ballBump x₀ hρ).normed μ)
      ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u,
    ?_, fun j hj ↦ ?_⟩
  · filter_upwards [value_sub_ae (m + 1) u _,
      value_averagedTaylorPolynomialL_ae hb (m + 1) m _ _ _ u] with x h₁ h₂
    rw [h₁, Pi.sub_apply, h₂]
  · by_cases hjm : j ≤ m
    · refine (seminorm_sub_averagedTaylorPolynomialL_ballBump_le hb hρ hstar hdiam hjm u).trans ?_
      have hc : (Fintype.card ι : ℝ) ^ j * (4 * γ) ^ Fintype.card ι /
          ((m + 1 - j)! : ℝ) ≤ (Fintype.card ι + 1) ^ m * (4 * γ) ^ Fintype.card ι := by
        refine (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans ?_
        gcongr
        exact (pow_le_pow_left₀ (by positivity) (by linarith) j).trans
          (pow_le_pow_right₀ (by linarith) hjm)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc.trans (le_max_left _ _))
        (pow_nonneg diam_nonneg _)) (apply_nonneg _ _)
    · have heq : j = m + 1 := by omega
      subst j
      rw [seminorm_sub_averagedTaylorPolynomialL hb m.lt_succ_self le_rfl _ _ _ u]
      simpa only [Nat.sub_self, pow_zero, mul_one] using
        le_mul_of_one_le_left (apply_nonneg (seminorm (m + 1) (m + 1) le_rfl) u)
          (le_max_right ((Fintype.card ι + 1) ^ m * (4 * γ) ^ Fintype.card ι) 1)

/-! ### Functional forms -/

/-- **The Bramble–Hilbert lemma for invariant functions.** Under the hypotheses of
`TauCeti.Wkp.seminorm_sub_averagedTaylorPolynomialL_ballBump_le`, let `ℓ` be a real function on
`W^{m+1,p}(Ω)` with `ℓ v ≤ M ‖v‖` for every `v`, where `0 ≤ M`, that is unchanged by adding a
polynomial class of degree at most `m`. Then `ℓ u ≤ M · C_BH · |u|_{m+1,p}`, where
`C_BH = √2 · (1 + ∑_{j ≤ m} c_j²)^{1/2}` and `c_j = n^j (4γ)^n / (m+1-j)! · (diam Ω)^{m+1-j}`.
Neither subadditivity nor homogeneity of `ℓ` is needed; a sublinear functional such as `‖f ·‖`
for a bounded linear map `f` vanishing on the polynomial classes
(`TauCeti.Wkp.le_opNorm_mul_seminorm`, Bramble–Hilbert's Theorem 2) is a special case. -/
theorem le_mul_seminorm_of_le_mul_norm_of_add_eq
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) {m : ℕ}
    {ℓ : Wkp μ Ω p (m + 1) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hℓ : ∀ v, ℓ v ≤ M * ‖v‖)
    (hadd : ∀ v, ∀ r ∈ polynomialClasses (m + 1) m, ℓ (v + r) = ℓ v) (u : Wkp μ Ω p (m + 1)) :
    ℓ u ≤ M * (√2 * √(1 + ∑ j : Fin (m + 1), (Fintype.card ι ^ (j : ℕ) *
        (4 * γ) ^ Fintype.card ι / ((m + 1 - j)! : ℝ) *
        diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1 - j)) ^ 2)) *
      seminorm (m + 1) (m + 1) le_rfl u := by
  set Q : Wkp μ Ω p (m + 1) →L[ℝ] Wkp μ Ω p (m + 1) :=
    averagedTaylorPolynomialL hb (m + 1) m ((ballBump x₀ hρ).normed μ)
      ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed)
  calc
    ℓ u = ℓ (u - Q u + Q u) := by rw [sub_add_cancel]
    _ = ℓ (u - Q u) := hadd _ _ (averagedTaylorPolynomialL_mem_polynomialClasses hb _ _ _ u)
    _ ≤ M * ‖u - Q u‖ := hℓ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_sub_averagedTaylorPolynomialL_ballBump_le hb hρ hstar
        hdiam u) hM

/-- **The Bramble–Hilbert lemma for bounded linear maps** (Bramble–Hilbert, Theorem 2). Under the
hypotheses of `TauCeti.Wkp.seminorm_sub_averagedTaylorPolynomialL_ballBump_le`, a bounded linear
map `f` on `W^{m+1,p}(Ω)` that vanishes on the polynomial classes of degree at most `m` satisfies
`‖f u‖ ≤ ‖f‖ · C_BH · |u|_{m+1,p}`, where `C_BH = √2 · (1 + ∑_{j ≤ m} c_j²)^{1/2}` and
`c_j = n^j (4γ)^n / (m+1-j)! · (diam Ω)^{m+1-j}`. -/
theorem le_opNorm_mul_seminorm {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) {m : ℕ}
    (f : Wkp μ Ω p (m + 1) →L[ℝ] F) (hf : ∀ r ∈ polynomialClasses (m + 1) m, f r = 0)
    (u : Wkp μ Ω p (m + 1)) :
    ‖f u‖ ≤ ‖f‖ * (√2 * √(1 + ∑ j : Fin (m + 1), (Fintype.card ι ^ (j : ℕ) *
        (4 * γ) ^ Fintype.card ι / ((m + 1 - j)! : ℝ) *
        diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1 - j)) ^ 2)) *
      seminorm (m + 1) (m + 1) le_rfl u :=
  le_mul_seminorm_of_le_mul_norm_of_add_eq (ℓ := fun v ↦ ‖f v‖) hb hρ hstar hdiam
    (norm_nonneg f) f.le_opNorm (fun v r hr ↦ by rw [map_add, hf r hr, add_zero]) u

/-- **The Bramble–Hilbert lemma for bounded bilinear maps** (Ciarlet, Theorem 4.1.3). Under the
hypotheses of `TauCeti.Wkp.seminorm_sub_averagedTaylorPolynomialL_ballBump_le`, let `B` be a
bounded bilinear map on `W^{m+1,p}(Ω) × W^{l+1,q}(Ω)` with `B r = 0` for every polynomial class
`r` of degree at most `m` and `B u s = 0` for every polynomial class `s` of degree at most `l`.
Then `‖B u v‖ ≤ ‖B‖ · C_BH(m) · C_BH(l) · |u|_{m+1,p} · |v|_{l+1,q}`, with `C_BH(m)` the
constant of `TauCeti.Wkp.le_opNorm_mul_seminorm`. -/
theorem le_opNorm₂_mul_seminorm_mul_seminorm {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) {m l : ℕ}
    (B : Wkp μ Ω p (m + 1) →L[ℝ] Wkp μ Ω q (l + 1) →L[ℝ] F)
    (hBl : ∀ r ∈ polynomialClasses (m + 1) m, B r = 0)
    (hBr : ∀ u, ∀ s ∈ polynomialClasses (l + 1) l, B u s = 0)
    (u : Wkp μ Ω p (m + 1)) (v : Wkp μ Ω q (l + 1)) :
    ‖B u v‖ ≤ ‖B‖ * (√2 * √(1 + ∑ j : Fin (m + 1), (Fintype.card ι ^ (j : ℕ) *
        (4 * γ) ^ Fintype.card ι / ((m + 1 - j)! : ℝ) *
        diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1 - j)) ^ 2)) *
      (√2 * √(1 + ∑ j : Fin (l + 1), (Fintype.card ι ^ (j : ℕ) *
        (4 * γ) ^ Fintype.card ι / ((l + 1 - j)! : ℝ) *
        diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (l + 1 - j)) ^ 2)) *
      seminorm (m + 1) (m + 1) le_rfl u * seminorm (l + 1) (l + 1) le_rfl v := by
  have hv := le_opNorm_mul_seminorm hb hρ hstar hdiam (B u) (hBr u) v
  have hu := le_opNorm_mul_seminorm hb hρ hstar hdiam B hBl u
  rw [mul_assoc] at hv
  refine (hv.trans (mul_le_mul_of_nonneg_right hu ?_)).trans_eq (by ring)
  exact mul_nonneg (by positivity) (apply_nonneg _ _)

end TauCeti.Wkp

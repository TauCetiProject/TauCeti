/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.OrnsteinUhlenbeck
public import TauCeti.Probability.Malliavin.Wick.Exponential
public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L2
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.Probability.HasLaw
import TauCeti.Probability.OrnsteinUhlenbeck.Mehler

/-!
# Mehler's formula on Wiener space, positivity and `Lᵖ` contraction

Let `W` be an isonormal Gaussian process on a real inner product space `H`. The Ornstein–Uhlenbeck
semigroup `P_t F = ∑ₙ e⁻ⁿᵗ Jₙ F` (`TauCeti.ouSemigroup`) is defined on the chaos expansion. This
file computes it on cylinder functionals: for a finite orthonormal family `k` and a function `f`
which is square integrable for the standard Gaussian law `γ` of `ℝⁿ`, Mehler's formula

`P_t f(W(k)) = ∫ f(e⁻ᵗ W(k) + √(1 - e⁻²ᵗ) y) dγ(y)`, `t ≥ 0`,

says that `P_t` acts as the semigroup of the Ornstein–Uhlenbeck kernels on `ℝⁿ`
(`TauCeti.Probability.ouSemigroup`). It follows that `P_t`, `t ≥ 0`, preserves nonnegativity and
does not increase any `Lᵖ` norm, `1 ≤ p ≤ ∞`.

## Main results

* `TauCeti.IsIsonormal.chaosProj_toL2_wickExp` and
  `TauCeti.IsIsonormal.ouSemigroup_toL2_wickExp`: the chaos components of a Wick exponential, and
  `P_t` maps the Wick exponential of `h` to that of `e⁻ᵗ h`.
* `TauCeti.IsIsonormal.eq_of_forall_inner_toL2_wickExp_eq`: a square-integrable functional of `W`
  is determined by its inner products with the Wick exponentials.
* `TauCeti.IsIsonormal.hasLaw_wVec`: the coordinates of `W` along a finite orthonormal family have
  the standard Gaussian law.
* `TauCeti.IsIsonormal.ouSemigroup_cylinder`: **Mehler's formula** on cylinder functionals;
  `TauCeti.IsIsonormal.ouSemigroup_toL2_comp_wVec` states it with the semigroup on `ℝⁿ`.
* `TauCeti.IsIsonormal.chaosProj_toL2_condExp` and
  `TauCeti.IsIsonormal.ouSemigroup_toL2_condExp`: `Jₙ F` and `P_t F` depend only on the conditional
  expectation of `F` given `W`.
* `TauCeti.IsIsonormal.lipschitzWith_ouSemigroup`: `P_t` is `1`-Lipschitz on `L²(P)`.
* `TauCeti.IsIsonormal.exists_orthonormal_eLpNorm_sub_condExp_lt`: a square-integrable functional
  of `W` is approximated in `L²(P)` by its conditional expectations given finitely many orthonormal
  coordinates.
* `TauCeti.IsIsonormal.ae_nonneg_ouSemigroup`: `P_t` preserves nonnegativity.
* `TauCeti.IsIsonormal.eLpNorm_ouSemigroup_le`: `‖P_t F‖_p ≤ ‖F‖_p` for `1 ≤ p ≤ ∞`.

## Implementation notes

Mehler's formula is usually checked on products of Hermite polynomials. Here it is checked on Wick
exponentials: on `ℝⁿ` both semigroups are symmetric and map the Wick exponential of `u` to that of
`e⁻ᵗ u`, and Wick exponentials are total. The formula on `Ω` follows because pulling back along
`(W k₁, …, W kₙ)` maps chaoses to chaoses.

For positivity and the contraction, `F` is approximated by its conditional expectations given
finitely many coordinates. These are cylinder functionals, they are nonnegative when `F` is, and
their `Lᵖ` norms are at most that of `F` for every `p ≥ 1`, so no truncation is needed when `p > 2`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, (1.67), p. 55
  (Mehler's formula and positivity).
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Theorem 2.8.2, p. 46, and Proposition 2.8.6, p. 47.
* V. I. Bogachev, *Gaussian Measures*, American Mathematical Society, 1998, Theorem 2.9.1, p. 78.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace TauCeti

variable {Ω H ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

namespace IsIsonormal

/-! ### Wick exponentials -/

/-- The chaos component of order `n` of the Wick exponential `exp (W h - ‖h‖² / 2)` is
`:W(h)ⁿ: / n!`. -/
theorem chaosProj_toL2_wickExp (hW : IsIsonormal W P) (n : ℕ) (h : H) :
    chaosProj W P n (toL2 P (wickExp W h)) = (n ! : ℝ)⁻¹ • toL2 P (wickPower W n h) := by
  have hmem (m : ℕ) : (m ! : ℝ)⁻¹ • toL2 P (wickPower W m h) ∈ wienerChaos W P m :=
    Submodule.smul_mem _ _ (toL2_wickPower_mem_wienerChaos W P m h)
  have hs := (hW.hasSum_toL2_wickPower_div_factorial h).mapL (chaosProj W P n)
  simp only [← wickExp_def] at hs
  rw [← chaosProj_eq_self_iff.2 (hmem n)]
  exact hs.unique (hasSum_single n fun m hm ↦
    hW.chaosProj_apply_eq_zero_of_ne_of_mem_wienerChaos hm.symm (hmem m))

/-- **The Ornstein–Uhlenbeck semigroup on Wick exponentials.** `P_t` maps the Wick exponential of
`h` to that of `e⁻ᵗ h`, for every real `t`. -/
theorem ouSemigroup_toL2_wickExp (hW : IsIsonormal W P) (t : ℝ) (h : H) :
    ouSemigroup W P t (toL2 P (wickExp W h)) = toL2 P (wickExp W (Real.exp (-t) • h)) := by
  have hs := (hW.hasSum_toL2_wickPower_div_factorial (Real.exp (-t) • h)).tsum_eq
  simp only [← wickExp_def] at hs
  rw [ouSemigroup_def, ← hs]
  refine tsum_congr fun n ↦ ?_
  have hpow : toL2 P (wickPower W n (Real.exp (-t) • h)) =
      Real.exp (-(n * t)) • toL2 P (wickPower W n h) := by
    rw [← toL2_smul, toL2_congr_ae (hW.wickPower_smul_ae_eq n (Real.exp (-t)) h),
      ← Real.exp_natCast_mul, mul_neg]
    simp only [Pi.smul_def, smul_eq_mul]
  rw [hW.chaosProj_toL2_wickExp, hpow, smul_comm]

/-! ### Orthonormal coordinates -/

section Coordinates

variable [Fintype ι]

/-- Along a finite orthonormal family `k`, the vector `(W (k i))ᵢ` has the standard Gaussian law. -/
theorem hasLaw_wVec (hW : IsIsonormal W P) {k : ι → H} (hk : Orthonormal ℝ k) :
    HasLaw (wVec W k) (stdGaussian (EuclideanSpace ℝ ι)) P := by
  have h : wVec W k = fun ω ↦ WithLp.toLp 2 fun i ↦ W (k i) ω := by
    ext ω i
    simp
  rw [h]
  exact (HasLaw.mk (by fun_prop) map_pi_eq_stdGaussian).fun_comp (hW.hasLaw_pi hk)

/-- Along an orthonormal family, the Wick powers of the coordinates of `ℝⁿ` pull back to Wick
powers of `W`. -/
private theorem wickPower_inner_wVec_ae_eq (hW : IsIsonormal W P) {k : ι → H}
    (hk : Orthonormal ℝ k) (n : ℕ) (u : EuclideanSpace ℝ ι) :
    (fun ω ↦ wickPower (fun v x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫) n u (wVec W k ω)) =ᵐ[P]
      wickPower W n (∑ i, u i • k i) := by
  have hnorm : ‖∑ i, u i • k i‖ = ‖u‖ := by
    rw [norm_eq_sqrt_real_inner, hk.inner_sum, EuclideanSpace.norm_eq]
    simp [sq]
  filter_upwards [hW.inner_wVec_ae_eq k u] with ω hω
  rw [wickPower_eq_mul_hermite, wickPower_eq_mul_hermite, hω, hnorm]

end Coordinates

/-- **Wick exponentials are total.** Two square-integrable functionals of `W` with the same inner
products with all Wick exponentials are equal. -/
theorem eq_of_forall_inner_toL2_wickExp_eq (hW : IsIsonormal W P) {F G : Lp ℝ 2 P}
    (hF : F ∈ gaussianL2 W P) (hG : G ∈ gaussianL2 W P)
    (h : ∀ u, ⟪F, toL2 P (wickExp W u)⟫ = ⟪G, toL2 P (wickExp W u)⟫) : F = G := by
  have hexp (u : H) := hW.memLp_exp u (p := 2) ENNReal.ofNat_ne_top
  refine sub_eq_zero.1 <| Lp.eq_zero_iff_ae_eq_zero.2 <|
    hW.ae_eq_zero_of_forall_integral_mul_exp_eq_zero (mem_gaussianL2_iff.1 (sub_mem hF hG))
      (fun u ↦ (Lp.memLp _).integrable_mul (hexp u)) fun u ↦ ?_
  -- `exp (W u)` is a multiple of the Wick exponential of `u`.
  have hzero : ⟪F - G, toL2 P fun ω ↦ Real.exp (W u ω)⟫ = 0 := by
    have hu := h u
    rw [← sub_eq_zero, ← inner_sub_left, wickExp_eq_smul, toL2_smul, inner_smul_right] at hu
    exact (mul_eq_zero.1 hu).resolve_left (Real.exp_ne_zero _)
  rw [← hzero, ← Lp.toL2_coeFn (F - G), (Lp.memLp _).inner_toL2 (hexp u), Lp.toL2_coeFn]
  simp only [Real.inner_apply]

section Cylinder

variable [Fintype ι]

/-- For the coordinates of `ℝⁿ` under the standard Gaussian law, the chaos semigroup is the
semigroup of the Ornstein–Uhlenbeck kernels. -/
private theorem ouSemigroup_inner_toL2 {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι))) {t : ℝ} (ht : 0 ≤ t) :
    ouSemigroup (fun v x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫) (stdGaussian (EuclideanSpace ℝ ι)) t
        (toL2 (stdGaussian (EuclideanSpace ℝ ι)) f) =
      toL2 (stdGaussian (EuclideanSpace ℝ ι)) (Probability.ouSemigroup t f) := by
  have hW := isIsonormal_inner_stdGaussian (E := EuclideanSpace ℝ ι)
  have hexp (u : EuclideanSpace ℝ ι) := hW.memLp_wickExp u (p := 2) ENNReal.ofNat_ne_top
  have hQ := Probability.memLp_ouSemigroup ht one_le_two hf
  refine hW.eq_of_forall_inner_toL2_wickExp_eq (hW.ouSemigroup_mem_gaussianL2 t _)
    (gaussianL2_inner (stdGaussian (EuclideanSpace ℝ ι)) ▸ Submodule.mem_top) fun u ↦ ?_
  -- Both semigroups are symmetric and act in the same way on the Wick exponential of `u`.
  have hu : Probability.ouSemigroup t (wickExp (fun v x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫) u) =
      wickExp (fun v x ↦ ⟪v, x⟫) (Real.exp (-t) • u) := by
    have hle : 0 ≤ 1 - Real.exp (-2 * t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
    have hone : (fun x : EuclideanSpace ℝ ι ↦ Real.exp ⟪u, x⟫) =
        fun x ↦ Real.exp (1 * ⟪u, x⟫) := by simp only [one_mul]
    ext x
    rw [wickExp_eq_smul, Probability.ouSemigroup_smul, Pi.smul_apply, hone,
      Probability.ouSemigroup_exp_mul_inner, wickExp_def, max_eq_left hle, smul_eq_mul,
      ← Real.exp_add, real_inner_smul_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_pow, Real.exp_neg_sq]
    ring_nf
  rw [hW.inner_ouSemigroup_left_eq_right ht, hW.ouSemigroup_toL2_wickExp, hf.inner_toL2 (hexp _),
    hQ.inner_toL2 (hexp u), ← hu]
  simp only [Real.inner_apply]
  rw [Probability.integral_mul_ouSemigroup_comm ht hf (hexp u)]
  simp only [mul_comm]

/-- Along an orthonormal family, pulling back a function of the coordinates of `ℝⁿ` commutes with
the chaos semigroups. -/
private theorem ouSemigroup_compMeasurePreserving (hW : IsIsonormal W P) {k : ι → H}
    (hk : Orthonormal ℝ k) {t : ℝ} (ht : 0 ≤ t)
    (g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    ouSemigroup W P t (Lp.compMeasurePreservingₗᵢ ℝ (wVec W k)
        ((hW.hasLaw_wVec hk).measurePreserving (hW.measurable_wVec k)) g) =
      Lp.compMeasurePreservingₗᵢ ℝ (wVec W k)
        ((hW.hasLaw_wVec hk).measurePreserving (hW.measurable_wVec k))
        (ouSemigroup (fun v x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫) (stdGaussian _) t g) := by
  have hV := (hW.hasLaw_wVec hk).measurePreserving (hW.measurable_wVec k)
  set K : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι)) →ₗᵢ[ℝ] Lp ℝ 2 P :=
    Lp.compMeasurePreservingₗᵢ ℝ (wVec W k) hV
  set W' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ := fun v x ↦ ⟪v, x⟫
  have hW' : IsIsonormal W' (stdGaussian _) := isIsonormal_inner_stdGaussian
  -- `K` maps each chaos of `ℝⁿ` into the chaos of `W` of the same order.
  have hchaos (n : ℕ) (g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
      K (chaosProj W' (stdGaussian _) n g) ∈ wienerChaos W P n := by
    refine wienerChaos_le (K := (wienerChaos W P n).comap K.toLinearMap)
      ((isClosed_wienerChaos W P n).preimage K.continuous) (fun u ↦ ?_)
      (chaosProj_apply_mem W' _ n g)
    have hw := hW'.memLp_wickPower n u (p := 2) ENNReal.ofNat_ne_top
    have hKw : K (toL2 _ (wickPower W' n u)) = toL2 P (wickPower W n (∑ i, u i • k i)) := by
      rw [← toL2_congr_ae (hW.wickPower_inner_wVec_ae_eq hk n u)]
      exact hw.compMeasurePreserving_toL2 hV
    rw [Submodule.mem_comap]
    exact hKw ▸ toL2_wickPower_mem_wienerChaos W P n _
  have hsum (g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
      HasSum (fun n ↦ K (chaosProj W' (stdGaussian _) n g)) (K g) :=
    (hW'.hasSum_chaosProj (gaussianL2_inner (stdGaussian (EuclideanSpace ℝ ι)) ▸
      Submodule.mem_top)).mapL K.toContinuousLinearMap
  have hproj (n : ℕ) (g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
      chaosProj W P n (K g) = K (chaosProj W' (stdGaussian _) n g) := by
    refine ((hsum g).mapL (chaosProj W P n)).unique ?_
    convert hasSum_single n fun m hm ↦ ?_ using 1
    · exact (chaosProj_eq_self_iff.2 (hchaos n g)).symm
    · exact hW.chaosProj_apply_eq_zero_of_ne_of_mem_wienerChaos (Ne.symm hm) (hchaos m g)
  refine hW.eq_of_forall_chaosProj_eq (hW.ouSemigroup_mem_gaussianL2 t _)
    ((hsum _).mem (isClosed_gaussianL2 hW.isonormalSigma_le) fun n ↦
      wienerChaos_le_gaussianL2 hW.isonormalSigma_le n (hchaos n _)) fun n ↦ ?_
  rw [hW.chaosProj_ouSemigroup ht, hproj, hproj, hW'.chaosProj_ouSemigroup ht, map_smul]

/-- **Mehler's formula on cylinder functionals, in terms of the semigroup on `ℝⁿ`.** For a finite
orthonormal family `k`, a function `f` in `L²` of the standard Gaussian law and `t ≥ 0`, `P_t` maps
the functional `f (W k₁, …, W kₙ)` to `(Q_t f) (W k₁, …, W kₙ)`, where `Q_t` is the
Ornstein–Uhlenbeck semigroup `TauCeti.Probability.ouSemigroup` on `ℝⁿ`. -/
theorem ouSemigroup_toL2_comp_wVec (hW : IsIsonormal W P) {k : ι → H} (hk : Orthonormal ℝ k)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι))) {t : ℝ}
    (ht : 0 ≤ t) :
    ouSemigroup W P t (toL2 P fun ω ↦ f (wVec W k ω)) =
      toL2 P fun ω ↦ Probability.ouSemigroup t f (wVec W k ω) := by
  have hV := (hW.hasLaw_wVec hk).measurePreserving (hW.measurable_wVec k)
  have hK {g : EuclideanSpace ℝ ι → ℝ} (hg : MemLp g 2 (stdGaussian (EuclideanSpace ℝ ι))) :
      Lp.compMeasurePreservingₗᵢ ℝ (wVec W k) hV (toL2 _ g) = toL2 P fun ω ↦ g (wVec W k ω) :=
    hg.compMeasurePreserving_toL2 hV
  rw [← hK hf, hW.ouSemigroup_compMeasurePreserving hk ht, ouSemigroup_inner_toL2 hf ht,
    hK (Probability.memLp_ouSemigroup ht one_le_two hf)]

/-- **Mehler's formula on cylinder functionals.** For a finite orthonormal family `k`, a function
`f` in `L²` of the standard Gaussian law `γ` and `t ≥ 0`,
`P_t f(W(k)) = ∫ f(e⁻ᵗ W(k) + √(1 - e⁻²ᵗ) y) dγ(y)`, where `W(k) = (W k₁, …, W kₙ)`. -/
theorem ouSemigroup_cylinder (hW : IsIsonormal W P) {k : ι → H} (hk : Orthonormal ℝ k)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι))) {t : ℝ}
    (ht : 0 ≤ t) :
    ouSemigroup W P t (toL2 P fun ω ↦ f (wVec W k ω)) =
      toL2 P fun ω ↦ ∫ y, f (Real.exp (-t) • wVec W k ω + √(1 - Real.exp (-(2 * t))) • y)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [hW.ouSemigroup_toL2_comp_wVec hk hf ht]
  simp only [Probability.ouSemigroup_def, Probability.integral_ouKernel_eq_integral_stdGaussian,
    neg_mul]

end Cylinder

/-! ### Approximation by cylinder functionals -/

/-- The chaos components of `F` are those of its conditional expectation given `W`. -/
theorem chaosProj_toL2_condExp (hW : IsIsonormal W P) (n : ℕ) (F : Lp ℝ 2 P) :
    chaosProj W P n (toL2 P (P[F | isonormalSigma W])) = chaosProj W P n F := by
  have := hW.isProbabilityMeasure
  rw [← sub_eq_zero, ← map_sub, chaosProj_apply_eq_zero_iff, ← neg_mem_iff, neg_sub,
    Submodule.mem_orthogonal]
  intro G hG
  have hc := (Lp.memLp F).condExp (m := isonormalSigma W) one_le_two
  have hsub : F - toL2 P (P[F | isonormalSigma W]) =
      toL2 P (⇑F - P[F | isonormalSigma W]) := by
    rw [(Lp.memLp F).toL2_sub hc, Lp.toL2_coeFn]
  rw [hsub, ← Lp.toL2_coeFn G, (Lp.memLp G).inner_toL2 ((Lp.memLp F).sub hc)]
  exact MeasureTheory.integral_inner_sub_condExp hW.isonormalSigma_le
    (mem_gaussianL2_iff.1 (wienerChaos_le_gaussianL2 hW.isonormalSigma_le n hG))
    ((Lp.memLp F).integrable one_le_two)

/-- `P_t F` depends only on the conditional expectation of `F` given `W`. -/
theorem ouSemigroup_toL2_condExp (hW : IsIsonormal W P) (t : ℝ) (F : Lp ℝ 2 P) :
    ouSemigroup W P t (toL2 P (P[F | isonormalSigma W])) = ouSemigroup W P t F := by
  simp only [ouSemigroup_def, hW.chaosProj_toL2_condExp]

/-- `P_t` is `1`-Lipschitz on `L²(P)` for `t ≥ 0`. -/
theorem lipschitzWith_ouSemigroup (hW : IsIsonormal W P) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith 1 (ouSemigroup W P t) :=
  LipschitzWith.mk_one fun F G ↦ by
    have h := hW.ouSemigroup_map_add ht (F - G) G
    rw [sub_add_cancel] at h
    rw [dist_eq_norm, dist_eq_norm, h, add_sub_cancel_right]
    exact hW.norm_ouSemigroup_le ht _

/-- **Approximation by finitely many coordinates.** For a square-integrable functional `F` of `W`
and `ε > 0` there is a finite orthonormal family `k` such that `F` is within `ε` in `L²(P)` of its
conditional expectation given `(W k₁, …, W kₙ)`. -/
theorem exists_orthonormal_eLpNorm_sub_condExp_lt (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ gaussianL2 W P) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (n : ℕ) (k : Fin n → H), Orthonormal ℝ k ∧
      eLpNorm (⇑F - P[F | MeasurableSpace.comap (wVec W k) inferInstance]) 2 P < ε := by
  have := hW.isProbabilityMeasure
  rw [← hW.closure_span_exp, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    EMetric.mem_closure_iff] at hF
  obtain ⟨G, hG, hFG⟩ := hF (ε / 2) (ENNReal.half_pos hε)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hG
  -- The exponentials in `G` are functions of `W` on the span `U` of finitely many vectors.
  let U : Submodule ℝ H := Submodule.span ℝ (c.support : Set H)
  let b := stdOrthonormalBasis ℝ U
  let k : Fin (Module.finrank ℝ U) → H := fun i ↦ (b i : H)
  have hV : Measurable[MeasurableSpace.comap (wVec W k) inferInstance] (wVec W k) :=
    comap_measurable _
  refine ⟨_, k, b.orthonormal.comp_linearIsometry U.subtypeₗᵢ, ?_⟩
  have hexp (h : H) (hh : h ∈ U) :
      AEStronglyMeasurable[MeasurableSpace.comap (wVec W k) inferInstance]
        (fun ω ↦ Real.exp (W h ω)) P := by
    have hsum : ∑ i, b.repr ⟨h, hh⟩ i • k i = h := by
      simpa [k] using congrArg (Subtype.val : U → H) (b.sum_repr ⟨h, hh⟩)
    refine ((by fun_prop : Measurable fun x ↦ Real.exp ⟪b.repr ⟨h, hh⟩, x⟫).comp
      hV).aestronglyMeasurable.congr ?_
    filter_upwards [hW.inner_wVec_ae_eq k (b.repr ⟨h, hh⟩)] with ω hω
    rw [Function.comp_apply, hω, hsum]
  have hGm : (c.sum fun h a ↦ a • (hW.memLp_exp h (p := 2) ENNReal.ofNat_ne_top).toLp _) ∈
      lpMeas ℝ ℝ (MeasurableSpace.comap (wVec W k) inferInstance) 2 P :=
    Submodule.sum_mem _ fun h hh ↦ Submodule.smul_mem _ _ <|
      mem_lpMeas_iff_aestronglyMeasurable.2 <|
        (hexp h (Submodule.subset_span hh)).congr (MemLp.coeFn_toLp _).symm
  refine (MeasureTheory.eLpNorm_sub_le_two_mul_of_ae_eq_condExp (hW.measurable_wVec k).comap_le
    ((Lp.memLp F).integrable one_le_two) ((Lp.memLp _).integrable one_le_two)
    (mem_lpMeas_iff_aestronglyMeasurable.1 hGm) .rfl one_le_two).trans_lt ?_
  rw [Lp.edist_def, ENNReal.lt_div_iff_mul_lt (by simp) (by simp)] at hFG
  rwa [mul_comm]

/-- A closed set of `L²(P)` contains `P_t F` as soon as it contains the classes of
`ω ↦ (Q_t f) (W k₁ ω, …, W kₙ ω)` for all finite orthonormal families `k` and all `f` such that
`f (W k₁, …, W kₙ)` is the conditional expectation of `F` given `(W k₁, …, W kₙ)`. Here `Q_t` is
the Ornstein–Uhlenbeck semigroup on `ℝⁿ`. -/
private theorem ouSemigroup_mem_of_isClosed (hW : IsIsonormal W P) {t : ℝ} (ht : 0 ≤ t)
    (F : Lp ℝ 2 P) {S : Set (Lp ℝ 2 P)} (hS : IsClosed S)
    (h : ∀ (n : ℕ) (k : Fin n → H) (f : EuclideanSpace ℝ (Fin n) → ℝ), Orthonormal ℝ k →
      Measurable f → MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) →
      (fun ω ↦ f (wVec W k ω)) =ᵐ[P] P[F | MeasurableSpace.comap (wVec W k) inferInstance] →
      toL2 P (fun ω ↦ Probability.ouSemigroup t f (wVec W k ω)) ∈ S) :
    ouSemigroup W P t F ∈ S := by
  have := hW.isProbabilityMeasure
  have hF' := (Lp.memLp F).condExp (m := isonormalSigma W) one_le_two
  have hmem : toL2 P (P[F | isonormalSigma W]) ∈ gaussianL2 W P := mem_gaussianL2_iff.2
    (stronglyMeasurable_condExp.aestronglyMeasurable.congr hF'.coeFn_toL2.symm)
  rw [← hW.ouSemigroup_toL2_condExp, ← hS.closure_eq, EMetric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, k, hk, hlt⟩ := hW.exists_orthonormal_eLpNorm_sub_condExp_lt hmem hε.ne'
  have hle : MeasurableSpace.comap (wVec W k) inferInstance ≤ isonormalSigma W :=
    (measurable_isonormalSigma_wVec W k).comap_le
  -- By the tower property the conditional expectation is that of `F`.
  have htower : P[toL2 P (P[F | isonormalSigma W]) |
      MeasurableSpace.comap (wVec W k) inferInstance] =ᵐ[P]
        P[F | MeasurableSpace.comap (wVec W k) inferInstance] :=
    (condExp_congr_ae hF'.coeFn_toL2).trans (condExp_condExp_of_le hle hW.isonormalSigma_le)
  obtain ⟨f, hfm, hf⟩ := StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (f := F) (μ := P)
      (m := MeasurableSpace.comap (wVec W k) inferInstance))
  have hfL : MemLp (fun ω ↦ f (wVec W k ω)) 2 P := by
    have := (Lp.memLp F).condExp (m := MeasurableSpace.comap (wVec W k) inferInstance) one_le_two
    rwa [hf] at this
  have hfγ : MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [← (hW.hasLaw_wVec hk).map_eq]
    exact (memLp_map_measure_iff hfm.aestronglyMeasurable
      (hW.measurable_wVec k).aemeasurable).2 hfL
  refine ⟨_, h n k f hk hfm.measurable hfγ (.of_eq hf.symm), ?_⟩
  rw [← hW.ouSemigroup_toL2_comp_wVec hk hfγ ht]
  refine ((hW.lipschitzWith_ouSemigroup ht).edist_le_mul _ _).trans_lt ?_
  rw [ENNReal.coe_one, one_mul, Lp.edist_def]
  refine (eLpNorm_congr_ae (.sub .rfl (hfL.coeFn_toL2.trans ?_))).trans_lt hlt
  exact (Filter.EventuallyEq.of_eq hf.symm).trans htower.symm

/-! ### Positivity and contraction -/

/-- **Positivity of the Ornstein–Uhlenbeck semigroup.** If `t ≥ 0` and `F ≥ 0` almost surely, then
`P_t F ≥ 0` almost surely. -/
theorem ae_nonneg_ouSemigroup (hW : IsIsonormal W P) {t : ℝ} (ht : 0 ≤ t) {F : Lp ℝ 2 P}
    (hF : 0 ≤ᵐ[P] F) : 0 ≤ᵐ[P] ouSemigroup W P t F := by
  rw [Lp.coeFn_nonneg]
  refine hW.ouSemigroup_mem_of_isClosed ht F isClosed_Ici fun n k f hk hfm hf hfF ↦ ?_
  rw [Set.mem_Ici, ← Lp.coeFn_nonneg]
  have hlaw := hW.hasLaw_wVec hk
  -- `f ≥ 0` almost everywhere, hence almost everywhere for almost every kernel.
  have hf0 : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), 0 ≤ f x := by
    refine (hlaw.ae_iff (measurableSet_setOfPred.1 (measurableSet_le measurable_const hfm))).1 ?_
    filter_upwards [hfF, condExp_nonneg hF] with ω h₁ h₂
    rw [h₁]
    exact h₂
  rw [← (Probability.invariant_ouKernel (ι := Fin n) ht).def] at hf0
  have hker := Measure.ae_ae_of_ae_comp hf0
  have hQ : MemLp (fun ω ↦ Probability.ouSemigroup t f (wVec W k ω)) 2 P :=
    (Probability.memLp_ouSemigroup ht one_le_two hf).comp_measurePreserving
      (hlaw.measurePreserving (hW.measurable_wVec k))
  filter_upwards [hQ.coeFn_toL2, hlaw.ae hker] with ω h₁ h₂
  exact (integral_nonneg_of_ae h₂).trans_eq (by rw [h₁, Probability.ouSemigroup_def])

/-- **`Lᵖ` contraction of the Ornstein–Uhlenbeck semigroup.** For `1 ≤ p ≤ ∞`, `t ≥ 0` and
`F ∈ L²(P)`, `‖P_t F‖_p ≤ ‖F‖_p`. The right-hand side may be infinite. -/
theorem eLpNorm_ouSemigroup_le (hW : IsIsonormal W P) {p : ℝ≥0∞} (hp : 1 ≤ p) {t : ℝ}
    (ht : 0 ≤ t) (F : Lp ℝ 2 P) : eLpNorm (ouSemigroup W P t F) p P ≤ eLpNorm F p P := by
  refine hW.ouSemigroup_mem_of_isClosed ht F
    ((lowerSemicontinuous_eLpNorm_Lp .rfl p).isClosed_preimage (eLpNorm F p P))
    fun n k f hk _ hf hfF ↦ ?_
  have hV := (hW.hasLaw_wVec hk).measurePreserving (hW.measurable_wVec k)
  have hQ := Probability.memLp_ouSemigroup ht one_le_two hf
  calc eLpNorm (toL2 P fun ω ↦ Probability.ouSemigroup t f (wVec W k ω)) p P
      = eLpNorm (Probability.ouSemigroup t f) p (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
        (eLpNorm_congr_ae (hQ.comp_measurePreserving hV).coeFn_toL2).trans
          (eLpNorm_comp_measurePreserving hQ.aestronglyMeasurable hV)
    _ ≤ eLpNorm f p (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
        Probability.eLpNorm_ouSemigroup_le_eLpNorm ht f hp
    _ = eLpNorm (P[F | MeasurableSpace.comap (wVec W k) inferInstance]) p P :=
        (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hV).symm.trans
          (eLpNorm_congr_ae hfF)
    _ ≤ eLpNorm F p P := eLpNorm_condExp_le_eLpNorm _ hp

end IsIsonormal

end TauCeti

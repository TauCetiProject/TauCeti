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
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.SpecialFunctions.Exp.Half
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
* `TauCeti.IsIsonormal.ouSemigroup_cylinder`: **Mehler's formula** on cylinder functionals;
  `TauCeti.IsIsonormal.ouSemigroup_toL2_comp_wVec` states it with the semigroup on `ℝⁿ`.
* `TauCeti.IsIsonormal.ae_nonneg_ouSemigroup`: `P_t` preserves nonnegativity.
* `TauCeti.IsIsonormal.eLpNorm_ouSemigroup_le`: `‖P_t F‖_p ≤ ‖F‖_p` for `1 ≤ p ≤ ∞`.

## Implementation notes

Mehler's formula is usually checked on products of Hermite polynomials. Here it is checked on Wick
exponentials: on `ℝⁿ` both semigroups are symmetric and map the Wick exponential of `u` to that of
`e⁻ᵗ u`, and Wick exponentials are total. The formula on `Ω` follows because pulling back along
`(W k₁, …, W kₙ)` maps chaoses to chaoses.

For positivity and contraction, `P_t F` depends only on `E[F | σ(W)]`. We approximate this
conditional expectation in `L²` by conditional expectations of `F` given finitely many coordinates.
These cylinder functionals are nonnegative when `F` is, and their `Lᵖ` norms are at most that of
`F` for every `p ≥ 1`, so no truncation is needed when `p > 2`.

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

private theorem chaosProj_of_hasSum (hW : IsIsonormal W P) {f : ℕ → Lp ℝ 2 P}
    {F : Lp ℝ 2 P} (hs : HasSum f F) (hm : ∀ m, f m ∈ wienerChaos W P m) (n : ℕ) :
    chaosProj W P n F = f n := by
  rw [← chaosProj_eq_self_iff.2 (hm n)]
  exact (hs.mapL (chaosProj W P n)).unique (hasSum_single n fun m hmn ↦
    hW.chaosProj_apply_eq_zero_of_ne_of_mem_wienerChaos hmn.symm (hm m))

/-- The chaos component of order `n` of the Wick exponential `exp (W h - ‖h‖² / 2)` is
`:W(h)ⁿ: / n!`. -/
theorem chaosProj_toL2_wickExp (hW : IsIsonormal W P) (n : ℕ) (h : H) :
    chaosProj W P n (toL2 P (wickExp W h)) = (n ! : ℝ)⁻¹ • toL2 P (wickPower W n h) := by
  have hmem (m : ℕ) : (m ! : ℝ)⁻¹ • toL2 P (wickPower W m h) ∈ wienerChaos W P m :=
    Submodule.smul_mem _ _ (toL2_wickPower_mem_wienerChaos W P m h)
  simpa only [← wickExp_def] using
    hW.chaosProj_of_hasSum (hW.hasSum_toL2_wickPower_div_factorial h) hmem n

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

/-- Along an orthonormal family, the Wick powers of the coordinates of `ℝⁿ` pull back to Wick
powers of `W`. -/
private theorem wickPower_inner_wVec_ae_eq (hW : IsIsonormal W P) {k : ι → H}
    (hk : Orthonormal ℝ k) (n : ℕ) (u : EuclideanSpace ℝ ι) :
    (fun ω ↦ wickPower (fun v x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫) n u (wVec W k ω)) =ᵐ[P]
      wickPower W n (∑ i, u i • k i) := by
  have hnorm : ‖∑ i, u i • k i‖ = ‖u‖ := by
    simpa only [Orthonormal.synthesisMapIsometry_apply] using hk.synthesisMapIsometry.norm_map u
  filter_upwards [hW.isLinearRandomField.inner_wVec_ae_eq k u] with ω hω
  rw [wickPower_eq_mul_hermite, wickPower_eq_mul_hermite, hω, hnorm]

end Coordinates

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
    (by simp) fun u ↦ ?_
  -- Both semigroups are symmetric and act in the same way on the Wick exponential of `u`.
  have hu : Probability.ouSemigroup t (wickExp (fun v x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫) u) =
      wickExp (fun v x ↦ ⟪v, x⟫) (Real.exp (-t) • u) := by
    have hle : 0 ≤ 1 - Real.exp (-2 * t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
    ext x
    have hkernel : Probability.ouSemigroup t (fun y ↦ Real.exp ⟪u, y⟫) x =
        Real.exp (Real.exp (-t) * ⟪u, x⟫ + (1 - Real.exp (-2 * t)) * ‖u‖ ^ 2 / 2) := by
      simpa only [one_mul, one_pow, mul_one, max_eq_left hle] using
        Probability.ouSemigroup_exp_mul_inner t 1 u x
    rw [wickExp_eq_smul, Probability.ouSemigroup_smul, Pi.smul_apply, hkernel]
    simp only [wickExp_def, smul_eq_mul, ← Real.exp_add, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, Real.exp_neg_sq]
    ring_nf
  rw [hW.inner_ouSemigroup_left_eq_right ht, hW.ouSemigroup_toL2_wickExp, hf.inner_toL2 (hexp _),
    hQ.inner_toL2 (hexp u), ← hu]
  simp only [Real.inner_apply]
  rw [Probability.integral_mul_ouSemigroup_comm ht hf (hexp u)]
  simp only [mul_comm]

/-- Along an orthonormal family, pulling back a function of the coordinates of `ℝⁿ` commutes with
the chaos semigroups. -/
private theorem ouSemigroup_compMeasurePreserving (hW : IsIsonormal W P) {k : ι → H}
    (hk : Orthonormal ℝ k) (t : ℝ)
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
      change Lp.compMeasurePreserving (wVec W k) hV (toL2 _ (wickPower W' n u)) = _
      exact hw.aestronglyMeasurable.compMeasurePreserving_toL2 hV
    rw [Submodule.mem_comap]
    exact hKw ▸ toL2_wickPower_mem_wienerChaos W P n _
  have hsum (g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
      HasSum (fun n ↦ K (chaosProj W' (stdGaussian _) n g)) (K g) :=
    (hW'.hasSum_chaosProj (F := g) (by simp [W'])).mapL K.toContinuousLinearMap
  have hproj (n : ℕ) : chaosProj W P n (K g) = K (chaosProj W' (stdGaussian _) n g) :=
    hW.chaosProj_of_hasSum (hsum g) (fun m ↦ hchaos m g) n
  rw [ouSemigroup_def, ouSemigroup_def, K.isometry.isClosedEmbedding.map_tsum]
  simp only [hproj, map_smul]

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
      Lp.compMeasurePreservingₗᵢ ℝ (wVec W k) hV (toL2 _ g) = toL2 P fun ω ↦ g (wVec W k ω) := by
    change Lp.compMeasurePreserving (wVec W k) hV (toL2 _ g) = _
    exact hg.aestronglyMeasurable.compMeasurePreserving_toL2 hV
  rw [← hK hf, hW.ouSemigroup_compMeasurePreserving hk t, ouSemigroup_inner_toL2 hf ht,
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
  rw [← ouSemigroup_toL2_condExp hW.isonormalSigma_le, ← hS.closure_eq, EMetric.mem_closure_iff]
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

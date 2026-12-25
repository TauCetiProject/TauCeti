/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.Semigroups.Generator.Invariance
public import TauCeti.Analysis.Semigroups.GrowthBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Symmetric
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# The smoothing effect of symmetric semigroups

Let `S` be a strongly continuous semigroup on a real Hilbert space whose generator `A` is symmetric.
Along every orbit started in the domain, the energy `-⟪A (S t x), S t x⟫` is nonincreasing, and
`S t` maps the whole space into the domain of `A` for every `t > 0`. If `A` is moreover nonpositive,
as for every contraction semigroup
(`TauCeti.Semigroups.ContractionSemigroup.real_inner_generator_nonpos`), then
`‖A (S t x)‖ ≤ ‖x‖ / t`.

## The argument

For `x` in the domain let `φ s = ⟪S s x, x⟫`. Its derivative is `g s = ⟪S s (A x), x⟫`, and the
derivative of `g` is `⟪S s (A x), A x⟫ = ‖S (s / 2) (A x)‖ ^ 2 ≥ 0`. So `g` is nondecreasing, which
is the statement on the energy, since `⟪A (S s x), S s x⟫ = g (2 * s)`. Moreover `φ` is convex and
nonnegative, so `-t * g t ≤ φ 0 - φ t ≤ ‖x‖ ^ 2`. If `A` is nonpositive, the symmetric form
`(x, y) ↦ -⟪S t (A x), y⟫` on the domain is nonnegative, and the Cauchy–Schwarz inequality turns the
bound of the quadratic form into the bound of the operator. The estimate extends from the dense
domain to the whole space because `A` is closed. For a general symmetric `A` a rescaled semigroup
`e ^ (-ω t) S t` is bounded in time, and its generator has the same domain. A bounded symmetric
semigroup is a contraction semigroup, because `‖S t‖ ^ (2 ^ n) = ‖S (2 ^ n * t)‖`, so its generator
is nonpositive. The spectral theorem is not used.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.antitone_neg_inner_generator_apply`: the energy
  is nonincreasing along orbits in the domain.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_apply_le_one_of_hasGrowthBound` and
  `TauCeti.Semigroups.StronglyContinuousSemigroup.inner_generator_nonpos_of_hasGrowthBound`: a
  symmetric semigroup that is bounded in time is a contraction semigroup, and its generator is
  nonpositive.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.apply_mem_domain_of_isFormalAdjoint`: a
  semigroup with symmetric generator maps into the domain of its generator at positive times.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_generator_apply_le_div`: the bound `‖x‖ / t`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer,
  2000, Chapter II, §4.
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace TauCeti.Semigroups

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace StronglyContinuousSemigroup

variable {S : StronglyContinuousSemigroup H}

variable [CompleteSpace H]

/-- The operators of a symmetric semigroup are nonnegative, being squares. -/
private theorem inner_realOperator_self_nonneg (hS : S.generator.IsFormalAdjoint S.generator)
    {t : ℝ} (ht : 0 ≤ t) (z : H) : 0 ≤ ⟪S.realOperator t z, z⟫_ℝ := by
  lift t to ℝ≥0 using ht
  rw [S.realOperator_coe, ← add_halves t, S.map_add_apply, S.inner_apply_eq_inner_apply hS]
  exact real_inner_self_nonneg

private theorem hasDerivWithinAt_inner_realOperator (x : S.generator.domain) (y : H) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ ⟪S.realOperator s x, y⟫_ℝ)
      ⟪S.realOperator t (S.generator x), y⟫_ℝ (Ici 0) t := by
  have h := S.realOperator_hasDerivWithinAt_Ici ⟨x, S.generator_domain ▸ x.property⟩ ht
  rw [S.realOperator_generator_map ⟨x, S.generator_domain ▸ x.property⟩] at h
  simpa using h.inner ℝ (hasDerivWithinAt_const t (Ici 0) y)

/-- For `x` in the domain of a symmetric generator `A`, the function `t ↦ ⟪S t (A x), x⟫` is
nondecreasing. -/
private theorem monotoneOn_inner_realOperator_generator
    (hS : S.generator.IsFormalAdjoint S.generator) (x : S.generator.domain) :
    MonotoneOn (fun t ↦ ⟪S.realOperator t (S.generator x), (x : H)⟫_ℝ) (Ici 0) := by
  have hsymm : ∀ t : ℝ, ⟪S.realOperator t (S.generator x), (x : H)⟫_ℝ =
      ⟪S.realOperator t x, S.generator x⟫_ℝ := fun t ↦ by
    rw [S.realOperator_def, S.inner_apply_eq_inner_apply hS, real_inner_comm]
  simp_rw [hsymm]
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (f' := fun t ↦ ⟪S.realOperator t (S.generator x), S.generator x⟫_ℝ)
    (fun t ht ↦ (hasDerivWithinAt_inner_realOperator x _ ht).continuousWithinAt)
    (fun t ht ↦ (hasDerivWithinAt_inner_realOperator x _ (interior_subset ht)).mono
      interior_subset)
    fun t ht ↦ inner_realOperator_self_nonneg hS (interior_subset ht) _

/-- **The energy is nonincreasing.** If the generator `A` of `S` is symmetric, then
`t ↦ -⟪A (S t x), S t x⟫` is nonincreasing for every `x` in the domain of `A`. -/
theorem antitone_neg_inner_generator_apply (hS : S.generator.IsFormalAdjoint S.generator)
    (x : S.generator.domain) :
    Antitone fun t : ℝ≥0 ↦ -⟪S.generator ⟨S t x,
      S.map_mem_generator_domain t x.property⟩, S t x⟫_ℝ := by
  intro s t hst
  have h (r : ℝ≥0) : ⟪S.generator ⟨S r x, S.map_mem_generator_domain r x.property⟩, S r x⟫_ℝ =
      ⟪S.realOperator (r + r) (S.generator x), (x : H)⟫_ℝ := by
    rw [S.generator_map_generator_domain, ← S.inner_apply_eq_inner_apply hS, ← S.map_add_apply,
      ← S.realOperator_coe, NNReal.coe_add]
  simp only [h]
  refine neg_le_neg (monotoneOn_inner_realOperator_generator hS x ?_ ?_ ?_)
  · exact add_nonneg s.coe_nonneg s.coe_nonneg
  · exact add_nonneg t.coe_nonneg t.coe_nonneg
  · exact add_le_add (NNReal.coe_le_coe.2 hst) (NNReal.coe_le_coe.2 hst)

/-- The bound of the quadratic form of `-S t A`, from the convexity of `s ↦ ⟪S s x, x⟫`. -/
private theorem neg_mul_inner_realOperator_generator_le
    (hS : S.generator.IsFormalAdjoint S.generator) (x : S.generator.domain) {t : ℝ} (ht : 0 ≤ t) :
    -(t * ⟪S.realOperator t (S.generator x), (x : H)⟫_ℝ) ≤ ‖(x : H)‖ ^ 2 := by
  set g : ℝ → ℝ := fun s ↦ ⟪S.realOperator s (S.generator x), (x : H)⟫_ℝ
  -- `s ↦ ⟪S s x, x⟫ - s * g t` has the derivative `g s - g t ≤ 0` on `[0, t]`.
  have hderiv {s : ℝ} (hs : 0 ≤ s) :
      HasDerivWithinAt (fun s ↦ ⟪S.realOperator s x, (x : H)⟫_ℝ - s * g t) (g s - g t)
        (Ici 0) s := by
    simpa only [one_mul, id_eq] using (hasDerivWithinAt_inner_realOperator x (x : H) hs).fun_sub
      ((hasDerivWithinAt_id s (Ici 0)).mul_const (g t))
  have hanti : AntitoneOn (fun s ↦ ⟪S.realOperator s x, (x : H)⟫_ℝ - s * g t) (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) (f' := fun s ↦ g s - g t)
      (fun s hs ↦ ((hderiv hs.1).mono Icc_subset_Ici_self).continuousWithinAt)
      (fun s hs ↦ (hderiv (interior_subset hs).1).mono
        (interior_subset.trans Icc_subset_Ici_self))
      fun s hs ↦ sub_nonpos.2 (monotoneOn_inner_realOperator_generator hS x
        (interior_subset hs).1 ht (interior_subset hs).2)
  have h := hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  simp only [S.realOperator_zero_apply, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at h
  linarith [inner_realOperator_self_nonneg hS ht (x : H)]

/-- The bound `‖A (S t x)‖ ≤ ‖x‖ / t` for `x` in the domain of `A`, where
`A (S t x) = S t (A x)`. -/
private theorem norm_apply_generator_le_div
    (hS : S.generator.IsFormalAdjoint S.generator)
    (hneg : ∀ x : S.generator.domain, ⟪S.generator x, (x : H)⟫_ℝ ≤ 0) {t : ℝ≥0} (ht : 0 < t)
    (x : S.generator.domain) :
    ‖S t (S.generator x)‖ ≤ ‖(x : H)‖ / t := by
  have ht' : (0 : ℝ) < t := ht
  -- The form `(x, y) ↦ -⟪S t (A x), y⟫` on the domain of `A` is symmetric and nonnegative.
  let B : LinearMap.BilinForm ℝ S.generator.domain := LinearMap.mk₂ ℝ
    (fun x y ↦ -⟪S t (S.generator x), (y : H)⟫_ℝ)
    (fun x x' y ↦ by rw [S.generator.map_add, (S t).map_add, inner_add_left, neg_add])
    (fun c x y ↦ by
      rw [S.generator.map_smul, (S t).map_smul, real_inner_smul_left, smul_eq_mul, mul_neg])
    (fun x y y' ↦ by simp [inner_add_right, add_comm])
    (fun c x y ↦ by simp [real_inner_smul_right])
  have hB (x y : S.generator.domain) : B x y = -⟪S t (S.generator x), (y : H)⟫_ℝ := rfl
  have hBsymm : LinearMap.IsSymm B := ⟨fun x y ↦ by
    have h : ⟪S t (S.generator x), (y : H)⟫_ℝ = ⟪S t (S.generator y), (x : H)⟫_ℝ := by
      rw [S.inner_apply_eq_inner_apply hS, hS x ⟨S t y, S.map_mem_generator_domain t y.property⟩,
        S.generator_map_generator_domain, real_inner_comm]
    rw [hB, hB, h, RingHom.id_apply]⟩
  have hBnonneg (x : S.generator.domain) : 0 ≤ B x x := by
    rw [hB, ← add_halves t, S.map_add_apply, S.inner_apply_eq_inner_apply hS,
      ← S.generator_map_generator_domain]
    exact neg_nonneg.2 (hneg ⟨S (t / 2) x, S.map_mem_generator_domain _ x.property⟩)
  have hBle (x : S.generator.domain) : B x x ≤ ‖(x : H)‖ ^ 2 / t := by
    have h := neg_mul_inner_realOperator_generator_le hS x t.coe_nonneg
    rw [S.realOperator_coe] at h
    rw [hB, le_div_iff₀ ht', neg_mul, mul_comm]
    exact h
  -- By the Cauchy–Schwarz inequality for `B`, tested against the dense domain.
  have hdom (y : S.generator.domain) :
      ⟪S t (S.generator x), (y : H)⟫_ℝ ≤ ‖(x : H)‖ / t * ‖(y : H)‖ := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
    calc ⟪S t (S.generator x), (y : H)⟫_ℝ ^ 2 = B x y ^ 2 := by rw [hB, neg_sq]
      _ ≤ B x x * B y y := B.apply_sq_le_of_symm hBnonneg hBsymm x y
      _ ≤ ‖(x : H)‖ ^ 2 / t * (‖(y : H)‖ ^ 2 / t) := by
        gcongr
        exacts [hBnonneg y, hBle x, hBle y]
      _ = (‖(x : H)‖ / t * ‖(y : H)‖) ^ 2 := by ring
  have hall (y : H) : ⟪S t (S.generator x), y⟫_ℝ ≤ ‖(x : H)‖ / t * ‖y‖ :=
    S.dense_generator_domain.induction (fun y hy ↦ hdom ⟨y, hy⟩)
      (isClosed_le (by fun_prop) (by fun_prop)) y
  have h := hall (S t (S.generator x))
  rw [real_inner_self_eq_norm_mul_norm] at h
  rcases (norm_nonneg (S t (S.generator x))).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h h0

private theorem exists_mem_generator_domain_and_norm_le
    (hS : S.generator.IsFormalAdjoint S.generator)
    (hneg : ∀ x : S.generator.domain, ⟪S.generator x, (x : H)⟫_ℝ ≤ 0) {t : ℝ≥0} (ht : 0 < t)
    (x : H) :
    ∃ h : S t x ∈ S.generator.domain,
      ‖S.generator ⟨S t x, h⟩‖ ≤ ‖x‖ / t := by
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 (S.dense_generator_domain x)
  -- The images `A (S t (u n)) = S t (A (u n))` form a Cauchy sequence by the bound on the domain.
  have hcauchy : CauchySeq fun n ↦ S t (S.generator ⟨u n, hu n⟩) := by
    have hlim : CauchySeq fun n ↦ (t : ℝ)⁻¹ • u n := (hux.const_smul _).cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hlim ⊢
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) hlim
    have h := norm_apply_generator_le_div hS hneg ht (⟨u p.1, hu p.1⟩ - ⟨u p.2, hu p.2⟩)
    rw [S.generator.map_sub, map_sub] at h
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, norm_inv, NNReal.norm_eq,
      inv_mul_eq_div]
    exact h
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨hmem, hval⟩ := S.isClosed_generator.mem_domain_of_tendsto
    (fun n ↦ S.map_mem_generator_domain t (hu n)) (((S t).continuous.tendsto x).comp hux)
    (hy.congr fun n ↦ (S.generator_map_generator_domain t ⟨u n, hu n⟩).symm)
  refine ⟨hmem, hval ▸ le_of_tendsto_of_tendsto hy.norm (hux.norm.div_const _)
    (.of_forall fun n ↦ norm_apply_generator_le_div hS hneg ht ⟨u n, hu n⟩)⟩

/-- A symmetric semigroup that is bounded in time is a contraction semigroup: since `S t` is
self-adjoint, `‖S t‖ ^ (2 ^ n) = ‖S (2 ^ n * t)‖` for every `n`. -/
theorem norm_apply_le_one_of_hasGrowthBound (hS : S.generator.IsFormalAdjoint S.generator) {M : ℝ}
    (hM : S.HasGrowthBound 0 M) (t : ℝ≥0) : ‖S t‖ ≤ 1 := by
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
  have hle : ‖S t‖ ^ 2 ^ n ≤ M := by
    rw [← (S.isSelfAdjoint_iff_isFormalAdjoint_generator.2 hS t).norm_pow_two_pow, ← S.map_nsmul]
    simpa only [S.realOperator_coe, zero_mul, Real.exp_zero, mul_one] using
      hM.bound ((2 ^ n • t : ℝ≥0) : ℝ) (NNReal.coe_nonneg _)
  exact (hn.trans_le (pow_le_pow_right₀ h.le Nat.lt_two_pow_self.le)).not_ge hle

/-- A symmetric semigroup that is bounded in time has a nonpositive generator. -/
theorem inner_generator_nonpos_of_hasGrowthBound (hS : S.generator.IsFormalAdjoint S.generator)
    {M : ℝ} (hM : S.HasGrowthBound 0 M) (x : S.generator.domain) :
    ⟪S.generator x, (x : H)⟫_ℝ ≤ 0 :=
  ContractionSemigroup.real_inner_generator_nonpos
    ⟨S, norm_apply_le_one_of_hasGrowthBound hS hM⟩ x

/-- **Smoothing of symmetric semigroups.** If the generator of a strongly continuous semigroup `S`
on a real Hilbert space is symmetric, then `S t` maps the whole space into the domain of the
generator for every `t > 0`. -/
theorem apply_mem_domain_of_isFormalAdjoint (hS : S.generator.IsFormalAdjoint S.generator)
    {t : ℝ≥0} (ht : 0 < t) (x : H) : S t x ∈ S.generator.domain := by
  obtain ⟨ω, M, hM⟩ := S.existsGrowthBound
  -- The rescaled semigroup `e ^ (-ω t) S t` is symmetric and bounded.
  have hω : (S.expShift ω).generator.IsFormalAdjoint (S.expShift ω).generator :=
    (S.expShift ω).isSelfAdjoint_iff_isFormalAdjoint_generator.1 fun s ↦ by
      rw [S.expShift_apply]
      exact (IsSelfAdjoint.all _).smul (S.isSelfAdjoint_iff_isFormalAdjoint_generator.2 hS s)
  have hbound : (S.expShift ω).HasGrowthBound 0 M := by simpa using hM.expShift (lambda := ω)
  have h := (exists_mem_generator_domain_and_norm_le hω
    (inner_generator_nonpos_of_hasGrowthBound hω hbound) ht x).1
  rw [S.generator_expShift, LinearPMap.subScalar_domain, S.expShift_apply_apply] at h
  exact (Submodule.smul_mem_iff _ (Real.exp_pos _).ne').1 h

/-- **The smoothing bound.** If the generator `A` of a
strongly continuous semigroup `S` on a real Hilbert space is symmetric and nonpositive, then
`‖A (S t x)‖ ≤ ‖x‖ / t` for every `t > 0` and every `x`. -/
theorem norm_generator_apply_le_div (hS : S.generator.IsFormalAdjoint S.generator)
    (hneg : ∀ x : S.generator.domain, ⟪S.generator x, (x : H)⟫_ℝ ≤ 0) {t : ℝ≥0} (ht : 0 < t)
    (x : H) :
    ‖S.generator ⟨S t x, apply_mem_domain_of_isFormalAdjoint hS ht x⟩‖ ≤ ‖x‖ / t :=
  (exists_mem_generator_domain_and_norm_le hS hneg ht x).2

end StronglyContinuousSemigroup

end TauCeti.Semigroups

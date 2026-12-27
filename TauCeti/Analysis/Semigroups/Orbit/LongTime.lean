/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Semigroups.Generator.FixedSubmodule
public import TauCeti.Analysis.Semigroups.Orbit.Estimates

/-!
# Long-time behaviour of symmetric contraction semigroups

Let `S` be a strongly continuous contraction semigroup on a real Hilbert space `H` whose operators
`S t` are self-adjoint, such as the heat semigroup or the semigroup of a symmetric Markov diffusion
operator. Then for every `x ∈ H` the orbit `S t x` converges as `t → ∞`, and its limit is the
orthogonal projection of `x` onto the closed subspace of vectors fixed by `S`
(`TauCeti.Semigroups.ContractionSemigroup.tendsto_atTop_starProjection_fixedSubmodule`). This
subspace is the kernel of the generator
(`TauCeti.Semigroups.StronglyContinuousSemigroup.mem_fixedSubmodule_iff_mem_graph_generator`).

The proof uses no spectral theory. The function `a(t) = ‖S t x‖²` is nonincreasing and bounded
below, hence convergent. By symmetry, `⟪S s x, S t x⟫ = ⟪x, S (s + t) x⟫ = a((s + t) / 2)`, so
`‖S t x - S s x‖² = a(t) + a(s) - 2 a((s + t) / 2) ≤ a(s) - a(t)` for `s ≤ t`, and the orbit is
Cauchy. Its limit is fixed by every `S s`, and `⟪S t x, y⟫ = ⟪x, S t y⟫ = ⟪x, y⟫` for every fixed
vector `y`, so the limit is the orthogonal projection of `x`.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.inner_apply_apply_eq_norm_sq_of_isSelfAdjoint`:
  for a semigroup of self-adjoint operators, `⟪S s x, S t x⟫ = ‖S ((s + t) / 2) x‖²`.
* `TauCeti.Semigroups.ContractionSemigroup.norm_sub_sq_le_of_isSelfAdjoint`: the bound
  `‖S t x - S s x‖² ≤ ‖S s x‖² - ‖S t x‖²` for `s ≤ t`.
* `TauCeti.Semigroups.ContractionSemigroup.tendsto_atTop_starProjection_fixedSubmodule`: the orbit
  `S t x` converges to the orthogonal projection of `x` onto the fixed vectors of `S`.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: Proposition 3.1.13.
-/

public section

noncomputable section

open Filter
open scoped InnerProductSpace NNReal Topology

namespace TauCeti.Semigroups

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a semigroup of self-adjoint operators, `⟪S s x, S t x⟫ = ‖S ((s + t) / 2) x‖²`. -/
theorem StronglyContinuousSemigroup.inner_apply_apply_eq_norm_sq_of_isSelfAdjoint
    (S : StronglyContinuousSemigroup H) (hS : ∀ t, IsSelfAdjoint (S t)) (x : H) (s t : ℝ≥0) :
    ⟪S s x, S t x⟫_ℝ = ‖S ((s + t) / 2) x‖ ^ 2 := by
  have hs := (hS s).isSymmetric x (S t x)
  have hm := (hS ((s + t) / 2)).isSymmetric x (S ((s + t) / 2) x)
  simp only [ContinuousLinearMap.coe_coe] at hs hm
  rw [← real_inner_self_eq_norm_sq, hs, hm, ← S.map_add_apply, ← S.map_add_apply, add_halves]

namespace ContractionSemigroup

/-- **The Cauchy estimate for a symmetric contraction semigroup.** If every `S t` is self-adjoint,
then `‖S t x - S s x‖² ≤ ‖S s x‖² - ‖S t x‖²` for `s ≤ t`. -/
theorem norm_sub_sq_le_of_isSelfAdjoint (S : ContractionSemigroup H)
    (hS : ∀ t, IsSelfAdjoint (S t)) (x : H) {s t : ℝ≥0} (hst : s ≤ t) :
    ‖S t x - S s x‖ ^ 2 ≤ ‖S s x‖ ^ 2 - ‖S t x‖ ^ 2 := by
  have hm : ‖S t x‖ ≤ ‖S ((s + t) / 2) x‖ :=
    S.antitone_norm_apply x (by rw [div_le_iff₀ two_pos, mul_two]; gcongr)
  have h := S.toStronglyContinuousSemigroup.inner_apply_apply_eq_norm_sq_of_isSelfAdjoint hS x s t
  simp only [toStronglyContinuousSemigroup_apply] at h
  rw [norm_sub_sq_real, real_inner_comm, h]
  nlinarith [norm_nonneg (S t x)]

/-- **Long-time behaviour of a symmetric contraction semigroup.** If every operator `S t` of a
strongly continuous contraction semigroup on a real Hilbert space is self-adjoint, then `S t x`
converges as `t → ∞` to the orthogonal projection of `x` onto the closed subspace of vectors fixed
by `S`, which is the kernel of the generator
(`TauCeti.Semigroups.StronglyContinuousSemigroup.mem_fixedSubmodule_iff_mem_graph_generator`). -/
theorem tendsto_atTop_starProjection_fixedSubmodule (S : ContractionSemigroup H)
    (hS : ∀ t, IsSelfAdjoint (S t)) (x : H) :
    Tendsto (fun t ↦ S t x) atTop
      (𝓝 (S.toStronglyContinuousSemigroup.fixedSubmodule.starProjection x)) := by
  set K := S.toStronglyContinuousSemigroup.fixedSubmodule
  -- `‖S t x‖²` decreases to a limit `ℓ`.
  have hanti : Antitone fun t ↦ ‖S t x‖ ^ 2 := fun s t hst ↦
    pow_le_pow_left₀ (norm_nonneg _) (S.antitone_norm_apply x hst) 2
  have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨t, rfl⟩; positivity⟩
  set ℓ := ⨅ t, ‖S t x‖ ^ 2
  have hℓ (t : ℝ≥0) : ℓ ≤ ‖S t x‖ ^ 2 := ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; positivity⟩ t
  -- So the orbit is Cauchy, and converges to some `g`.
  have hcauchy : CauchySeq fun t ↦ S t x := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right ℓ (pow_pos hε 2)))).exists
    refine ⟨N, fun t ht ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    linarith [S.norm_sub_sq_le_of_isSelfAdjoint hS x ht, hℓ t]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- The limit is fixed by every `S s`.
  have hgK : g ∈ K := by
    refine (StronglyContinuousSemigroup.mem_fixedSubmodule_iff _).2 fun s ↦ ?_
    have hshift : Tendsto (fun t : ℝ≥0 ↦ s + t) atTop atTop :=
      tendsto_atTop_mono (fun t ↦ le_add_self) tendsto_id
    refine tendsto_nhds_unique (((S s).continuous.tendsto g).comp hg) ?_
    refine (hg.comp hshift).congr fun t ↦ ?_
    simp only [Function.comp_apply, ← toStronglyContinuousSemigroup_apply,
      StronglyContinuousSemigroup.map_add_apply]
  -- And `x - g` is orthogonal to the fixed vectors, since `⟪S t x, y⟫ = ⟪x, y⟫` for `y ∈ K`.
  have horth : ∀ y ∈ K, ⟪x - g, y⟫_ℝ = 0 := by
    intro y hy
    have hy' := (StronglyContinuousSemigroup.mem_fixedSubmodule_iff _).1 hy
    have hconst : Tendsto (fun t ↦ ⟪S t x, y⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ) :=
      tendsto_const_nhds.congr fun t ↦ by
        have h := (hS t).isSymmetric x y
        simp only [ContinuousLinearMap.coe_coe] at h
        rw [h, ← toStronglyContinuousSemigroup_apply, hy' t]
    rw [inner_sub_left, tendsto_nhds_unique (hg.inner tendsto_const_nhds) hconst, sub_self]
  rwa [Submodule.eq_starProjection_of_mem_of_inner_eq_zero hgK horth]

end ContractionSemigroup

end TauCeti.Semigroups

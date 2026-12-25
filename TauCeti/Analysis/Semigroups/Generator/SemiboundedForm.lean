/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.SemiboundedForm
public import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.Smoothing
import TauCeti.Analysis.Semigroups.Generator.Symmetric
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Decay of the energy along the semigroup of a semibounded form

Let `q` be a densely defined semibounded form on a real Hilbert space, `A` the operator it
represents, and `S` a strongly continuous semigroup with generator `-A`. Every `S t` maps the domain
of `q` into itself, and the energy `q (S t u, S t u)` is nonincreasing in `t`: on `[0, ∞)` for `u`
in the domain of `q`, and on `(0, ∞)` for every `u`. The form need not be nonnegative.

At positive times this is the monotonicity of `-⟪-A (S t u), S t u⟫` on the domain of the generator
(`TauCeti.Semigroups.StronglyContinuousSemigroup.antitone_neg_inner_generator_apply`), since `S t u`
lies in this domain. For `u` in the domain of `q` and `t > 0` one has
`q (S (2 t) u, u) = q (S t u, S t u)`, so that

`q (S (2 t) u - u, S (2 t) u - u) = q (S (2 t) u, S (2 t) u) - 2 q (S t u, S t u) + q (u, u)`.

If `γ` is a lower bound of `q`, this and `q (S (2 t) u, S (2 t) u) ≤ q (S t u, S t u)` give
`q (S t u, S t u) ≤ q (u, u) - γ ‖S (2 t) u - u‖ ^ 2`, and `t → 0` gives the monotonicity from
time `0`.

## Main results

* `TauCeti.SemiboundedForm.semigroup_apply_mem_domain`: the semigroup preserves the form domain.
* `TauCeti.SemiboundedForm.antitone_form_semigroup_apply_self`: the energy is nonincreasing on
  `[0, ∞)` for vectors of the form domain.
* `TauCeti.SemiboundedForm.form_semigroup_apply_self_le_of_le`: the energy is nonincreasing on
  `(0, ∞)` for every vector.

## References

* M. Fukushima, Y. Oshima and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd ed., de Gruyter, 2011: §1.3.
-/

public section

open Filter TauCeti.Semigroups
open scoped InnerProductSpace NNReal Topology

namespace TauCeti.SemiboundedForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {q : SemiboundedForm ℝ H} {hd : Dense (q.domain : Set H)} {S : StronglyContinuousSemigroup H}
  {s t : ℝ≥0}

/-- The domain of a generator represented by `-q` lies in the domain of `q`. -/
theorem generator_domain_le (hS : S.generator = -q.operator hd) : S.generator.domain ≤ q.domain :=
  hS ▸ q.domain_operator_le hd

/-- On the domain of a generator `B` represented by `-q`, the form is `q (u, v) = -⟪B u, v⟫`. -/
theorem form_eq_neg_inner_generator (hS : S.generator = -q.operator hd) (u : S.generator.domain)
    (v : q.domain) :
    q.form ⟨u, generator_domain_le hS u.property⟩ v = -⟪S.generator u, (v : H)⟫_ℝ := by
  have hu : (u : H) ∈ (-q.operator hd).domain := hS ▸ u.property
  rw [LinearPMap.congr_fun hS u.property hu, LinearPMap.neg_apply, inner_neg_left, neg_neg]
  exact q.form_eq_inner_operator hd ⟨u, hu⟩ v

/-- A generator represented by `-q` is symmetric. -/
theorem isFormalAdjoint_generator (hS : S.generator = -q.operator hd) :
    S.generator.IsFormalAdjoint S.generator := by
  intro u v
  have h := q.form_apply_eq_star ⟨u, generator_domain_le hS u.property⟩
    ⟨v, generator_domain_le hS v.property⟩
  rw [form_eq_neg_inner_generator hS, form_eq_neg_inner_generator hS, star_trivial, neg_inj] at h
  rw [h, real_inner_comm]

variable [CompleteSpace H]

/-- At positive times the semigroup of `q` maps every vector into the domain of `q`. -/
theorem semigroup_apply_mem_domain_of_pos (hS : S.generator = -q.operator hd) (ht : 0 < t)
    (u : H) : S t u ∈ q.domain :=
  generator_domain_le hS (StronglyContinuousSemigroup.apply_mem_generator_domain_of_isFormalAdjoint
    (isFormalAdjoint_generator hS) ht u)

/-- **The semigroup of a semibounded form preserves the form domain.** -/
theorem semigroup_apply_mem_domain (hS : S.generator = -q.operator hd) {u : H}
    (hu : u ∈ q.domain) (t : ℝ≥0) : S t u ∈ q.domain := by
  rcases eq_zero_or_pos t with rfl | ht
  · rwa [S.map_zero_apply]
  · exact semigroup_apply_mem_domain_of_pos hS ht u

/-- **The energy is nonincreasing at positive times**: if `S` is the semigroup of `q`, then
`q (S t u, S t u) ≤ q (S s u, S s u)` for `0 < s ≤ t` and every `u`, also outside the domain of
`q`. -/
theorem form_semigroup_apply_self_le_of_le (hS : S.generator = -q.operator hd) (hs : 0 < s)
    (hst : s ≤ t) (u : H) :
    q.form ⟨S t u, semigroup_apply_mem_domain_of_pos hS (hs.trans_le hst) u⟩
        ⟨S t u, semigroup_apply_mem_domain_of_pos hS (hs.trans_le hst) u⟩ ≤
      q.form ⟨S s u, semigroup_apply_mem_domain_of_pos hS hs u⟩
        ⟨S s u, semigroup_apply_mem_domain_of_pos hS hs u⟩ := by
  have hmem {r : ℝ≥0} (hr : 0 < r) : S r u ∈ S.generator.domain :=
    StronglyContinuousSemigroup.apply_mem_generator_domain_of_isFormalAdjoint
      (isFormalAdjoint_generator hS) hr u
  have h := StronglyContinuousSemigroup.antitone_neg_inner_generator_apply
    (isFormalAdjoint_generator hS) ⟨S s u, hmem hs⟩ (zero_le (a := t - s))
  simp only [S.map_zero_apply, S.map_tsub_apply_apply hst] at h
  rw [form_eq_neg_inner_generator hS ⟨S t u, hmem (hs.trans_le hst)⟩,
    form_eq_neg_inner_generator hS ⟨S s u, hmem hs⟩]
  exact h

/-- The energy at a positive time exceeds the initial energy by at most a multiple of the squared
distance of `S (t + t) u` from `u`. -/
private theorem form_semigroup_apply_self_le_sub (hS : S.generator = -q.operator hd) {γ : ℝ}
    (hγ : q.IsLowerBound γ) (u : q.domain) (ht : 0 < t) :
    q.form ⟨S t u, semigroup_apply_mem_domain hS u.property t⟩
        ⟨S t u, semigroup_apply_mem_domain hS u.property t⟩ ≤
      q.form u u - γ * ‖S (t + t) u - u‖ ^ 2 := by
  have hsymm := isFormalAdjoint_generator hS
  have hv : S t u ∈ S.generator.domain :=
    StronglyContinuousSemigroup.apply_mem_generator_domain_of_isFormalAdjoint hsymm ht _
  set w : q.domain := ⟨S (t + t) u, semigroup_apply_mem_domain hS u.property _⟩ with hw
  -- `q (S t v, u) = -⟪S t (B v), u⟫ = -⟪B v, S t u⟫ = q (v, v)` for `v = S t u`.
  have hcross : q.form w u = q.form ⟨S t u, semigroup_apply_mem_domain hS u.property t⟩
      ⟨S t u, semigroup_apply_mem_domain hS u.property t⟩ := by
    have h := form_eq_neg_inner_generator hS ⟨S t (S t u), S.map_mem_generator_domain t hv⟩ u
    rw [S.generator_map_generator_domain t ⟨S t u, hv⟩, S.inner_apply_eq_inner_apply hsymm] at h
    simp only [hw, S.map_add_apply]
    rw [h, form_eq_neg_inner_generator hS ⟨S t u, hv⟩]
  have hle := form_semigroup_apply_self_le_of_le hS ht (le_add_of_nonneg_left (zero_le (a := t)))
    (u : H)
  have hlow := (q.isLowerBound_iff).1 hγ (w - u)
  have hswap := q.form_apply_eq_star u w
  simp only [map_sub, LinearMap.sub_apply, hcross, hswap, star_trivial, RCLike.re_to_real,
    AddSubgroupClass.coe_sub] at hlow
  linarith

/-- **The energy is nonincreasing in time**: if `S` is the semigroup of `q`, then
`t ↦ q (S t u, S t u)` is nonincreasing on `[0, ∞)` for `u` in the domain of `q`. -/
theorem antitone_form_semigroup_apply_self (hS : S.generator = -q.operator hd) (u : q.domain) :
    Antitone fun t : ℝ≥0 ↦ q.form ⟨S t u, semigroup_apply_mem_domain hS u.property t⟩
      ⟨S t u, semigroup_apply_mem_domain hS u.property t⟩ := by
  intro s t hst
  rcases eq_zero_or_pos s with rfl | hs
  swap
  · exact form_semigroup_apply_self_le_of_le hS hs hst u
  rcases eq_zero_or_pos t with rfl | ht
  · exact le_rfl
  simp only [S.map_zero_apply]
  obtain ⟨γ, hγ⟩ := q.exists_isLowerBound
  have hlim : Tendsto (fun r : ℝ≥0 ↦ q.form u u - γ * ‖S (r + r) u - u‖ ^ 2) (𝓝[>] 0)
      (𝓝 (q.form u u)) := by
    have h0 : Tendsto (fun r : ℝ≥0 ↦ r + r) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (α := ℝ≥0) (x := 𝓝 0)).add tendsto_id
    have h := ((S.continuousAt_zero_tendsto (u : H)).comp h0).sub_const (u : H)
    have h' := ((h.norm.pow 2).const_mul γ).const_sub (q.form u u)
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT ht] with r hr
  exact (form_semigroup_apply_self_le_of_le hS hr.1 hr.2 u).trans
    (form_semigroup_apply_self_le_sub hS hγ u hr.1)

end TauCeti.SemiboundedForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Calculus.FDeriv.ParametricSum
import TauCeti.Topology.MetricSpace.Lebesgue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# `C¹`-small perturbations of compositions and iterates

Let `f₁ : E → F` and `f₂ : F → G` be differentiable maps of normed spaces, and let `K` be a
compact set. If `g₁` is `C¹`-close to `f₁` on `K`, meaning that its values and its derivatives
are uniformly close to those of `f₁` there, and `g₂` is `C¹`-close to `f₂` on a neighbourhood of
`f₁ '' K`, then `g₂ ∘ g₁` is `C¹`-close to `f₂ ∘ f₁` on `K`
(`IsCompact.exists_pos_forall_differentiableAt_comp_and_norm_sub_le`). Only the derivative of
`f₁` has to be continuous on `K`, and only the value and the derivative of `f₂` have to be
continuous at the points of `f₁ '' K`: by compactness they are then uniformly continuous at these
sets (`IsCompact.exists_pos_forall_mem_and_dist_lt`), which controls the error made by evaluating
`f₂` and its derivative at `g₁ x` instead of `f₁ x`.

Iterating, if `f : E → E` is `C¹` near the first `k` points of the orbits of the points of `K`,
then every map `g` which is `C¹`-close enough to `f` on a given neighbourhood `U` of these orbit
points has its `k`-th iterate `C¹`-close to `f^[k]` on `K`
(`IsCompact.exists_pos_forall_differentiableAt_iterate_and_norm_sub_le`). This is one ingredient
in showing that conditions on the iterates of a map, such as nondegeneracy of all its periodic
points of period at most `k` in a compact set, are open in the `C¹` topology, as a Baire argument
making all periodic points of a map nondegenerate up to a period cutoff needs. The other
ingredients, persistence of nondegenerate fixed points under `C¹`-small perturbations (applied to
`f^[k]` and `g^[k]`) and control of the periodic points of `g` in the compact set, are not proved
in this file.

The induction uses that `f^[k]` is `C¹` along the orbit (`TauCeti.contDiffAt_iterate`).

Local perturbations are compositions `f ∘ ψ` with a map `ψ` that is the identity outside a compact
set `S`. If `f` is `C¹` at the points of `S` and `ψ` is `C¹`-close enough to the identity on `S`,
then `f ∘ ψ` is `C¹`-close to `f` at every point, not only on `S`
(`IsCompact.exists_pos_forall_norm_comp_sub_le`). Likewise a strict bound `∂ᵥ f < φ` on a
directional derivative, with `φ` continuous, survives adding a function supported in a compact set
whose derivative in the direction `v` is small enough
(`IsCompact.exists_pos_forall_fderiv_add_apply_lt`), and so does adding a small combination
`∑ cᵢ hᵢ` of finitely many compactly supported `C¹` functions supported where the bound holds
(`TauCeti.exists_pos_forall_fderiv_add_sum_apply_lt`).

Perturbations are often built as compositions `g ∘ ψ` with maps `ψ` close to the identity in `C¹`
(`TauCeti.IsNearId`). Such maps compose with an explicit bound (`TauCeti.IsNearId.comp`), and a
`C¹`-open condition on `g` holds for `g ∘ ψ` once `ψ` is close enough to the identity
(`TauCeti.eventually_forall_isNearId_comp`). Closeness in value and derivative at every point
satisfies the triangle inequality (`TauCeti.norm_sub_and_norm_fderiv_sub_le_of_add_le`), so the
`C¹` distances of successive perturbations add up.

For a family of maps depending `C¹` on a parameter, an open condition on the derivative that holds
on a compact set at one parameter value persists for nearby parameters
(`IsCompact.eventually_forall_fderiv_mem`). An open condition that holds on a set `S` also
survives, on `S`, adding a map supported in a compact subset of `S` with small derivative
(`IsCompact.exists_pos_forall_fderiv_add_mem`). Finite combinations `∑ i, β i z • c i` of
compactly supported `C¹` functions `β i` are uniformly `C¹`-small for small coefficients `c i`
(`TauCeti.eventually_forall_norm_sum_smul_lt`).

## Main results

* `IsCompact.exists_pos_forall_differentiableAt_comp_and_norm_sub_le`: composition of `C¹`-close
  maps.
* `IsCompact.exists_pos_forall_differentiableAt_iterate_and_norm_sub_le`: iterates of `C¹`-close
  maps.
* `TauCeti.IsNearId`: closeness to the identity in `C¹`, with its composition law
  `TauCeti.IsNearId.comp`.
* `ContinuousLinearEquiv.norm_apply_apply_symm_sub_le`,
  `ContinuousLinearEquiv.norm_fderiv_comp_comp_symm_sub_id_le`: conjugating by a linear
  equivalence scales the closeness to the identity in value and derivative.
* `TauCeti.eventually_forall_isNearId_comp`: `C¹`-open conditions on `g` hold for `g ∘ ψ` with `ψ`
  close enough to the identity.
* `IsCompact.eventually_forall_norm_iterate_sub_le`: iterates of maps `C¹`-close everywhere.
* `IsCompact.exists_pos_forall_norm_comp_sub_le`: composition with a compactly supported
  `C¹`-small perturbation of the identity.
* `IsCompact.exists_pos_forall_fderiv_add_apply_lt`: strict bounds on a directional derivative
  survive compactly supported perturbations.
* `IsCompact.exists_pos_forall_fderiv_add_mem`: open conditions on the derivative survive
  compactly supported perturbations.
* `TauCeti.exists_pos_forall_fderiv_add_sum_apply_lt`: strict bounds on a directional derivative
  survive small combinations of compactly supported variations.
* `TauCeti.eventually_forall_norm_sum_smul_lt`: small combinations of compactly supported `C¹`
  functions are uniformly `C¹`-small.
* `TauCeti.norm_sub_and_norm_fderiv_sub_le_of_add_le`: the triangle inequality for closeness in
  value and derivative at every point.
* `IsCompact.eventually_forall_fderiv_mem`: open conditions on the derivatives of a `C¹` family
  on a compact set persist for nearby parameters.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, for the continuity of composition in the `C¹` topologies.
* R. C. Robinson, *Generic properties of conservative systems*, Amer. J. Math. 92 (1970),
  562–603, for the use of `C¹`-openness of conditions on iterates in the genericity of
  nondegenerate periodic points.
-/

public section

open ContinuousLinearMap Filter Metric Set Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Compositions of `C¹`-close maps are `C¹`-close.** Let `K` be compact, let `f₁` be
differentiable on `K` with derivative continuous on `K`, and let `f₂` be differentiable at the
points of `f₁ '' K` with derivative continuous there. For every `ε > 0` and every neighbourhood `U`
of `f₁ '' K` there is `δ > 0` with the following property. If `g₁` is differentiable at the points
of `K` and `δ`-close to `f₁` there in value and derivative, and `g₂` is differentiable at the
points of `U` and `δ`-close to `f₂` there in value and derivative, then at every point of `K` the
composition `g₂ ∘ g₁` is differentiable and `ε`-close to `f₂ ∘ f₁` in value and derivative. -/
theorem IsCompact.exists_pos_forall_differentiableAt_comp_and_norm_sub_le {K : Set E}
    (hK : IsCompact K) {f₁ : E → F} {f₂ : F → G}
    (hf₁ : ∀ x ∈ K, DifferentiableAt 𝕜 f₁ x) (hf₁' : ContinuousOn (fderiv 𝕜 f₁) K)
    (hf₂ : ∀ y ∈ f₁ '' K, DifferentiableAt 𝕜 f₂ y)
    (hf₂' : ∀ y ∈ f₁ '' K, ContinuousAt (fderiv 𝕜 f₂) y)
    {ε : ℝ} (hε : 0 < ε) {U : Set F} (hU : U ∈ 𝓝ˢ (f₁ '' K)) :
    ∃ δ > 0, ∀ g₁ : E → F, ∀ g₂ : F → G,
      (∀ x ∈ K, DifferentiableAt 𝕜 g₁ x) → (∀ x ∈ K, ‖g₁ x - f₁ x‖ ≤ δ) →
      (∀ x ∈ K, ‖fderiv 𝕜 g₁ x - fderiv 𝕜 f₁ x‖ ≤ δ) →
      (∀ y ∈ U, DifferentiableAt 𝕜 g₂ y) → (∀ y ∈ U, ‖g₂ y - f₂ y‖ ≤ δ) →
      (∀ y ∈ U, ‖fderiv 𝕜 g₂ y - fderiv 𝕜 f₂ y‖ ≤ δ) →
      ∀ x ∈ K, DifferentiableAt 𝕜 (g₂ ∘ g₁) x ∧ ‖(g₂ ∘ g₁) x - (f₂ ∘ f₁) x‖ ≤ ε ∧
        ‖fderiv 𝕜 (g₂ ∘ g₁) x - fderiv 𝕜 (f₂ ∘ f₁) x‖ ≤ ε := by
  have hL : IsCompact (f₁ '' K) :=
    hK.image_of_continuousOn fun x hx ↦ (hf₁ x hx).continuousAt.continuousWithinAt
  -- Bounds for the derivatives of `f₁` on `K` and of `f₂` on `f₁ '' K`, made nonnegative.
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hf₁'
  obtain ⟨M₂, hM₂⟩ := hL.exists_bound_of_continuousOn (continuousOn_of_forall_continuousAt hf₂')
  set B : ℝ := |M₁| + 1
  have hB : 0 < B := by positivity
  set τ : ℝ := ε / (2 * B)
  have hτ : 0 < τ := by positivity
  have hτB : τ * B = ε / 2 := by simp only [τ]; field_simp
  -- Radii near `f₁ '' K` for staying in `U` and for the continuity of `f₂` and its derivative.
  obtain ⟨η₁, hη₁, H₁⟩ := hL.exists_pos_forall_mem_and_dist_lt hU
    (fun y hy ↦ (hf₂ y hy).continuousAt) (half_pos hε)
  obtain ⟨η₂, hη₂, H₂⟩ := hL.exists_pos_forall_mem_and_dist_lt hU hf₂' hτ
  set A : ℝ := B + |M₂|
  set δ : ℝ := min (min 1 (ε / 2)) (min (min η₁ η₂ / 2) (ε / (2 * A)))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδη : δ < min η₁ η₂ :=
    (min_le_right _ _).trans_lt <| (min_le_left _ _).trans_lt (half_lt_self (lt_min hη₁ hη₂))
  have hδA : δ * A ≤ ε / 2 := by
    have : δ ≤ ε / (2 * A) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨δ, hδ, fun g₁ g₂ hg₁ hg₁₀ hg₁₁ hg₂ hg₂₀ hg₂₁ x hx ↦ ?_⟩
  have hy : f₁ x ∈ f₁ '' K := mem_image_of_mem f₁ hx
  have hd : dist (g₁ x) (f₁ x) < min η₁ η₂ := by rw [dist_eq_norm]; exact (hg₁₀ x hx).trans_lt hδη
  obtain ⟨hz, hf₂z⟩ := H₁ (f₁ x) hy (g₁ x) (hd.trans_le (min_le_left _ _))
  obtain ⟨-, hDf₂z⟩ := H₂ (f₁ x) hy (g₁ x) (hd.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at hf₂z hDf₂z
  refine ⟨(hg₂ _ hz).comp x (hg₁ x hx), ?_, ?_⟩
  · -- The value: compare `g₂ (g₁ x)` with `f₂ (g₁ x)`, and that with `f₂ (f₁ x)`.
    calc ‖(g₂ ∘ g₁) x - (f₂ ∘ f₁) x‖
        ≤ ‖g₂ (g₁ x) - f₂ (g₁ x)‖ + ‖f₂ (g₁ x) - f₂ (f₁ x)‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ δ + ε / 2 := add_le_add (hg₂₀ _ hz) hf₂z.le
      _ ≤ ε := by linarith
  · -- The derivative, by the chain rule and the three-term estimate for compositions.
    rw [fderiv_comp x (hg₂ _ hz) (hg₁ x hx), fderiv_comp x (hf₂ _ hy) (hf₁ x hx)]
    have hP : ‖fderiv 𝕜 g₂ (g₁ x) - fderiv 𝕜 f₂ (f₁ x)‖ ≤ δ + τ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (fderiv 𝕜 f₂ (g₁ x)) _).trans
        (add_le_add (hg₂₁ _ hz) hDf₂z.le)
    have hQ : ‖fderiv 𝕜 g₁ x - fderiv 𝕜 f₁ x‖ ≤ δ := hg₁₁ x hx
    have hQ1 : ‖fderiv 𝕜 g₁ x - fderiv 𝕜 f₁ x‖ ≤ 1 := hQ.trans hδ1
    have hDf₁ : ‖fderiv 𝕜 f₁ x‖ ≤ |M₁| := (hM₁ x hx).trans (le_abs_self _)
    have hDf₂ : ‖fderiv 𝕜 f₂ (f₁ x)‖ ≤ |M₂| := (hM₂ _ hy).trans (le_abs_self _)
    calc _ ≤ _ := norm_comp_sub_comp_le _ _ _ _
      _ ≤ (δ + τ) * 1 + (δ + τ) * |M₁| + |M₂| * δ := by gcongr
      _ = δ * A + τ * B := by simp only [A, B]; ring
      _ ≤ ε := by linarith

/-- **Iterates of `C¹`-close maps are `C¹`-close.** Let `K` be compact and let `f` be `C¹` at the
first `k` points `f^[j] x`, `j < k`, of the orbit of every `x ∈ K`. For every `ε > 0` and every
neighbourhood `U` of these orbit points there is `δ > 0` with the following property. If `g` is
differentiable at the points of `U` and `δ`-close to `f` there in value and derivative, then at
every point of `K` the iterate `g^[k]` is differentiable and `ε`-close to `f^[k]` in value and
derivative. -/
theorem IsCompact.exists_pos_forall_differentiableAt_iterate_and_norm_sub_le {K : Set E}
    (hK : IsCompact K) {f : E → E} {k : ℕ} (hf : ∀ j < k, ∀ x ∈ K, ContDiffAt 𝕜 1 f (f^[j] x))
    {ε : ℝ} (hε : 0 < ε) {U : Set E} (hU : U ∈ 𝓝ˢ (⋃ j < k, f^[j] '' K)) :
    ∃ δ > 0, ∀ g : E → E, (∀ y ∈ U, DifferentiableAt 𝕜 g y) → (∀ y ∈ U, ‖g y - f y‖ ≤ δ) →
      (∀ y ∈ U, ‖fderiv 𝕜 g y - fderiv 𝕜 f y‖ ≤ δ) →
      ∀ x ∈ K, DifferentiableAt 𝕜 g^[k] x ∧ ‖g^[k] x - f^[k] x‖ ≤ ε ∧
        ‖fderiv 𝕜 g^[k] x - fderiv 𝕜 f^[k] x‖ ≤ ε := by
  induction k generalizing ε with
  | zero =>
    exact ⟨1, one_pos, fun g _ _ _ x _ ↦ ⟨differentiableAt_id, by simp [hε.le], by simp [hε.le]⟩⟩
  | succ k ih =>
    -- Write `g^[k + 1] = g ∘ g^[k]` and compose the inductive hypothesis with the closeness of
    -- `g` to `f` near `f^[k] '' K`.
    have hfk (x : E) (hx : x ∈ K) : ContDiffAt 𝕜 1 f^[k] x :=
      TauCeti.contDiffAt_iterate fun j hj ↦ hf j (by omega) x hx
    have hUk : U ∈ 𝓝ˢ (f^[k] '' K) :=
      nhdsSet_mono (subset_iUnion₂ (s := fun j (_ : j < k + 1) ↦ f^[j] '' K) k (by omega)) hU
    have hU' : U ∈ 𝓝ˢ (⋃ j < k, f^[j] '' K) := nhdsSet_mono
      (iUnion₂_subset fun j hj ↦ subset_iUnion₂ (s := fun j (_ : j < k + 1) ↦ f^[j] '' K) j
        (by omega)) hU
    obtain ⟨δ₁, hδ₁, h₁⟩ := hK.exists_pos_forall_differentiableAt_comp_and_norm_sub_le
      (fun x hx ↦ (hfk x hx).differentiableAt one_ne_zero)
      (continuousOn_of_forall_continuousAt fun x hx ↦ (hfk x hx).continuousAt_fderiv one_ne_zero)
      (by rintro _ ⟨x, hx, rfl⟩; exact (hf k (by omega) x hx).differentiableAt one_ne_zero)
      (by rintro _ ⟨x, hx, rfl⟩; exact (hf k (by omega) x hx).continuousAt_fderiv one_ne_zero)
      hε hUk
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih (fun j hj ↦ hf j (by omega)) hδ₁ hU'
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun g hg hg₀ hg₁ x hx ↦ ?_⟩
    have hk := h₂ g hg (fun y hy ↦ (hg₀ y hy).trans (min_le_right _ _))
      (fun y hy ↦ (hg₁ y hy).trans (min_le_right _ _))
    rw [Function.iterate_succ', Function.iterate_succ']
    exact h₁ g^[k] g (fun x hx ↦ (hk x hx).1) (fun x hx ↦ (hk x hx).2.1)
      (fun x hx ↦ (hk x hx).2.2) hg (fun y hy ↦ (hg₀ y hy).trans (min_le_left _ _))
      (fun y hy ↦ (hg₁ y hy).trans (min_le_left _ _)) x hx

/-- **Iterates of maps `C¹`-close everywhere.** Let `K` be compact and let `f` be `C¹`. For every
`ε > 0` and all small enough `δ > 0`, every differentiable map `g` that is `δ`-close to `f` in
value and derivative at every point has its iterate `g^[k]` `ε`-close to `f^[k]` on `K`. This is
the global form of `IsCompact.exists_pos_forall_differentiableAt_iterate_and_norm_sub_le`, stated
as an eventual property so that several such conditions on `δ` can be combined. -/
theorem IsCompact.eventually_forall_norm_iterate_sub_le {K : Set E} (hK : IsCompact K) {f : E → E}
    (hf : ContDiff 𝕜 1 f) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ g : E → E, Differentiable 𝕜 g → (∀ y, ‖g y - f y‖ ≤ δ) →
      (∀ y, ‖fderiv 𝕜 g y - fderiv 𝕜 f y‖ ≤ δ) → ∀ x ∈ K, ‖g^[k] x - f^[k] x‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := hK.exists_pos_forall_differentiableAt_iterate_and_norm_sub_le
    (k := k) (fun _ _ _ _ ↦ hf.contDiffAt) hε univ_mem
  filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' g hg h₀ h₁ x hx
  exact (h g (fun y _ ↦ hg y) (fun y _ ↦ (h₀ y).trans hδ'.2.le)
    (fun y _ ↦ (h₁ y).trans hδ'.2.le) x hx).2.1

/-- **Compactly supported `C¹`-small perturbations of the identity.** Let `S` be compact and let
`f` be `C¹` at the points of `S`. For every `ε > 0` there is `δ > 0` with the following property.
If `ψ` is the identity outside `S`, differentiable at the points of `S` and `δ`-close to the
identity there in value and derivative, then `f ∘ ψ` is `ε`-close to `f` in value and derivative
at every point. -/
theorem IsCompact.exists_pos_forall_norm_comp_sub_le {S : Set E} (hS : IsCompact S) {f : E → F}
    (hf : ∀ x ∈ S, ContDiffAt 𝕜 1 f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ψ : E → E, (∀ x ∉ S, ψ x = x) → (∀ x ∈ S, DifferentiableAt 𝕜 ψ x) →
      (∀ x ∈ S, ‖ψ x - x‖ ≤ δ) → (∀ x ∈ S, ‖fderiv 𝕜 ψ x - ContinuousLinearMap.id 𝕜 E‖ ≤ δ) →
      ∀ x, ‖f (ψ x) - f x‖ ≤ ε ∧ ‖fderiv 𝕜 (f ∘ ψ) x - fderiv 𝕜 f x‖ ≤ ε := by
  -- `f` is `C¹` near `S`, so on this neighbourhood it is its own `0`-close perturbation.
  have hU : {y | ContDiffAt 𝕜 1 f y} ∈ 𝓝ˢ (id '' S) := by
    rw [image_id, mem_nhdsSet_iff_forall]
    exact fun x hx ↦ (hf x hx).eventually (by simp)
  obtain ⟨δ, hδ, h⟩ := hS.exists_pos_forall_differentiableAt_comp_and_norm_sub_le
    (fun x _ ↦ differentiableAt_id) (continuousOn_const.congr fun _ _ ↦ fderiv_id)
    (fun y hy ↦ (hf y (by simpa using hy)).differentiableAt one_ne_zero)
    (fun y hy ↦ (hf y (by simpa using hy)).continuousAt_fderiv one_ne_zero) hε hU
  refine ⟨δ, hδ, fun ψ hψS hψ hψ₀ hψ₁ x ↦ ?_⟩
  by_cases hx : x ∈ S
  · obtain ⟨-, h₀, h₁⟩ := h ψ f hψ (by simpa using hψ₀) (by simpa [fderiv_id] using hψ₁)
      (fun y hy ↦ hy.differentiableAt one_ne_zero) (by simp [hδ.le]) (by simp [hδ.le]) x hx
    exact ⟨by simpa using h₀, by simpa using h₁⟩
  · -- Outside `S`, `ψ` is the identity near `x`.
    have hev : f ∘ ψ =ᶠ[𝓝 x] f := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [hψS y hy]
    rw [hψS x hx, hev.fderiv_eq]
    simp [hε.le]

/-- **Strict bounds on a directional derivative survive compactly supported perturbations.** Let
`f` be `C¹`, `φ` continuous and `v` a direction with `∂ᵥ f < φ` on a set `S`, and let `K ⊆ S` be
compact. There is `ε > 0` such that for every differentiable `k` supported in `K` whose derivative
in the direction `v` is less than `ε` in absolute value, `∂ᵥ (f + k) < φ` still holds on `S`. -/
theorem IsCompact.exists_pos_forall_fderiv_add_apply_lt [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact K) {f φ : E → ℝ} (hf : ContDiff ℝ 1 f) (hφ : Continuous φ) {v : E}
    {S : Set E} (hlt : ∀ z ∈ S, fderiv ℝ f z v < φ z) (hKS : K ⊆ S) :
    ∃ ε > 0, ∀ k : E → ℝ, Differentiable ℝ k → tsupport k ⊆ K →
      (∀ z, |fderiv ℝ k z v| < ε) → ∀ z ∈ S, fderiv ℝ (f + k) z v < φ z := by
  -- The margin `φ - ∂ᵥ f` is continuous and positive on `K`, so bounded below there by some
  -- `ε > 0`.
  have hcont : Continuous fun z ↦ φ z - fderiv ℝ f z v :=
    hφ.sub ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨ε, hε, hεK⟩ :=
    hK.exists_forall_le' hcont.continuousOn fun z hz ↦ sub_pos.2 (hlt z (hKS hz))
  refine ⟨ε, hε, fun k hk hkK hkε z hz ↦ ?_⟩
  rw [fderiv_add (hf.differentiable one_ne_zero z) (hk z), add_apply]
  by_cases hzK : z ∈ K
  · have := hεK z hzK
    have := (abs_lt.1 (hkε z)).2
    linarith
  · rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hzK (hkK h), zero_apply, add_zero]
    exact hlt z hz

/-- **Open conditions on the derivative survive compactly supported perturbations.** Let `f` be
`C¹`, let `s` be an open set of continuous linear maps containing the derivative of `f` at every
point of a set `S`, and let `K ⊆ S` be compact. There is `ε > 0` such that for every differentiable
`k` supported in `K` whose derivative has norm less than `ε`, the derivative of `f + k` still lies
in `s` at every point of `S`. -/
theorem IsCompact.exists_pos_forall_fderiv_add_mem {K : Set E} (hK : IsCompact K) {f : E → F}
    (hf : ContDiff 𝕜 1 f) {s : Set (E →L[𝕜] F)} (hs : IsOpen s) {S : Set E}
    (hfs : ∀ z ∈ S, fderiv 𝕜 f z ∈ s) (hKS : K ⊆ S) :
    ∃ ε > 0, ∀ k : E → F, Differentiable 𝕜 k → tsupport k ⊆ K → (∀ z, ‖fderiv 𝕜 k z‖ < ε) →
      ∀ z ∈ S, fderiv 𝕜 (f + k) z ∈ s := by
  obtain ⟨ε, hε, hεs⟩ := (hK.image (hf.continuous_fderiv one_ne_zero)).exists_thickening_subset_open
    hs (Set.image_subset_iff.2 fun z hz ↦ hfs z (hKS hz))
  refine ⟨ε, hε, fun k hk hkK hkε z hz ↦ ?_⟩
  rw [fderiv_add (hf.differentiable one_ne_zero z) (hk z)]
  by_cases hzK : z ∈ K
  · exact hεs (Metric.mem_thickening_iff.2 ⟨_, Set.mem_image_of_mem _ hzK, by simpa using hkε z⟩)
  · rw [fderiv_of_notMem_tsupport 𝕜 fun h ↦ hzK (hkK h), add_zero]
    exact hfs z hz

/-- **Open conditions on the derivative persist in a `C¹` family.** Let `f x : F → G` be a family
of maps, jointly `C¹` in the parameter `x` and the variable. If the derivative of `f x₀` lies in an
open set `s` at every point of a compact set `K`, then so does the derivative of `f x` for every
parameter `x` close enough to `x₀`: the partial derivative is continuous in `(x, z)`. -/
theorem IsCompact.eventually_forall_fderiv_mem {f : E → F → G} {K : Set F} (hK : IsCompact K)
    (hf : ContDiff 𝕜 1 (Function.uncurry f)) {s : Set (F →L[𝕜] G)} (hs : IsOpen s) {x₀ : E}
    (h₀ : ∀ z ∈ K, fderiv 𝕜 (f x₀) z ∈ s) :
    ∀ᶠ x in 𝓝 x₀, ∀ z ∈ K, fderiv 𝕜 (f x) z ∈ s := by
  have hc : Continuous fun q : E × F ↦ fderiv 𝕜 (f q.1) q.2 :=
    (ContDiff.fderiv (f := fun q : E × F ↦ f q.1) (m := 1) (n := 0)
      (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
      (by norm_num)).continuous
  exact hK.eventually_forall_of_forall_eventually fun z hz ↦
    hc.continuousAt.preimage_mem_nhds (hs.mem_nhds (h₀ z hz))

/-! ### Conjugation by a linear equivalence -/

/-- **Displacement of a conjugate.** If `ψ` moves no point by more than `a`, its conjugate
`e ∘ ψ ∘ e⁻¹` by a continuous linear equivalence `e` moves no point by more than `‖e‖ a`. -/
theorem ContinuousLinearEquiv.norm_apply_apply_symm_sub_le (e : E ≃L[𝕜] F) {ψ : E → E} {a : ℝ}
    (h : ∀ w, ‖ψ w - w‖ ≤ a) (z : F) : ‖e (ψ (e.symm z)) - z‖ ≤ ‖(e : E →L[𝕜] F)‖ * a := by
  calc ‖e (ψ (e.symm z)) - z‖ = ‖(e : E →L[𝕜] F) (ψ (e.symm z) - e.symm z)‖ := by
        rw [ContinuousLinearEquiv.coe_coe, map_sub, e.apply_symm_apply]
    _ ≤ ‖(e : E →L[𝕜] F)‖ * a :=
        ((e : E →L[𝕜] F).le_opNorm _).trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))

/-- **Derivative of a conjugate.** If the derivative of `ψ` is within `b` of the identity
everywhere, the derivative of its conjugate `e ∘ ψ ∘ e⁻¹` by a continuous linear equivalence `e` is
within `‖e‖ b ‖e⁻¹‖` of the identity everywhere. -/
theorem ContinuousLinearEquiv.norm_fderiv_comp_comp_symm_sub_id_le (e : E ≃L[𝕜] F) {ψ : E → E}
    {b : ℝ} (h : ∀ w, ‖fderiv 𝕜 ψ w - ContinuousLinearMap.id 𝕜 E‖ ≤ b) (z : F) :
    ‖fderiv 𝕜 (e ∘ ψ ∘ e.symm) z - ContinuousLinearMap.id 𝕜 F‖ ≤
      ‖(e : E →L[𝕜] F)‖ * (b * ‖(e.symm : F →L[𝕜] E)‖) := by
  -- `D(e ∘ ψ ∘ e⁻¹) - 1 = e ∘ (Dψ - 1) ∘ e⁻¹`.
  have hid : ContinuousLinearMap.id 𝕜 F = (e : E →L[𝕜] F).comp
      ((ContinuousLinearMap.id 𝕜 E).comp (e.symm : F →L[𝕜] E)) := by
    ext v
    simp
  rw [e.comp_fderiv, e.symm.comp_right_fderiv, hid, ← ContinuousLinearMap.comp_sub,
    ← ContinuousLinearMap.sub_comp]
  exact ((e : E →L[𝕜] F).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))) (norm_nonneg _))

namespace TauCeti

/-- **Small combinations of compactly supported variations keep a strict derivative bound.** Let
`f` be `C¹`, `φ` continuous and `v` a direction with `∂ᵥ f < φ` on a set `S`, and let
`h₁, …, hₘ` be compactly supported `C¹` functions supported in `S`. There is `ε > 0` such that
`∂ᵥ (f + ∑ cᵢ hᵢ) < φ` on `S` whenever every `|cᵢ| ≤ ε`. -/
theorem exists_pos_forall_fderiv_add_sum_apply_lt [NormedSpace ℝ E] {f φ : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hφ : Continuous φ) {v : E} {S : Set E}
    (hlt : ∀ z ∈ S, fderiv ℝ f z v < φ z) {m : ℕ} {h : Fin m → E → ℝ}
    (hh : ∀ i, ContDiff ℝ 1 (h i)) (hc : ∀ i, HasCompactSupport (h i))
    (hS : ∀ i, tsupport (h i) ⊆ S) :
    ∃ ε > 0, ∀ c : Fin m → ℝ, (∀ i, |c i| ≤ ε) → ∀ z ∈ S,
      fderiv ℝ (f + fun z ↦ ∑ i, c i * h i z) z v < φ z := by
  -- The supports lie in the compact set `K`, the union of the supports.
  set K : Set E := ⋃ i, tsupport (h i)
  have hK : IsCompact K := isCompact_iUnion fun i ↦ hc i
  obtain ⟨ε₀, hε₀, hA⟩ := hK.exists_pos_forall_fderiv_add_apply_lt hf hφ hlt (iUnion_subset hS)
  -- A common bound `M'` for the derivatives of the `hᵢ` in the direction `v`.
  choose M hM using fun i ↦
    ((hh i).continuous_fderiv one_ne_zero).bounded_above_of_compact_support ((hc i).fderiv ℝ)
  set M' := (∑ i, max (M i) 0) * ‖v‖
  have hM' (i : Fin m) (w : E) : |fderiv ℝ (h i) w v| ≤ M' := by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ (h i) w v‖ ≤ ‖fderiv ℝ (h i) w‖ * ‖v‖ := le_opNorm _ _
      _ ≤ max (M i) 0 * ‖v‖ := by gcongr; exact (hM i w).trans (le_max_left _ _)
      _ ≤ (∑ j, max (M j) 0) * ‖v‖ := by
        gcongr
        exact Finset.single_le_sum (f := fun j ↦ max (M j) 0) (fun _ _ ↦ le_max_right _ _)
          (Finset.mem_univ i)
  have hden : 0 < m * M' + 1 := by positivity
  refine ⟨ε₀ / (m * M' + 1), div_pos hε₀ hden, fun c hcε ↦ ?_⟩
  -- The derivative of the combination is `∑ cᵢ Dhᵢ`.
  have hsum (z : E) : HasFDerivAt (fun z ↦ ∑ i, c i * h i z)
      (∑ i, c i • fderiv ℝ (h i) z) z :=
    HasFDerivAt.fun_sum fun i _ ↦
      (((hh i).differentiable one_ne_zero z).hasFDerivAt).const_mul (c i)
  refine hA _ (fun z ↦ (hsum z).differentiableAt) ?_ fun z ↦ ?_
  · refine closure_minimal (fun z hz ↦ ?_) hK.isClosed
    by_contra hzK
    refine hz (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hzK (mem_iUnion.2 ⟨i, h'⟩), mul_zero]
  · -- The derivative of the combination in the direction `v` is `∑ cᵢ ∂ᵥ hᵢ`, bounded by `m ε M'`.
    rw [(hsum z).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hterm (i : Fin m) : |c i * fderiv ℝ (h i) z v| ≤ ε₀ / (m * M' + 1) * M' := by
      rw [abs_mul]
      exact mul_le_mul (hcε i) (hM' i _) (abs_nonneg _) (div_pos hε₀ hden).le
    calc |∑ i, c i * fderiv ℝ (h i) z v|
        ≤ ∑ i : Fin m, ε₀ / (m * M' + 1) * M' :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
      _ = ε₀ * (m * M' / (m * M' + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ < ε₀ * 1 := mul_lt_mul_of_pos_left
          ((div_lt_one hden).2 (lt_add_one _)) hε₀
      _ = ε₀ := mul_one ε₀

section SumSMul

variable {ι : Type*} [Fintype ι] {β : ι → E → 𝕜}

/-- **Small combinations of compactly supported functions are `C¹`-small.** The combinations
`z ↦ ∑ i, β i z • c i` of finitely many compactly supported `C¹` functions `β i` are, uniformly in
`z`, small together with their derivatives for all small enough coefficients `c`. -/
theorem eventually_forall_norm_sum_smul_lt (hβ : ∀ i, ContDiff 𝕜 1 (β i))
    (hβc : ∀ i, HasCompactSupport (β i)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c in 𝓝 (0 : ι → F), ∀ z, ‖∑ i, β i z • c i‖ < δ ∧
      ‖fderiv 𝕜 (fun z ↦ ∑ i, β i z • c i) z‖ < δ := by
  choose A hA using fun i ↦ (hβc i).exists_bound_of_continuous (hβ i).continuous
  choose B hB using fun i ↦ ((hβc i).fderiv 𝕜).exists_bound_of_continuous
    ((hβ i).continuous_fderiv one_ne_zero)
  have hlim (C : ι → ℝ) : ∀ᶠ c in 𝓝 (0 : ι → F), ∑ i, C i * ‖c i‖ < δ := by
    have hc : Continuous fun c : ι → F ↦ ∑ i, C i * ‖c i‖ := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [hlim A, hlim B] with c hcA hcB z
  refine ⟨(norm_sum_le_of_le _ fun i _ ↦ ?_).trans_lt hcA, ?_⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hA i z) (norm_nonneg _)
  · rw [fderiv_sum_smul (fun i ↦ (hβ i).differentiable one_ne_zero z)]
    refine (norm_sum_le_of_le _ fun i _ ↦ ?_).trans_lt hcB
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hB i z) (norm_nonneg _)

end SumSMul

/-- **Closeness in value and derivative satisfies the triangle inequality.** If `f₁` is within
`a` of `f₀` and `f₂` within `b` of `f₁`, in value and derivative at every point, then `f₂` is
within any `c ≥ a + b` of `f₀`. -/
theorem norm_sub_and_norm_fderiv_sub_le_of_add_le {f₀ f₁ f₂ : E → F} {a b c : ℝ}
    (h₁₀ : ∀ y, ‖f₁ y - f₀ y‖ ≤ a) (h₁₁ : ∀ y, ‖fderiv 𝕜 f₁ y - fderiv 𝕜 f₀ y‖ ≤ a)
    (h₂₀ : ∀ y, ‖f₂ y - f₁ y‖ ≤ b) (h₂₁ : ∀ y, ‖fderiv 𝕜 f₂ y - fderiv 𝕜 f₁ y‖ ≤ b)
    (habc : a + b ≤ c) :
    (∀ y, ‖f₂ y - f₀ y‖ ≤ c) ∧ ∀ y, ‖fderiv 𝕜 f₂ y - fderiv 𝕜 f₀ y‖ ≤ c :=
  ⟨fun y ↦ (norm_sub_le_norm_sub_add_norm_sub _ (f₁ y) _).trans
      ((add_comm a b ▸ add_le_add (h₂₀ y) (h₁₀ y)).trans habc),
    fun y ↦ (norm_sub_le_norm_sub_add_norm_sub _ (fderiv 𝕜 f₁ y) _).trans
      ((add_comm a b ▸ add_le_add (h₂₁ y) (h₁₁ y)).trans habc)⟩

/-! ### Maps close to the identity in `C¹` -/

/-- A self-map `ψ` is `η`-close to the identity in `C¹`: it is differentiable, moves no point by
more than `η`, and its derivative is within `η` of the identity everywhere. -/
structure IsNearId (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (η : ℝ) (ψ : E → E) : Prop where
  /-- A map close to the identity in `C¹` is differentiable. -/
  differentiable : Differentiable 𝕜 ψ
  /-- A map `η`-close to the identity in `C¹` moves no point by more than `η`. -/
  norm_sub_le (w : E) : ‖ψ w - w‖ ≤ η
  /-- The derivative of a map `η`-close to the identity in `C¹` is within `η` of the identity. -/
  norm_fderiv_sub_id_le (w : E) : ‖fderiv 𝕜 ψ w - ContinuousLinearMap.id 𝕜 E‖ ≤ η

/-- The identity is `η`-close to itself in `C¹` for every `η ≥ 0`. -/
theorem isNearId_id {η : ℝ} (hη : 0 ≤ η) : IsNearId 𝕜 η (id : E → E) :=
  ⟨differentiable_id, by simpa using hη, by simpa [fderiv_id] using hη⟩

/-- The bound of a map close to the identity in `C¹` is nonnegative. -/
theorem IsNearId.nonneg {η : ℝ} {ψ : E → E} (h : IsNearId 𝕜 η ψ) : 0 ≤ η :=
  (norm_nonneg _).trans (h.norm_sub_le 0)

/-- Closeness to the identity in `C¹` is monotone in the bound. -/
theorem IsNearId.mono {η η' : ℝ} {ψ : E → E} (h : IsNearId 𝕜 η ψ) (hη : η ≤ η') :
    IsNearId 𝕜 η' ψ :=
  ⟨h.differentiable, fun w ↦ (h.norm_sub_le w).trans hη,
    fun w ↦ (h.norm_fderiv_sub_id_le w).trans hη⟩

/-- The composition of a map `a`-close to the identity in `C¹` with one `b`-close to it is
`(a + b + a * b)`-close to it. -/
theorem IsNearId.comp {a b : ℝ} {Ψ ψ : E → E} (hΨ : IsNearId 𝕜 a Ψ) (hψ : IsNearId 𝕜 b ψ) :
    IsNearId 𝕜 (a + b + a * b) (Ψ ∘ ψ) := by
  have ha : 0 ≤ a := hΨ.nonneg
  have hb : 0 ≤ b := hψ.nonneg
  obtain ⟨hΨd, hΨ₀, hΨ₁⟩ := hΨ
  obtain ⟨hψd, hψ₀, hψ₁⟩ := hψ
  refine ⟨hΨd.comp hψd, fun w ↦ ?_, fun w ↦ ?_⟩
  · calc ‖Ψ (ψ w) - w‖ ≤ ‖Ψ (ψ w) - ψ w‖ + ‖ψ w - w‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ a + b := add_le_add (hΨ₀ _) (hψ₀ w)
      _ ≤ a + b + a * b := le_add_of_nonneg_right (mul_nonneg ha hb)
  · -- `DΨ ∘ Dψ - 1 = (DΨ - 1) ∘ Dψ + (Dψ - 1)`, and `‖Dψ‖ ≤ 1 + b`.
    set A := fderiv 𝕜 Ψ (ψ w)
    set B := fderiv 𝕜 ψ w
    have hB : ‖B‖ ≤ 1 + b := by
      calc ‖B‖ = ‖(B - ContinuousLinearMap.id 𝕜 E) + ContinuousLinearMap.id 𝕜 E‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖B - ContinuousLinearMap.id 𝕜 E‖ + ‖ContinuousLinearMap.id 𝕜 E‖ := norm_add_le _ _
        _ ≤ b + 1 := add_le_add (hψ₁ w) ContinuousLinearMap.norm_id_le
        _ = 1 + b := add_comm _ _
    rw [fderiv_comp w (hΨd _) (hψd w)]
    calc ‖A.comp B - ContinuousLinearMap.id 𝕜 E‖
        = ‖(A - ContinuousLinearMap.id 𝕜 E).comp B + (B - ContinuousLinearMap.id 𝕜 E)‖ := by
          congr 1
          ext v
          simp
      _ ≤ ‖A - ContinuousLinearMap.id 𝕜 E‖ * ‖B‖ + ‖B - ContinuousLinearMap.id 𝕜 E‖ :=
          (norm_add_le _ _).trans (add_le_add_left (ContinuousLinearMap.opNorm_comp_le _ _) _)
      _ ≤ a * (1 + b) + b := by gcongr; exacts [hΨ₁ _, hψ₁ w]
      _ = a + b + a * b := by ring

/-- A conclusion about the maps `C¹`-close to a `C¹` map `g` on a compact set `U` holds for the
compositions `g ∘ ψ` with every `ψ` close enough to the identity in `C¹`. -/
theorem eventually_forall_isNearId_comp {g : E → E} (hg : ContDiff 𝕜 1 g) {U : Set E}
    (hU : IsCompact U) {Q : (E → E) → Prop}
    (h : ∃ δ > 0, ∀ g' : E → E, (∀ y ∈ U, DifferentiableAt 𝕜 g' y) →
      (∀ y ∈ U, ‖g' y - g y‖ ≤ δ) → (∀ y ∈ U, ‖fderiv 𝕜 g' y - fderiv 𝕜 g y‖ ≤ δ) → Q g') :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ψ, IsNearId 𝕜 η ψ → Q (g ∘ ψ) := by
  obtain ⟨δ, hδ, hQ⟩ := h
  obtain ⟨η₀, hη₀, hcomp⟩ := hU.exists_pos_forall_differentiableAt_comp_and_norm_sub_le
    (f₁ := id) (f₂ := g) (fun x _ ↦ differentiableAt_id)
    ((continuousOn_const (c := ContinuousLinearMap.id 𝕜 E)).congr fun _ _ ↦ fderiv_id)
    (fun y _ ↦ hg.differentiable one_ne_zero y)
    (fun y _ ↦ (hg.continuous_fderiv one_ne_zero).continuousAt) hδ univ_mem
  filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη ψ ⟨hψd, hψ₀, hψ₁⟩
  have H := hcomp ψ g (fun x _ ↦ hψd x) (fun x _ ↦ (hψ₀ x).trans hη.2.le)
    (fun x _ ↦ by rw [fderiv_id]; exact (hψ₁ x).trans hη.2.le)
    (fun y _ ↦ hg.differentiable one_ne_zero y) (fun y _ ↦ by simp [hη₀.le])
    (fun y _ ↦ by simp [hη₀.le])
  exact hQ _ (fun y hy ↦ (H y hy).1) (fun y hy ↦ (H y hy).2.1) fun y hy ↦ (H y hy).2.2

end TauCeti

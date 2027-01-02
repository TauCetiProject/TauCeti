/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.ClosedProperConvex
public import TauCeti.Analysis.Convex.NormalCone.Basic
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj
public import TauCeti.Analysis.InnerProductSpace.Resolvent
import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
import TauCeti.Analysis.Convex.Subdifferential.MaximalMonotone

/-!
# The proximal map of a closed proper convex function

Let `g : E → EReal` be an extended-real function on a real Hilbert space and `η > 0`. The
*proximal map* `prox g η` sends `x` to the minimizer of the penalized function
`u ↦ g u + ‖u - x‖² / (2η)`. It is an implicit gradient step for `g`, and it is the building
block of proximal gradient descent and its accelerated forms.

For closed proper convex `g` the minimizer exists and is unique (`TauCeti.existsUnique_prox`),
and it is characterized by the subgradient condition `η⁻¹ • (x - p) ∈ ∂g(p)`
(`TauCeti.eq_prox_iff`). So `prox g η` is the resolvent of the subdifferential of `g`
(`TauCeti.resolvent_subdifferential_eq_prox`), which makes it firmly nonexpansive
(`TauCeti.firmlyNonexpansiveOn_prox`). Its fixed points are the minimizers of `g`
(`TauCeti.prox_eq_self_iff`).

The link between the two descriptions is the inequality
`g p + (‖p - x‖² + ‖u - p‖²) / (2η) ≤ g u + ‖u - x‖² / (2η)`, valid for every `u`, whenever
`η⁻¹ • (x - p) ∈ ∂g(p)`. It needs no hypothesis on `g`, and it says that `p` minimizes the
penalized function with quadratic growth, so that `p` is the only minimizer. Conversely, for
closed proper convex `g` a point `p` with this subgradient exists because the subdifferential is
maximal monotone.

## Main definitions

* `TauCeti.prox g η x`: the unique minimizer of `u ↦ g u + ‖u - x‖² / (2η)` when there is exactly
  one, and `x` otherwise.

## Main results

* `TauCeti.prox_eq_of_mem_subdifferential`: a point `p` with `η⁻¹ • (x - p) ∈ ∂g(p)` is
  `prox g η x`, for every function `g`.
* `TauCeti.existsUnique_prox`: existence and uniqueness of the minimizer.
* `TauCeti.eq_prox_iff`: the subdifferential characterization.
* `TauCeti.apply_prox_add_le`: quadratic growth of the penalized function at its minimizer, and
  `TauCeti.apply_prox_add_smul_add_le`, its form after a forward step, with the real-valued
  version `TauCeti.toReal_apply_prox_add_smul_add_le`.
* `TauCeti.moreauYosidaResolvent_eq_prox`: the Moreau–Yosida resolvent `J_η x` of `g` is
  `{prox g η x}`.
* `TauCeti.moreauYosida_eq_apply_prox_add`: the Moreau–Yosida approximation (Moreau envelope) of
  `g` at `x` is the minimum value `g p + ‖p - x‖² / (2η)`, `p = prox g η x`, of the penalized
  function.
* `TauCeti.firmlyNonexpansiveOn_prox`, `TauCeti.lipschitzWith_prox`: firm nonexpansiveness.
* `TauCeti.prox_constraintIndicator`: the proximal map of the indicator of a nonempty closed
  convex set is the metric projection onto it.
* `TauCeti.prox_half_norm_sq`: the proximal map of `‖·‖² / 2` is `x ↦ (1 + η)⁻¹ • x`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017: Definition 12.23,
  Propositions 12.28, 12.29 and 16.44, and Example 23.3.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti

section Defs

variable {E : Type*} [SeminormedAddCommGroup E] {g : E → EReal} {η : ℝ} {x p : E}

open scoped Classical in
/-- The *proximal map* `prox g η x`: the unique minimizer of `u ↦ g u + ‖u - x‖² / (2η)` when
there is exactly one, and `x` otherwise (Bauschke–Combettes, Definition 12.23). -/
noncomputable def prox (g : E → EReal) (η : ℝ) (x : E) : E :=
  if h : ∃! p, ∀ u, g p + ((‖p - x‖ ^ 2 / (2 * η) : ℝ) : EReal) ≤
    g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal) then h.choose else x

/-- Where the penalized function has exactly one minimizer, the proximal map minimizes it. -/
theorem apply_prox_add_le_of_existsUnique
    (h : ∃! p, ∀ u, g p + ((‖p - x‖ ^ 2 / (2 * η) : ℝ) : EReal) ≤
      g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal)) (u : E) :
    g (prox g η x) + ((‖prox g η x - x‖ ^ 2 / (2 * η) : ℝ) : EReal) ≤
      g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal) := by
  rw [prox, dite_eq_left h]
  exact h.choose_spec.1 u

/-- Where the penalized function has exactly one minimizer, the proximal map is that
minimizer. -/
theorem prox_eq_of_existsUnique
    (h : ∃! p, ∀ u, g p + ((‖p - x‖ ^ 2 / (2 * η) : ℝ) : EReal) ≤
      g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal))
    (hp : ∀ u, g p + ((‖p - x‖ ^ 2 / (2 * η) : ℝ) : EReal) ≤
      g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal)) : prox g η x = p :=
  h.unique (apply_prox_add_le_of_existsUnique h) hp

/-- Where the penalized function does not have exactly one minimizer, the proximal map returns
its argument. -/
theorem prox_eq_self_of_not_existsUnique
    (h : ¬∃! p, ∀ u, g p + ((‖p - x‖ ^ 2 / (2 * η) : ℝ) : EReal) ≤
      g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal)) : prox g η x = x := by
  rw [prox, dite_eq_right h]

/-- For `η ≥ 0`, the proximal map of the zero function is the identity. -/
@[simp]
theorem prox_zero (hη : 0 ≤ η) (x : E) : prox (0 : E → EReal) η x = x := by
  by_cases h : ∃! p, ∀ u, (0 : E → EReal) p + ((‖p - x‖ ^ 2 / (2 * η) : ℝ) : EReal) ≤
      (0 : E → EReal) u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal)
  · refine prox_eq_of_existsUnique h fun u ↦ ?_
    simp only [Pi.zero_apply, sub_self, norm_zero, zero_add, zero_pow two_ne_zero, zero_div,
      EReal.coe_zero, EReal.coe_nonneg]
    positivity
  · exact prox_eq_self_of_not_existsUnique h

/-- For `η > 0`, the points of the resolvent `J_η x` of `g` are the minimizers of
`u ↦ g u + ‖u - x‖² / (2η)`. -/
theorem mem_moreauYosidaResolvent_toNNReal_iff (hη : 0 < η) :
    p ∈ moreauYosidaResolvent g η.toNNReal x ↔
      ∀ u, g p + ((‖p - x‖ ^ 2 / (2 * η) : ℝ) : EReal) ≤
        g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal) := by
  simp only [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff,
    coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 hη), Real.coe_toNNReal η hη.le,
    dist_eq_norm_sub']

/-- For `η > 0`, if the resolvent `J_η x` of `g` is the single point `p`, then `prox g η x = p`.
No convexity is assumed. -/
theorem prox_eq_of_moreauYosidaResolvent_eq_singleton (hη : 0 < η)
    (h : moreauYosidaResolvent g η.toNNReal x = {p}) : prox g η x = p := by
  simp only [eq_singleton_iff_unique_mem, mem_moreauYosidaResolvent_toNNReal_iff hη] at h
  exact prox_eq_of_existsUnique ⟨p, h⟩ h.1

end Defs

section SeminormedInnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {g : E → EReal} {η : ℝ}
  {x p : E}

/-- **Quadratic growth of the penalized function.** If `η⁻¹ • (x - p)` is a subgradient of `g` at
`p`, then `g p + (‖p - x‖² + ‖u - p‖²) / (2η) ≤ g u + ‖u - x‖² / (2η)` for every `u`. -/
theorem add_le_of_inv_smul_sub_mem_subdifferential
    (hp : η⁻¹ • (x - p) ∈ subdifferential (innerₗ E) g p) (u : E) :
    g p + (((‖p - x‖ ^ 2 + ‖u - p‖ ^ 2) / (2 * η) : ℝ) : EReal) ≤
      g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal) := by
  have h : (‖p - x‖ ^ 2 + ‖u - p‖ ^ 2) / (2 * η) =
      ⟪u - p, η⁻¹ • (x - p)⟫ + ‖u - x‖ ^ 2 / (2 * η) := by
    have hux : u - x = (u - p) - (x - p) := by abel
    rw [hux, norm_sub_sq_real (u - p), real_inner_smul_right, norm_sub_rev p x]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [h, EReal.coe_add, ← add_assoc]
  gcongr
  simpa only [innerₗ_apply_apply] using add_le_of_mem_subdifferential (innerₗ E) hp u

end SeminormedInnerProductSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : E → EReal} {η : ℝ}
  {x p : E}

/-- For `η > 0`, a point `p` with `η⁻¹ • (x - p) ∈ ∂g(p)` is the only minimizer of
`u ↦ g u + ‖u - x‖² / (2η)`. -/
private theorem minimizer_spec_of_mem_subdifferential (hη : 0 < η)
    (hp : η⁻¹ • (x - p) ∈ subdifferential (innerₗ E) g p) :
    (∀ u, g p + ((‖p - x‖ ^ 2 / (2 * η) : ℝ) : EReal) ≤
      g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal)) ∧
    ∀ q, (∀ u, g q + ((‖q - x‖ ^ 2 / (2 * η) : ℝ) : EReal) ≤
      g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal)) → q = p := by
  have hgrow := add_le_of_inv_smul_sub_mem_subdifferential hp
  refine ⟨fun u ↦ le_trans ?_ (hgrow u), fun q hq ↦ ?_⟩
  · gcongr
    exact le_add_of_nonneg_right (sq_nonneg _)
  · -- `q` has at most the penalized value of `p`, which is finite, so its growth term vanishes.
    have h := (hgrow q).trans (hq p)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, g p = r := ⟨_, (EReal.coe_toReal
      (ne_top_of_mem_subdifferential _ hp) (ne_bot_of_mem_subdifferential _ hp)).symm⟩
    rw [hr] at h
    norm_cast at h
    have hqp : ‖q - p‖ ^ 2 / (2 * η) ≤ 0 := by
      rw [add_div] at h
      linarith
    have hqp' : ‖q - p‖ ^ 2 ≤ 0 := by
      simpa using (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * η)).1 hqp
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_nonpos_iff _ |>.1 hqp'))

/-- For `η > 0` and any function `g`, a point `p` with `η⁻¹ • (x - p) ∈ ∂g(p)` is
`prox g η x`. -/
theorem prox_eq_of_mem_subdifferential (hη : 0 < η)
    (hp : η⁻¹ • (x - p) ∈ subdifferential (innerₗ E) g p) : prox g η x = p :=
  have h := minimizer_spec_of_mem_subdifferential hη hp
  prox_eq_of_existsUnique ⟨p, h⟩ h.1

variable [CompleteSpace E]

/-- For closed proper convex `g` and `η > 0`, every `x` has a point `p` with
`η⁻¹ • (x - p) ∈ ∂g(p)`, since the subdifferential of `g` is maximal monotone. -/
private theorem ClosedProperConvex.exists_mem_subdifferential (hg : ClosedProperConvex g)
    (hη : 0 < η) (x : E) : ∃ p, η⁻¹ • (x - p) ∈ subdifferential (innerₗ E) g p :=
  ((resolvent_spec (maximal_isMonotoneSet_subdifferential hg.convex_epigraph hg.ne_bot
    hg.exists_ne_top hg.lowerSemicontinuous) hη).1 x).exists

/-- **Existence and uniqueness of the proximal point.** For closed proper convex `g` on a real
Hilbert space and `η > 0`, the penalized function `u ↦ g u + ‖u - x‖² / (2η)` has exactly one
minimizer. -/
theorem existsUnique_prox (hg : ClosedProperConvex g) (hη : 0 < η) (x : E) :
    ∃! p, ∀ u, g p + ((‖p - x‖ ^ 2 / (2 * η) : ℝ) : EReal) ≤
      g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal) :=
  let ⟨p, hp⟩ := hg.exists_mem_subdifferential hη x
  ⟨p, minimizer_spec_of_mem_subdifferential hη hp⟩

/-- For closed proper convex `g` and `η > 0`, the scaled step `η⁻¹ • (x - prox g η x)` is a
subgradient of `g` at `prox g η x`. -/
theorem inv_smul_sub_prox_mem_subdifferential (hg : ClosedProperConvex g) (hη : 0 < η) (x : E) :
    η⁻¹ • (x - prox g η x) ∈ subdifferential (innerₗ E) g (prox g η x) := by
  obtain ⟨p, hp⟩ := hg.exists_mem_subdifferential hη x
  rwa [prox_eq_of_mem_subdifferential hη hp]

/-- **The subdifferential characterization of the proximal map** (Bauschke–Combettes,
Proposition 16.44): for closed proper convex `g` and `η > 0`, `p = prox g η x` exactly when
`η⁻¹ • (x - p) ∈ ∂g(p)`. -/
theorem eq_prox_iff (hg : ClosedProperConvex g) (hη : 0 < η) :
    p = prox g η x ↔ η⁻¹ • (x - p) ∈ subdifferential (innerₗ E) g p :=
  ⟨fun h ↦ h ▸ inv_smul_sub_prox_mem_subdifferential hg hη x,
    fun h ↦ (prox_eq_of_mem_subdifferential hη h).symm⟩

/-- **The proximal inequality.** For closed proper convex `g` and `η > 0`, the penalized function
grows quadratically away from the proximal point: with `p = prox g η x`,
`g p + (‖p - x‖² + ‖u - p‖²) / (2η) ≤ g u + ‖u - x‖² / (2η)` for every `u`. -/
theorem apply_prox_add_le (hg : ClosedProperConvex g) (hη : 0 < η) (x u : E) :
    g (prox g η x) + (((‖prox g η x - x‖ ^ 2 + ‖u - prox g η x‖ ^ 2) / (2 * η) : ℝ) : EReal) ≤
      g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal) :=
  add_le_of_inv_smul_sub_mem_subdifferential (inv_smul_sub_prox_mem_subdifferential hg hη x) u

/-- **The proximal inequality after a forward step.** For closed proper convex `g` and `η > 0`,
let `p = prox g η (x + η • v)` be the proximal point of a forward step from `x` along `v`. Then
`g p + (‖p - x‖² + ‖u - p‖²) / (2η) + ⟪u - p, v⟫ ≤ g u + ‖u - x‖² / (2η)` for every `u`. This
is the estimate behind the proximal steps of splitting and primal–dual methods. -/
theorem apply_prox_add_smul_add_le (hg : ClosedProperConvex g) (hη : 0 < η) (x v u : E) :
    g (prox g η (x + η • v)) +
        (((‖prox g η (x + η • v) - x‖ ^ 2 + ‖u - prox g η (x + η • v)‖ ^ 2) / (2 * η) +
          ⟪u - prox g η (x + η • v), v⟫ : ℝ) : EReal) ≤
      g u + ((‖u - x‖ ^ 2 / (2 * η) : ℝ) : EReal) := by
  set p := prox g η (x + η • v)
  -- Both sides differ from those of `apply_prox_add_le` at `x + η • v` by the same real `c`.
  set c : ℝ := ‖u - x‖ ^ 2 / (2 * η) - ‖u - (x + η • v)‖ ^ 2 / (2 * η)
  have h₁ : (‖p - x‖ ^ 2 + ‖u - p‖ ^ 2) / (2 * η) + ⟪u - p, v⟫ =
      (‖p - (x + η • v)‖ ^ 2 + ‖u - p‖ ^ 2) / (2 * η) + c := by
    have hp : p - (x + η • v) = (p - x) - η • v := by abel
    have hu : u - (x + η • v) = (u - x) - η • v := by abel
    simp only [c, hp, hu, norm_sub_sq_real (p - x), norm_sub_sq_real (u - x),
      real_inner_smul_right, inner_sub_left]
    field_simp
    ring
  have h₂ : ‖u - x‖ ^ 2 / (2 * η) = ‖u - (x + η • v)‖ ^ 2 / (2 * η) + c := by ring
  rw [h₁, h₂, EReal.coe_add, EReal.coe_add, ← add_assoc, ← add_assoc]
  exact add_le_add_left (apply_prox_add_le hg hη (x + η • v) u) _

/-- A closed proper convex function is finite at its proximal points. -/
theorem apply_prox_ne_top (hg : ClosedProperConvex g) (hη : 0 < η) (x : E) :
    g (prox g η x) ≠ ⊤ :=
  ne_top_of_mem_subdifferential _ (inv_smul_sub_prox_mem_subdifferential hg hη x)

/-- **The proximal inequality after a forward step, between real values.** For closed proper
convex `g`, `η > 0` and `u` with `g u` finite, the point `p = prox g η (x + η • v)` satisfies
`(g p).toReal + (‖p - x‖² + ‖u - p‖²) / (2η) + ⟪u - p, v⟫ ≤ (g u).toReal + ‖u - x‖² / (2η)`.
This is `TauCeti.apply_prox_add_smul_add_le` with both values of `g` finite. -/
theorem toReal_apply_prox_add_smul_add_le (hg : ClosedProperConvex g) (hη : 0 < η) (x v : E)
    {u : E} (hu : g u ≠ ⊤) :
    (g (prox g η (x + η • v))).toReal +
        ((‖prox g η (x + η • v) - x‖ ^ 2 + ‖u - prox g η (x + η • v)‖ ^ 2) / (2 * η) +
          ⟪u - prox g η (x + η • v), v⟫) ≤
      (g u).toReal + ‖u - x‖ ^ 2 / (2 * η) := by
  have h := apply_prox_add_smul_add_le hg hη x v u
  rw [← EReal.coe_toReal (apply_prox_ne_top hg hη _) (hg.ne_bot _),
    ← EReal.coe_toReal hu (hg.ne_bot u)] at h
  exact_mod_cast h

/-- The fixed points of the proximal map are the minimizers of the function. -/
theorem prox_eq_self_iff (hg : ClosedProperConvex g) (hη : 0 < η) :
    prox g η x = x ↔ ∀ u, g x ≤ g u := by
  rw [eq_comm, eq_prox_iff hg hη]
  simp only [sub_self, smul_zero, mem_subdifferential_iff, map_zero, EReal.coe_zero, add_zero]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨hg.ne_bot x, ?_, h⟩⟩
  obtain ⟨u, hu⟩ := hg.exists_ne_top
  exact ne_top_of_le_ne_top hu (h u)

/-- The Moreau–Yosida resolvent `J_η x` of a closed proper convex function `g` consists of the
proximal point alone. -/
theorem moreauYosidaResolvent_eq_prox (hg : ClosedProperConvex g) (hη : 0 < η) (x : E) :
    moreauYosidaResolvent g η.toNNReal x = {prox g η x} := by
  obtain ⟨p, hp⟩ := existsUnique_prox hg hη x
  rw [prox_eq_of_existsUnique ⟨p, hp⟩ hp.1]
  simpa only [eq_singleton_iff_unique_mem, mem_moreauYosidaResolvent_toNNReal_iff hη] using hp

/-- For closed proper convex `g` and `η > 0`, the Moreau–Yosida approximation (Moreau envelope) of
`g` at `x` is the value `g p + ‖p - x‖² / (2η)` of the penalized function at `p = prox g η x`. -/
theorem moreauYosida_eq_apply_prox_add (hg : ClosedProperConvex g) (hη : 0 < η) (x : E) :
    moreauYosida g η.toNNReal x =
      g (prox g η x) + ((‖prox g η x - x‖ ^ 2 / (2 * η) : ℝ) : EReal) := by
  have h : prox g η x ∈ moreauYosidaResolvent g η.toNNReal x :=
    (moreauYosidaResolvent_eq_prox hg hη x).ge (mem_singleton _)
  rw [← (mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 h).2,
    coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 hη), Real.coe_toNNReal η hη.le,
    dist_comm, dist_eq_norm]

/-- **Proximal maps are resolvents** (Bauschke–Combettes, Example 23.3): for closed proper convex
`g` and `η > 0`, the resolvent of the graph of the subdifferential of `g` is the proximal map. -/
theorem resolvent_subdifferential_eq_prox (hg : ClosedProperConvex g) (hη : 0 < η) :
    resolvent {q : E × E | q.2 ∈ subdifferential (innerₗ E) g q.1} η = prox g η :=
  funext fun x ↦ (isMonotoneSet_subdifferential _ g).resolvent_eq hη
    (inv_smul_sub_prox_mem_subdifferential hg hη x)

/-- **Firm nonexpansiveness of the proximal map** (Bauschke–Combettes, Proposition 12.28). In
inner-product form this is `‖prox g η x - prox g η y‖² ≤ ⟪x - y, prox g η x - prox g η y⟫`
(`TauCeti.FirmlyNonexpansiveOn.norm_sub_sq_le_re_inner`). -/
theorem firmlyNonexpansiveOn_prox (hg : ClosedProperConvex g) (hη : 0 < η) :
    FirmlyNonexpansiveOn (prox g η) univ :=
  resolvent_subdifferential_eq_prox hg hη ▸
    (resolvent_spec (maximal_isMonotoneSet_subdifferential hg.convex_epigraph hg.ne_bot
      hg.exists_ne_top hg.lowerSemicontinuous) hη).2

/-- The proximal map of a closed proper convex function is nonexpansive. -/
theorem lipschitzWith_prox (hg : ClosedProperConvex g) (hη : 0 < η) :
    LipschitzWith 1 (prox g η) :=
  lipschitzOnWith_univ.1 (firmlyNonexpansiveOn_prox hg hη).lipschitzOnWith_one

end InnerProductSpace

/-! ### Examples of proximal maps -/

section Examples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {η : ℝ}

/-- **Projections are proximal maps**: for a nonempty complete convex set `C`, in particular a
nonempty closed convex set of a Hilbert space, the proximal map of the indicator `ι_C` is the
metric projection onto `C`, for every step `η > 0`. -/
theorem prox_constraintIndicator {C : Set E} (hne : C.Nonempty) (hc : IsComplete C)
    (hC : Convex ℝ C) (hη : 0 < η) :
    prox (constraintIndicator C) η = metricProj C := by
  funext x
  refine prox_eq_of_mem_subdifferential hη ?_
  rw [mem_subdifferential_innerₗ_iff,
    subdifferential_constraintIndicator (metricProj_mem hne hc hC x), SetLike.mem_coe,
    mem_normalCone_iff]
  intro u hu
  rw [innerSL_apply_apply, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hη.le)
    (inner_sub_metricProj_sub_metricProj_nonpos hc hC x hu)

/-- The proximal map of `‖·‖² / 2` with step `η > 0` is the scaling `x ↦ (1 + η)⁻¹ • x`. -/
@[simp]
theorem prox_half_norm_sq (hη : 0 < η) (x : E) :
    prox (fun u ↦ ((‖u‖ ^ 2 / 2 : ℝ) : EReal)) η x = (1 + η)⁻¹ • x :=
  prox_eq_of_moreauYosidaResolvent_eq_singleton hη <| by
    rw [moreauYosidaResolvent_half_norm_sq, Real.coe_toNNReal η hη.le]

end Examples

end TauCeti

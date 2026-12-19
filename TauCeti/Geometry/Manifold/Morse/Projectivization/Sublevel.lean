/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Perfect
public import TauCeti.Geometry.Manifold.Morse.Projectivization
public import TauCeti.Topology.CWComplex.Classical.ComplexProjective
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Basic
public import TauCeti.Topology.Homotopy.DeformationRetract
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.Topology.Algebra.Projectivization

/-!
# Sublevels of the moment function on projective space

Let `f` be the moment function `[v] ↦ (∑ i, w i * ‖v i‖ ^ 2) / ∑ i, ‖v i‖ ^ 2` on the projective
space `ℙ 𝕜 (Fin (n + 1) → 𝕜)`, `𝕜 = ℝ` or `ℂ` (`TauCeti.projectiveMomentFunction`). This file
identifies each of its sublevels `{f ≤ c}` up to homotopy: it deformation retracts onto the linear
subspace `ℙ(V_c)` of the lines in `V_c`, the span of the coordinate vectors `eᵢ` of weight
`w i ≤ c` (`Pi.spanSubset 𝕜 {i | w i ≤ c}`). So, if exactly `m + 1` weights are at most `c`, the
sublevel is homotopy equivalent to `ℙᵐ = ℙ 𝕜 (Fin (m + 1) → 𝕜)`, embedded linearly onto `ℙ(V_c)`
(`TauCeti.exists_homotopyEquiv_sublevel_projectiveMomentFunction`). With the standard weights
`w i = i` and `m ≤ c < m + 1` this is the inclusion `ℙᵐ ⊆ ℙⁿ` of the first `m + 1` coordinates
(`TauCeti.exists_homotopyEquiv_sublevel_projectiveMomentFunction_natCast`).

The sublevels of a Morse function change, up to homotopy, only when a critical value is crossed,
and then by attaching one cell for each critical point on the level. For pairwise distinct weights
the critical points are the coordinate points `[eₖ]`, of value `w k`, and for standard weights over
`ℂ` the cell attached
at `[eₘ]` has dimension `2m`. Up to homotopy, the sublevels between consecutive critical values
are the linear subspaces `ℂℙᵐ`, the skeleta of the standard cell structure of `ℂℙⁿ` with one cell in
each even dimension; over `ℝ` they are the skeleta `ℝℙᵐ` of the standard cell structure of `ℝℙⁿ`.
Through the homeomorphisms of the sphere-quotient models `ℂℙⁿ` and `ℝℙⁿ`, which carry these CW
structures, with the projectivizations, the sublevel `{f ≤ c}` with `m ≤ c < m + 1` deformation
retracts onto the image of the `2m`-skeleton of `ℂℙⁿ`, respectively the `m`-skeleton of `ℝℙⁿ`, and
the homeomorphism restricts to a homotopy equivalence from that skeleton onto the sublevel. On
`ℂℙⁿ` the Betti numbers of the sublevels grow by one, in degree `2m`, as the critical value `m` is
crossed.

The deformation scales the coordinates of weight greater than `c` to zero: at time `t ∈ [0, 1]` it
sends `[v]` to `[G_t v]`, where `G_t` multiplies these coordinates by `1 - t` and fixes the
others. In terms of the quadratic form `Q(v) = ∑ i, (w i - c) * ‖v i‖ ^ 2`, the sublevel is
`{[v] | Q(v) ≤ 0}` (`TauCeti.projectiveMomentFunction_mk_le_iff`). Scaling down the coordinates
with `w i > c` only decreases `Q`, so the deformation stays in the sublevel. A point of the sublevel
has a nonzero coordinate of weight at most `c`, so `G_t v` never vanishes, and at time `1` the line
lies in `V_c`. The lines of `V_c` are fixed throughout
(`TauCeti.exists_sublevel_deformation_projectiveMomentFunction`).

## Main results

* `TauCeti.projectiveMomentFunction_mk_le_iff`: `f [v] ≤ c` exactly when
  `∑ i, (w i - c) * ‖v i‖ ^ 2 ≤ 0`.
* `TauCeti.projectiveMomentFunction_le_of_mem_projectivization`: the lines of `V_c` lie in the
  sublevel `{f ≤ c}`.
* `TauCeti.exists_sublevel_deformation_projectiveMomentFunction`: the sublevel `{f ≤ c}` strong
  deformation retracts onto `ℙ(V_c)`.
* `TauCeti.exists_homotopyEquiv_sublevel_projectiveMomentFunction`: if exactly `m + 1` weights are
  at most `c`, every linear embedding `ℙᵐ → ℙ(V_c)` is a homotopy equivalence onto `{f ≤ c}`.
* `TauCeti.exists_homotopyEquiv_sublevel_projectiveMomentFunction_natCast`: for the standard
  weights and `m ≤ c < m + 1`, the inclusion of the first `m + 1` coordinates is a homotopy
  equivalence from `ℙᵐ` onto `{f ≤ c}`.
* `TauCeti.exists_sublevel_deformation_projectiveMomentFunction_natCast_complex`,
  `TauCeti.exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_complex`: for
  the standard weights and `m ≤ c < m + 1`, the sublevel `{f ≤ c}` on `ℂℙⁿ` deformation retracts
  onto the image of the `2m`-skeleton of the standard CW structure, which is homotopy equivalent
  to it.
* `TauCeti.projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT`: the skeleton
  `skeletonLT k` of `ℂℙⁿ` lies in the sublevel `{f ≤ c}` when every `j` with `2j < k` has `j ≤ c`.
* `TauCeti.exists_sublevel_deformation_projectiveMomentFunction_natCast_real`,
  `TauCeti.exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_real`: the
  same on `ℝℙⁿ`, with the `m`-skeleton.
* `TauCeti.bettiNumber_sublevel_projectiveMomentFunction_complex`: on `ℂℙⁿ`, if exactly `m + 1`
  weights are at most `c`, the sublevel `{f ≤ c}` has the Betti numbers of `ℂℙᵐ`;
  `TauCeti.bettiNumber_sublevel_projectiveMomentFunction_natCast_complex` is the case of the
  standard weights and `m ≤ c < m + 1`.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, §4 (the example of `ℂℙⁿ`).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Example 0.6 (the cell
  structures of `ℝℙⁿ` and `ℂℙⁿ`).
-/

public section

open Function Set Projectivization
open scoped ContinuousMap LinearAlgebra.Projectivization unitInterval

noncomputable section

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {w : Fin (n + 1) → ℝ} {c : ℝ}

/-- **The sublevels of the moment function as a quadratic condition.** A line `[v]` lies in the
sublevel `{f ≤ c}` of the moment function exactly when `∑ i, (w i - c) * ‖v i‖ ^ 2 ≤ 0`. -/
theorem projectiveMomentFunction_mk_le_iff {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) :
    projectiveMomentFunction 𝕜 w (mk 𝕜 v hv) ≤ c ↔ ∑ i, (w i - c) * ‖v i‖ ^ 2 ≤ 0 := by
  rw [projectiveMomentFunction_mk, div_le_iff₀ (sum_norm_sq_pos hv), ← sub_nonpos, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp_rw [sub_mul]

/-- **The lines of `V_c` lie in the sublevel.** Every line spanned by a vector whose coordinates of
weight greater than `c` vanish lies in the sublevel `{f ≤ c}` of the moment function. -/
theorem projectiveMomentFunction_le_of_mem_projectivization {x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ (Pi.spanSubset 𝕜 {i | w i ≤ c}).projectivization) :
    projectiveMomentFunction 𝕜 w x ≤ c := by
  induction x using ind with | h v hv =>
  rw [Submodule.mk_mem_projectivization_iff, Pi.mem_spanSubset_iff] at hx
  rw [projectiveMomentFunction_mk_le_iff]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  by_cases hi : w i ≤ c
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hi) (by positivity)
  · simp [hx i hi]

/-! ### The scaling deformation -/

variable (𝕜 w c) in
/-- The linear map `G_t` multiplying the coordinates of weight greater than `c` by `1 - t` and
fixing the others. -/
private def sublevelScaling (t : ℝ) : (Fin (n + 1) → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜 :=
  LinearMap.pi fun i ↦ ((if c < w i then 1 - t else 1 : ℝ) : 𝕜) • LinearMap.proj i

private theorem sublevelScaling_apply (t : ℝ) (v : Fin (n + 1) → 𝕜) (i : Fin (n + 1)) :
    sublevelScaling 𝕜 w c t v i = ((if c < w i then 1 - t else 1 : ℝ) : 𝕜) * v i :=
  (rfl)

private theorem continuous_sublevelScaling :
    Continuous fun p : ℝ × (Fin (n + 1) → 𝕜) ↦ sublevelScaling 𝕜 w c p.1 p.2 := by
  refine continuous_pi fun i ↦ ?_
  simp only [sublevelScaling_apply]
  by_cases hi : c < w i
  · simp only [hi, ↓reduceIte]
    fun_prop
  · simp only [hi, ↓reduceIte]
    fun_prop

private theorem sublevelScaling_zero (v : Fin (n + 1) → 𝕜) : sublevelScaling 𝕜 w c 0 v = v := by
  ext i
  simp [sublevelScaling_apply]

/-- `G_t` fixes the vectors whose coordinates of weight greater than `c` vanish. -/
private theorem sublevelScaling_of_mem (t : ℝ) {v : Fin (n + 1) → 𝕜}
    (hv : v ∈ Pi.spanSubset 𝕜 {i | w i ≤ c}) : sublevelScaling 𝕜 w c t v = v := by
  rw [Pi.mem_spanSubset_iff] at hv
  ext i
  by_cases hi : c < w i
  · simp [sublevelScaling_apply, hv i (not_le.2 hi)]
  · simp [sublevelScaling_apply, hi]

/-- `G_1` maps every vector into `V_c`. -/
private theorem sublevelScaling_one_mem (v : Fin (n + 1) → 𝕜) :
    sublevelScaling 𝕜 w c 1 v ∈ Pi.spanSubset 𝕜 {i | w i ≤ c} := by
  rw [Pi.mem_spanSubset_iff]
  intro i hi
  simp only [mem_ofPred_eq, not_le] at hi
  simp [sublevelScaling_apply, hi]

/-- Scaling down the coordinates of weight greater than `c` decreases the quadratic form
`∑ i, (w i - c) * ‖v i‖ ^ 2`. -/
private theorem sum_mul_norm_sublevelScaling_sq_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (v : Fin (n + 1) → 𝕜) :
    ∑ i, (w i - c) * ‖sublevelScaling 𝕜 w c t v i‖ ^ 2 ≤ ∑ i, (w i - c) * ‖v i‖ ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sublevelScaling_apply, norm_mul, RCLike.norm_ofReal]
  by_cases hi : c < w i
  · simp only [hi, ↓reduceIte, abs_of_nonneg (sub_nonneg.2 ht.2)]
    have h1 : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h2 : 0 ≤ (w i - c) * ‖v i‖ ^ 2 := mul_nonneg (sub_pos.2 hi).le (by positivity)
    nlinarith
  · simp [hi]

/-- On the sublevel, `G_t` never vanishes: a nonzero vector with `∑ i, (w i - c) * ‖v i‖ ^ 2 ≤ 0`
has a nonzero coordinate of weight at most `c`, which `G_t` fixes. -/
private theorem sublevelScaling_ne_zero (t : ℝ) {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0)
    (hle : ∑ i, (w i - c) * ‖v i‖ ^ 2 ≤ 0) : sublevelScaling 𝕜 w c t v ≠ 0 := by
  intro h
  have hlow : ∀ i, w i ≤ c → v i = 0 := fun i hi ↦ by
    simpa [sublevelScaling_apply, not_lt.2 hi] using congrFun h i
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have hjc : c < w j := not_le.1 fun hj' ↦ hj (hlow j hj')
  refine (Finset.sum_pos' (fun i _ ↦ ?_) ⟨j, Finset.mem_univ _,
    mul_pos (sub_pos.2 hjc) (pow_pos (norm_pos_iff.2 hj) 2)⟩).not_ge hle
  by_cases hi : w i ≤ c
  · simp [hlow i hi]
  · exact mul_nonneg (sub_pos.2 (not_le.1 hi)).le (by positivity)

/-- `G_t` preserves the sublevel `{f ≤ c}`, in homogeneous coordinates. -/
private theorem sum_mul_norm_sublevelScaling_sq_nonpos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {v : Fin (n + 1) → 𝕜} (hle : ∑ i, (w i - c) * ‖v i‖ ^ 2 ≤ 0) :
    ∑ i, (w i - c) * ‖sublevelScaling 𝕜 w c t v i‖ ^ 2 ≤ 0 :=
  (sum_mul_norm_sublevelScaling_sq_le ht v).trans hle

/-- The sublevel `{f ≤ c}` lies in the domain of the map `[v] ↦ [G_t v]` for `t ∈ [0, 1]`. -/
private theorem mem_linearProjectionDomain_sublevelScaling (t : ℝ)
    {x : ℙ 𝕜 (Fin (n + 1) → 𝕜)} (hx : projectiveMomentFunction 𝕜 w x ≤ c) :
    x ∈ linearProjectionDomain (sublevelScaling 𝕜 w c t) := by
  induction x using ind with | h v hv =>
  rw [mk_mem_linearProjectionDomain_iff]
  exact sublevelScaling_ne_zero t hv ((projectiveMomentFunction_mk_le_iff hv).1 hx)

/-- The deformation `(t, [v]) ↦ [G_t v]` of the sublevel `{f ≤ c}`, read in projective space. -/
private def sublevelDeformation (p : I × {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) |
    projectiveMomentFunction 𝕜 w x ≤ c}) : ℙ 𝕜 (Fin (n + 1) → 𝕜) :=
  linearProjection (sublevelScaling 𝕜 w c p.1) (p.2 : ℙ 𝕜 (Fin (n + 1) → 𝕜))

/-- In homogeneous coordinates the deformation is `[v] ↦ [G_t v]`. -/
private theorem sublevelDeformation_mk (t : I) {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0)
    (hx : projectiveMomentFunction 𝕜 w (mk 𝕜 v hv) ≤ c) :
    sublevelDeformation (t, ⟨mk 𝕜 v hv, hx⟩) =
      mk 𝕜 (sublevelScaling 𝕜 w c t v)
        (sublevelScaling_ne_zero t hv ((projectiveMomentFunction_mk_le_iff hv).1 hx)) :=
  linearProjection_mk _ hv _

/-- Writes a point of the sublevel `{f ≤ c}` through its representative. -/
private theorem exists_eq_mk_of_mem_sublevel
    (x : {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) | projectiveMomentFunction 𝕜 w x ≤ c}) :
    ∃ (v : Fin (n + 1) → 𝕜) (hv : v ≠ 0) (hx : projectiveMomentFunction 𝕜 w (mk 𝕜 v hv) ≤ c),
      x = ⟨mk 𝕜 v hv, hx⟩ :=
  ⟨x.val.rep, x.val.rep_ne_zero, by rw [mk_rep]; exact x.property, Subtype.ext (mk_rep _).symm⟩

private theorem sublevelDeformation_mem (p : I × {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) |
    projectiveMomentFunction 𝕜 w x ≤ c}) :
    projectiveMomentFunction 𝕜 w (sublevelDeformation p) ≤ c := by
  obtain ⟨t, x⟩ := p
  obtain ⟨v, hv, hx, rfl⟩ := exists_eq_mk_of_mem_sublevel x
  rw [sublevelDeformation_mk, projectiveMomentFunction_mk_le_iff]
  exact sum_mul_norm_sublevelScaling_sq_nonpos t.property
    ((projectiveMomentFunction_mk_le_iff hv).1 hx)

private theorem continuous_sublevelDeformation :
    Continuous (sublevelDeformation (𝕜 := 𝕜) (w := w) (c := c)) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  have h := continuousAt_linearProjection (G := sublevelScaling 𝕜 w c) continuous_sublevelScaling
    (mem_linearProjectionDomain_sublevelScaling (p.1 : ℝ) p.2.property)
  exact h.comp (f := fun q : I × {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) |
    projectiveMomentFunction 𝕜 w x ≤ c} ↦ ((q.1 : ℝ), (q.2 : ℙ 𝕜 (Fin (n + 1) → 𝕜))))
    (by fun_prop)

private theorem sublevelDeformation_zero (x : {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) |
    projectiveMomentFunction 𝕜 w x ≤ c}) : sublevelDeformation (0, x) = x := by
  obtain ⟨v, hv, hx, rfl⟩ := exists_eq_mk_of_mem_sublevel x
  rw [sublevelDeformation_mk]
  simp only [Icc.coe_zero, sublevelScaling_zero]

private theorem sublevelDeformation_one_mem (x : {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) |
    projectiveMomentFunction 𝕜 w x ≤ c}) :
    sublevelDeformation (1, x) ∈ (Pi.spanSubset 𝕜 {i | w i ≤ c}).projectivization := by
  obtain ⟨v, hv, hx, rfl⟩ := exists_eq_mk_of_mem_sublevel x
  rw [sublevelDeformation_mk, Submodule.mk_mem_projectivization_iff]
  exact sublevelScaling_one_mem v

private theorem sublevelDeformation_of_mem (t : I) (x : {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) |
    projectiveMomentFunction 𝕜 w x ≤ c})
    (hx : (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) ∈ (Pi.spanSubset 𝕜 {i | w i ≤ c}).projectivization) :
    sublevelDeformation (t, x) = x := by
  obtain ⟨v, hv, hx', rfl⟩ := exists_eq_mk_of_mem_sublevel x
  rw [Submodule.mk_mem_projectivization_iff] at hx
  rw [sublevelDeformation_mk]
  simp only [sublevelScaling_of_mem _ hx]

variable (𝕜 w c) in
/-- The inclusion of the lines of `V_c` into the sublevel `{f ≤ c}`, a homotopy equivalence
because `[v] ↦ [G_t v]` deformation retracts the sublevel onto these lines. -/
private def sublevelHomotopyEquiv :
    ((Pi.spanSubset 𝕜 {i | w i ≤ c}).projectivization : Set (ℙ 𝕜 (Fin (n + 1) → 𝕜))) ≃ₕ
      {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) | projectiveMomentFunction 𝕜 w x ≤ c} :=
  .ofWeakDeformationRetraction (fun _ hx ↦ projectiveMomentFunction_le_of_mem_projectivization hx)
    sublevelDeformation continuous_sublevelDeformation sublevelDeformation_mem
    (fun x ↦ sublevelDeformation_zero x) (fun x ↦ sublevelDeformation_one_mem x) fun t x hx ↦ by
      rw [sublevelDeformation_of_mem t x hx]
      exact hx

private theorem coe_sublevelHomotopyEquiv_apply
    (x : ((Pi.spanSubset 𝕜 {i | w i ≤ c}).projectivization : Set (ℙ 𝕜 (Fin (n + 1) → 𝕜)))) :
    (sublevelHomotopyEquiv 𝕜 w c x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) = x :=
  ContinuousMap.HomotopyEquiv.coe_ofWeakDeformationRetraction_apply _ _ _ _ _ _ _ x

/-! ### The sublevels up to homotopy -/

variable (𝕜 w c) in
/-- **The sublevels of the moment function deformation retract onto linear subspaces.** The
sublevel `{f ≤ c}` of the moment function with weights `w` strong deformation retracts onto the
lines of `V_c`, the span of the coordinate vectors `eᵢ` of weight `w i ≤ c`: there is a
retraction `r` onto these lines and a homotopy from the identity to `r` fixing them. -/
theorem exists_sublevel_deformation_projectiveMomentFunction :
    ∃ r : C({x : ℙ 𝕜 (Fin (n + 1) → 𝕜) | projectiveMomentFunction 𝕜 w x ≤ c},
      {x : {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) | projectiveMomentFunction 𝕜 w x ≤ c} |
        (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) ∈ (Pi.spanSubset 𝕜 {i | w i ≤ c}).projectivization}),
      (∀ x : {x : {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) | projectiveMomentFunction 𝕜 w x ≤ c} |
        (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) ∈ (Pi.spanSubset 𝕜 {i | w i ≤ c}).projectivization}, r x = x) ∧
      Nonempty ((ContinuousMap.id _).HomotopyRel
        ((ContinuousMap.subtypeVal _).comp r)
        {x : {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) | projectiveMomentFunction 𝕜 w x ≤ c} |
          (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) ∈ (Pi.spanSubset 𝕜 {i | w i ≤ c}).projectivization}) :=
  exists_strong_deformation_retraction_of_homotopy
    (F := fun p ↦ ⟨sublevelDeformation p, sublevelDeformation_mem p⟩)
    (continuous_sublevelDeformation.subtype_mk _)
    (fun x ↦ Subtype.ext (sublevelDeformation_zero x)) (fun x ↦ sublevelDeformation_one_mem x)
    fun t x hx ↦ Subtype.ext (sublevelDeformation_of_mem t x hx)

/-- **The sublevels of the moment function are projective spaces up to homotopy.** If exactly
`m + 1` weights are at most `c`, and `L` is an injective linear map from `𝕜ᵐ⁺¹` into the span of
the coordinate vectors `eᵢ` of weight `w i ≤ c`, then the induced map `[u] ↦ [L u]` is a homotopy
equivalence from `ℙᵐ` onto the sublevel `{f ≤ c}` of the moment function with weights `w`. -/
theorem exists_homotopyEquiv_sublevel_projectiveMomentFunction {m : ℕ}
    (L : (Fin (m + 1) → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜) (hL : Injective L)
    (hLw : ∀ u i, c < w i → L u i = 0) (hm : {i | w i ≤ c}.ncard = m + 1) :
    ∃ e : ℙ 𝕜 (Fin (m + 1) → 𝕜) ≃ₕ
        {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) | projectiveMomentFunction 𝕜 w x ≤ c},
      ∀ x, (e x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) = map L hL x := by
  set P : Set (ℙ 𝕜 (Fin (n + 1) → 𝕜)) := ((Pi.spanSubset 𝕜 {i | w i ≤ c}).projectivization :
    Set (ℙ 𝕜 (Fin (n + 1) → 𝕜)))
  -- `V_c` has dimension `m + 1`, so `L` is onto `V_c`, and the map `ℙᵐ → ℙⁿ` induced by `L` is a
  -- closed embedding onto the lines of `V_c`.
  have hrange : range (map L hL) = P := by
    rw [range_map, L.range_eq_spanSubset_of_injective hL (fun u i hi ↦ hLw u i (not_le.1 hi))
      (by rw [hm, Module.finrank_fin_fun])]
  let eL : ℙ 𝕜 (Fin (m + 1) → 𝕜) ≃ₜ P :=
    (isClosedEmbedding_map L hL).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨eL.toHomotopyEquiv.trans (sublevelHomotopyEquiv 𝕜 w c), fun x ↦ ?_⟩
  rw [ContinuousMap.HomotopyEquiv.trans_apply, coe_sublevelHomotopyEquiv_apply,
    Homeomorph.coe_toHomotopyEquiv]
  simp [eL, Homeomorph.setCongr]

/-- For the standard weights `w i = i` and `m ≤ c < m + 1`, the coordinates of weight at most `c`
are those before `m + 1`. -/
private theorem setOf_natCast_le_eq_setOf_lt {m : ℕ} (hmc : m ≤ c) (hcm : c < m + 1) :
    {i : Fin (n + 1) | ((i : ℕ) : ℝ) ≤ c} = {i : Fin (n + 1) | (i : ℕ) < m + 1} := by
  ext i
  constructor
  · intro h
    exact_mod_cast h.trans_lt hcm
  · intro h
    exact (Nat.cast_le.2 (Nat.lt_succ_iff.1 h)).trans hmc

/-- For the standard weights `w i = i` and `m ≤ c < m + 1`, the coordinates of weight at most `c`
are exactly the first `m + 1`. -/
private theorem setOf_natCast_le_eq_range {m : ℕ} (hmn : m ≤ n) (hmc : m ≤ c) (hcm : c < m + 1) :
    {i : Fin (n + 1) | ((i : ℕ) : ℝ) ≤ c} = range (Fin.castLE (Nat.succ_le_succ hmn)) := by
  rw [setOf_natCast_le_eq_setOf_lt hmc hcm, Fin.range_castLE]

/-- For the standard weights `w i = i` and `m ≤ c < m + 1`, exactly `m + 1` weights are at most
`c`. -/
private theorem ncard_setOf_natCast_le {m : ℕ} (hmn : m ≤ n) (hmc : m ≤ c) (hcm : c < m + 1) :
    {i : Fin (n + 1) | ((i : ℕ) : ℝ) ≤ c}.ncard = m + 1 := by
  rw [setOf_natCast_le_eq_range hmn hmc hcm, ncard_range_of_injective (Fin.castLE_injective _),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The sublevels of the moment function with the standard weights.** With the weights
`w i = i` and `m ≤ c < m + 1`, the inclusion `ℙᵐ ⊆ ℙⁿ` of the lines in the span of the first
`m + 1` coordinate vectors is a homotopy equivalence onto the sublevel `{f ≤ c}`. For `𝕜 = ℂ`,
this `ℂℙᵐ ⊆ ℂℙⁿ` is the `2m`-skeleton of the standard cell structure of `ℂℙⁿ`, which has one cell
in each even dimension `0, 2, …, 2n`. -/
theorem exists_homotopyEquiv_sublevel_projectiveMomentFunction_natCast {m : ℕ} (hmn : m ≤ n)
    (hmc : m ≤ c) (hcm : c < m + 1) :
    ∃ e : ℙ 𝕜 (Fin (m + 1) → 𝕜) ≃ₕ {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) |
        projectiveMomentFunction 𝕜 (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c},
      ∀ (v : Fin (m + 1) → 𝕜) (hv : v ≠ 0), (e (mk 𝕜 v hv) : ℙ 𝕜 (Fin (n + 1) → 𝕜)) =
        mk 𝕜 (extend (Fin.castLE (Nat.succ_le_succ hmn)) v 0)
          (((extend_injective (Fin.castLE_injective _) 0).ne_iff' (extend_zero _)).2 hv) := by
  have hset := setOf_natCast_le_eq_range hmn hmc hcm
  set ι := Fin.castLE (Nat.succ_le_succ hmn)
  let L := ExtendByZero.linearMap 𝕜 𝕜 ι
  have hLapply : ⇑L = (extend ι · 0) :=
    funext fun v ↦ funext (ExtendByZero.linearMap_apply 𝕜 𝕜 ι v)
  have hL : Injective L := by
    rw [hLapply]
    exact extend_injective (Fin.castLE_injective _) 0
  have hLw : ∀ u (i : Fin (n + 1)), c < ((i : ℕ) : ℝ) → L u i = 0 := fun u i hi ↦ by
    rw [hLapply]
    refine extend_apply' _ _ _ ?_
    rintro ⟨j, rfl⟩
    exact not_le.2 hi (by simpa only [← hset, mem_ofPred_eq] using mem_range_self (f := ι) j)
  obtain ⟨e, he⟩ := exists_homotopyEquiv_sublevel_projectiveMomentFunction L hL hLw
    (ncard_setOf_natCast_le hmn hmc hcm)
  exact ⟨e, fun v hv ↦ by rw [he, map_mk]; exact mk_eq_mk_of_eq (congrFun hLapply v)⟩

/-- **The Betti numbers of the sublevels of the moment function on `ℂℙⁿ`.** If exactly `m + 1`
weights are at most `c`, the sublevel `{f ≤ c}` has, with coefficients in any division ring, Betti
number `1` in each even degree `j ≤ 2m` and `0` otherwise: it is homotopy equivalent to `ℂℙᵐ`. -/
theorem bettiNumber_sublevel_projectiveMomentFunction_complex (k : Type) [DivisionRing k] {m : ℕ}
    (hm : {i | w i ≤ c}.ncard = m + 1) (j : ℕ) :
    bettiNumber k {x : ℙ ℂ (Fin (n + 1) → ℂ) | projectiveMomentFunction ℂ w x ≤ c} j =
      if Even j ∧ j ≤ 2 * m then 1 else 0 := by
  -- An injective linear map from `ℂᵐ⁺¹` onto `V_c`, which has dimension `m + 1`.
  let L : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] Pi.spanSubset ℂ {i | w i ≤ c} :=
    .ofFinrankEq _ _ (by rw [Pi.dim_spanSubset, hm, Module.finrank_fin_fun])
  obtain ⟨e, -⟩ := exists_homotopyEquiv_sublevel_projectiveMomentFunction
    ((Submodule.subtype _).comp L.toLinearMap) (Subtype.val_injective.comp L.injective)
    (fun u i hi ↦ Pi.mem_spanSubset_iff.1 (L u).property i (not_le.2 hi)) hm
  rw [← e.bettiNumber_eq, bettiNumber_projectivization_complex]

/-- **The Betti numbers of the sublevels of the moment function on `ℂℙⁿ`, standard weights.** With
the weights `w i = i` and `m ≤ c < m + 1`, the sublevel `{f ≤ c}` has, with coefficients in any
division ring, Betti number `1` in each even degree `j ≤ 2m` and `0` otherwise. Crossing the
critical value `m`, of the critical point `[eₘ]` of index `2m`, thus adds one class in degree
`2m`. -/
theorem bettiNumber_sublevel_projectiveMomentFunction_natCast_complex (k : Type) [DivisionRing k]
    {m : ℕ} (hmn : m ≤ n) (hmc : m ≤ c) (hcm : c < m + 1) (j : ℕ) :
    bettiNumber k {x : ℙ ℂ (Fin (n + 1) → ℂ) |
        projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c} j =
      if Even j ∧ j ≤ 2 * m then 1 else 0 :=
  bettiNumber_sublevel_projectiveMomentFunction_complex k (ncard_setOf_natCast_le hmn hmc hcm) j

/-! ### The sublevels are the skeleta of the standard CW structures -/

section Skeleton

open Topology Topology.RelCWComplex

/-- A subset `S` of a space `X` that a homeomorphism `h : X ≃ₜ ℙ 𝕜 (Fin (n + 1) → 𝕜)` carries onto
the lines of `V_c` is homotopy equivalent to the sublevel `{f ≤ c}` through `h`. -/
private theorem exists_homotopyEquiv_sublevel_of_image_eq {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ ℙ 𝕜 (Fin (n + 1) → 𝕜)) {S : Set X}
    (hS : h '' S = (Pi.spanSubset 𝕜 {i | w i ≤ c}).projectivization) :
    ∃ e : S ≃ₕ {x : ℙ 𝕜 (Fin (n + 1) → 𝕜) | projectiveMomentFunction 𝕜 w x ≤ c},
      ∀ x, (e x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) = h x := by
  refine ⟨((h.image S).trans (Homeomorph.setCongr hS)).toHomotopyEquiv.trans
    (sublevelHomotopyEquiv 𝕜 w c), fun x ↦ ?_⟩
  rw [ContinuousMap.HomotopyEquiv.trans_apply, coe_sublevelHomotopyEquiv_apply,
    Homeomorph.coe_toHomotopyEquiv]
  simp only [Homeomorph.setCongr, Homeomorph.trans_apply, Homeomorph.homeomorph_mk_coe,
    Set.equivOfEq_apply, Homeomorph.image_apply_coe]

/-- With the standard weights `w i = i` and `m ≤ c < m + 1`, the homeomorphism
`ℂℙⁿ ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ)` carries the `2m`-skeleton of the standard CW structure onto the
lines of `V_c`. -/
private theorem image_skeletonLT_eq_projectivization_complex {m : ℕ} (hmc : m ≤ c)
    (hcm : c < m + 1) :
    letI := ComplexProjectiveSpace.cwComplex n
    ComplexProjectiveSpace.homeomorphProjectivization n ''
        (skeletonLT (univ : Set (ComplexProjectiveSpace n)) ((2 * m + 1 : ℕ) : ℕ∞) :
          Set (ComplexProjectiveSpace n)) =
      (Pi.spanSubset ℂ {i : Fin (n + 1) | ((i : ℕ) : ℝ) ≤ c}).projectivization := by
  have h : {j : Fin (n + 1) | 2 * (j : ℕ) < 2 * m + 1} = {j : Fin (n + 1) | (j : ℕ) < m + 1} := by
    ext j
    simp only [mem_ofPred_eq]
    omega
  rw [ComplexProjectiveSpace.image_homeomorphProjectivization_skeletonLT_cwComplex, h,
    setOf_natCast_le_eq_setOf_lt hmc hcm]

/-- **The skeleta of `ℂℙⁿ` lie in sublevels of the moment function.** If every `j` with `2j < k`
satisfies `j ≤ c`, the moment function `f` with the standard weights is at most `c` on the image in
`ℙ ℂ (Fin (n + 1) → ℂ)` of the skeleton `skeletonLT k` of the standard CW structure: that image is
the set of lines spanned by the coordinate vectors `eⱼ` with `2j < k`. -/
theorem projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT {k : ℕ}
    (hc : ∀ j : ℕ, 2 * j < k → (j : ℝ) ≤ c) {x : ComplexProjectiveSpace n}
    (hx : letI := ComplexProjectiveSpace.cwComplex n
      x ∈ (skeletonLT (univ : Set (ComplexProjectiveSpace n)) (k : ℕ∞) :
        Set (ComplexProjectiveSpace n))) :
    projectiveMomentFunction ℂ (fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
      (ComplexProjectiveSpace.homeomorphProjectivization n x) ≤ c := by
  let := ComplexProjectiveSpace.cwComplex n
  have hx' := mem_image_of_mem (ComplexProjectiveSpace.homeomorphProjectivization n) hx
  rw [ComplexProjectiveSpace.image_homeomorphProjectivization_skeletonLT_cwComplex,
    SetLike.mem_coe, Submodule.mem_projectivization_iff_submodule_le] at hx'
  refine projectiveMomentFunction_le_of_mem_projectivization ?_
  rw [Submodule.mem_projectivization_iff_submodule_le]
  exact hx'.trans (Submodule.span_mono (image_mono fun j hj ↦ hc j hj))

/-- With the standard weights `w i = i` and `m ≤ c < m + 1`, the homeomorphism
`ℝℙⁿ ≃ₜ ℙ ℝ (Fin (n + 1) → ℝ)` carries the `m`-skeleton of the standard CW structure onto the
lines of `V_c`. -/
private theorem image_skeletonLT_eq_projectivization_real {m : ℕ} (hmc : m ≤ c)
    (hcm : c < m + 1) :
    letI := RealProjectiveSpace.cwComplex n
    RealProjectiveSpace.homeomorphProjectivization n ''
        (skeletonLT (univ : Set (RealProjectiveSpace n)) ((m + 1 : ℕ) : ℕ∞) :
          Set (RealProjectiveSpace n)) =
      (Pi.spanSubset ℝ {i : Fin (n + 1) | ((i : ℕ) : ℝ) ≤ c}).projectivization := by
  rw [RealProjectiveSpace.image_homeomorphProjectivization_skeletonLT_cwComplex,
    setOf_natCast_le_eq_setOf_lt hmc hcm]

/-- **The sublevels of the moment function on `ℂℙⁿ` deformation retract onto the skeleta.** With
the weights `w i = i` and `m ≤ c < m + 1`, the sublevel `{f ≤ c}` strong deformation retracts onto
the image of the `2m`-skeleton `ℂℙᵐ` of the standard CW structure on `ℂℙⁿ` under the homeomorphism
`ℂℙⁿ ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ)`: there is a retraction `r` onto this image and a homotopy from the
identity to `r` fixing it. -/
theorem exists_sublevel_deformation_projectiveMomentFunction_natCast_complex {m : ℕ}
    (hmc : m ≤ c) (hcm : c < m + 1) :
    letI := ComplexProjectiveSpace.cwComplex n
    ∃ r : C({x : ℙ ℂ (Fin (n + 1) → ℂ) |
        projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c},
      {x : {x : ℙ ℂ (Fin (n + 1) → ℂ) | projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c} |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈ ComplexProjectiveSpace.homeomorphProjectivization n ''
          (skeletonLT (univ : Set (ComplexProjectiveSpace n)) ((2 * m + 1 : ℕ) : ℕ∞) :
            Set (ComplexProjectiveSpace n))}),
      (∀ x : {x : {x : ℙ ℂ (Fin (n + 1) → ℂ) |
          projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c} |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈ ComplexProjectiveSpace.homeomorphProjectivization n ''
            (skeletonLT (univ : Set (ComplexProjectiveSpace n)) ((2 * m + 1 : ℕ) : ℕ∞) :
              Set (ComplexProjectiveSpace n))}, r x = x) ∧
      Nonempty ((ContinuousMap.id _).HomotopyRel ((ContinuousMap.subtypeVal _).comp r)
        {x : {x : ℙ ℂ (Fin (n + 1) → ℂ) |
          projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c} |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈ ComplexProjectiveSpace.homeomorphProjectivization n ''
            (skeletonLT (univ : Set (ComplexProjectiveSpace n)) ((2 * m + 1 : ℕ) : ℕ∞) :
              Set (ComplexProjectiveSpace n))}) := by
  let := ComplexProjectiveSpace.cwComplex n
  rw [image_skeletonLT_eq_projectivization_complex hmc hcm]
  exact exists_sublevel_deformation_projectiveMomentFunction ℂ _ c

/-- **The sublevels of the moment function on `ℂℙⁿ` are the skeleta up to homotopy.** With the
weights `w i = i` and `m ≤ c < m + 1`, the homeomorphism `ℂℙⁿ ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ)` restricts
to a homotopy equivalence from the `2m`-skeleton `ℂℙᵐ` of the standard CW structure on `ℂℙⁿ` onto
the sublevel `{f ≤ c}`. So crossing the critical value `m`, of the critical point `[eₘ]` of index
`2m`, passes from the `(2m - 2)`-skeleton to the `2m`-skeleton, which has one more cell, of
dimension `2m`. -/
theorem exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_complex
    {m : ℕ} (hmc : m ≤ c) (hcm : c < m + 1) :
    letI := ComplexProjectiveSpace.cwComplex n
    ∃ e : (skeletonLT (univ : Set (ComplexProjectiveSpace n)) ((2 * m + 1 : ℕ) : ℕ∞) :
          Set (ComplexProjectiveSpace n)) ≃ₕ
        {x : ℙ ℂ (Fin (n + 1) → ℂ) | projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c},
      ∀ x, (e x : ℙ ℂ (Fin (n + 1) → ℂ)) = ComplexProjectiveSpace.homeomorphProjectivization n x :=
  letI := ComplexProjectiveSpace.cwComplex n
  exists_homotopyEquiv_sublevel_of_image_eq _ (image_skeletonLT_eq_projectivization_complex hmc hcm)

/-- **The sublevels of the moment function on `ℝℙⁿ` deformation retract onto the skeleta.** With
the weights `w i = i` and `m ≤ c < m + 1`, the sublevel `{f ≤ c}` strong deformation retracts onto
the image of the `m`-skeleton `ℝℙᵐ` of the standard CW structure on `ℝℙⁿ` under the homeomorphism
`ℝℙⁿ ≃ₜ ℙ ℝ (Fin (n + 1) → ℝ)`: there is a retraction `r` onto this image and a homotopy from the
identity to `r` fixing it. -/
theorem exists_sublevel_deformation_projectiveMomentFunction_natCast_real {m : ℕ}
    (hmc : m ≤ c) (hcm : c < m + 1) :
    letI := RealProjectiveSpace.cwComplex n
    ∃ r : C({x : ℙ ℝ (Fin (n + 1) → ℝ) |
        projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c},
      {x : {x : ℙ ℝ (Fin (n + 1) → ℝ) | projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c} |
        (x : ℙ ℝ (Fin (n + 1) → ℝ)) ∈ RealProjectiveSpace.homeomorphProjectivization n ''
          (skeletonLT (univ : Set (RealProjectiveSpace n)) ((m + 1 : ℕ) : ℕ∞) :
            Set (RealProjectiveSpace n))}),
      (∀ x : {x : {x : ℙ ℝ (Fin (n + 1) → ℝ) |
          projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c} |
          (x : ℙ ℝ (Fin (n + 1) → ℝ)) ∈ RealProjectiveSpace.homeomorphProjectivization n ''
            (skeletonLT (univ : Set (RealProjectiveSpace n)) ((m + 1 : ℕ) : ℕ∞) :
              Set (RealProjectiveSpace n))}, r x = x) ∧
      Nonempty ((ContinuousMap.id _).HomotopyRel ((ContinuousMap.subtypeVal _).comp r)
        {x : {x : ℙ ℝ (Fin (n + 1) → ℝ) |
          projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c} |
          (x : ℙ ℝ (Fin (n + 1) → ℝ)) ∈ RealProjectiveSpace.homeomorphProjectivization n ''
            (skeletonLT (univ : Set (RealProjectiveSpace n)) ((m + 1 : ℕ) : ℕ∞) :
              Set (RealProjectiveSpace n))}) := by
  let := RealProjectiveSpace.cwComplex n
  rw [image_skeletonLT_eq_projectivization_real hmc hcm]
  exact exists_sublevel_deformation_projectiveMomentFunction ℝ _ c

/-- **The sublevels of the moment function on `ℝℙⁿ` are the skeleta up to homotopy.** With the
weights `w i = i` and `m ≤ c < m + 1`, the homeomorphism `ℝℙⁿ ≃ₜ ℙ ℝ (Fin (n + 1) → ℝ)` restricts
to a homotopy equivalence from the `m`-skeleton `ℝℙᵐ` of the standard CW structure on `ℝℙⁿ` onto
the sublevel `{f ≤ c}`. So crossing the critical value `m`, of the critical point `[eₘ]` of index
`m`, passes from the `(m - 1)`-skeleton to the `m`-skeleton, which has one more cell, of
dimension `m`. -/
theorem exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_real
    {m : ℕ} (hmc : m ≤ c) (hcm : c < m + 1) :
    letI := RealProjectiveSpace.cwComplex n
    ∃ e : (skeletonLT (univ : Set (RealProjectiveSpace n)) ((m + 1 : ℕ) : ℕ∞) :
          Set (RealProjectiveSpace n)) ≃ₕ
        {x : ℙ ℝ (Fin (n + 1) → ℝ) | projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c},
      ∀ x, (e x : ℙ ℝ (Fin (n + 1) → ℝ)) = RealProjectiveSpace.homeomorphProjectivization n x :=
  letI := RealProjectiveSpace.cwComplex n
  exists_homotopyEquiv_sublevel_of_image_eq _ (image_skeletonLT_eq_projectivization_real hmc hcm)

end Skeleton

end TauCeti

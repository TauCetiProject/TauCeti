/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Comp.HolderField.Basic

/-!
# Continuity of restriction along a moving graph

Fix a bounded Hölder base field `p` and a linear map `j` into the ambient coordinate space.
Restricting a coefficient to the displaced field `x ↦ p(x) + j(u(x))` depends continuously
in operator norm on a Hölder displacement `u` if the coefficient has two bounded derivatives.
The coordinate domain need only contain the tube in the directions of displacement.
-/

public noncomputable section

open Filter Metric Set TopologicalSpace
open scoped NNReal Topology

namespace TauCeti.CkHolderSpaceOn

variable {X E V F : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {α β : ℝ≥0} {Ω : Opens E} (hΩ : Convex ℝ (Ω : Set E))
  (p : HolderSpace α X E) (j : V →L[ℝ] E)

/-- Restriction of a coefficient to the displaced graph `p + j ∘ u`. The value is zero if any
point of the displaced graph lies outside the coordinate domain. -/
def compDisplacedFieldL (hk : 1 ≤ k) (u : HolderSpace α X V) :
    CkHolderSpaceOn k β Ω F →L[ℝ] HolderSpace α X F := by
  classical
  let q := p + HolderSpace.compLeftL j u
  exact if h : ∀ x, q x ∈ Ω then compHolderFieldL hΩ q h hk else 0

/-- On a graph contained in the coordinate domain, the graph restriction is the fixed-field
restriction operator. -/
@[simp] theorem compDisplacedFieldL_of_forall_mem (hk : 1 ≤ k) (u : HolderSpace α X V)
    (hu : ∀ x, p x + j (u x) ∈ Ω) :
    compDisplacedFieldL (β := β) (F := F) hΩ p j hk u =
      compHolderFieldL hΩ (p + HolderSpace.compLeftL j u) (fun x ↦ by simpa using hu x) hk := by
  have h : ∀ x, (p + HolderSpace.compLeftL j u) x ∈ Ω := fun x ↦ by simpa using hu x
  rw [compDisplacedFieldL, dite_eq_left h]

/-- The graph restriction is zero when the graph is not contained in the coordinate domain. -/
@[simp] theorem compDisplacedFieldL_of_not_forall_mem (hk : 1 ≤ k) (u : HolderSpace α X V)
    (hu : ¬ ∀ x, p x + j (u x) ∈ Ω) :
    compDisplacedFieldL (β := β) (F := F) hΩ p j hk u = 0 := by
  have h : ¬ ∀ x, (p + HolderSpace.compLeftL j u) x ∈ Ω := by simpa using hu
  rw [compDisplacedFieldL, dite_eq_right h]

/-- On graphs contained in the coordinate domain, restriction is pointwise evaluation along
the graph. -/
theorem compDisplacedFieldL_apply (hk : 1 ≤ k) (u : HolderSpace α X V)
    (hu : ∀ x, p x + j (u x) ∈ Ω) (a : CkHolderSpaceOn k β Ω F) (x : X) :
    compDisplacedFieldL hΩ p j hk u a x = a.extend (p x + j (u x)) := by
  rw [compDisplacedFieldL_of_forall_mem hΩ p j hk u hu, compHolderFieldL_apply,
    extend_apply_of_mem _ (hu x)]
  simp

/-- On a directional tube, moving the graph changes the restriction operator by a quantity
linear in the Hölder norm of the displacement. -/
theorem norm_compDisplacedFieldL_sub_le (hk : 2 ≤ k) {r : ℝ}
    (htube : ∀ (x : X) (t : V), ‖t‖ < r → p x + j t ∈ Ω) {u v : HolderSpace α X V}
    (huv : ‖u‖ + ‖v - u‖ < r) :
    ‖compDisplacedFieldL (β := β) (F := F) hΩ p j (by omega : 1 ≤ k) v -
      compDisplacedFieldL hΩ p j (by omega : 1 ≤ k) u‖ ≤
      ((2 + ‖p + HolderSpace.compLeftL j u‖) * ‖j‖) * ‖v - u‖ := by
  classical
  let J := HolderSpace.compLeftL (α := α) (X := X) j
  let q := p + J u
  let w := J (v - u)
  have he (x : X) : q x = p x + j (u x) := by simp [q, J]
  have hw (x : X) : w x = j ((v - u) x) := by simp only [w, J, HolderSpace.compLeftL_apply]
  have hu : ∀ x, q x ∈ Ω := fun x ↦ he x ▸ htube x _ ((u.norm_apply_le x).trans_lt
    ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt huv))
  have hm (x y : X) : q x + w y ∈ Ω := by
    rw [he, hw, add_assoc, ← map_add]
    exact htube _ _ ((norm_add_le _ _).trans_lt
      ((add_le_add (u.norm_apply_le x) ((v - u).norm_apply_le y)).trans_lt huv))
  have heq : p + J v = q + w := by simp [q, w, map_sub]
  have hv : ∀ x, (q + w) x ∈ Ω := fun x ↦ by simpa using hm x x
  have hnorm : ‖w‖ ≤ ‖j‖ * ‖v - u‖ :=
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_right (HolderSpace.norm_compLeftL_le j)
      (norm_nonneg _))
  have hv' : ∀ x, p x + j (v x) ∈ Ω := fun x ↦ by
    simpa only [← heq, J, HolderSpace.add_apply, HolderSpace.compLeftL_apply] using hv x
  rw [compDisplacedFieldL_of_forall_mem hΩ p j _ v hv',
    compDisplacedFieldL_of_forall_mem hΩ p j _ u (fun x ↦ (he x) ▸ hu x)]
  simpa only [← heq, mul_assoc] using
    (norm_compHolderFieldL_add_sub_compHolderFieldL_le hΩ q hu hk w hm).trans
      (mul_le_mul_of_nonneg_left hnorm (by positivity))

/-- The family of restriction operators is continuous in the moving graph on a directional tube
of a convex open coordinate domain. -/
theorem continuousAt_compDisplacedFieldL (hk : 2 ≤ k) {r : ℝ}
    (htube : ∀ (x : X) (t : V), ‖t‖ < r → p x + j t ∈ Ω)
    {u : HolderSpace α X V} (hu : ‖u‖ < r) :
    ContinuousAt (compDisplacedFieldL (β := β) (F := F) hΩ p j (by omega : 1 ≤ k)) u := by
  apply continuousAt_of_locally_lipschitz (sub_pos.mpr hu)
    ((2 + ‖p + HolderSpace.compLeftL j u‖) * ‖j‖)
  intro v hv
  rw [dist_eq_norm] at hv
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_compDisplacedFieldL_sub_le hΩ p j hk htube (by linarith)

end TauCeti.CkHolderSpaceOn

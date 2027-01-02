/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Fixed points in a convex set of maps that do not increase the norm

A nonempty complete convex subset `K` of a real inner product space has exactly one point of
smallest norm. So every self-map of `K` that does not increase the norm, for instance a linear
isometry preserving `K`, fixes this point. No continuity is assumed.

Convexity is needed: `x ↦ -x` has no fixed point in the unit sphere. So is completeness: on the
half-open interval `(0, 1]` in `ℝ`, `x ↦ x / 2` has none.

As an application, let a linear isometry `g` of a finite-dimensional space with a positive definite
form permute a finite set `S` of linear forms. If the open chamber where all of `S` is positive is
nonempty, then `g` fixes a point of it: the shortest vector `x` with `1 ≤ γ(x)` for `γ ∈ S`.

Likewise all invertible linear isometries mapping a convex set with nonempty interior in a real
Hilbert space into itself fix a common interior point: the shortest among the centers of the balls
of a fixed radius contained in the closure.

## Main results

* `Convex.exists_mem_forall_apply_eq_self_of_norm_le`: the common fixed point.
* `Convex.exists_mem_apply_eq_self_of_norm_le`: the fixed point of one map.
* `Convex.exists_mem_interior_forall_apply_eq_self_of_isometry`: the common fixed point in the
  interior.
* `LinearMap.BilinForm.exists_apply_eq_self_forall_pos`: the fixed point in an open chamber.
-/

public section

open scoped Pointwise RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F}

/-- The self-maps of a nonempty complete convex subset `K` of a real inner product space that do not
increase the norm have a common fixed point in `K`, namely the point of `K` of smallest norm. -/
theorem Convex.exists_mem_forall_apply_eq_self_of_norm_le (hK : Convex ℝ K) (hne : K.Nonempty)
    (hc : IsComplete K) :
    ∃ x ∈ K, ∀ f : F → F, Set.MapsTo f K K → (∀ y ∈ K, ‖f y‖ ≤ ‖y‖) → f x = x := by
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hK 0
  refine ⟨v, hv, fun f hf hn ↦ ?_⟩
  -- `⟪v, f v - v⟫ ≥ 0`, so `‖f v - v‖ ^ 2 ≤ ‖f v‖ ^ 2 - ‖v‖ ^ 2 ≤ 0`.
  have h := (norm_eq_iInf_iff_real_inner_le_zero hK hv).1 hmin (f v) (hf hv)
  rw [zero_sub, inner_neg_left, neg_nonpos] at h
  have h1 := norm_add_sq_real v (f v - v)
  rw [add_sub_cancel] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hn v hv) 2
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  nlinarith [sq_nonneg ‖f v - v‖]

/-- A self-map of a nonempty complete convex subset `K` of a real inner product space that does not
increase the norm has a fixed point in `K`, namely the point of `K` of smallest norm. -/
theorem Convex.exists_mem_apply_eq_self_of_norm_le (hK : Convex ℝ K) (hne : K.Nonempty)
    (hc : IsComplete K) {f : F → F} (hf : Set.MapsTo f K K) (hn : ∀ x ∈ K, ‖f x‖ ≤ ‖x‖) :
    ∃ x ∈ K, f x = x :=
  (hK.exists_mem_forall_apply_eq_self_of_norm_le hne hc).imp fun _ h ↦ ⟨h.1, h.2 f hf hn⟩

/-! ### Common fixed points in the interior -/

/-- Every convex set with nonempty interior in a real Hilbert space has an interior point fixed by
all invertible linear isometries that map the set into itself. -/
theorem Convex.exists_mem_interior_forall_apply_eq_self_of_isometry [CompleteSpace F]
    (hK : Convex ℝ K) (hn : (interior K).Nonempty) :
    ∃ e ∈ interior K, ∀ g : F ≃ₗ[ℝ] F, Set.MapsTo g K K → Isometry g → g e = e := by
  -- Take the center of least norm among the balls of a fixed radius contained in the closure.
  obtain ⟨x, hx⟩ := hn
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let S := ⋂ z ∈ Metric.ball (0 : F) r, (fun y ↦ y + z) ⁻¹' closure K
  have hS (y : F) : y ∈ S ↔ Metric.ball y r ⊆ closure K := by
    rw [← vadd_ball_zero (δ := r) y]
    simp only [S, Set.mem_iInter, Set.mem_preimage, Set.vadd_set_subset_iff, vadd_eq_add]
  have hcl : IsClosed S :=
    isClosed_biInter fun _ _ ↦ isClosed_closure.preimage (continuous_id.add continuous_const)
  have hconv : Convex ℝ S :=
    convex_iInter₂ fun z _ ↦ hK.closure.translate_preimage_left z
  obtain ⟨e, he, hfix⟩ := hconv.exists_mem_forall_apply_eq_self_of_norm_le
    ⟨x, (hS x).mpr (hb.trans subset_closure)⟩ hcl.isComplete
  refine ⟨e, (hK.interior_closure_eq_interior_of_nonempty_interior ⟨x, hx⟩).subset
    (mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, (hS e).mp he⟩)),
    fun g hg hi ↦ hfix g (fun y hy ↦ (hS _).mpr ?_) fun y _ ↦
      (hi.norm_map_of_map_zero (map_zero g) y).le⟩
  rw [← g.surjective.preimage_subset_preimage_iff, hi.preimage_ball]
  exact ((hS y).mp hy).trans (hg.closure hi.continuous).subset_preimage

/-! ### Fixed points in open chambers -/

namespace LinearMap.BilinForm

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- **An isometry preserving an open chamber fixes a point of it.** Let `B` be positive
definite on `V`, finite-dimensional over `ℝ`, `S` a finite set of linear forms and `g` a linear map
with `B(g x, g x) = B(x, x)` such that `γ ∘ g ∈ S` for `γ ∈ S`. If all `γ ∈ S` are positive at some
point, then they are positive at a point fixed by `g`. -/
theorem exists_apply_eq_self_forall_pos [FiniteDimensional ℝ V] {S : Set (Dual ℝ V)}
    (hB : B.toQuadraticMap.PosDef) (hS : S.Finite) {g : V →ₗ[ℝ] V}
    (hg : ∀ x, B (g x) (g x) = B x x) (hgS : ∀ γ ∈ S, γ ∘ₗ g ∈ S) {x₀ : V}
    (hx₀ : ∀ γ ∈ S, 0 < γ x₀) : ∃ x, g x = x ∧ ∀ γ ∈ S, 0 < γ x := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner x y := (B x y + B y x) / 2
      conj_inner_symm x y := by simp [add_comm]
      re_inner_nonneg x := by simpa using hB.nonneg x
      add_left x y z := by simp only [map_add, LinearMap.add_apply]; ring
      smul_left x y r := by simp; ring
      definite x hx := hB.anisotropic x (by simpa using hx) }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := .ofCore core.toCore
  -- `InnerProductSpace.ofCore` takes its inner product from `core`.
  have hinner (x : V) : inner ℝ x x = B x x := add_self_div_two (B x x)
  have hnorm (x : V) : ‖g x‖ ≤ ‖x‖ := by
    refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner, hinner, hg]
  -- `K = {x | 1 ≤ γ x for γ ∈ S}` is closed, convex, preserved by `g`, and contains a multiple of
  -- `x₀`.
  set K : Set V := ⋂ γ ∈ S, {x | 1 ≤ γ x}
  have hKmem {x : V} : x ∈ K ↔ ∀ γ ∈ S, 1 ≤ γ x := by simp [K]
  have hKc : IsClosed K := isClosed_biInter fun γ _ ↦
    isClosed_le continuous_const γ.continuous_of_finiteDimensional
  have hKconv : Convex ℝ K := convex_iInter₂ fun γ _ ↦ convex_halfSpace_ge γ.isLinear 1
  have hne : K.Nonempty := by
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ γ ∈ S, c ≤ γ x₀ := by
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨γ, hγ, hmin⟩ := Set.exists_min_image S (fun γ ↦ γ x₀) hS hSne
        exact ⟨γ x₀, hx₀ γ hγ, hmin⟩
    refine ⟨c⁻¹ • x₀, hKmem.2 fun γ hγ ↦ ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_eq_div, one_le_div hc0]
    exact hc γ hγ
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨x, hx, hgx⟩ := hKconv.exists_mem_apply_eq_self_of_norm_le hne hKc.isComplete (f := g)
    (fun x hx ↦ hKmem.2 fun γ hγ ↦ hKmem.1 hx _ (hgS γ hγ)) fun x _ ↦ hnorm x
  exact ⟨x, hgx, fun γ hγ ↦ zero_lt_one.trans_le (hKmem.1 hx γ hγ)⟩

end LinearMap.BilinForm

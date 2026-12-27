/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Von Neumann boundedness helpers

A product `s ×ˢ t` of von Neumann bounded subsets of two topological spaces with a `𝕜`-action is
von Neumann bounded in the product space (`Bornology.IsVonNBounded.prod`, used to check the
boundedness condition in Mathlib's `Bundle.RiemannianMetric` for the product of two Riemannian
metrics).

The translate `(p + ·) ⁻¹' s` of a von Neumann bounded set is von Neumann bounded
(`Bornology.IsVonNBounded.preimage_add`). This is used to transport Mathlib's gauge, which is
centred at `0`, to an arbitrary centre.

In a locally convex space, the closed absolutely convex hull of a von Neumann bounded set is von
Neumann bounded (`Bornology.IsVonNBounded.closedAbsConvexHull`): each closed absolutely convex
neighbourhood of `0` that absorbs the set absorbs its hull. In a Montel space such a hull is then
compact, which is how semi-reflexivity of Montel spaces is proved.

Moreover, scaling a von Neumann bounded set by a constant keeps it von Neumann bounded
(`Bornology.IsVonNBounded.smul_set`), the norms of a continuous semilinear map into a seminormed
space are bounded above on any von Neumann bounded set
(`Bornology.IsVonNBounded.bddAbove_range_norm_apply`), and so is every
continuous seminorm (`Bornology.IsVonNBounded.bddAbove_image_seminorm`). Finally, an `R`-linear
map from a finitely generated `R`-module into a seminormed `K`-vector space has von Neumann bounded
range over `K` whenever `‖algebraMap R K r‖ ≤ 1` for all `r : R`
(`LinearMap.isVonNBounded_range_of_finite`).
-/

public section

open Set
open scoped Pointwise

open Bornology in
variable {K E : Type*} [NontriviallyNormedField K] [MulAction K E] {s t : Set E} in
/-- A balanced set absorbs another set precisely when a single nonzero scalar
multiple contains it. -/
theorem Balanced.absorbs_iff_exists_smul (hs : Balanced K s) :
    Absorbs K s t ↔ ∃ a : K, a ≠ 0 ∧ t ⊆ a • s := by
  constructor
  · intro h
    obtain ⟨a, ha, ha₀⟩ := (h.eventually.and (eventually_ne_cobounded 0)).exists
    exact ⟨a, ha₀, ha⟩
  · rintro ⟨a, -, ha⟩
    rw [absorbs_iff_eventually_cobounded_mapsTo]
    filter_upwards [eventually_cobounded_le_norm ‖a‖] with b hb x hx
    obtain ⟨y, hy, rfl⟩ := ha hx
    dsimp only
    rw [← mul_smul]
    refine hs.smul_mem ?_ hy
    rw [norm_mul, norm_inv, ← div_eq_inv_mul]
    exact div_le_one_of_le₀ hb (norm_nonneg _)

namespace Bornology

section Prod

variable {𝕜 E F : Type*} [SeminormedRing 𝕜]
  [Zero E] [SMul 𝕜 E] [TopologicalSpace E] [Zero F] [SMul 𝕜 F] [TopologicalSpace F]

/-- A product of von Neumann bounded sets is von Neumann bounded. -/
protected theorem IsVonNBounded.prod {s : Set E} {t : Set F} (hs : IsVonNBounded 𝕜 s)
    (ht : IsVonNBounded 𝕜 t) : IsVonNBounded 𝕜 (s ×ˢ t) := by
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  filter_upwards [(hs hU).eventually, (ht hV).eventually] with a ha hb
  grw [← hUV, smul_set_prod, ha, hb]

end Prod

/-- The translate of a von Neumann bounded set is von Neumann bounded. -/
protected theorem IsVonNBounded.preimage_add {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E] {s : Set E}
    (hb : IsVonNBounded 𝕜 s) (p : E) : IsVonNBounded 𝕜 ((p + ·) ⁻¹' s) := by
  simpa [← image_vadd, image_add_left] using hb.vadd (-p)

/-- Scaling a von Neumann bounded set by a constant keeps it von Neumann bounded. -/
protected theorem IsVonNBounded.smul_set {𝕜 E : Type*} [NormedField 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] [TopologicalSpace E] {s : Set E} (hs : IsVonNBounded 𝕜 s) (a : 𝕜) :
    IsVonNBounded 𝕜 (a • s) := by
  intro V hV
  rcases eq_or_ne a 0 with rfl | ha
  · exact Filter.Eventually.of_forall fun _ _ ⟨x, _, hx⟩ ↦
      ⟨0, mem_of_mem_nhds hV, by simp [← hx]⟩
  · obtain ⟨r, _, hr⟩ := (hs hV).exists_pos
    rw [absorbs_iff_norm]
    refine ⟨‖a‖ * r, fun c hc _ ⟨x, hx, hax⟩ ↦ ?_⟩
    have hc' : r ≤ ‖a⁻¹ * c‖ := by
      rw [norm_mul, norm_inv]
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr ha)).mpr hc
    obtain ⟨v, hv, hxv⟩ := hr (a⁻¹ * c) hc' hx
    refine ⟨v, hv, ?_⟩
    simp only [← hax, ← hxv, smul_smul, mul_inv_cancel_left₀ ha]

/-- In a locally convex space, the closed absolutely convex hull of a von Neumann bounded set is
von Neumann bounded. -/
protected theorem IsVonNBounded.closedAbsConvexHull {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace 𝕜 E] {s : Set E}
    (hs : IsVonNBounded 𝕜 s) : IsVonNBounded 𝕜 (closedAbsConvexHull 𝕜 s) := by
  rw [(nhds_hasBasis_absConvex_closed 𝕜 E).isVonNBounded_iff]
  rintro V ⟨hV, hVc, hVa⟩
  filter_upwards [hs hV, eventually_ne_cobounded (0 : 𝕜)] with a ha ha0
  exact closedAbsConvexHull_min ha ⟨hVa.1.smul a, hVa.2.smul a⟩ (hVc.smul_of_ne_zero ha0)

section Normed

variable {𝕜₁ 𝕜₂ E F : Type*} [NormedDivisionRing 𝕜₁] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} [RingHomSurjective σ] [RingHomIsometric σ]
  [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- The norms of a continuous semilinear map into a seminormed space are bounded above on any
von Neumann bounded set. -/
protected theorem IsVonNBounded.bddAbove_range_norm_apply {s : Set E} (hs : IsVonNBounded 𝕜₁ s)
    (f : E →SL[σ] F) :
    BddAbove (Set.range fun x : s ↦ ‖f x‖) := by
  obtain ⟨r, hr⟩ := (NormedSpace.image_isVonNBounded_iff 𝕜₂).1 (hs.image f)
  exact ⟨r, Set.forall_mem_range.2 fun x ↦ hr x x.property⟩

end Normed

/-- A continuous seminorm is bounded above on any von Neumann bounded set. -/
protected theorem IsVonNBounded.bddAbove_image_seminorm {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {s : Set E} (hs : IsVonNBounded 𝕜 s)
    {p : Seminorm 𝕜 E} (hp : Continuous p) : BddAbove (p '' s) := by
  -- The set `s` is absorbed by the unit ball of `p`, a neighbourhood of `0`.
  obtain ⟨r, hr0, hr⟩ := (hs (p.ball_mem_nhds hp one_pos)).exists_pos
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 r
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hr0.trans hc)
  refine ⟨‖c‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hr c hc.le hx
  rw [Seminorm.smul_ball_zero hc0, mul_one, Seminorm.mem_ball_zero] at hx'
  exact hx'.le

end Bornology

/-- An `R`-linear map from a finitely generated `R`-module into a seminormed `K`-vector space has
von Neumann bounded range over `K` whenever `‖algebraMap R K r‖ ≤ 1` for every `r : R`. -/
theorem LinearMap.isVonNBounded_range_of_finite {R K M E : Type*} [CommSemiring R]
    [NormedField K] [Algebra R K] [AddCommMonoid M] [Module R M] [Module.Finite R M]
    [SeminormedAddCommGroup E] [NormedSpace K E] [Module R E] [IsScalarTower R K E]
    (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) (L : M →ₗ[R] E) :
    Bornology.IsVonNBounded K (Set.range L) := by
  refine NormedSpace.isVonNBounded_of_isBounded K (isBounded_iff_forall_norm_le.mpr ?_)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨∑ m ∈ s, ‖L m‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (hs.symm ▸ Submodule.mem_top : x ∈ _)
  rw [← hc, map_sum]
  refine (norm_sum_le s fun m ↦ L (c m • m)).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [map_smul, ← algebraMap_smul K (c m), norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hR (c m))

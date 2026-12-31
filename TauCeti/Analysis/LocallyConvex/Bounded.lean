/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Analysis.SpecificLimits.Basic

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

In a real topological vector space with closed points, a von Neumann bounded set contains no ray
`{n • v | n : ℕ}` with `v ≠ 0`, since `(1 / n) • (n • v) = v` would have to tend to `0`
(`Bornology.IsVonNBounded.eq_zero_of_forall_nsmul_mem`). Hence such a space has no nontrivial
von Neumann bounded subgroup (`AddSubgroup.eq_bot_of_isVonNBounded`), in particular no
nontrivial compact subgroup, and every continuous homomorphism from a compact monoid to it is
trivial (`AddMonoidHom.eq_zero_of_continuous_of_compactSpace`,
`MonoidHom.eq_one_of_continuous_of_compactSpace`). For `E = ℝⁿ` this is the fact that a compact
group has no nontrivial continuous homomorphism to a vector group.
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
    refine absorbs_iff_norm.2 ⟨‖a‖, fun b hb ↦ ha.trans ?_⟩
    have h : a ∈ b • Metric.closedBall (0 : K) 1 :=
      balanced_closedBall_zero.smul_mono hb ⟨1, by simp, mul_one a⟩
    obtain ⟨c, hc, rfl⟩ := h
    rw [smul_assoc]
    exact smul_set_mono (hs c (mem_closedBall_zero_iff.mp hc))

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

section Real

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T1Space E]

/-- **A von Neumann bounded set contains no nonzero ray.** In a real topological vector space with
closed points, if `n • v` lies in a fixed von Neumann bounded set for every `n : ℕ`, then
`v = 0`. -/
theorem IsVonNBounded.eq_zero_of_forall_nsmul_mem {s : Set E} (hs : IsVonNBounded ℝ s) {v : E}
    (hv : ∀ n : ℕ, n • v ∈ s) : v = 0 := by
  have h := hs.smul_tendsto_zero (x := fun n : ℕ ↦ n • v) (Filter.Eventually.of_forall hv)
    tendsto_inv_atTop_nhds_zero_nat
  refine tendsto_const_nhds_iff.mp (h.congr' ?_)
  filter_upwards [Filter.eventually_ne_atTop 0] with n hn
  simp [← Nat.cast_smul_eq_nsmul ℝ, hn]

/-- **A real topological vector space has no nontrivial bounded subgroup.** A von Neumann bounded
additive subgroup of a real topological vector space with closed points is trivial. -/
theorem _root_.AddSubgroup.eq_bot_of_isVonNBounded {H : AddSubgroup E}
    (hH : IsVonNBounded ℝ (H : Set E)) : H = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall H).2 fun _ hv ↦
    hH.eq_zero_of_forall_nsmul_mem fun n ↦ H.nsmul_mem hv n

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {G : Type*} [TopologicalSpace G]
  [CompactSpace G]

/-- **A compact monoid has no nonzero continuous homomorphism to a real topological vector
space** with closed points, such as `ℝⁿ`: the range would be a compact, hence von Neumann
bounded, set containing every multiple of each of its points. -/
theorem _root_.AddMonoidHom.eq_zero_of_continuous_of_compactSpace [AddMonoid G] (f : G →+ E)
    (hf : Continuous f) : f = 0 :=
  AddMonoidHom.ext fun x ↦ ((isCompact_range hf).isVonNBounded (𝕜 := ℝ)).eq_zero_of_forall_nsmul_mem
    fun n ↦ ⟨n • x, map_nsmul f n x⟩

/-- **A compact monoid has no nontrivial continuous homomorphism to a real topological vector
space** with closed points, such as `ℝⁿ`, written multiplicatively. This is the multiplicative
form of `AddMonoidHom.eq_zero_of_continuous_of_compactSpace`, for a compact group such as the
circle written multiplicatively. -/
theorem _root_.MonoidHom.eq_one_of_continuous_of_compactSpace [Monoid G]
    (f : G →* Multiplicative E) (hf : Continuous f) : f = 1 :=
  have hS := (isCompact_range (continuous_toAdd.comp hf)).isVonNBounded (𝕜 := ℝ)
  MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective <|
    hS.eq_zero_of_forall_nsmul_mem fun n ↦ ⟨x ^ n, by simp⟩

end Real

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

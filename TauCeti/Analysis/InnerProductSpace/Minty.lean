/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Convex.MonotoneSet
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Minty's theorem

A monotone set `Γ ⊆ E × E` in a real Hilbert space, monotone for the inner product, is maximal
monotone exactly when `ran (Id + Γ) = E`, that is, when every `z` splits as `z = x + u` with
`(x, u) ∈ Γ`. This is what makes the resolvents of maximal monotone operators defined everywhere.

The direction from the range condition to maximality holds in every real inner product space
(`TauCeti.maximal_isMonotoneSet_of_forall_exists`). For the converse we may translate `z` to `0`.
The Fitzpatrick function `F` of a maximal monotone `Γ` satisfies `F (x, u) ≥ ⟪x, u⟫`, so
`F + ‖·‖² / 2` is nonnegative on `E × E`. Fenchel–Rockafellar duality then gives a continuous linear
functional, represented by a pair `(a, b)`, with `⟪a, y⟫ + ⟪b, v⟫ + ⟪y, v⟫ ≥ (‖a‖² + ‖b‖²) / 2` for
all `(y, v) ∈ Γ`. Hence `(-b, -a)` is monotonically related to `Γ`, so it lies in `Γ`, and
evaluating at it forces `a + b = 0`.

The same maximality argument shows that a maximal monotone set is sequentially closed in
`E_weak × E`: a limit of points `(x n, u n) ∈ Γ` with `x n` converging weakly and `u n` converging
in norm lies in `Γ`. This is how the limits of the proximal-point and splitting iterations are
identified as zeros. Weak convergence of `x` to `z` is convergence of `toWeakSpace ℝ E ∘ x` to
`toWeakSpace ℝ E z` in Mathlib's weak topology `WeakSpace ℝ E`.

## Main results

* `TauCeti.maximal_isMonotoneSet_of_forall_exists`: a monotone set with `ran (Id + Γ) = E` is
  maximal monotone.
* `TauCeti.maximal_isMonotoneSet_iff`: **Minty's theorem**.
* `TauCeti.mem_of_maximal_isMonotoneSet_of_tendsto`: a maximal monotone set is sequentially
  closed for weak convergence in the first and norm convergence in the second coordinate.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017: Proposition 20.38 and
  Theorem 21.1, p. 369.
* G. J. Minty, Monotone (nonlinear) operators in Hilbert space, *Duke Math. J.* 29 (1962),
  341–346.
* S. Simons and C. Zălinescu, A new proof for Rockafellar's characterization of maximal monotone
  operators, *Proc. Amer. Math. Soc.* 132 (2004), 2969–2972.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Γ : Set (E × E)}

/-- The easy direction of Minty's theorem: a monotone set `Γ` such that every `z` is `x + u` for
some `(x, u) ∈ Γ` is maximal monotone. -/
theorem maximal_isMonotoneSet_of_forall_exists (hΓ : IsMonotoneSet (innerₗ E) Γ)
    (h : ∀ z, ∃ x, (x, z - x) ∈ Γ) : Maximal (IsMonotoneSet (innerₗ E)) Γ := by
  refine maximal_isMonotoneSet_iff_forall_mem.2 ⟨hΓ, fun p hp ↦ ?_⟩
  obtain ⟨x, hx⟩ := h (p.1 + p.2)
  have hle := hp _ hx
  -- The monotonicity gap of `p` and `(x, p.1 + p.2 - x)` is `-‖p.1 - x‖²`, so it is nonnegative
  -- only if `p.1 = x`.
  have hgap : p.2 - (p.1 + p.2 - x) = -(p.1 - x) := by abel
  simp only [innerₗ_apply_apply, hgap, inner_neg_right, neg_nonneg, real_inner_self_nonpos,
    sub_eq_zero] at hle
  convert hx using 1
  ext <;> simp [hle]

/-- **Maximal monotone sets are weak–strong sequentially closed** (Bauschke–Combettes,
Proposition 20.38(ii)): if `(x n, u n) ∈ Γ` for a maximal monotone `Γ`, `x n` converges weakly to
`z` and `u n` converges in norm to `w`, then `(z, w) ∈ Γ`. -/
theorem mem_of_maximal_isMonotoneSet_of_tendsto (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ)
    {x u : ℕ → E} {z w : E} (hmem : ∀ n, (x n, u n) ∈ Γ)
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E z)))
    (hu : Tendsto u atTop (𝓝 w)) : (z, w) ∈ Γ := by
  refine (maximal_isMonotoneSet_iff_forall_mem.1 hΓ).2 (z, w) fun q hq ↦ ?_
  simp only [innerₗ_apply_apply]
  -- `⟪x n - q.1, u n - q.2⟫` is the pairing of the bounded sequence `x n - q.1` with the null
  -- sequence `u n - w`, plus the pairing of `x n - q.1` with the fixed vector `w - q.2`.
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hx.isBounded_range_of_toWeakSpace
  have h₁ : Tendsto (fun n ↦ ⟪x n - q.1, u n - w⟫) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul (C + ‖q.1‖))
    calc ‖⟪x n - q.1, u n - w⟫‖ ≤ ‖x n - q.1‖ * ‖u n - w‖ := norm_inner_le_norm _ _
      _ ≤ (C + ‖q.1‖) * ‖u n - w‖ := mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add_left (hC _ (mem_range_self n)) _))
          (norm_nonneg _)
  have h₂ : Tendsto (fun n ↦ ⟪x n - q.1, w - q.2⟫) atTop (𝓝 ⟪z - q.1, w - q.2⟫) := by
    simpa only [innerSL_apply_apply, ← inner_sub_right, real_inner_comm (w - q.2)] using
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hx (innerSL ℝ (w - q.2))).sub_const
        ⟪w - q.2, q.1⟫
  refine ge_of_tendsto' (by simpa using h₁.add h₂) fun n ↦ ?_
  rw [← inner_add_right, sub_add_sub_cancel]
  exact hΓ.prop.nonneg (hmem n) hq

/-- Fenchel–Rockafellar duality for the Fitzpatrick function `f` of a maximal monotone `Γ` and
`g (y, v) = (‖y‖² + ‖v‖²) / 2`: since `f + g ≥ 0`, some continuous linear functional `φ` on
`E × E` has `f⋆ (-φ) + g⋆ φ ≤ 0`. -/
private theorem exists_neg_fenchelConjugate_fitzpatrick_sub_nonneg
    (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ) :
    ∃ φ : StrongDual ℝ (E × E), (0 : EReal) ≤
      -fenchelConjugate (topDualPairing ℝ (E × E)).flip (fitzpatrick (innerₗ E) Γ)
          (-(φ.comp (ContinuousLinearMap.id ℝ (E × E)))) -
        fenchelConjugate (topDualPairing ℝ (E × E)).flip
          (fun p ↦ ((‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2 : ℝ) : EReal)) φ := by
  obtain ⟨hmono, hmax⟩ := maximal_isMonotoneSet_iff_forall_mem.1 hΓ
  obtain ⟨q₀, hq₀⟩ : Γ.Nonempty := ne_empty_iff_nonempty.1 fun h ↦ by
    simpa [h] using hmax 0
  have hg : ConvexOn ℝ univ fun p : E × E ↦ ‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2 := by
    have h := convexOn_mul_norm_sq_add (convex_univ (𝕜 := ℝ) (E := E)) zero_le_one 0
    refine ((h.comp_linearMap (LinearMap.fst ℝ E E)).add
      (h.comp_linearMap (LinearMap.snd ℝ E E))).congr fun p _ ↦ ?_
    simp only [Pi.add_apply, Function.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    ring
  obtain ⟨φ, hφ⟩ := exists_iInf_add_eq_neg_fenchelConjugate_sub_of_continuousAt
    convex_epigraph_fitzpatrick hg.convex_epigraph_coe
    (ContinuousLinearMap.id ℝ (E × E))
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hmono.fitzpatrick_le hq₀))
    (EReal.coe_ne_top _) (continuous_coe_real_ereal.comp
      (f := fun p : E × E ↦ ‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2) (by fun_prop)).continuousAt
  refine ⟨φ, hφ ▸ le_iInf fun p ↦ ?_⟩
  -- The primal value is nonnegative, since `f (x, u) ≥ ⟪x, u⟫`.
  have h2 : 0 ≤ ⟪p.1, p.2⟫ + (‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2) := by
    nlinarith [norm_add_sq_real p.1 p.2, sq_nonneg ‖p.1 + p.2‖]
  calc (0 : EReal) ≤ ((⟪p.1, p.2⟫ + (‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2) : ℝ) : EReal) :=
        EReal.coe_nonneg.2 h2
    _ ≤ _ := by
        rw [EReal.coe_add]
        exact add_le_add_left (le_fitzpatrick_of_maximal hΓ p) _

variable [CompleteSpace E]

/-- The dual step of Minty's theorem: for a maximal monotone `Γ` there are `a` and `b` with
`(‖a‖² + ‖b‖²) / 2 ≤ ⟪a, y⟫ + ⟪b, v⟫ + ⟪y, v⟫` for every `(y, v) ∈ Γ`. The pair `(a, b)`
represents the dual solution of `exists_neg_fenchelConjugate_fitzpatrick_sub_nonneg`. -/
private theorem exists_forall_mem_le_inner_add_inner_add_inner
    (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ) :
    ∃ a b : E, ∀ q ∈ Γ, ‖a‖ ^ 2 / 2 + ‖b‖ ^ 2 / 2 ≤ ⟪a, q.1⟫ + ⟪b, q.2⟫ + ⟪q.1, q.2⟫ := by
  obtain ⟨φ, h0⟩ := exists_neg_fenchelConjugate_fitzpatrick_sub_nonneg hΓ
  set a := (InnerProductSpace.toDual ℝ E).symm (φ.comp (ContinuousLinearMap.inl ℝ E E))
  set b := (InnerProductSpace.toDual ℝ E).symm (φ.comp (ContinuousLinearMap.inr ℝ E E))
  have hφab (p : E × E) : φ p = ⟪a, p.1⟫ + ⟪b, p.2⟫ := by
    simp only [a, b, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
      add_zero, zero_add]
  refine ⟨a, b, fun q hq ↦ ?_⟩
  -- Lower bounds for the two conjugates, at `q` and at `(a, b)`.
  have hF := sub_le_fenchelConjugate (B := (topDualPairing ℝ (E × E)).flip)
    (fitzpatrick (innerₗ E) Γ) q (-(φ.comp (ContinuousLinearMap.id ℝ (E × E))))
  have hG := sub_le_fenchelConjugate (B := (topDualPairing ℝ (E × E)).flip)
    (fun p : E × E ↦ ((‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2 : ℝ) : EReal)) (a, b) φ
  simp only [LinearMap.flip_apply, topDualPairing_apply, neg_apply,
    ContinuousLinearMap.comp_id] at hF hG
  have hF' := (EReal.sub_le_sub le_rfl (hΓ.prop.fitzpatrick_le hq)).trans hF
  have h1 := h0.trans (EReal.sub_le_sub (EReal.neg_le_neg_iff.2 hF') hG)
  norm_cast at h1
  simp only [hφab, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at h1
  linarith

/-- For a maximal monotone `Γ` there is `x` with `(x, -x) ∈ Γ`: the case `z = 0` of Minty's
theorem. -/
private theorem exists_mem_neg_of_maximal (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ) :
    ∃ x, (x, -x) ∈ Γ := by
  obtain ⟨a, b, hab⟩ := exists_forall_mem_le_inner_add_inner_add_inner hΓ
  -- `(-b, -a)` is monotonically related to every point of `Γ`, so it lies in `Γ`.
  have hmem : ((-b, -a) : E × E) ∈ Γ := by
    refine (maximal_isMonotoneSet_iff_forall_mem.1 hΓ).2 _ fun q hq ↦ ?_
    have := hab q hq
    simp only [innerₗ_apply_apply, inner_sub_left, inner_sub_right, inner_neg_left,
      inner_neg_right]
    nlinarith [norm_add_sq_real a b, sq_nonneg ‖a + b‖, real_inner_comm a b,
      real_inner_comm a q.1]
  -- Evaluating the inequality at `(-b, -a)` gives `‖a + b‖² ≤ 0`.
  have := hab _ hmem
  simp only [inner_neg_left, inner_neg_right, neg_neg] at this
  have hab0 : a + b = 0 := real_inner_self_nonpos.1 <| by
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_add_sq_real a b, real_inner_comm a b]
  refine ⟨-b, ?_⟩
  simpa [neg_eq_of_add_eq_zero_right hab0] using hmem

/-- **Minty's theorem** (Bauschke–Combettes, Theorem 21.1): in a real Hilbert space a monotone
set `Γ ⊆ E × E` is maximal monotone if and only if `ran (Id + Γ) = E`, that is, every `z` is
`x + u` for some `(x, u) ∈ Γ`. -/
theorem maximal_isMonotoneSet_iff (hΓ : IsMonotoneSet (innerₗ E) Γ) :
    Maximal (IsMonotoneSet (innerₗ E)) Γ ↔ ∀ z, ∃ x, (x, z - x) ∈ Γ := by
  refine ⟨fun h z ↦ ?_, maximal_isMonotoneSet_of_forall_exists hΓ⟩
  -- Translate `Γ` by `z` in the first coordinate and apply the case `z = 0`.
  obtain ⟨x, hx⟩ := exists_mem_neg_of_maximal
    ((maximal_isMonotoneSet_preimage_iff z 0 one_pos).2 h)
  refine ⟨x + z, ?_⟩
  simpa using hx

end TauCeti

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
import TauCeti.Analysis.InnerProductSpace.WeakSpace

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
in norm lies in `Γ`. This is how the weak sequential cluster points of the proximal-point iterates
are identified as zeros. Applied to both sets, the same argument gives a closedness property of
pairs of maximal monotone sets `Γ`, `Γ'`: if `(x n, u n) ∈ Γ` and `(z n, v n) ∈ Γ'` with `x n`
and `u n` converging weakly to `x₀` and `u₀`, `z n - x n → 0` and `u n + v n → 0`, then
`(x₀, u₀) ∈ Γ` and `(x₀, -u₀) ∈ Γ'`. Neither closedness result needs completeness. This
identifies the weak limits of the Douglas–Rachford shadow sequences. Weak convergence of `x` to
`z` is convergence of `toWeakSpace ℝ E ∘ x` to `toWeakSpace ℝ E z` in Mathlib's weak topology
`WeakSpace ℝ E`.

## Main results

* `TauCeti.maximal_isMonotoneSet_of_forall_exists`: a monotone set with `ran (Id + Γ) = E` is
  maximal monotone.
* `TauCeti.maximal_isMonotoneSet_iff`: **Minty's theorem**.
* `Maximal.mem_of_isMonotoneSet_of_tendsto`: a maximal monotone set is sequentially closed for
  weak convergence in the first and norm convergence in the second coordinate.
* `Maximal.mem_and_mem_of_isMonotoneSet_of_tendsto`: the closedness property of pairs of maximal
  monotone sets.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017: Proposition 20.38 and
  Theorem 21.1, p. 369.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 1st ed., CMS Books in Mathematics, Springer, 2011: Corollary 25.5.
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
theorem _root_.Maximal.mem_of_isMonotoneSet_of_tendsto {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Γ : Set (E × E)} (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ)
    {x u : ℕ → E} {z w : E} (hmem : ∀ n, (x n, u n) ∈ Γ)
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E z)))
    (hu : Tendsto u atTop (𝓝 w)) : (z, w) ∈ Γ := by
  refine (maximal_isMonotoneSet_iff_forall_mem.1 hΓ).2 (z, w) fun q hq ↦ ?_
  -- `⟪x n - q.1, u n - q.2⟫ ≥ 0` pairs a weakly and a strongly convergent sequence.
  have hx' : Tendsto (fun n ↦ toWeakSpace ℝ E (x n - q.1)) atTop
      (𝓝 (toWeakSpace ℝ E (z - q.1))) := by
    simpa only [map_sub] using hx.sub_const (toWeakSpace ℝ E q.1)
  rw [innerₗ_apply_apply]
  exact ge_of_tendsto' (hx'.inner_of_toWeakSpace (hu.sub_const q.2)) fun n ↦ by
    simpa only [innerₗ_apply_apply] using hΓ.prop.nonneg (hmem n) hq

/-- If `x` and `u` satisfy `0 ≤ ⟪x - p.1, u - p.2⟫ + ⟪x - q.1, -u - q.2⟫` for all `p ∈ Γ` and
`q ∈ Γ'`, with `Γ` and `Γ'` maximal monotone, then `(x, u) ∈ Γ`. -/
private theorem mem_of_forall_le_inner_add_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Γ Γ' : Set (E × E)} (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ)
    (hΓ' : Maximal (IsMonotoneSet (innerₗ E)) Γ') {x u : E}
    (h : ∀ p ∈ Γ, ∀ q ∈ Γ', 0 ≤ ⟪x - p.1, u - p.2⟫ + ⟪x - q.1, -u - q.2⟫) :
    (x, u) ∈ Γ := by
  refine (maximal_isMonotoneSet_iff_forall_mem.1 hΓ).2 (x, u) fun p hp ↦ ?_
  rw [innerₗ_apply_apply]
  by_contra! hneg
  -- A negative gap against `p` makes every gap of `(x, -u)` against `Γ'` positive, so
  -- `(x, -u) ∈ Γ'` by maximality; but its gap against itself is zero.
  have hmem : (x, -u) ∈ Γ' :=
    (maximal_isMonotoneSet_iff_forall_mem.1 hΓ').2 (x, -u) fun q hq ↦ by
      rw [innerₗ_apply_apply]
      linarith [h p hp q hq]
  have h0 := h p hp _ hmem
  simp only [sub_self, inner_zero_left, add_zero] at h0
  linarith

/-- **Weak closedness of a pair of maximal monotone sets** (Bauschke–Combettes, 1st ed., 2011,
Corollary 25.5): let `Γ` and `Γ'` be maximal monotone in a real inner product space,
`(x n, u n) ∈ Γ` and `(z n, v n) ∈ Γ'`. If `x n` converges weakly to `x₀`, `u n` converges weakly
to `u₀`, `z n - x n → 0` and `u n + v n → 0` in norm, then `(x₀, u₀) ∈ Γ` and `(x₀, -u₀) ∈ Γ'`.
In operator terms, `x₀` is a zero of `Γ + Γ'`. No completeness is needed. -/
theorem _root_.Maximal.mem_and_mem_of_isMonotoneSet_of_tendsto {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {Γ Γ' : Set (E × E)}
    (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ) (hΓ' : Maximal (IsMonotoneSet (innerₗ E)) Γ')
    {x u z v : ℕ → E} {x₀ u₀ : E} (hxu : ∀ n, (x n, u n) ∈ Γ) (hzv : ∀ n, (z n, v n) ∈ Γ')
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x₀)))
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀)))
    (hzx : Tendsto (fun n ↦ z n - x n) atTop (𝓝 0))
    (huv : Tendsto (fun n ↦ u n + v n) atTop (𝓝 0)) : (x₀, u₀) ∈ Γ ∧ (x₀, -u₀) ∈ Γ' := by
  -- The sum of the monotonicity gaps of `(x n, u n)` against `p ∈ Γ` and of `(z n, v n)` against
  -- `q ∈ Γ'` splits into terms that vanish in the limit and terms that are weakly continuous in
  -- `(x n, u n)`; its limit is the sum of the gaps of `(x₀, u₀)` against `p` and of `(x₀, -u₀)`
  -- against `q`, which is therefore nonnegative.
  have hgap (p : E × E) (hp : p ∈ Γ) (q : E × E) (hq : q ∈ Γ') :
      0 ≤ ⟪x₀ - p.1, u₀ - p.2⟫ + ⟪x₀ - q.1, -u₀ - q.2⟫ := by
    have hsplit (n : ℕ) : ⟪x n - p.1, u n - p.2⟫ + ⟪z n - q.1, v n - q.2⟫ =
        ⟪x n - q.1, u n + v n⟫ + ⟪z n - x n, u n + v n⟫ - ⟪u n + q.2, z n - x n⟫ +
          ⟪u n, q.1 - p.1⟫ - ⟪x n, p.2 + q.2⟫ + (⟪p.1, p.2⟫ + ⟪q.1, q.2⟫) := by
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      rw [real_inner_comm (z n) (u n), real_inner_comm (x n) (u n), real_inner_comm q.1 (u n),
        real_inner_comm p.1 (u n), real_inner_comm (z n) q.2, real_inner_comm (x n) q.2]
      ring
    have hx' : Tendsto (fun n ↦ toWeakSpace ℝ E (x n - q.1)) atTop
        (𝓝 (toWeakSpace ℝ E (x₀ - q.1))) := by
      simpa only [map_sub] using hx.sub_const (toWeakSpace ℝ E q.1)
    have hu' : Tendsto (fun n ↦ toWeakSpace ℝ E (u n + q.2)) atTop
        (𝓝 (toWeakSpace ℝ E (u₀ + q.2))) := by
      simpa only [map_add] using hu.add_const (toWeakSpace ℝ E q.2)
    -- The first three terms of the splitting pair a bounded sequence with a null one.
    have h₁ := hx'.inner_of_toWeakSpace huv
    have h₂ := hzx.inner (𝕜 := ℝ) huv
    have h₃ := hu'.inner_of_toWeakSpace hzx
    -- The next two pair a weakly convergent sequence with a fixed vector.
    have h₄ := hu.inner_of_toWeakSpace (tendsto_const_nhds (x := q.1 - p.1))
    have h₅ := hx.inner_of_toWeakSpace (tendsto_const_nhds (x := p.2 + q.2))
    have hlim := ((((h₁.add h₂).sub h₃).add h₄).sub h₅).add_const (⟪p.1, p.2⟫ + ⟪q.1, q.2⟫)
    refine le_of_le_of_eq (ge_of_tendsto' hlim fun n ↦ ?_) ?_
    · rw [← hsplit n]
      exact add_nonneg (by simpa only [innerₗ_apply_apply] using hΓ.prop.nonneg (hxu n) hp)
        (by simpa only [innerₗ_apply_apply] using hΓ'.prop.nonneg (hzv n) hq)
    · simp only [inner_zero_right, add_zero, zero_sub, inner_add_right, inner_sub_left,
        inner_sub_right, inner_neg_right]
      rw [real_inner_comm q.1 u₀, real_inner_comm p.1 u₀]
      ring
  refine ⟨mem_of_forall_le_inner_add_inner hΓ hΓ' hgap,
    mem_of_forall_le_inner_add_inner hΓ' hΓ fun q hq p hp ↦ ?_⟩
  simpa only [neg_neg, add_comm] using hgap p hp q hq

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

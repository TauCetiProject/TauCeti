/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Localization of integral inequalities to needles

Let `K` be a compact convex subset of a Euclidean space, and let `f` and `g` be integrable on `K`
with `∫_K f = 0` and `∫_K g > 0`. Then for every `δ > 0` there is a compact convex `T ⊆ K` with
`∫_T f = 0` and `∫_T g > 0` that is a *needle* of width `δ`: for some unit vector `e`, any two
points of `T` differ from each other by a multiple of `e` up to an error of norm at most `δ`.

This is the localization method of Payne and Weinberger, and of Lovász and Simonovits. It reduces
an integral inequality on convex sets, for functions of mean zero, to sets which are nearly
one-dimensional: a counterexample `K`, with `g` the difference of the two sides, would produce
arbitrarily thin ones.

## Proof

For two affine functions `l₁`, `l₂` with independent linear parts, rotating the half-space
`{cos θ l₁ + sin θ l₂ ≤ 0}` by the angle `π` exchanges it with its complement, so by continuity
some half-space of the family contains exactly half of the integral of `f`, that is zero. One of
the two complementary half-spaces also keeps the integral of `g` positive. Repeat this for the
pairs `(l₁, l₂)` of a countable dense family. The intersection of the resulting decreasing
sequence lies in a line: if it contained a nondegenerate triangle, a pair `(l₁, l₂)` of the family
would map this triangle to one with the origin in its interior, and no half-space
`{s l₁ + t l₂ ≤ 0}` contains such a triangle. By compactness the sets of the sequence are
eventually as thin as wanted.

## Main result

* `TauCeti.exists_needle`: the localization theorem.

## References

* L. E. Payne and H. F. Weinberger, *An optimal Poincaré inequality for convex domains*,
  Arch. Rational Mech. Anal. 5 (1960), 286–292.
* L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume algorithm*,
  Random Structures Algorithms 4 (1993), 359–412, Lemma 2.5.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Bisection by a half-space of a pencil -/

section Bisection

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- A set and its complementary closed half-spaces: integrals add up, because the common
hyperplane is a null set. -/
private theorem setIntegral_inter_halfSpace_add
    (hμ : ∀ a : E, a ≠ 0 → ∀ b : ℝ, μ {x | ⟪a, x⟫_ℝ = b} = 0) {T : Set E} (hT : MeasurableSet T)
    {f : E → ℝ} (hf : IntegrableOn f T μ) {a : E} (ha : a ≠ 0) (b : ℝ) :
    ∫ x in T ∩ {x | ⟪a, x⟫_ℝ ≤ b}, f x ∂μ + ∫ x in T ∩ {x | ⟪-a, x⟫_ℝ ≤ -b}, f x ∂μ =
      ∫ x in T, f x ∂μ := by
  have hm (c : E) (d : ℝ) : MeasurableSet {x | ⟪c, x⟫_ℝ ≤ d} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [← setIntegral_union₀ ?_ (hT.inter (hm _ _)).nullMeasurableSet
    (hf.mono_set inter_subset_left) (hf.mono_set inter_subset_left), ← inter_union_distrib_left]
  · congr 2
    refine inter_eq_left.2 fun x _ ↦ ?_
    simpa [inner_neg_left] using le_total _ _
  · refine measure_mono_null (fun x hx ↦ ?_) (hμ a ha b)
    have h1 : ⟪a, x⟫_ℝ ≤ b := hx.1.2
    have h2 : ⟪-a, x⟫_ℝ ≤ -b := hx.2.2
    rw [inner_neg_left] at h2
    exact le_antisymm h1 (by linarith)

/-- If `∫_T f = 0`, some closed half-space `{s l₁ + t l₂ ≤ 0}` of the pencil spanned by the
affine functions `lᵢ x = ⟪aᵢ, x⟫ - bᵢ` satisfies `∫_{T ∩ H} f = 0`. -/
private theorem exists_setIntegral_inter_halfSpace_eq_zero
    (hμ : ∀ a : E, a ≠ 0 → ∀ b : ℝ, μ {x | ⟪a, x⟫_ℝ = b} = 0) {T : Set E} (hT : MeasurableSet T)
    {f : E → ℝ} (hf : IntegrableOn f T μ) (hf0 : ∫ x in T, f x ∂μ = 0) {a₁ a₂ : E}
    (ha : LinearIndependent ℝ ![a₁, a₂]) (b₁ b₂ : ℝ) :
    ∃ s t : ℝ, s • a₁ + t • a₂ ≠ 0 ∧
      ∫ x in T ∩ {x | ⟪s • a₁ + t • a₂, x⟫_ℝ ≤ s * b₁ + t * b₂}, f x ∂μ = 0 := by
  set a : ℝ → E := fun θ ↦ Real.cos θ • a₁ + Real.sin θ • a₂ with ha_def
  set b : ℝ → ℝ := fun θ ↦ Real.cos θ * b₁ + Real.sin θ * b₂ with hb_def
  have ha0 (θ : ℝ) : a θ ≠ 0 := fun h ↦ by
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 ha _ _ h
    simpa [h1, h2] using Real.cos_sq_add_sin_sq θ
  have hac : Continuous a := by fun_prop
  have hbc : Continuous b := by fun_prop
  have hm (θ : ℝ) : MeasurableSet {x | ⟪a θ, x⟫_ℝ ≤ b θ} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  set I : ℝ → ℝ := fun θ ↦ ∫ x in T ∩ {x | ⟪a θ, x⟫_ℝ ≤ b θ}, f x ∂μ with hI
  have hIeq (θ : ℝ) : I θ = ∫ x in T, {x | ⟪a θ, x⟫_ℝ ≤ b θ}.indicator f x ∂μ := by
    rw [hI, setIntegral_indicator (hm θ)]
  have hIc : Continuous I := by
    refine continuous_iff_continuousAt.2 fun θ ↦ ?_
    simp only [funext hIeq]
    refine continuousAt_of_dominated (bound := fun x ↦ ‖f x‖)
      (.of_forall fun η ↦ hf.aestronglyMeasurable.indicator (hm η))
      (.of_forall fun η ↦ .of_forall fun x ↦ norm_indicator_le_norm_self _ _) hf.norm ?_
    -- Off the hyperplane the indicator is locally constant in the angle.
    have hne : ∀ᵐ x ∂μ.restrict T, ⟪a θ, x⟫_ℝ ≠ b θ :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hμ _ (ha0 θ) (b θ)))
    filter_upwards [hne] with x hx
    have hc : Continuous fun η ↦ ⟪a η, x⟫_ℝ := by fun_prop
    refine ContinuousAt.congr (f := fun _ ↦ {x | ⟪a θ, x⟫_ℝ ≤ b θ}.indicator f x)
      continuousAt_const ?_
    rcases hx.lt_or_gt with h | h
    · filter_upwards [(isOpen_lt hc hbc).mem_nhds h] with η hη
      rw [indicator_of_mem (show x ∈ {x | ⟪a θ, x⟫_ℝ ≤ b θ} from h.le),
        indicator_of_mem (show x ∈ {x | ⟪a η, x⟫_ℝ ≤ b η} from le_of_lt hη)]
    · filter_upwards [(isOpen_lt hbc hc).mem_nhds h] with η hη
      rw [indicator_of_notMem (show x ∉ {x | ⟪a θ, x⟫_ℝ ≤ b θ} from not_le.2 h),
        indicator_of_notMem (show x ∉ {x | ⟪a η, x⟫_ℝ ≤ b η} from not_le.2 hη)]
  have hsum : I 0 + I Real.pi = 0 := by
    have h := setIntegral_inter_halfSpace_add hμ hT hf (ha0 0) (b 0)
    rw [hf0] at h
    have hπa : a Real.pi = -a 0 := by simp [ha_def]
    have hπb : b Real.pi = -b 0 := by simp [hb_def]
    simp only [hI, hπa, hπb]
    exact h
  have hmem : (0 : ℝ) ∈ uIcc (I 0) (I Real.pi) := by
    rw [mem_uIcc]
    rcases le_total (I 0) 0 with h | h
    · exact .inl ⟨h, by linarith⟩
    · exact .inr ⟨by linarith, h⟩
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc hIc.continuousOn hmem
  exact ⟨Real.cos θ, Real.sin θ, ha0 θ, hθ⟩

end Bisection

/-! ### Triangles around the origin -/

/-- Three points of the plane close to `(-1, -1)`, `(2, -1)`, `(-1, 2)` do not lie in a common
half-plane through the origin. -/
private theorem exists_pos_of_near_triangle {p q : Fin 3 → ℝ}
    (hp : ∀ i, |p i - ![-1, 2, -1] i| < 1 / 10) (hq : ∀ i, |q i - ![-1, -1, 2] i| < 1 / 10)
    {s t : ℝ} (hst : s ≠ 0 ∨ t ≠ 0) : ∃ i, 0 < s * p i + t * q i := by
  have hp0 := abs_lt.1 (hp 0)
  have hp1 := abs_lt.1 (hp 1)
  have hp2 := abs_lt.1 (hp 2)
  have hq0 := abs_lt.1 (hq 0)
  have hq1 := abs_lt.1 (hq 1)
  have hq2 := abs_lt.1 (hq 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp0 hp1 hp2 hq0 hq1 hq2
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hs : s = 0 := by
    rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht <;> nlinarith
  have ht : t = 0 := by
    subst hs
    rcases le_total 0 t with ht | ht <;> nlinarith
  exact hst.elim (absurd hs) (absurd ht)

/-- For linearly independent `u` and `w` there is a vector with prescribed inner product with
`u` and orthogonal to `w`. -/
private theorem exists_inner_eq_and_inner_eq_zero {u w : E} (h : LinearIndependent ℝ ![u, w])
    (c : ℝ) : ∃ a : E, ⟪a, u⟫_ℝ = c ∧ ⟪a, w⟫_ℝ = 0 := by
  have hw : w ≠ 0 := by simpa using h.ne_zero 1
  have hw2 : ⟪w, w⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hw
  set z := u - (⟪u, w⟫_ℝ / ⟪w, w⟫_ℝ) • w with hz
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have := LinearIndependent.pair_iff.1 h 1 (-(⟪u, w⟫_ℝ / ⟪w, w⟫_ℝ))
      (by rw [one_smul, neg_smul, ← sub_eq_add_neg, ← hz, h0])
    exact one_ne_zero this.1
  have hzw : ⟪z, w⟫_ℝ = 0 := by
    rw [hz, inner_sub_left, inner_smul_left, RCLike.conj_to_real, div_mul_cancel₀ _ hw2, sub_self]
  have hzu : ⟪z, u⟫_ℝ = ⟪z, z⟫_ℝ := by
    conv_rhs => rw [hz, inner_sub_right, inner_smul_right, ← hz, hzw, mul_zero, sub_zero]
  refine ⟨(c / ⟪z, z⟫_ℝ) • z, ?_, ?_⟩
  · rw [inner_smul_left, hzu, RCLike.conj_to_real, div_mul_cancel₀ _ (inner_self_ne_zero.2 hz0)]
  · rw [inner_smul_left, hzw, mul_zero]

/-- If, for a dense family of pairs of affine functions with independent linear parts, a set lies
in a half-space of the pencil of the pair, then it contains no nondegenerate triangle. -/
private theorem not_linearIndependent_of_forall_exists_halfSpace {S : Set E}
    {q : ℕ → (E × ℝ) × E × ℝ} (hq : DenseRange q)
    (h : ∀ n, LinearIndependent ℝ ![(q n).1.1, (q n).2.1] → ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧
      ∀ x ∈ S, s * (⟪(q n).1.1, x⟫_ℝ - (q n).1.2) + t * (⟪(q n).2.1, x⟫_ℝ - (q n).2.2) ≤ 0)
    {x y z : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    ¬LinearIndependent ℝ ![y - x, z - x] := by
  intro hli
  obtain ⟨a₁, h₁y, h₁z⟩ := exists_inner_eq_and_inner_eq_zero hli 3
  obtain ⟨a₂, h₂z, h₂y⟩ := exists_inner_eq_and_inner_eq_zero
    (LinearIndependent.pair_symm_iff.1 hli) 3
  rw [inner_sub_right] at h₁y h₁z h₂y h₂z
  -- The pairs of affine functions with values near those of a triangle around the origin.
  set P : Fin 3 → E := ![x, y, z] with hP
  set U : Set ((E × ℝ) × E × ℝ) := {r | (∀ i, |⟪r.1.1, P i⟫_ℝ - r.1.2 - ![-1, 2, -1] i| < 1 / 10) ∧
    ∀ i, |⟪r.2.1, P i⟫_ℝ - r.2.2 - ![-1, -1, 2] i| < 1 / 10} with hU
  have hUo : IsOpen U := by
    simp only [hU, ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const)
  have hUne : U.Nonempty := by
    refine ⟨((a₁, ⟪a₁, x⟫_ℝ + 1), (a₂, ⟪a₂, x⟫_ℝ + 1)), fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;> simp only [hP, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      rw [abs_lt] <;> constructor <;> linarith
  obtain ⟨n, hn⟩ := hq.exists_mem_open hUo hUne
  have hpos {s t : ℝ} (hst : s ≠ 0 ∨ t ≠ 0) := exists_pos_of_near_triangle hn.1 hn.2 hst
  have hPS (i : Fin 3) : P i ∈ S := by fin_cases i <;> simpa [hP]
  obtain ⟨s, t, hst, hle⟩ := h n <| LinearIndependent.pair_iff.2 fun s t h0 ↦ by
    by_contra hst
    have hst : s ≠ 0 ∨ t ≠ 0 := not_and_or.1 hst
    have hc (i : Fin 3) : s * ⟪(q n).1.1, P i⟫_ℝ + t * ⟪(q n).2.1, P i⟫_ℝ = 0 := by
      simpa [inner_add_left, inner_smul_left] using congrArg (⟪·, P i⟫_ℝ) h0
    obtain ⟨i, hi⟩ := hpos hst
    obtain ⟨j, hj⟩ := hpos (s := -s) (t := -t) (by simpa using hst)
    linarith [hc i, hc j]
  obtain ⟨i, hi⟩ := hpos hst
  exact absurd (hle _ (hPS i)) (not_le.2 hi)

/-! ### The localization theorem -/

/-- The compact convex subsets of `K` on which `f` has integral zero and `g` positive integral. -/
private structure IsLocalization [MeasurableSpace E] (μ : Measure E) (K : Set E) (f g : E → ℝ)
    (T : Set E) : Prop where
  subset : T ⊆ K
  isCompact : IsCompact T
  convex : Convex ℝ T
  integral_eq_zero : ∫ x in T, f x ∂μ = 0
  integral_pos : 0 < ∫ x in T, g x ∂μ

/-- One step of the localization: a compact convex set with `∫ f = 0` and `∫ g > 0` contains
another one, which lies in a half-space of a given pencil. -/
private theorem exists_subset_halfSpace [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    (hμ : ∀ a : E, a ≠ 0 → ∀ b : ℝ, μ {x | ⟪a, x⟫_ℝ = b} = 0) {K : Set E} {f g : E → ℝ}
    (hf : IntegrableOn f K μ) (hg : IntegrableOn g K μ) (r : (E × ℝ) × E × ℝ)
    (T : {T : Set E // IsLocalization μ K f g T}) :
    ∃ T' : {T : Set E // IsLocalization μ K f g T}, (T' : Set E) ⊆ T ∧
      (LinearIndependent ℝ ![r.1.1, r.2.1] → ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧
        ∀ x ∈ (T' : Set E), s * (⟪r.1.1, x⟫_ℝ - r.1.2) + t * (⟪r.2.1, x⟫_ℝ - r.2.2) ≤ 0) := by
  obtain ⟨T, hTK, hT, hTc, hf0, hg0⟩ := T
  by_cases hr : LinearIndependent ℝ ![r.1.1, r.2.1]
  swap
  · exact ⟨⟨T, hTK, hT, hTc, hf0, hg0⟩, subset_rfl, fun h ↦ absurd h hr⟩
  have hTm := hT.isClosed.measurableSet
  obtain ⟨s, t, ha, hst⟩ := exists_setIntegral_inter_halfSpace_eq_zero hμ hTm
    (hf.mono_set hTK) hf0 hr r.1.2 r.2.2
  have hf' := setIntegral_inter_halfSpace_add hμ hTm (hf.mono_set hTK) ha
    (s * r.1.2 + t * r.2.2)
  have hg' := setIntegral_inter_halfSpace_add hμ hTm (hg.mono_set hTK) ha
    (s * r.1.2 + t * r.2.2)
  rw [hst, hf0, zero_add] at hf'
  have hne : s ≠ 0 ∨ t ≠ 0 := by
    by_contra! h
    simp [h.1, h.2] at ha
  have hsub (c : E) (d : ℝ) : T ∩ {x | ⟪c, x⟫_ℝ ≤ d} ⊆ K := inter_subset_left.trans hTK
  have hcomp (c : E) (d : ℝ) : IsCompact (T ∩ {x | ⟪c, x⟫_ℝ ≤ d}) :=
    hT.inter_right (isClosed_le (by fun_prop) continuous_const)
  have hconv (c : E) (d : ℝ) : Convex ℝ (T ∩ {x | ⟪c, x⟫_ℝ ≤ d}) :=
    hTc.inter (convex_halfSpace_le (innerₛₗ ℝ c).isLinear d)
  -- One of the two half-spaces keeps the integral of `g` positive.
  rcases lt_or_ge 0 (∫ x in T ∩ {x | ⟪s • r.1.1 + t • r.2.1, x⟫_ℝ ≤ s * r.1.2 + t * r.2.2},
    g x ∂μ) with hpos | hneg
  · refine ⟨⟨_, hsub _ _, hcomp _ _, hconv _ _, hst, hpos⟩, inter_subset_left, fun _ ↦
      ⟨s, t, hne, fun x hx ↦ ?_⟩⟩
    have h : ⟪s • r.1.1 + t • r.2.1, x⟫_ℝ ≤ s * r.1.2 + t * r.2.2 := hx.2
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h
    linarith
  · refine ⟨⟨_, hsub _ _, hcomp _ _, hconv _ _, hf', by linarith⟩, inter_subset_left, fun _ ↦
      ⟨-s, -t, by simpa using hne, fun x hx ↦ ?_⟩⟩
    have h : ⟪-(s • r.1.1 + t • r.2.1), x⟫_ℝ ≤ -(s * r.1.2 + t * r.2.2) := hx.2
    rw [inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h
    linarith

/-- A nonempty set without nondegenerate triangles lies in a line. -/
private theorem exists_norm_eq_one_and_forall_eq_smul [Nontrivial E] {S : Set E} {p : E}
    (hp : p ∈ S) (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬LinearIndependent ℝ ![y - x, z - x]) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ z ∈ S, ∃ r : ℝ, z - p = r • e := by
  by_cases hS : ∃ y ∈ S, y ≠ p
  · obtain ⟨y, hy, hyp⟩ := hS
    have hne : y - p ≠ 0 := sub_ne_zero.2 hyp
    refine ⟨(‖y - p‖⁻¹ : ℝ) • (y - p), norm_smul_inv_norm hne, fun z hz ↦ ?_⟩
    have hz' := h p hp y hy z hz
    rw [LinearIndependent.pair_iff' hne] at hz'
    push Not at hz'
    obtain ⟨r, hr⟩ := hz'
    refine ⟨r * ‖y - p‖, ?_⟩
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hne), mul_one, hr]
  · push Not at hS
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    exact ⟨e, he, fun z hz ↦ ⟨0, by simp [hS z hz]⟩⟩

/-- **Localization to a needle.** Let `K` be a compact convex subset of a separable real inner
product space, for instance a Euclidean space, and let `μ` be a measure for which affine hyperplanes
are null sets. If `∫_K f = 0` and `∫_K g > 0`, then
for every `δ > 0` there are a compact convex `T ⊆ K` with `∫_T f = 0` and `∫_T g > 0`, and a unit
vector `e`, such that the component of `x - y` orthogonal to `e` has norm at most `δ` for all
`x, y ∈ T`. -/
theorem exists_needle [SeparableSpace E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : ∀ a : E, a ≠ 0 → ∀ b : ℝ, μ {x | ⟪a, x⟫_ℝ = b} = 0) {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) {f g : E → ℝ} (hf : IntegrableOn f K μ)
    (hf0 : ∫ x in K, f x ∂μ = 0) (hg0 : 0 < ∫ x in K, g x ∂μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ⊆ K, IsCompact T ∧ Convex ℝ T ∧ ∫ x in T, f x ∂μ = 0 ∧ 0 < ∫ x in T, g x ∂μ ∧
      ∃ e : E, ‖e‖ = 1 ∧ ∀ x ∈ T, ∀ y ∈ T, ‖x - y - ⟪e, x - y⟫_ℝ • e‖ ≤ δ := by
  have hg : IntegrableOn g K μ := .of_integral_ne_zero hg0.ne'
  choose step hstep_sub hstep using exists_subset_halfSpace hμ hf hg
  set q := denseSeq ((E × ℝ) × E × ℝ)
  -- Bisect successively along the pencils of a dense sequence.
  let T : ℕ → {T : Set E // IsLocalization μ K f g T} := fun n ↦
    Nat.rec ⟨K, subset_rfl, hK, hKc, hf0, hg0⟩ (fun n T ↦ step (q n) T) n
  have hanti : Antitone fun n ↦ (T n).val :=
    antitone_nat_of_succ_le fun n ↦ hstep_sub (q n) (T n)
  have hcomp (n : ℕ) : IsCompact (T n).val := (T n).property.isCompact
  obtain ⟨p, hp⟩ : (⋂ n, (T n).val).Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      hanti.directed_ge (fun n ↦ ?_) hcomp fun n ↦ (hcomp n).isClosed
    by_contra hemp
    have := (T n).property.integral_pos
    rw [not_nonempty_iff_eq_empty.1 hemp] at this
    simp at this
  -- The intersection lies in a line.
  obtain ⟨e, he, hline⟩ := exists_norm_eq_one_and_forall_eq_smul hp fun x hx y hy z hz ↦
    not_linearIndependent_of_forall_exists_halfSpace (denseRange_denseSeq _)
      (fun n hn ↦ (hstep (q n) (T n) hn).imp fun s ↦ Exists.imp fun t ↦
        And.imp_right fun h x hx ↦ h x (mem_iInter.1 hx (n + 1))) hx hy hz
  -- By compactness, the sets of the sequence are eventually close to the intersection.
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact hanti.directed_ge hcomp
    (Metric.thickening_mem_nhdsSet (⋂ n, (T n).val) (show 0 < δ / 4 by positivity))
  refine ⟨(T n).val, (T n).property.subset, hcomp n, (T n).property.convex,
    (T n).property.integral_eq_zero, (T n).property.integral_pos, e, he, fun x hx y hy ↦ ?_⟩
  obtain ⟨x', hx', hxx'⟩ := Metric.mem_thickening_iff.1 (hn hx)
  obtain ⟨y', hy', hyy'⟩ := Metric.mem_thickening_iff.1 (hn hy)
  obtain ⟨r, hr⟩ := hline x' hx'
  obtain ⟨t, ht⟩ := hline y' hy'
  set v := x - x' - (y - y') with hv
  have hxy : x - y = v + (r - t) • e := by
    rw [sub_smul, ← hr, ← ht, hv]
    abel
  have hnorm : ‖v‖ ≤ δ / 2 := by
    rw [dist_eq_norm] at hxx' hyy'
    linarith [norm_sub_le (x - x') (y - y')]
  have heq : x - y - ⟪e, x - y⟫_ℝ • e = v - ⟪e, v⟫_ℝ • e := by
    rw [hxy, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    module
  calc ‖x - y - ⟪e, x - y⟫_ℝ • e‖ ≤ ‖v‖ + ‖⟪e, v⟫_ℝ • e‖ := heq ▸ norm_sub_le _ _
    _ ≤ ‖v‖ + ‖v‖ := by
        rw [norm_smul, he, mul_one]
        gcongr
        simpa [he] using norm_inner_le_norm (𝕜 := ℝ) e v
    _ ≤ δ := by linarith

end TauCeti

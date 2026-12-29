/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.InnerProductSpace.Gram.Distance
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Analysis.Normed.Affine.Collinear
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.LinearAlgebra.AffineSpace.Independent
import TauCeti.MeasureTheory.Integral.HalfSpace

/-!
# Localization of integral inequalities to needles

Let `K` be a compact convex subset of a Euclidean space of positive dimension, and let `f` and `g`
be integrable on `K` with `∫_K f = 0` and `∫_K g > 0`. Then for every `δ > 0` there is a compact
convex `T ⊆ K` with `∫_T f = 0` and `∫_T g > 0` that is a *needle* of width `δ`: for some unit
vector `e`, any two points of `T` differ from each other by a multiple of `e` up to an error of norm
at most `δ`.

This is the localization method of Payne and Weinberger, and of Lovász and Simonovits. It reduces
an integral inequality on convex sets, for functions of mean zero, to sets which are nearly
one-dimensional: a counterexample `K`, with `g` the difference of the two sides, would produce
arbitrarily thin ones.

## Proof

For two affine functions `l₁`, `l₂` with independent linear parts, rotating the half-space
`{cos θ l₁ + sin θ l₂ ≤ 0}` by the angle `π` exchanges it with its complement, so by continuity
some half-space of the family contains exactly half of the integral of `f`, that is zero. One of
the two complementary half-spaces also keeps the integral of `g` positive. Repeat this for the
pairs `(l₁, l₂)` of a countable dense family; since `K` is compact, its span is separable, and only
linear parts given by vectors of this span matter. The intersection of the resulting decreasing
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

/-- If, for a dense family of pairs of affine functions with independent linear parts, a set lies
in a half-space of the pencil of the pair, then it contains no nondegenerate triangle. -/
private theorem collinear_triple_of_forall_exists_halfSpace {S : Set E}
    {q : ℕ → (E × ℝ) × E × ℝ} (hq : DenseRange q)
    (h : ∀ n, LinearIndependent ℝ ![(q n).1.1, (q n).2.1] → ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧
      ∀ x ∈ S, s * (⟪(q n).1.1, x⟫_ℝ - (q n).1.2) + t * (⟪(q n).2.1, x⟫_ℝ - (q n).2.2) ≤ 0)
    {x y z : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    Collinear ℝ {y, x, z} := by
  rw [collinear_iff_not_affineIndependent_set, affineIndependent_iff_linearIndependent_vsub_vsub]
  intro hli
  obtain ⟨a₁, h₁⟩ := hli.exists_forall_inner_eq ![3, 0]
  obtain ⟨a₂, h₂⟩ := hli.exists_forall_inner_eq ![0, 3]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub,
    inner_sub_right] at h₁ h₂
  obtain ⟨h₁y, h₁z⟩ := h₁
  obtain ⟨h₂y, h₂z⟩ := h₂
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

/-- If, for a dense family of pairs of affine functions with independent normals in a subspace `V`,
a subset of `V` lies in a half-space of the pencil of the pair, then it lies in a line. -/
private theorem collinear_of_forall_exists_halfSpace {S : Set E} {V : Submodule ℝ E} (hSV : S ⊆ V)
    {q : ℕ → (V × ℝ) × V × ℝ} (hq : DenseRange q)
    (h : ∀ n, LinearIndependent ℝ ![((q n).1.1 : E), ((q n).2.1 : E)] →
      ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ x ∈ S,
        s * (⟪((q n).1.1 : E), x⟫_ℝ - (q n).1.2) + t * (⟪((q n).2.1 : E), x⟫_ℝ - (q n).2.2) ≤ 0) :
    Collinear ℝ S := by
  refine collinear_iff_forall_triple.2 fun y hy x hx z hz ↦ ?_
  have hcol : Collinear ℝ {(⟨y, hSV hy⟩ : V), ⟨x, hSV hx⟩, ⟨z, hSV hz⟩} := by
    refine collinear_triple_of_forall_exists_halfSpace (S := ((↑) : V → E) ⁻¹' S) hq
      (fun n hn ↦ ?_) (x := ⟨x, _⟩) (y := ⟨y, _⟩) (z := ⟨z, _⟩) hx hy hz
    obtain ⟨s, t, hst, hle⟩ := h n <| LinearIndependent.pair_iff.2 fun s t h0 ↦
      LinearIndependent.pair_iff.1 hn s t (Subtype.ext (by simpa using h0))
    exact ⟨s, t, hst, fun w hw ↦ by simpa only [Submodule.coe_inner] using hle w hw⟩
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hcol
  refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨p, v, ?_⟩
  have hv' {w : V} (hw : w ∈ ({⟨y, hSV hy⟩, ⟨x, hSV hx⟩, ⟨z, hSV hz⟩} : Set V)) :
      ∃ r : ℝ, (w : E) = r • (v : E) +ᵥ (p : E) := (hv w hw).imp fun r hr ↦ by
    simpa only [vadd_eq_add, Submodule.coe_add, Submodule.coe_smul] using congrArg Subtype.val hr
  rintro _ (rfl | rfl | rfl)
  exacts [hv' (.inl rfl), hv' (.inr (.inl rfl)), hv' (.inr (.inr rfl))]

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
    (hf : IntegrableOn f K μ) (r : (E × ℝ) × E × ℝ) (T : {T : Set E // IsLocalization μ K f g T}) :
    ∃ T' : {T : Set E // IsLocalization μ K f g T}, (T' : Set E) ⊆ T ∧
      (LinearIndependent ℝ ![r.1.1, r.2.1] → ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧
        ∀ x ∈ (T' : Set E), s * (⟪r.1.1, x⟫_ℝ - r.1.2) + t * (⟪r.2.1, x⟫_ℝ - r.2.2) ≤ 0) := by
  obtain ⟨T, hTK, hT, hTc, hf0, hg0⟩ := T
  by_cases hr : LinearIndependent ℝ ![r.1.1, r.2.1]
  swap
  · exact ⟨⟨T, hTK, hT, hTc, hf0, hg0⟩, subset_rfl, fun h ↦ absurd h hr⟩
  set l : ℝ → ℝ → E → ℝ := fun s t x ↦ s * (⟪r.1.1, x⟫_ℝ - r.1.2) + t * (⟪r.2.1, x⟫_ℝ - r.2.2)
  have hl (s t : ℝ) (x : E) :
      l s t x = ⟪s • r.1.1 + t • r.2.1, x⟫_ℝ - (s * r.1.2 + t * r.2.2) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have hne {s t : ℝ} (hst : s ^ 2 + t ^ 2 = 1) : s ≠ 0 ∨ t ≠ 0 := by
    by_contra! h
    simp [h.1, h.2] at hst
  have hnull (s t : ℝ) (hst : s ^ 2 + t ^ 2 = 1) : μ (T ∩ {x | l s t x = 0}) = 0 := by
    refine measure_mono_null inter_subset_right ?_
    simp only [hl, sub_eq_zero]
    refine hμ _ (fun h ↦ ?_) _
    obtain ⟨hs, ht⟩ := LinearIndependent.pair_iff.1 hr s t h
    exact (hne hst).elim (absurd hs) (absurd ht)
  -- Both parts cut out by a half-space of the pencil are compact and convex.
  have hloc {s t : ℝ} (h1 : ∫ x in T ∩ {x | l s t x ≤ 0}, f x ∂μ = 0)
      (h2 : 0 < ∫ x in T ∩ {x | l s t x ≤ 0}, g x ∂μ) :
      IsLocalization μ K f g (T ∩ {x | l s t x ≤ 0}) := by
    refine ⟨inter_subset_left.trans hTK,
      hT.inter_right (isClosed_le (by fun_prop) continuous_const), hTc.inter ?_, h1, h2⟩
    simpa only [hl, sub_nonpos, innerₛₗ_apply_apply] using
      convex_halfSpace_le (innerₛₗ ℝ (s • r.1.1 + t • r.2.1)).isLinear (s * r.1.2 + t * r.2.2)
  obtain ⟨s, t, hst, hhalf⟩ := exists_setIntegral_inter_pencil_eq_half (T := T)
    (l₁ := fun x ↦ ⟪r.1.1, x⟫_ℝ - r.1.2) (l₂ := fun x ↦ ⟪r.2.1, x⟫_ℝ - r.2.2)
    (by fun_prop) (by fun_prop) hnull f
  rw [hf0, zero_div] at hhalf
  have hsplit {w : E → ℝ} (hw : IntegrableOn w T μ) :
      ∫ x in T ∩ {x | l s t x ≤ 0}, w x ∂μ + ∫ x in T ∩ {x | l (-s) (-t) x ≤ 0}, w x ∂μ =
        ∫ x in T, w x ∂μ := by
    have hneg (x : E) : l (-s) (-t) x = -l s t x := by simp only [l]; ring
    simp only [hneg, neg_nonpos]
    exact setIntegral_inter_le_add_setIntegral_inter_ge
      (isClosed_le (by fun_prop) continuous_const).measurableSet.nullMeasurableSet
      (hnull s t hst) hw
  have hf' := hsplit (hf.mono_set hTK)
  have hg' := hsplit (.of_integral_ne_zero hg0.ne')
  rw [hf0, hhalf, zero_add] at hf'
  -- One of the two half-spaces keeps the integral of `g` positive.
  rcases lt_or_ge 0 (∫ x in T ∩ {x | l s t x ≤ 0}, g x ∂μ) with hpos | hneg
  · exact ⟨⟨_, hloc hhalf hpos⟩, inter_subset_left, fun _ ↦ ⟨s, t, hne hst, fun x hx ↦ hx.2⟩⟩
  · exact ⟨⟨_, hloc hf' (by linarith)⟩, inter_subset_left, fun _ ↦
      ⟨-s, -t, by simpa using hne hst, fun x hx ↦ hx.2⟩⟩

/-- **Localization to a needle.** Let `K` be a compact convex subset of a nontrivial real inner
product space, for instance a Euclidean space of positive dimension, and let `μ` be a measure for
which affine hyperplanes are null sets. If `f` is integrable on `K` with `∫_K f = 0`, and
`∫_K g > 0`, then for every `δ > 0` there are a compact convex `T ⊆ K` with `∫_T f = 0` and
`∫_T g > 0`, and a unit vector `e`, such that the component of `x - y` orthogonal to `e` has norm at
most `δ` for all `x, y ∈ T`. -/
theorem exists_needle [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : ∀ a : E, a ≠ 0 → ∀ b : ℝ, μ {x | ⟪a, x⟫_ℝ = b} = 0) {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) {f g : E → ℝ} (hf : IntegrableOn f K μ)
    (hf0 : ∫ x in K, f x ∂μ = 0) (hg0 : 0 < ∫ x in K, g x ∂μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ⊆ K, IsCompact T ∧ Convex ℝ T ∧ ∫ x in T, f x ∂μ = 0 ∧ 0 < ∫ x in T, g x ∂μ ∧
      ∃ e : E, ‖e‖ = 1 ∧ ∀ x ∈ T, ∀ y ∈ T, ‖x - y - ⟪e, x - y⟫_ℝ • e‖ ≤ δ := by
  choose step hstep_sub hstep using exists_subset_halfSpace (g := g) hμ hf
  -- Only normals in the span of `K` matter, and this span is separable.
  set V := Submodule.span ℝ K
  have : SeparableSpace V := hK.isSeparable.span.separableSpace
  set q := denseSeq ((V × ℝ) × V × ℝ)
  set r : ℕ → (E × ℝ) × E × ℝ := fun n ↦ (((q n).1.1, (q n).1.2), ((q n).2.1, (q n).2.2))
  -- Bisect successively along the pencils of a dense sequence.
  let T : ℕ → {T : Set E // IsLocalization μ K f g T} := fun n ↦
    Nat.rec ⟨K, subset_rfl, hK, hKc, hf0, hg0⟩ (fun n T ↦ step (r n) T) n
  have hanti : Antitone fun n ↦ (T n).val :=
    antitone_nat_of_succ_le fun n ↦ hstep_sub (r n) (T n)
  have hcomp (n : ℕ) : IsCompact (T n).val := (T n).property.isCompact
  obtain ⟨p, hp⟩ : (⋂ n, (T n).val).Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      hanti.directed_ge (fun n ↦ ?_) hcomp fun n ↦ (hcomp n).isClosed
    by_contra hemp
    have := (T n).property.integral_pos
    rw [not_nonempty_iff_eq_empty.1 hemp] at this
    simp at this
  -- The intersection lies in a line.
  have hcol : Collinear ℝ (⋂ n, (T n).val) := by
    refine collinear_of_forall_exists_halfSpace (V := V)
      ((iInter_subset _ 0).trans Submodule.subset_span) (denseRange_denseSeq _) fun n hn ↦ ?_
    obtain ⟨s, t, hst, hle⟩ := hstep (r n) (T n) hn
    exact ⟨s, t, hst, fun x hx ↦ hle x (mem_iInter.1 hx (n + 1))⟩
  obtain ⟨e, he, hline⟩ := hcol.exists_norm_eq_one_and_forall_eq_smul_vadd hp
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
    rw [hv, sub_smul, eq_sub_of_add_eq hr.symm, eq_sub_of_add_eq ht.symm]
    abel
  have hnorm : ‖v‖ ≤ δ / 2 := by
    rw [dist_eq_norm] at hxx' hyy'
    linarith [norm_sub_le (x - x') (y - y')]
  have heq : x - y - ⟪e, x - y⟫_ℝ • e = v - ⟪e, v⟫_ℝ • e := by
    rw [hxy, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    module
  rw [heq, real_inner_comm]
  exact (norm_sub_inner_smul_le v he.le).trans (hnorm.trans (half_le_self hδ.le))

end TauCeti

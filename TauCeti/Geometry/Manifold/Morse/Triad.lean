/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.ScalarComposition

/-!
# Triad functions and excellent functions

A compact triad `(W; V₀, V₁)` is a compact manifold `W` with boundary whose boundary is split into
two disjoint closed sets `V₀` and `V₁`. Morse theory and Cerf theory on cobordisms study the
*triad functions*: smooth `f : W → [0, 1]`, equal to `0` exactly on `V₀` and to `1` exactly on
`V₁`, with no critical point on the boundary. Such a function is *excellent* when it is Morse on
the interior and its critical values are pairwise distinct; an excellent triad function gives a
handle decomposition of `W` relative to `V₀`, one handle for each critical point, attached in the
order of the critical values.

This file sets up both notions for a manifold over an arbitrary model with corners, and proves the
first facts about them:

* the critical set of a triad function is closed, lies in the interior, and its complement is a
  neighbourhood of the boundary; on a compact manifold it is compact;
* an excellent triad function on a compact manifold has finitely many critical points;
* the triad functions with given `V₀` and `V₁` form a convex set, as soon as the boundary is
  contained in `V₀ ∪ V₁`, and any two of them are joined by a smooth path of triad functions,
  constant in time for `t ≤ 0` and for `t ≥ 1`;
* on an interval `[a, b]` the affine function `(x - a) / (b - a)` is an excellent triad function
  for the triad `([a, b]; {a}, {b})`.

Convexity rests on a boundary form of Fermat's theorem: at every point `x` there is one tangent
vector `v` on which the differential of *every* function with a local minimum at `x` and no
critical point there is positive (`TauCeti.exists_forall_isLocalMin_mvfderiv_pos`). The vector
`v` points into the interior of the model range, whose convexity makes the differential at a local
minimum nonnegative on all such directions. At a boundary point lying in `V₀` every triad function
has a minimum, and at one in `V₁` a maximum, so the differentials of two triad functions there are
positive, respectively negative, on a common vector, and so is every convex combination.

## Main declarations

* `TauCeti.IsTriadFunction`: triad functions for the triad `(M; V₀, V₁)`.
* `TauCeti.IsExcellent`: Morse on the interior, with pairwise distinct critical values.
* `TauCeti.exists_forall_isLocalMin_mvfderiv_pos`: a common inward vector for local minima.
* `TauCeti.notMem_criticalPoints_smul_add_smul_of_isLocalMin`: a nonnegative combination of two
  functions with a regular local minimum at `x` has no critical point at `x`.
* `TauCeti.IsTriadFunction.isCompact_criticalPoints`,
  `TauCeti.IsTriadFunction.criticalPoints_subset_interior`: the critical set is a compact subset
  of the interior.
* `TauCeti.IsExcellent.finite_criticalPoints`: an excellent triad function has finitely many
  critical points.
* `TauCeti.convex_setOf_isTriadFunction`: triad functions form a convex set.
* `TauCeti.IsTriadFunction.exists_path`: two triad functions are joined by a smooth path of triad
  functions.
* `TauCeti.isTriadFunction_Icc`, `TauCeti.isExcellent_Icc`: the affine function on an interval.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, §§2–3 (Morse functions on triads).
* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS 39 (1970), Chapter I (excellent functions).
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {f g : M → ℝ} {x : M} {V₀ V₁ : Set M}

/-! ### A common inward vector at local minima -/

/-- **A common inward vector at local minima.** At every point `x` there is a tangent vector `v`
on which the differential of every function with a local minimum at `x` and no critical point
there is positive. At an interior point the statement is vacuous, a local minimum there being a
critical point; it has content at boundary points. The model range need only be convex with
nonempty interior, as it is for every real model with corners; for the half-space model,
`TauCeti.exists_pos_mvfderiv_eq_smul_chartAt_of_isLocalMin` identifies the differential itself up
to a positive factor. -/
theorem exists_forall_isLocalMin_mvfderiv_pos (x : M) :
    ∃ v : TangentSpace I x, ∀ f : M → ℝ, IsLocalMin f x → x ∉ criticalPoints I f →
      0 < mvfderiv I f x v := by
  obtain ⟨z, hz⟩ := I.nonempty_interior
  set y := extChartAt I x x
  have hy : y ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  refine ⟨z - y, fun f hmin hcrit ↦ ?_⟩
  have hf : MDifferentiableAt I 𝓘(ℝ) f x := by
    by_contra h
    exact hcrit (mem_criticalPoints_iff_mfderiv_eq_zero.2 (mfderiv_zero_of_not_mdifferentiableAt h))
  -- In the chart, the differential is the derivative within the model range.
  set L : E →L[ℝ] ℝ := fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) y
  have hL : mvfderiv I f x = L := by
    rw [hf.mvfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp, L, y]
    -- The two sides differ only in reading the tangent space at `x` as `E`.
    rfl
  have hL0 : L ≠ 0 := fun h ↦ hcrit (by rw [mem_criticalPoints, hL, h]; rfl)
  -- The model range is convex, so a local minimum makes `L` nonnegative on its directions.
  have hnonneg : ∀ w ∈ range I, 0 ≤ L (w - y) := fun w hw ↦
    (hmin.comp_extChartAt_symm (I := I)).isLocalMinOn (range I) |>.fderivWithin_nonneg <|
      mem_posTangentConeAt_of_segment_subset <| by
        rw [add_sub_cancel]
        exact I.convex_range.segment_subset hy hw
  -- If `L` vanished on `z - y`, it would have a local minimum at the interior point `z`.
  have hpos : 0 < L (z - y) := by
    by_contra! hle
    have hzmin : IsLocalMin (L : E → ℝ) z := by
      filter_upwards [isOpen_interior.mem_nhds hz] with w hw
      have := hnonneg w (interior_subset hw)
      rw [L.map_sub] at this hle
      linarith
    exact hL0 (hzmin.hasFDerivAt_eq_zero L.hasFDerivAt)
  rw [hL]
  exact hpos

/-- A nonnegative combination `a f + b g`, not both coefficients zero, of two functions with a
local minimum at `x` and no critical point there has no critical point at `x`. -/
theorem notMem_criticalPoints_smul_add_smul_of_isLocalMin {a b : ℝ} (hf : IsLocalMin f x)
    (hg : IsLocalMin g x) (hfx : x ∉ criticalPoints I f) (hgx : x ∉ criticalPoints I g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    x ∉ criticalPoints I (a • f + b • g) := by
  obtain ⟨v, hv⟩ := exists_forall_isLocalMin_mvfderiv_pos (I := I) x
  have hfv := hv f hf hfx
  have hgv := hv g hg hgx
  rw [mem_criticalPoints,
    mvfderiv_add ((mdifferentiableAt_of_mvfderiv_apply_ne_zero hfv.ne').const_smul a)
      ((mdifferentiableAt_of_mvfderiv_apply_ne_zero hgv.ne').const_smul b),
    mvfderiv_const_smul_field, mvfderiv_const_smul_field]
  intro h0
  have h0v := congr($h0 v)
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at h0v
  rcases ha.eq_or_lt with rfl | ha
  · nlinarith
  · nlinarith [mul_nonneg hb hgv.le]

/-! ### Triad functions -/

/-- A **triad function** for the triad `(M; V₀, V₁)`: a smooth function with values in `[0, 1]`,
equal to `0` exactly on `V₀` and to `1` exactly on `V₁`, with no critical point on the boundary
of `M`. That the boundary is contained in `V₀ ∪ V₁` is a hypothesis of the results which need it,
not part of this predicate. -/
structure IsTriadFunction (I : ModelWithCorners ℝ E H) (V₀ V₁ : Set M) (f : M → ℝ) : Prop where
  /-- A triad function is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- A triad function takes values in `[0, 1]`. -/
  mem_Icc (x : M) : f x ∈ Icc 0 1
  /-- A triad function vanishes exactly on `V₀`. -/
  preimage_zero : f ⁻¹' {0} = V₀
  /-- A triad function equals `1` exactly on `V₁`. -/
  preimage_one : f ⁻¹' {1} = V₁
  /-- A triad function has no critical point on the boundary. -/
  disjoint_criticalPoints_boundary : Disjoint (criticalPoints I f) (I.boundary M)

namespace IsTriadFunction

variable (hf : IsTriadFunction I V₀ V₁ f)
include hf

/-- A triad function is nonnegative. -/
theorem nonneg (x : M) : 0 ≤ f x := (hf.mem_Icc x).1

/-- A triad function is at most `1`. -/
theorem le_one (x : M) : f x ≤ 1 := (hf.mem_Icc x).2

/-- A triad function vanishes exactly at the points of `V₀`. -/
theorem apply_eq_zero_iff : f x = 0 ↔ x ∈ V₀ := by
  rw [← hf.preimage_zero, mem_preimage, mem_singleton_iff]

/-- A triad function equals `1` exactly at the points of `V₁`. -/
theorem apply_eq_one_iff : f x = 1 ↔ x ∈ V₁ := by
  rw [← hf.preimage_one, mem_preimage, mem_singleton_iff]

/-- A triad function attains its minimum `0` at every point of `V₀`. -/
theorem isMinOn (hx : x ∈ V₀) : IsMinOn f univ x := fun y _ ↦ by
  simpa [(hf.apply_eq_zero_iff).2 hx] using hf.nonneg y

/-- A triad function attains its maximum `1` at every point of `V₁`. -/
theorem isMaxOn (hx : x ∈ V₁) : IsMaxOn f univ x := fun y _ ↦ by
  simpa [(hf.apply_eq_one_iff).2 hx] using hf.le_one y

/-- The two ends `V₀` and `V₁` of a triad admitting a triad function are disjoint. -/
theorem disjoint : Disjoint V₀ V₁ := by
  rw [← hf.preimage_zero, ← hf.preimage_one]
  exact (disjoint_singleton.2 zero_ne_one).preimage f

/-- A boundary point is not a critical point of a triad function. -/
theorem notMem_criticalPoints (hx : x ∈ I.boundary M) : x ∉ criticalPoints I f :=
  fun hc ↦ hf.disjoint_criticalPoints_boundary.notMem_of_mem_left hc hx

/-- The critical points of a triad function lie in the interior. -/
theorem criticalPoints_subset_interior : criticalPoints I f ⊆ I.interior M := by
  rw [← I.compl_boundary]
  exact hf.disjoint_criticalPoints_boundary.subset_compl_right

variable [IsManifold I 1 M]

/-- The critical set of a triad function is closed. -/
theorem isClosed_criticalPoints : IsClosed (criticalPoints I f) :=
  TauCeti.isClosed_criticalPoints (hf.contMDiff.of_le (by simp))

/-- A triad function has no critical point on some neighbourhood of the boundary. -/
theorem compl_criticalPoints_mem_nhdsSet_boundary :
    (criticalPoints I f)ᶜ ∈ 𝓝ˢ (I.boundary M) :=
  hf.isClosed_criticalPoints.isOpen_compl.mem_nhdsSet.2
    hf.disjoint_criticalPoints_boundary.subset_compl_left

/-- On a compact manifold the critical set of a triad function is compact. -/
theorem isCompact_criticalPoints [CompactSpace M] : IsCompact (criticalPoints I f) :=
  hf.isClosed_criticalPoints.isCompact

end IsTriadFunction

/-- On `[0, ∞)`, a convex combination of two numbers, with the two vanishing together, vanishes
exactly when the first does. -/
private theorem smul_add_smul_eq_zero_iff {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u = 0 ↔ v = 0) :
    a * u + b * v = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, huv.1 h]⟩
  rcases ha.eq_or_lt with rfl | ha
  · exact huv.2 (by simpa [show b = 1 by linarith] using h)
  · nlinarith [mul_nonneg hb hv, mul_nonneg ha.le hu]

/-- **A convex combination of two triad functions is a triad function**, when the boundary is
contained in `V₀ ∪ V₁`. -/
theorem IsTriadFunction.smul_add_smul (hf : IsTriadFunction I V₀ V₁ f)
    (hg : IsTriadFunction I V₀ V₁ g) (hV : I.boundary M ⊆ V₀ ∪ V₁) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : IsTriadFunction I V₀ V₁ (a • f + b • g) where
  contMDiff := ((contMDiff_const (I' := 𝓘(ℝ)) (c := a)).smul hf.contMDiff).add
    ((contMDiff_const (I' := 𝓘(ℝ)) (c := b)).smul hg.contMDiff)
  mem_Icc x := convex_Icc (0 : ℝ) 1 (hf.mem_Icc x) (hg.mem_Icc x) ha hb hab
  preimage_zero := by
    ext x
    simp only [mem_preimage, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mem_singleton_iff]
    rw [smul_add_smul_eq_zero_iff ha hb hab (hf.nonneg x) (hg.nonneg x)
      (hf.apply_eq_zero_iff.trans hg.apply_eq_zero_iff.symm), hf.apply_eq_zero_iff]
  preimage_one := by
    ext x
    simp only [mem_preimage, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mem_singleton_iff]
    have key := smul_add_smul_eq_zero_iff ha hb hab (sub_nonneg.2 (hf.le_one x))
      (sub_nonneg.2 (hg.le_one x))
      (by simp only [sub_eq_zero, eq_comm (a := (1 : ℝ)), hf.apply_eq_one_iff,
        hg.apply_eq_one_iff])
    have e : a * (1 - f x) + b * (1 - g x) = 1 - (a * f x + b * g x) := by
      linear_combination hab
    rw [← hf.apply_eq_one_iff]
    constructor
    · intro h
      linarith [key.1 (by rw [e, h, sub_self])]
    · intro h
      linarith [e ▸ key.2 (by rw [h, sub_self])]
  disjoint_criticalPoints_boundary := by
    refine Set.disjoint_right.2 fun x hx ↦ ?_
    have hab' : 0 < a + b := by linarith
    rcases hV hx with hx₀ | hx₁
    · exact notMem_criticalPoints_smul_add_smul_of_isLocalMin
        ((hf.isMinOn hx₀).isLocalMin Filter.univ_mem)
        ((hg.isMinOn hx₀).isLocalMin Filter.univ_mem) (hf.notMem_criticalPoints hx)
        (hg.notMem_criticalPoints hx) ha hb hab'
    · -- On `V₁` both functions have a maximum, so their negatives have a minimum.
      have := notMem_criticalPoints_smul_add_smul_of_isLocalMin (I := I) (f := -f) (g := -g)
        ((hf.isMaxOn hx₁).isLocalMax Filter.univ_mem).neg
        ((hg.isMaxOn hx₁).isLocalMax Filter.univ_mem).neg
        (by rw [criticalPoints_neg]; exact hf.notMem_criticalPoints hx)
        (by rw [criticalPoints_neg]; exact hg.notMem_criticalPoints hx) ha hb hab'
      rwa [smul_neg, smul_neg, ← neg_add, criticalPoints_neg] at this

/-- **Triad functions form a convex set**, when the boundary is contained in `V₀ ∪ V₁`. -/
theorem convex_setOf_isTriadFunction (hV : I.boundary M ⊆ V₀ ∪ V₁) :
    Convex ℝ {f : M → ℝ | IsTriadFunction I V₀ V₁ f} :=
  fun _ hf _ hg _ _ ha hb hab ↦ IsTriadFunction.smul_add_smul hf hg hV ha hb hab

/-- **Two triad functions are joined by a smooth path of triad functions**, when the boundary is
contained in `V₀ ∪ V₁`: there is a jointly smooth `F : ℝ × M → ℝ`, a triad function at every
time, equal to `f` at times `t ≤ 0` and to `g` at times `t ≥ 1`. -/
theorem IsTriadFunction.exists_path (hf : IsTriadFunction I V₀ V₁ f)
    (hg : IsTriadFunction I V₀ V₁ g) (hV : I.boundary M ⊆ V₀ ∪ V₁) :
    ∃ F : C^∞⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯, (∀ t, IsTriadFunction I V₀ V₁ fun x ↦ F (t, x)) ∧
      (∀ t ≤ 0, ∀ x, F (t, x) = f x) ∧ (∀ t ≥ 1, ∀ x, F (t, x) = g x) := by
  set ρ := Real.smoothTransition
  have hρ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × M ↦ ρ p.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hρ' : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × M ↦ 1 - ρ p.1 :=
    (contDiff_const.sub Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst
  refine ⟨⟨fun p ↦ (1 - ρ p.1) • f p.2 + ρ p.1 • g p.2,
    (hρ'.smul (hf.contMDiff.comp contMDiff_snd)).add
      (hρ.smul (hg.contMDiff.comp contMDiff_snd))⟩, fun t ↦ ?_, fun t ht x ↦ ?_,
    fun t ht x ↦ ?_⟩
  · exact hf.smul_add_smul hg hV (sub_nonneg.2 (Real.smoothTransition.le_one t))
      (Real.smoothTransition.nonneg t) (sub_add_cancel 1 _)
  · simp [ρ, Real.smoothTransition.zero_of_nonpos ht]
  · simp [ρ, Real.smoothTransition.one_of_one_le ht]

/-! ### Excellent functions -/

/-- A function is **excellent** when it is Morse on the interior and takes pairwise distinct
values at its critical points. -/
structure IsExcellent (I : ModelWithCorners ℝ E H) (f : M → ℝ) : Prop where
  /-- An excellent function is Morse on the interior. -/
  isMorseOn_interior : IsMorseOn I f (I.interior M)
  /-- An excellent function takes pairwise distinct values at its critical points. -/
  injOn_criticalPoints : InjOn f (criticalPoints I f)

/-- A smooth function without critical points is excellent. -/
theorem isExcellent_of_criticalPoints_eq_empty (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hcrit : criticalPoints I f = ∅) : IsExcellent I f where
  isMorseOn_interior := by
    refine isMorseOn_iff.2 ⟨hf.contMDiffOn, fun x hx h0 ↦ ?_⟩
    -- At an interior point the derivative in the chart is the derivative within the model range.
    have hd := ((mdifferentiableAt_iff f x).mp (hf.mdifferentiableAt (by simp))).2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] at hd
    have hc := (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_differentiableAt
      (hd.differentiableAt (range_mem_nhds_isInteriorPoint hx))).2 h0
    simp [hcrit] at hc
  injOn_criticalPoints := by simp [hcrit]

/-- **An excellent function has finitely many critical points** on a compact manifold, when it is
`C¹` and has no critical point on the boundary; in particular an excellent triad function does. -/
theorem IsExcellent.finite_criticalPoints [IsManifold I 1 M] [CompactSpace M]
    (he : IsExcellent I f) (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hb : Disjoint (criticalPoints I f) (I.boundary M)) : (criticalPoints I f).Finite := by
  have hint : criticalPoints I f ⊆ I.interior M := by
    rw [← I.compl_boundary]
    exact hb.subset_compl_right
  simpa using finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint hf
    isCompact_univ fun x hx ↦
      he.isMorseOn_interior.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (hint hx.1) hx.1

/-! ### The interval -/

section Interval

variable {a b : ℝ} [Fact (a < b)]

/-- The inclusion of an interval `[a, b]` into `ℝ` has no critical point, the two endpoints
included. -/
theorem criticalPoints_subtypeVal_Icc :
    criticalPoints (𝓡∂ 1) (Subtype.val : Icc a b → ℝ) = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  have h := congrArg (· 1) (mem_criticalPoints_iff_mfderiv_eq_zero.1 hz)
  simp only [mfderiv_subtypeVal_Icc_one, zero_apply] at h
  -- The tangent spaces of `ℝ` are `ℝ` itself, with its own unit.
  exact one_ne_zero (α := ℝ) h

/-- The affine function `x ↦ (x - a) / (b - a)` on an interval `[a, b]` has no critical point. -/
private theorem criticalPoints_div_Icc :
    criticalPoints (𝓡∂ 1) (fun z : Icc a b ↦ ((z : ℝ) - a) / (b - a)) = ∅ := by
  have hab : b - a ≠ 0 := (sub_pos.2 Fact.out).ne'
  have hφ' : ∀ t, deriv (fun t : ℝ ↦ (t - a) / (b - a)) t ≠ 0 := fun t ↦ by
    simp [deriv_div_const, hab]
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  have hval := (contMDiff_subtypeVal_Icc (x := a) (y := b) (n := 1) z).mdifferentiableAt
    one_ne_zero
  rw [show (fun z : Icc a b ↦ ((z : ℝ) - a) / (b - a)) =
      (fun t : ℝ ↦ (t - a) / (b - a)) ∘ Subtype.val from rfl,
    mem_criticalPoints_scalar_comp_iff hval (hφ' _), criticalPoints_subtypeVal_Icc] at hz
  exact hz

/-- On the triad `([a, b]; {a}, {b})`, the affine function `x ↦ (x - a) / (b - a)` is a triad
function. -/
theorem isTriadFunction_Icc :
    IsTriadFunction (𝓡∂ 1) {z : Icc a b | (z : ℝ) = a} {z | (z : ℝ) = b}
      fun z ↦ ((z : ℝ) - a) / (b - a) := by
  have hab : 0 < b - a := sub_pos.2 Fact.out
  refine ⟨(((contDiff_id.sub contDiff_const).div_const _).contMDiff).comp contMDiff_subtypeVal_Icc,
    fun z ↦ ⟨div_nonneg (sub_nonneg.2 z.property.1) hab.le,
      (div_le_one hab).2 (sub_le_sub_right z.property.2 a)⟩, ?_, ?_,
    by simp [criticalPoints_div_Icc]⟩
  · ext z
    simp [sub_eq_zero, hab.ne']
  · ext z
    simp [div_eq_one_iff_eq hab.ne']

/-- On the triad `([a, b]; {a}, {b})`, the affine function `x ↦ (x - a) / (b - a)` is excellent:
it has no critical point. -/
theorem isExcellent_Icc : IsExcellent (𝓡∂ 1) fun z : Icc a b ↦ ((z : ℝ) - a) / (b - a) :=
  isExcellent_of_criticalPoints_eq_empty isTriadFunction_Icc.contMDiff criticalPoints_div_Icc

end Interval

end TauCeti

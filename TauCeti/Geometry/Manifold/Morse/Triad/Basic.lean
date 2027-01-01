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
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Icc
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
  constant in time for `t ≤ 0` and for `t ≥ 1`. Both results also hold with the functions
  fixed on an open set covering the rest of the boundary when `V₀ ∪ V₁` covers only part of it;
* on an interval `[a, b]` the affine function `(x - a) / (b - a)` is an excellent triad function
  for the triad `([a, b]; {a}, {b})`.

Convexity rests on a boundary form of Fermat's theorem: at every point `x` there is one tangent
vector `v` on which the differential of *every* function with a local minimum at `x` and no
critical point there is positive (`TauCeti.exists_forall_isLocalMin_mvfderiv_pos`). The vector
`v` points into the interior of the model range, whose convexity makes the differential at a local
minimum nonnegative on all such directions. At a boundary point lying in `V₀` every triad function
has a minimum, and at one in `V₁` a maximum, so the differentials of two triad functions there are
positive, respectively negative, on a common vector, and so is every convex combination.
On the frozen region the entire germ of the convex combination is unchanged.

## Main declarations

* `TauCeti.IsTriadFunction`: triad functions for the triad `(M; V₀, V₁)`.
* `TauCeti.IsExcellent`: Morse on the interior, with pairwise distinct critical values.
* `TauCeti.isTriadFunction_iff`, `TauCeti.isExcellent_iff`: both predicates unfolded as
  conjunctions.
* `TauCeti.IsTriadFunction.isCompact_criticalPoints`,
  `TauCeti.IsTriadFunction.criticalPoints_subset_interior`: the critical set lies in the interior
  and, on a compact manifold, is compact.
* `TauCeti.isTriadFunction_iff_mapsTo_criticalPoints_Ioo`: on a compact manifold with boundary
  `V₀ ∪ V₁`, a smooth function equal to `0` on `V₀` and `1` on `V₁` is a triad function exactly
  when all its critical values lie in `(0, 1)`.
* `TauCeti.IsExcellent.finite_criticalPoints`: on a compact manifold, an excellent triad function
  has finitely many critical points.
* `TauCeti.convex_setOf_isTriadFunction`: triad functions form a convex set.
* `TauCeti.convex_setOf_isTriadFunction_eqOn`: convexity with a frozen region.
* `TauCeti.IsTriadFunction.exists_path`: two triad functions are joined by a smooth path of triad
  functions fixed wherever the endpoints agree.
* `TauCeti.isTriadFunction_Icc`, `TauCeti.isExcellent_Icc`: the affine function on an interval.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, §§2–3 (Morse functions on triads).
* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS 39 (1970), Chapter I (excellent functions).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {f g : M → ℝ} {x : M} {V₀ V₁ : Set M}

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

/-- `IsTriadFunction` unfolded: smooth, with range in `[0, 1]`, vanishing exactly on `V₀`, equal
to `1` exactly on `V₁`, and with no critical point on the boundary. -/
theorem isTriadFunction_iff : IsTriadFunction I V₀ V₁ f ↔
    ContMDiff I 𝓘(ℝ) ∞ f ∧ range f ⊆ Icc 0 1 ∧ f ⁻¹' {0} = V₀ ∧ f ⁻¹' {1} = V₁ ∧
      criticalPoints I f ∩ I.boundary M = ∅ := by
  rw [range_subset_iff, ← disjoint_iff_inter_eq_empty]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

namespace IsTriadFunction

variable (hf : IsTriadFunction I V₀ V₁ f)
include hf

/-- A triad function is nonnegative. -/
theorem nonneg (x : M) : 0 ≤ f x := (hf.mem_Icc x).1

/-- A triad function is at most `1`. -/
theorem le_one (x : M) : f x ≤ 1 := (hf.mem_Icc x).2

/-- The range of a triad function lies in `[0, 1]`. -/
theorem range_subset_Icc : range f ⊆ Icc 0 1 := range_subset_iff.2 hf.mem_Icc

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
theorem criticalPoints_subset_interior : criticalPoints I f ⊆ I.interior M :=
  I.compl_boundary (M := M) ▸ hf.disjoint_criticalPoints_boundary.subset_compl_right

/-- A value of a triad function lies strictly between `0` and `1` exactly away from its two
ends. -/
theorem mem_Ioo_iff : f x ∈ Ioo 0 1 ↔ x ∉ V₀ ∪ V₁ := by
  constructor
  · intro h hx
    exact hx.elim (fun hx₀ ↦ h.1.ne' (hf.apply_eq_zero_iff.2 hx₀))
      (fun hx₁ ↦ h.2.ne (hf.apply_eq_one_iff.2 hx₁))
  · intro hx
    have hx₀ : x ∉ V₀ := fun hx₀ ↦ hx (Or.inl hx₀)
    have hx₁ : x ∉ V₁ := fun hx₁ ↦ hx (Or.inr hx₁)
    exact ⟨lt_of_le_of_ne (hf.nonneg _) fun h ↦ hx₀ (hf.apply_eq_zero_iff.1 h.symm),
      lt_of_le_of_ne (hf.le_one _) fun h ↦ hx₁ (hf.apply_eq_one_iff.1 h)⟩

/-- When both ends lie in the boundary, every value of a triad function at an interior point
lies strictly between `0` and `1`. -/
theorem mem_Ioo_of_mem_interior (hV : V₀ ∪ V₁ ⊆ I.boundary M) {x : M}
    (hx : x ∈ I.interior M) : f x ∈ Ioo 0 1 :=
  hf.mem_Ioo_iff.2 fun hxV ↦ I.disjoint_interior_boundary.notMem_of_mem_left hx (hV hxV)

/-- If both ends lie in the boundary, every critical value of a triad function is strictly
between `0` and `1`. -/
theorem mapsTo_criticalPoints_Ioo (hV : V₀ ∪ V₁ ⊆ I.boundary M) :
    MapsTo f (criticalPoints I f) (Ioo 0 1) :=
  fun _ hx ↦ hf.mem_Ioo_of_mem_interior hV (hf.criticalPoints_subset_interior hx)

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

/-- Suppose `M` is compact with boundary `V₀ ∪ V₁` and `f` is smooth, equal to `0` on `V₀`
and `1` on `V₁`. Then `f` is a triad function if and only if all its critical values lie in
`(0, 1)`. Either end may be empty. -/
theorem isTriadFunction_iff_mapsTo_criticalPoints_Ioo [CompactSpace M]
    (hV : I.boundary M = V₀ ∪ V₁) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (h₀ : ∀ x ∈ V₀, f x = 0) (h₁ : ∀ x ∈ V₁, f x = 1) :
    IsTriadFunction I V₀ V₁ f ↔ MapsTo f (criticalPoints I f) (Ioo 0 1) := by
  refine ⟨fun h ↦ h.mapsTo_criticalPoints_Ioo hV.ge, fun hc ↦ ?_⟩
  have hb (x : M) (hx : x ∈ I.boundary M) : f x = 0 ∨ f x = 1 :=
    (hV.le hx).imp (h₀ x) (h₁ x)
  have hcrit_or_boundary {x : M} (hx : IsExtrOn f univ x) :
      x ∈ criticalPoints I f ∨ x ∈ I.boundary M := by
    rw [ModelWithCorners.boundary, mem_ofPred_eq]
    exact (I.isInteriorPoint_or_isBoundaryPoint x).imp_left fun hi ↦ hx.mem_criticalPoints hi
  have hbound (x : M) (hx : IsExtrOn f univ x) : f x ∈ Icc 0 1 := by
    rcases hcrit_or_boundary hx with h | h
    · exact Ioo_subset_Icc_self (hc h)
    rcases hb x h with e | e <;> simp [e]
  have hr (x : M) : f x ∈ Icc 0 1 := by
    have hne : (univ : Set M).Nonempty := ⟨x, mem_univ x⟩
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn hne hf.continuous.continuousOn
    obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn hne hf.continuous.continuousOn
    exact ⟨(hbound a ha.isExtrOn).1.trans (isMinOn_univ_iff.mp ha x),
      (isMaxOn_univ_iff.mp hb x).trans (hbound b hb.isExtrOn).2⟩
  have hnc {x : M} (he : f x = 0 ∨ f x = 1) : x ∉ criticalPoints I f :=
    fun hx ↦ he.elim (hc hx).1.ne' (hc hx).2.ne
  -- Either end value gives an extremum, which must therefore be on the boundary.
  have hend {x : M} (he : f x = 0 ∨ f x = 1) : x ∈ V₀ ∪ V₁ := by
    have hex : IsExtrOn f univ x := he.elim
      (fun e ↦ (isMinOn_univ_iff.mpr fun y ↦ e.le.trans (hr y).1).isExtrOn)
      (fun e ↦ (isMaxOn_univ_iff.mpr fun y ↦ (hr y).2.trans e.ge).isExtrOn)
    exact hV.le ((hcrit_or_boundary hex).resolve_left (hnc he))
  refine ⟨hf, hr, ?_, ?_, disjoint_right.mpr fun x hx ↦ hnc (hb x hx)⟩
  · ext x
    rw [mem_preimage, mem_singleton_iff]
    exact ⟨fun e ↦ (hend (.inl e)).resolve_right fun hx ↦ zero_ne_one (e.symm.trans (h₁ x hx)),
      h₀ x⟩
  · ext x
    rw [mem_preimage, mem_singleton_iff]
    exact ⟨fun e ↦ (hend (.inr e)).resolve_left fun hx ↦ one_ne_zero (e.symm.trans (h₀ x hx)),
      h₁ x⟩

/-- If `f₀` is a triad function whose ends lie in the boundary, any smooth function agreeing
with `f₀` on a neighbourhood of the boundary and taking values in `(0, 1)` on the interior is also
a triad function. -/
theorem IsTriadFunction.of_eventuallyEq_nhdsSet_boundary_of_mapsTo_interior_Ioo
    {f₀ : M → ℝ} (hf₀ : IsTriadFunction I V₀ V₁ f₀) (hV : V₀ ∪ V₁ ⊆ I.boundary M)
    {f : M → ℝ} (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (heq : f =ᶠ[𝓝ˢ (I.boundary M)] f₀) (hgval : MapsTo f (I.interior M) (Ioo 0 1)) :
    IsTriadFunction I V₀ V₁ f := by
  have key {x : M} {c : ℝ} (hc : c ∉ Ioo 0 1) : f x = c ↔ f₀ x = c := by
    by_cases hx : x ∈ I.boundary M
    · rw [heq.self_of_nhdsSet hx]
    · have hxi : x ∈ I.interior M := by rwa [← I.compl_boundary]
      exact iff_of_false (fun h ↦ hc (h ▸ hgval hxi))
        (fun h ↦ hc (h ▸ hf₀.mem_Ioo_of_mem_interior hV hxi))
  have hnc : Disjoint (criticalPoints I f) (I.boundary M) := by
    rw [disjoint_left]
    intro x hxc hxb
    have heq' : f =ᶠ[𝓝 x] f₀ := heq.filter_mono (nhds_le_nhdsSet hxb)
    exact hf₀.notMem_criticalPoints hxb (heq'.mem_criticalPoints_iff.1 hxc)
  refine ⟨hfs, ?_, ?_, ?_, hnc⟩
  · intro x
    by_cases hx : x ∈ I.boundary M
    · rw [heq.self_of_nhdsSet hx]
      exact hf₀.mem_Icc x
    · exact Ioo_subset_Icc_self (hgval (x := x) (by rw [← I.compl_boundary]; exact hx))
  · ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact (key (by simp)).trans hf₀.apply_eq_zero_iff
  · ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact (key (by simp)).trans hf₀.apply_eq_one_iff

/-- A convex combination of triad functions is a triad function if the two germs agree
at each boundary point outside the prescribed end levels. -/
theorem IsTriadFunction.smul_add_smul (hf : IsTriadFunction I V₀ V₁ f)
    (hg : IsTriadFunction I V₀ V₁ g)
    (hV : ∀ x ∈ I.boundary M, x ∈ V₀ ∪ V₁ ∨ f =ᶠ[𝓝 x] g) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : IsTriadFunction I V₀ V₁ (a • f + b • g) := by
  -- Two nonnegative numbers vanishing under the same condition `P` have a combination vanishing
  -- exactly under `P`: `a` and `b` are nonnegative and do not both vanish.
  have key {u v : ℝ} {P : Prop} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u = 0 ↔ P) (hv' : v = 0 ↔ P) :
      a * u + b * v = 0 ↔ P := by
    rw [add_eq_zero_iff_of_nonneg_left (mul_nonneg ha hu) (mul_nonneg hb hv), mul_eq_zero,
      mul_eq_zero, hu', hv']
    grind
  refine ⟨((contMDiff_const (I' := 𝓘(ℝ)) (c := a)).smul hf.contMDiff).add
    ((contMDiff_const (I' := 𝓘(ℝ)) (c := b)).smul hg.contMDiff),
    fun x ↦ convex_Icc (0 : ℝ) 1 (hf.mem_Icc x) (hg.mem_Icc x) ha hb hab, ?_, ?_, ?_⟩
  · ext x
    exact key (hf.nonneg x) (hg.nonneg x) hf.apply_eq_zero_iff hg.apply_eq_zero_iff
  · ext x
    -- Pass to the distances `1 - f x` and `1 - g x` from the top value `1`.
    have e : a * f x + b * g x = 1 ↔ a * (1 - f x) + b * (1 - g x) = 0 :=
      ⟨fun h ↦ by linear_combination hab - h, fun h ↦ by linear_combination hab - h⟩
    exact e.trans (key (sub_nonneg.2 (hf.le_one x)) (sub_nonneg.2 (hg.le_one x))
      (sub_eq_zero.trans (eq_comm.trans hf.apply_eq_one_iff))
      (sub_eq_zero.trans (eq_comm.trans hg.apply_eq_one_iff)))
  · refine Set.disjoint_right.2 fun x hx ↦ ?_
    have hab' : 0 < a + b := by linarith
    rcases hV x hx with (hx₀ | hx₁) | he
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
    · have hfix : a • f + b • g =ᶠ[𝓝 x] g := by
        filter_upwards [he] with y hy
        simp only [Pi.add_apply, Pi.smul_apply, hy, ← add_smul, hab, one_smul]
      exact fun hc ↦ hg.notMem_criticalPoints hx (hfix.mem_criticalPoints_iff.mp hc)

/-- **Triad functions form a convex set**, when the boundary is contained in `V₀ ∪ V₁`. -/
theorem convex_setOf_isTriadFunction (hV : I.boundary M ⊆ V₀ ∪ V₁) :
    Convex ℝ {f : M → ℝ | IsTriadFunction I V₀ V₁ f} :=
  fun _ hf _ hg _ _ ha hb hab ↦
    IsTriadFunction.smul_add_smul hf hg (fun _ hx ↦ .inl (hV hx)) ha hb hab

/-- Triad functions agreeing with a reference function on `U` form a convex set if
the interior of `U` covers the boundary outside the two end levels. -/
theorem convex_setOf_isTriadFunction_eqOn {U : Set M} (hV : I.boundary M ⊆ V₀ ∪ V₁ ∪ interior U)
    (f₀ : M → ℝ) : Convex ℝ {f : M → ℝ | IsTriadFunction I V₀ V₁ f ∧ EqOn f f₀ U} := by
  rintro f ⟨hf, hef⟩ g ⟨hg, heg⟩ a b ha hb hab
  refine ⟨hf.smul_add_smul hg (fun x hx ↦ ?_) ha hb hab, fun x hx ↦ ?_⟩
  · exact (hV hx).imp_right fun hu ↦
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hu) fun _ hy ↦ hef.trans heg.symm hy
  · simp only [Pi.add_apply, Pi.smul_apply, hef hx, heg hx, ← add_smul, hab, one_smul]

/-- Two triad functions agreeing near every boundary point outside the end levels are joined
by a smooth path of triad functions. The path is fixed wherever the two functions agree,
and is constant in time for `t ≤ 0` and for `t ≥ 1`. -/
theorem IsTriadFunction.exists_path (hf : IsTriadFunction I V₀ V₁ f)
    (hg : IsTriadFunction I V₀ V₁ g)
    (hV : ∀ x ∈ I.boundary M, x ∈ V₀ ∪ V₁ ∨ f =ᶠ[𝓝 x] g) :
    ∃ F : C^∞⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯, (∀ t, IsTriadFunction I V₀ V₁ fun x ↦ F (t, x)) ∧
      (∀ t ≤ 0, ∀ x, F (t, x) = f x) ∧ (∀ t ≥ 1, ∀ x, F (t, x) = g x) ∧
      ∀ t x, f x = g x → F (t, x) = f x := by
  set ρ := Real.smoothTransition
  have hρ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × M ↦ ρ p.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hρ' : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × M ↦ 1 - ρ p.1 :=
    (contDiff_const.sub Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst
  refine ⟨⟨fun p ↦ (1 - ρ p.1) • f p.2 + ρ p.1 • g p.2,
    (hρ'.smul (hf.contMDiff.comp contMDiff_snd)).add
      (hρ.smul (hg.contMDiff.comp contMDiff_snd))⟩, fun t ↦ ?_, fun t ht x ↦ ?_,
    fun t ht x ↦ ?_, fun t x hx ↦ ?_⟩
  · exact hf.smul_add_smul hg hV (sub_nonneg.2 (Real.smoothTransition.le_one t))
      (Real.smoothTransition.nonneg t) (sub_add_cancel 1 _)
  · simp [ρ, Real.smoothTransition.zero_of_nonpos ht]
  · simp [ρ, Real.smoothTransition.one_of_one_le ht]
  · simp only [ContMDiffMap.coeFn_mk, hx, ← add_smul, sub_add_cancel, one_smul]

/-! ### Excellent functions -/

/-- A function is **excellent** when it is Morse on the interior and takes pairwise distinct
values at its critical points. -/
structure IsExcellent (I : ModelWithCorners ℝ E H) (f : M → ℝ) : Prop where
  /-- An excellent function is Morse on the interior. -/
  isMorseOn_interior : IsMorseOn I f (I.interior M)
  /-- An excellent function takes pairwise distinct values at its critical points. -/
  injOn_criticalPoints : InjOn f (criticalPoints I f)

/-- `IsExcellent` unfolded: Morse on the interior, and injective on the critical set. -/
theorem isExcellent_iff :
    IsExcellent I f ↔ IsMorseOn I f (I.interior M) ∧ InjOn f (criticalPoints I f) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A smooth function without critical points is excellent. -/
theorem isExcellent_of_criticalPoints_eq_empty (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hcrit : criticalPoints I f = ∅) : IsExcellent I f where
  isMorseOn_interior := (isMorseOn_iff_criticalPoints_of_subset_interior subset_rfl).2
    ⟨hf.contMDiffOn, by simp [hcrit]⟩
  injOn_criticalPoints := by simp [hcrit]

/-- **An excellent function has finitely many critical points** on a compact manifold, when it is
`C¹` and has no critical point on the boundary; in particular an excellent triad function does. -/
theorem IsExcellent.finite_criticalPoints [IsManifold I 1 M] [CompactSpace M]
    (he : IsExcellent I f) (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hb : Disjoint (criticalPoints I f) (I.boundary M)) : (criticalPoints I f).Finite :=
  he.isMorseOn_interior.finite_criticalPoints_of_subset hf
    (I.compl_boundary (M := M) ▸ hb.subset_compl_right)

/-! ### The interval -/

section Interval

variable {a b : ℝ} [Fact (a < b)]

/-- The affine function `x ↦ (x - a) / (b - a)` on an interval `[a, b]` has no critical point. -/
private theorem criticalPoints_div_Icc :
    criticalPoints (𝓡∂ 1) (fun z : Icc a b ↦ ((z : ℝ) - a) / (b - a)) = ∅ := by
  have hab : b - a ≠ 0 := (sub_pos.2 Fact.out).ne'
  have hφ' : ∀ t, deriv (fun t : ℝ ↦ (t - a) / (b - a)) t ≠ 0 := fun t ↦ by
    simp [deriv_div_const, hab]
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  have hval := (contMDiff_subtypeVal_Icc (x := a) (y := b) (n := 1) z).mdifferentiableAt
    one_ne_zero
  -- `mem_criticalPoints_scalar_comp_iff` needs the function as a composition with `Subtype.val`,
  -- which it is by definition.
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

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.ArcCrossing
public import TauCeti.LowDimTopology.Heegaard.CurveSystem.FirstHomology

/-!
# Null-homologous cycles of `α ∪ β` bound domains

Let a Heegaard region system `H` be drawn on an oriented surface `Σ`. A `1`-cycle of `α ∪ β` is an
integer combination of the arcs into which the intersection points cut the attaching circles, and a
domain is an integer combination of the regions of `Σ ∖ (α ∪ β)`. The group
`TauCeti.HeegaardRegionSystem.CurveHomology` of `1`-cycles modulo boundaries of domains and whole
curves maps to `H₁(Σ; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩`, and it embeds there as soon as every `α`- and `β`-curve
carries an intersection point and every cycle of `α ∪ β` that is null-homologous in `Σ` is the
boundary of a domain
(`TauCeti.HeegaardRegionSystem.Drawing.curveHomologyMap_injective`). This file proves that
statement for a drawing with regions.

The regions are given by a family of subsets `R r` of `Σ`, one for each region of `H`. We ask that
`d.IsRegionDrawing oℂ o R`: every `R r` is preconnected and disjoint from the curves, and every arc
is crossed somewhere in its interior by an oriented chart with the region that `H` records on the
left of the arc on its left, and the one recorded on the right on its right
(`TauCeti.IsArcChart`). For the components of `Σ ∖ (α ∪ β)` this says that `H` records the regions
on the two sides of every arc correctly. The sets `R r` need not be open or exhaust the complement
of the curves, and `Σ` need not be compact.

## The argument

Suppose that the singular cycle drawn by `c` is the boundary of a singular `2`-chain `b` of `Σ`. At
a point `x` off the curves `b` has a degree, the integer by which it represents a multiple of the
orientation in `H₂(Σ, Σ ∖ x; ℤ)` (`TauCeti.HomologicalOrientation.chainDegree`). The degree is
constant on each region, and by
`TauCeti.HomologicalOrientation.exists_units_chainDegree_sub_eq_of_isArcChart` it jumps by `κ c(a)`
across the arc `a`, for a sign `κ = ±1` depending only on the orientations. So the domain with
multiplicity `κ deg b` in each region has boundary `c`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDrawing`: subsets of the surface realize the regions
  of a region system.

## Main results

* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDrawing.mem_range_domainBoundary`: a cycle of
  `α ∪ β` that is null-homologous in the surface is the boundary of a domain.
* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDrawing.curveHomologyMap_injective`: curve homology
  embeds in the first homology of the surface modulo the attaching circles.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.3 (orientations and local
  homology).
-/

public section

noncomputable section

open Module Set TauCeti.HurewiczOne unitInterval

namespace TauCeti

namespace HeegaardRegionSystem

namespace Drawing

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {p : ℝ} [Fact (0 < p)] {X : Type}
  [TopologicalSpace X] (d : H.Drawing p X)

/-- The arc of the drawing along the `α`-circle from the point `q` to the next one. -/
abbrev alphaArc (q : Point) : C(I, X) :=
  d.curves.alpha.arc d.continuous_alpha d.curves.intersectionPoints_subset_support_alpha
    (d.pointEquiv q)

/-- The arc of the drawing along the `β`-circle from the point `q` to the next one. -/
abbrev betaArc (q : Point) : C(I, X) :=
  d.curves.beta.arc d.continuous_beta d.curves.intersectionPoints_subset_support_beta
    (d.pointEquiv q)

variable [T2Space X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X]

/-- **A drawing of the regions.** The subsets `R r` of the oriented surface `X` realize the regions
of the region system `H` drawn by `d`: they are preconnected and disjoint from the curves, and every
arc has an oriented chart across it with the region on its left on the left and the region on its
right on the right. -/
structure IsRegionDrawing (oℂ : HomologicalOrientation ℂ ℂ 2) (o : HomologicalOrientation X E 2)
    (R : Region → Set X) : Prop where
  /-- The regions are preconnected. -/
  isPreconnected (r : Region) : IsPreconnected (R r)
  /-- The regions are disjoint from the `α`-circles. -/
  disjoint_alpha (r : Region) : Disjoint (R r) d.curves.alpha.support
  /-- The regions are disjoint from the `β`-circles. -/
  disjoint_beta (r : Region) : Disjoint (R r) d.curves.beta.support
  /-- Every `α`-arc has its recorded regions on its two sides. -/
  exists_isArcChart_alphaArc (q : Point) :
    ∃ j, IsArcChart oℂ o (d.alphaArc q) (R (H.alphaLeft q)) (R (H.alphaRight q)) j
  /-- Every `β`-arc has its recorded regions on its two sides. -/
  exists_isArcChart_betaArc (q : Point) :
    ∃ j, IsArcChart oℂ o (d.betaArc q) (R (H.betaLeft q)) (R (H.betaRight q)) j

/-! ### The arcs of both families -/

/-- The arcs of both families. -/
private def curveArc : d.curves.intersectionPoints ⊕ d.curves.intersectionPoints → C(I, X) :=
  Sum.elim
    (d.curves.alpha.arc d.continuous_alpha d.curves.intersectionPoints_subset_support_alpha)
    (d.curves.beta.arc d.continuous_beta d.curves.intersectionPoints_subset_support_beta)

omit [T2Space X] in
private theorem arcChain_eq_sum_curveArc [Fintype d.curves.intersectionPoints]
    (c : (Point → ℤ) × (Point → ℤ)) :
    d.arcChain c = ∑ a, Sum.elim (c.1 ∘ d.pointEquiv.symm) (c.2 ∘ d.pointEquiv.symm) a •
      pathChain ℤ (X := TopCat.of X) (d.curveArc a) := by
  rw [arcChain_apply, CircleSystem.arcChain_apply, CircleSystem.arcChain_apply,
    Fintype.sum_sum_type]
  rfl

omit [T2Space X] in
/-- The interiors of the arcs of both families are disjoint and embedded. -/
private theorem curveArc_eq_curveArc
    {a a' : d.curves.intersectionPoints ⊕ d.curves.intersectionPoints} {t t' : I} (ht₀ : 0 < t)
    (ht₁ : t < 1) (h : d.curveArc a' t' = d.curveArc a t) : a' = a ∧ t' = t := by
  rcases a with x | x <;> rcases a' with x' | x'
  · obtain ⟨rfl, rfl⟩ := (CircleSystem.arc_eq_arc_iff _ _ _ ht₀ ht₁).1 h
    exact ⟨rfl, rfl⟩
  · exact (CircleSystem.arc_notMem _ d.continuous_alpha
      d.curves.intersectionPoints_subset_support_alpha x ht₀ ht₁
      (d.curves.mem_intersectionPoints.2
        ⟨CircleSystem.arc_mem_support .., h ▸ CircleSystem.arc_mem_support ..⟩)).elim
  · exact (CircleSystem.arc_notMem _ d.continuous_beta
      d.curves.intersectionPoints_subset_support_beta x ht₀ ht₁
      (d.curves.mem_intersectionPoints.2
        ⟨h ▸ CircleSystem.arc_mem_support .., CircleSystem.arc_mem_support ..⟩)).elim
  · obtain ⟨rfl, rfl⟩ := (CircleSystem.arc_eq_arc_iff _ _ _ ht₀ ht₁).1 h
    exact ⟨rfl, rfl⟩

namespace IsRegionDrawing

variable {d} {oℂ : HomologicalOrientation ℂ ℂ 2} {o : HomologicalOrientation X E 2}
  {R : Region → Set X}

private theorem disjoint_range_curveArc (hR : d.IsRegionDrawing oℂ o R) (r : Region)
    (a : d.curves.intersectionPoints ⊕ d.curves.intersectionPoints) :
    Disjoint (R r) (range (d.curveArc a)) := by
  rcases a with x | x
  · exact (hR.disjoint_alpha r).mono_right
      (range_subset_iff.2 fun t ↦ CircleSystem.arc_mem_support ..)
  · exact (hR.disjoint_beta r).mono_right
      (range_subset_iff.2 fun t ↦ CircleSystem.arc_mem_support ..)

/-- A chain bounded by the arcs has a locally constant degree on the regions, which jumps by the
coefficients of the arcs, up to a common sign. -/
private theorem exists_domain (hR : d.IsRegionDrawing oℂ o R) (hE : finrank ℝ E = 2)
    [Fintype d.curves.intersectionPoints]
    (c : d.curves.intersectionPoints ⊕ d.curves.intersectionPoints → ℤ)
    {b : ((singularChains ℤ).obj (TopCat.of X)).X 2}
    (hb : ((singularChains ℤ).obj (TopCat.of X)).d 2 1 b =
      ∑ a, c a • pathChain ℤ (X := TopCat.of X) (d.curveArc a)) :
    ∃ D : Region → ℤ, ∀ a r r' j, IsArcChart oℂ o (d.curveArc a) (R r) (R r') j →
      D r - D r' = c a := by
  classical
  obtain ⟨κ, hκ⟩ := oℂ.exists_units_chainDegree_sub_eq_of_isArcChart o hE
  have hA : IsClosed (⋃ a, range (d.curveArc a)) :=
    isClosed_iUnion_of_finite fun a ↦ (isCompact_range (d.curveArc a).continuous).isClosed
  have hRA (r : Region) : Disjoint (R r) (⋃ a, range (d.curveArc a)) :=
    disjoint_iUnion_right.2 (hR.disjoint_range_curveArc r)
  have hbA : b ∈ singularRelativeCycles (⋃ a, range (d.curveArc a)) 2 :=
    mem_singularRelativeCycles_iff.2 (hb ▸ sum_mem fun a _ ↦ zsmul_mem
      (pathChain_mem_singularChainsIn _ fun t ↦ mem_iUnion.2 ⟨a, mem_range_self t⟩) _)
  have hoff {r : Region} {x : X} (hx : x ∈ R r) : b ∈ singularRelativeCycles ({x}ᶜ : Set X) 2 :=
    singularRelativeCycles_mono (subset_compl_singleton_iff.2 (disjoint_left.1 (hRA r) hx)) 2 hbA
  let D (r : Region) : ℤ := if h : (R r).Nonempty then
    κ * o.chainDegree (n := 1) hE h.some ⟨b, hoff h.some_mem⟩ else 0
  have hD {r : Region} {x : X} (hx : x ∈ R r) :
      D r = κ * o.chainDegree (n := 1) hE x ⟨b, hoff hx⟩ := by
    have h : (R r).Nonempty := ⟨x, hx⟩
    simp only [D, h, ↓reduceDIte]
    rw [o.chainDegree_eq_of_isPreconnected (n := 1) hE hA (hR.isPreconnected r) (hRA r) hbA
      h.some_mem hx]
  refine ⟨D, fun a r r' j hj ↦ ?_⟩
  have hl : j (Complex.I / 2) ∈ R r := hj.apply_mem_left (by norm_num)
  have hr : j (-(Complex.I / 2)) ∈ R r' := hj.apply_mem_right (by norm_num)
  obtain ⟨t₀, ht₀, ht₁, hjt⟩ := hj.exists_apply_zero_eq
  have hsimple (a' t t') (ht : d.curveArc a t = j 0) (ht' : d.curveArc a' t' = j 0) :
      a' = a ∧ t' = t := by
    obtain ⟨-, rfl⟩ := d.curveArc_eq_curveArc ht₀ ht₁ (ht.trans hjt)
    exact d.curveArc_eq_curveArc ht₀ ht₁ (ht'.trans hjt)
  have h := hκ d.curveArc c b hb a _ _ j hj (hR.disjoint_range_curveArc r)
    (hR.disjoint_range_curveArc r') hsimple (hoff hl) (hoff hr)
  rw [hD hl, hD hr, ← mul_sub, h, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_mul]

/-- **Null-homologous cycles bound domains.** Let a region system be drawn on an oriented surface
with its regions. If a `1`-cycle of `α ∪ β` is null-homologous in the surface, then it is the
boundary of a domain. -/
theorem mem_range_domainBoundary (hR : d.IsRegionDrawing oℂ o R) (hE : finrank ℝ E = 2)
    {c : H.arcCycles} (hc : d.arcClass c = 0) : c.val ∈ H.domainBoundary.range := by
  let := Fintype.ofFinite d.curves.intersectionPoints
  rw [arcClass_apply, EmbeddingLike.map_eq_zero_iff, H₁.mk_eq_zero_iff] at hc
  obtain ⟨b, hb⟩ := hc
  obtain ⟨D, hD⟩ := hR.exists_domain hE _ (hb.trans (d.arcChain_eq_sum_curveArc c.val))
  refine ⟨D, Prod.ext (funext fun q ↦ ?_) (funext fun q ↦ ?_)⟩
  · obtain ⟨j, hj⟩ := hR.exists_isArcChart_alphaArc q
    simpa using hD (.inl (d.pointEquiv q)) _ _ j hj
  · obtain ⟨j, hj⟩ := hR.exists_isArcChart_betaArc q
    simpa using hD (.inr (d.pointEquiv q)) _ _ j hj

/-- **Curve homology embeds in the first homology of the surface modulo the attaching circles.** Let
a region system be drawn on an oriented surface with its regions. If the boundaries of domains are
null-homologous in the surface, and every `α`- and every `β`-curve carries an intersection point,
then `CurveHomology → H₁(X; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩` is injective. -/
theorem curveHomologyMap_injective (hR : d.IsRegionDrawing oℂ o R) (hE : finrank ℝ E = 2)
    (hD : ∀ D : Region → ℤ, d.arcClass ⟨_, H.domainBoundary_mem_arcCycles D⟩ = 0)
    (hα : Function.Surjective H.alpha) (hβ : Function.Surjective H.beta) :
    Function.Injective (d.curveHomologyMap hD) :=
  d.curveHomologyMap_injective hD hα hβ fun _ ↦ hR.mem_range_domainBoundary hE

end IsRegionDrawing

end Drawing

end HeegaardRegionSystem

end TauCeti

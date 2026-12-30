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
curves maps to `H₁(Σ; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩` when the boundary of every domain is null-homologous in
`Σ`. The map is injective if moreover every `α`- and `β`-curve carries an intersection point and
every cycle of `α ∪ β` that is null-homologous in `Σ` is the boundary of a domain
(`TauCeti.HeegaardRegionSystem.Drawing.curveHomologyMap_injective`). This file proves the last of
these conditions for a drawing with regions. That the boundaries of domains are null-homologous
remains a hypothesis of the injectivity statement below; it holds when `Σ` is compact, the
regions are the components of the complement of the curves, and every curve carries an intersection
point
(`TauCeti.LowDimTopology.Heegaard.CurveSystem.RegionDecomposition`).

The regions are given by a family of subsets `R r` of `Σ`, one for each region of `H`. We ask that
`d.IsRegionDrawing o R`: every `R r` is preconnected and disjoint from the curves, and every arc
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

* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDrawing.exists_domainBoundary_eq_of_d_eq`: the
  degrees of a singular `2`-chain bounded by arcs form, up to a common sign,
  a domain with the same boundary.
* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDrawing.mem_range_domainBoundary`: a cycle of
  `α ∪ β` that is null-homologous in the surface is the boundary of a domain.
* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDrawing.curveHomologyMap_injective`: if the
  boundaries of domains are null-homologous in the surface and every curve carries an intersection
  point, curve homology embeds in the first homology of the surface modulo the attaching circles.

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

variable [T2Space X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X]

/-- **A drawing of the regions.** The subsets `R r` of the oriented surface `X` realize the regions
of the region system `H` drawn by `d`: they are preconnected and disjoint from the curves, and every
arc has an oriented chart across it with the region on its left on the left and the region on its
right on the right. -/
structure IsRegionDrawing (o : HomologicalOrientation X E 2) (R : Region → Set X) : Prop where
  /-- The regions are preconnected. -/
  isPreconnected (r : Region) : IsPreconnected (R r)
  /-- The regions are disjoint from the `α`-circles. -/
  disjoint_alpha (r : Region) : Disjoint (R r) d.curves.alpha.support
  /-- The regions are disjoint from the `β`-circles. -/
  disjoint_beta (r : Region) : Disjoint (R r) d.curves.beta.support
  /-- Every `α`-arc has its recorded regions on its two sides. -/
  exists_isArcChart_alphaArc (q : Point) :
    ∃ j, IsArcChart o (d.alphaArc q) (R (H.alphaLeft q)) (R (H.alphaRight q)) j
  /-- Every `β`-arc has its recorded regions on its two sides. -/
  exists_isArcChart_betaArc (q : Point) :
    ∃ j, IsArcChart o (d.betaArc q) (R (H.betaLeft q)) (R (H.betaRight q)) j

namespace IsRegionDrawing

variable {d} {o : HomologicalOrientation X E 2} {R : Region → Set X}

private theorem disjoint_range_curveArc (hR : d.IsRegionDrawing o R) (r : Region)
    (a : Point ⊕ Point) : Disjoint (R r) (range (d.curveArc a)) := by
  rcases a with q | q
  · rw [curveArc_inl]
    exact (hR.disjoint_alpha r).mono_right
      (range_subset_iff.2 fun t ↦ CircleSystem.arc_mem_support ..)
  · rw [curveArc_inr]
    exact (hR.disjoint_beta r).mono_right
      (range_subset_iff.2 fun t ↦ CircleSystem.arc_mem_support ..)

/-- **The domain of a chain bounded by arcs.** Let a region system be drawn on an oriented surface
with its regions. There is one sign `κ` for the given drawing and regions, independent of `b` and
`c`, such that every singular `2`-chain `b` whose boundary is the chain drawn by a `1`-chain `c` of
`α ∪ β` has a domain with boundary `c`: its multiplicity in a region is `κ` times the degree of `b`
at the points of the region. -/
theorem exists_domainBoundary_eq_of_d_eq (hR : d.IsRegionDrawing o R)
    (hE : finrank ℝ E = 2) :
    ∃ κ : ℤˣ, ∀ (c : (Point → ℤ) × (Point → ℤ)) (b : ((singularChains ℤ).obj (TopCat.of X)).X 2),
      ((singularChains ℤ).obj (TopCat.of X)).d 2 1 b = d.arcChain c →
        ∃ D : Region → ℤ, H.domainBoundary D = c ∧
          ∀ r, ∀ x ∈ R r, ∃ hb : b ∈ singularRelativeCycles ℤ ({x}ᶜ : Set X) 2,
            o.chainDegree (n := 1) hE x ⟨b, hb⟩ = κ * D r := by
  classical
  have : Finite Point := .of_equiv _ d.pointEquiv.symm
  let := Fintype.ofFinite Point
  obtain ⟨κ, hκ⟩ := o.exists_units_chainDegree_sub_eq_of_isArcChart hE
  refine ⟨κ, fun c b hb ↦ ?_⟩
  rw [d.arcChain_eq_sum_curveArc] at hb
  have hκκ (m : ℤ) : (κ * (κ * m) : ℤ) = m := by
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  have hA : IsClosed (⋃ a, range (d.curveArc a)) :=
    isClosed_iUnion_of_finite fun a ↦ (isCompact_range (d.curveArc a).continuous).isClosed
  have hRA (r : Region) : Disjoint (R r) (⋃ a, range (d.curveArc a)) :=
    disjoint_iUnion_right.2 (hR.disjoint_range_curveArc r)
  have hbA : b ∈ singularRelativeCycles ℤ (⋃ a, range (d.curveArc a)) 2 :=
    mem_singularRelativeCycles_iff.2 (hb ▸ sum_mem fun a _ ↦ zsmul_mem
      (pathChain_mem_singularChainsIn _ fun t ↦ mem_iUnion.2 ⟨a, mem_range_self t⟩) _)
  have hoff {r : Region} {x : X} (hx : x ∈ R r) : b ∈ singularRelativeCycles ℤ ({x}ᶜ : Set X) 2 :=
    singularRelativeCycles_mono (subset_compl_singleton_iff.2 (disjoint_left.1 (hRA r) hx)) 2 hbA
  let D (r : Region) : ℤ := if h : (R r).Nonempty then
    κ * o.chainDegree (n := 1) hE h.some ⟨b, hoff h.some_mem⟩ else 0
  have hD {r : Region} {x : X} (hx : x ∈ R r) :
      o.chainDegree (n := 1) hE x ⟨b, hoff hx⟩ = κ * D r := by
    have h : (R r).Nonempty := ⟨x, hx⟩
    simp only [D, h, ↓reduceDIte, hκκ]
    exact o.chainDegree_eq_of_isPreconnected (n := 1) hE hA (hR.isPreconnected r) (hRA r) hbA hx
      h.some_mem
  -- The degree jumps by the coefficient of an arc, up to the sign `κ`, across the arc.
  have hjump {a r r' j} (hj : IsArcChart o (d.curveArc a) (R r) (R r') j) :
      D r - D r' = Sum.elim c.1 c.2 a := by
    have hl : j (Complex.I / 2) ∈ R r := hj.apply_mem_left (by norm_num)
    have hr : j (-(Complex.I / 2)) ∈ R r' := hj.apply_mem_right (by norm_num)
    obtain ⟨t₀, ht₀, ht₁, hjt⟩ := hj.exists_apply_zero_eq
    have hsimple (a' t t') (ht : d.curveArc a t = j 0) (ht' : d.curveArc a' t' = j 0) :
        a' = a ∧ t' = t := by
      obtain ⟨-, rfl⟩ := (d.curveArc_eq_curveArc_iff ht₀ ht₁).1 (ht.trans hjt)
      exact (d.curveArc_eq_curveArc_iff ht₀ ht₁).1 (ht'.trans hjt)
    have h := hκ d.curveArc _ b hb a _ _ j hj (hR.disjoint_range_curveArc r)
      (hR.disjoint_range_curveArc r') hsimple (hoff hl) (hoff hr)
    rw [hD hl, hD hr, ← mul_sub] at h
    rw [← hκκ (D r - D r'), h, hκκ]
  refine ⟨D, Prod.ext (funext fun q ↦ ?_) (funext fun q ↦ ?_), fun r x hx ↦ ⟨hoff hx, hD hx⟩⟩
  · obtain ⟨j, hj⟩ := hR.exists_isArcChart_alphaArc q
    simpa using hjump (a := .inl q) (j := j) (by simpa using hj)
  · obtain ⟨j, hj⟩ := hR.exists_isArcChart_betaArc q
    simpa using hjump (a := .inr q) (j := j) (by simpa using hj)

/-- **Null-homologous cycles bound domains.** Let a region system be drawn on an oriented surface
with its regions. If a `1`-cycle of `α ∪ β` is null-homologous in the surface, then it is the
boundary of a domain. -/
theorem mem_range_domainBoundary (hR : d.IsRegionDrawing o R) (hE : finrank ℝ E = 2)
    {c : H.arcCycles} (hc : d.arcClass c = 0) : c.val ∈ H.domainBoundary.range := by
  rw [arcClass_apply, EmbeddingLike.map_eq_zero_iff, H₁.mk_eq_zero_iff] at hc
  obtain ⟨b, hb⟩ := hc
  obtain ⟨κ, hκ⟩ := hR.exists_domainBoundary_eq_of_d_eq hE
  obtain ⟨D, hD, -⟩ := hκ c.val b hb
  exact ⟨D, hD⟩

/-- **Curve homology embeds in the first homology of the surface modulo the attaching circles.** Let
a region system be drawn on an oriented surface with its regions. If the boundaries of domains are
null-homologous in the surface, and every `α`- and every `β`-curve carries an intersection point,
then `CurveHomology → H₁(X; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩` is injective. -/
theorem curveHomologyMap_injective (hR : d.IsRegionDrawing o R) (hE : finrank ℝ E = 2)
    (hD : ∀ D : Region → ℤ, d.arcClass ⟨_, H.domainBoundary_mem_arcCycles D⟩ = 0)
    (hα : Function.Surjective H.alpha) (hβ : Function.Surjective H.beta) :
    Function.Injective (d.curveHomologyMap hD) :=
  d.curveHomologyMap_injective hD hα hβ fun _ ↦ hR.mem_range_domainBoundary hE

end IsRegionDrawing

end Drawing

end HeegaardRegionSystem

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.LowDimTopology.Heegaard.CurveHomology
public import TauCeti.LowDimTopology.Heegaard.CurveSystem.ArcChain

/-!
# Curve homology in the first homology of the surface modulo the attaching circles

Let `(Σ, α, β)` be a Heegaard diagram of a closed `3`-manifold `Y`. The class `ε(x, y)` of two
generators is, by Ozsváth and Szabó's definition, the class in
`H₁(Σ; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩ ≅ H₁(Y; ℤ)` of a `1`-cycle made of paths along the `α`-curves from the
points of `x` to those of `y` and of paths back along the `β`-curves. The incidence data
`TauCeti.HeegaardRegionSystem` of the diagram define `ε(x, y)` in the group `CurveHomology` of
`1`-cycles of `α ∪ β` modulo the boundaries of domains and whole curves. This file maps
`CurveHomology` to the topological group, in any genus.

A `TauCeti.HeegaardRegionSystem.Drawing` of a region system `H` on a space `X` consists of two
systems of circles in `X`, whose intersection points are the points of `H` and follow each other
along the circles as in `H`. Replacing every arc by the path it stands for turns a `1`-cycle of
`α ∪ β` into a singular cycle, with class `d.arcClass c` in `H₁(X; ℤ)`. Whole curves go to
combinations of the `[αᵢ]` and `[βⱼ]`. So if the boundaries of domains are null-homologous in `X`,
the class descends to

  `d.curveHomologyMap : CurveHomology → H₁(X; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩`,

and it sends `ε(x, y)` to the class of the singular `1`-cycle formed by summing *any* paths along
the `α`-circles from `x` to `y` and along the `β`-circles from `y` to `x`, a cycle which may have
several components (`TauCeti.HeegaardRegionSystem.Drawing.curveHomologyMap_epsilon`). If the
boundaries of domains are all the null-homologous cycles of `α ∪ β`, and every curve carries an
intersection point, the map is injective
(`TauCeti.HeegaardRegionSystem.Drawing.curveHomologyMap_injective`). It need not be onto: its image
consists of the classes carried by `α ∪ β`.

A drawing says nothing about the regions of `H`, so the two conditions on the boundaries of domains
are hypotheses of these theorems: `d.arcClass` vanishes on the boundary of every domain, and every
cycle of `α ∪ β` in the kernel of `d.arcClass` is the boundary of a domain. The second one holds
when the regions of `H` are realized by subsets of an oriented surface that lie on the recorded
sides of the arcs (`TauCeti.HeegaardRegionSystem.Drawing.IsRegionDrawing.mem_range_domainBoundary`).
The first one holds when moreover the surface is compact, these subsets are the components of the
complement of `α ∪ β`, and every curve carries an intersection point
(`TauCeti.LowDimTopology.Heegaard.CurveSystem.RegionDecomposition`). For the genus-one diagrams of
lens spaces the two conditions are proved directly in
`TauCeti.LowDimTopology.Heegaard.LensSpace.Drawing`. The composite with
`H₁(Σ; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩ ≅ H₁(Y; ℤ)` for a Heegaard splitting of `Y` is in
`TauCeti.LowDimTopology.Heegaard.AttachingCurve.CurveHomology`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.Drawing`: a drawing of the curves of a region system on a space.
* `TauCeti.HeegaardRegionSystem.Drawing.alphaArc`, `TauCeti.HeegaardRegionSystem.Drawing.betaArc`
  and `TauCeti.HeegaardRegionSystem.Drawing.curveArc`: the arcs of a drawing, along the `α`-circles,
  along the `β`-circles, and of both families together.
* `TauCeti.HeegaardRegionSystem.Drawing.arcClass`: the class in `H₁(X; ℤ)` of a cycle of `α ∪ β`.
* `TauCeti.HeegaardRegionSystem.Drawing.curveHomologyMap`: the homomorphism from `CurveHomology` to
  `H₁(X; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩`.

## Main results

* `TauCeti.HeegaardRegionSystem.Drawing.curveArc_eq_curveArc_iff`: the interiors of the arcs of both
  families are disjoint and embedded.
* `TauCeti.HeegaardRegionSystem.Drawing.iUnion_range_curveArc`: the arcs cover the circles if every
  circle carries an intersection point.
* `TauCeti.HeegaardRegionSystem.Drawing.arcClass_eq_sum`: the class of a combination of whole
  curves.
* `TauCeti.HeegaardRegionSystem.Drawing.arcClass_eq_zero_iff_mem_ker`: such a combination is
  null-homologous exactly when its coefficients are a relation between the classes of the circles.
* `TauCeti.HeegaardRegionSystem.Drawing.curveHomologyMap_injective`: injectivity.
* `TauCeti.HeegaardRegionSystem.Drawing.curveHomologyMap_epsilon`: the class `ε(x, y)` is
  represented by paths along the `α`-circles followed by paths along the `β`-circles.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (Definition 2.11 of `ε(x, y)`).
-/

public section

noncomputable section

open CategoryTheory ContinuousMap Set TauCeti.HurewiczOne

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}

/-- A **drawing** of the curves of a region system `H` on a space `X`: two systems of circles of
`X`, parametrized by continuous maps of `ℝ / pℤ`, whose intersection points are identified with the
points of `H`, so that the labels of `H` are the circles through a point and the successors of `H`
are the next intersection points along the circles. The regions of `H` are not part of the
drawing. -/
structure Drawing (H : HeegaardRegionSystem n Point Region Basepoint) (p : ℝ) [Fact (0 < p)]
    (X : Type) [TopologicalSpace X] where
  /-- The two systems of circles. -/
  curves : HeegaardCurveSystem n (AddCircle p) X
  /-- The `α`-circles are parametrized by continuous maps. -/
  continuous_alpha (i : Fin n) : Continuous (curves.alpha.curve i)
  /-- The `β`-circles are parametrized by continuous maps. -/
  continuous_beta (j : Fin n) : Continuous (curves.beta.curve j)
  /-- The points of the region system are the intersection points of the circles. -/
  pointEquiv : Point ≃ curves.intersectionPoints
  /-- The `α`-label of a point is the `α`-circle through it. -/
  alpha_pointEquiv (q : Point) :
    curves.toHeegaardIntersectionSystem.alpha (pointEquiv q) = H.alpha q
  /-- The `β`-label of a point is the `β`-circle through it. -/
  beta_pointEquiv (q : Point) :
    curves.toHeegaardIntersectionSystem.beta (pointEquiv q) = H.beta q
  /-- The successor along an `α`-curve is the next intersection point along the `α`-circle. -/
  pointEquiv_alphaNext (q : Point) : pointEquiv (H.alphaNext q) = curves.alphaNext (pointEquiv q)
  /-- The successor along a `β`-curve is the next intersection point along the `β`-circle. -/
  pointEquiv_betaNext (q : Point) : pointEquiv (H.betaNext q) = curves.betaNext (pointEquiv q)

namespace Drawing

attribute [simp] alpha_pointEquiv beta_pointEquiv

variable {H : HeegaardRegionSystem n Point Region Basepoint} {p : ℝ} [Fact (0 < p)] {X : Type}
  [TopologicalSpace X] (d : H.Drawing p X)

/-! ### The arcs of a drawing -/

/-- The arc of the drawing along the `α`-circle from the point `q` to the next one. -/
abbrev alphaArc (q : Point) : C(unitInterval, X) :=
  d.curves.alpha.arc d.continuous_alpha d.curves.intersectionPoints_subset_support_alpha
    (d.pointEquiv q)

/-- The arc of the drawing along the `β`-circle from the point `q` to the next one. -/
abbrev betaArc (q : Point) : C(unitInterval, X) :=
  d.curves.beta.arc d.continuous_beta d.curves.intersectionPoints_subset_support_beta
    (d.pointEquiv q)

/-- The arcs of both families: `.inl q` is the `α`-arc and `.inr q` the `β`-arc starting at `q`. -/
def curveArc : Point ⊕ Point → C(unitInterval, X) :=
  Sum.elim d.alphaArc d.betaArc

@[simp]
theorem curveArc_inl (q : Point) : d.curveArc (.inl q) = d.alphaArc q :=
  (rfl)

@[simp]
theorem curveArc_inr (q : Point) : d.curveArc (.inr q) = d.betaArc q :=
  (rfl)

/-- **The arcs of a drawing do not overlap.** An interior point of an arc of either family lies on
no other arc of the two families, and the arc passes through it only once. -/
theorem curveArc_eq_curveArc_iff {a a' : Point ⊕ Point} {t t' : unitInterval} (ht₀ : 0 < t)
    (ht₁ : t < 1) : d.curveArc a' t' = d.curveArc a t ↔ a' = a ∧ t' = t := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rcases a with q | q <;> rcases a' with q' | q' <;>
    simp only [curveArc_inl, curveArc_inr] at h
  · obtain ⟨hq, rfl⟩ := (CircleSystem.arc_eq_arc_iff _ _ _ ht₀ ht₁).1 h
    exact ⟨congrArg _ (d.pointEquiv.injective hq), rfl⟩
  · exact (CircleSystem.arc_notMem _ d.continuous_alpha
      d.curves.intersectionPoints_subset_support_alpha _ ht₀ ht₁
      (d.curves.mem_intersectionPoints.2
        ⟨CircleSystem.arc_mem_support .., h ▸ CircleSystem.arc_mem_support ..⟩)).elim
  · exact (CircleSystem.arc_notMem _ d.continuous_beta
      d.curves.intersectionPoints_subset_support_beta _ ht₀ ht₁
      (d.curves.mem_intersectionPoints.2
        ⟨h ▸ CircleSystem.arc_mem_support .., CircleSystem.arc_mem_support ..⟩)).elim
  · obtain ⟨hq, rfl⟩ := (CircleSystem.arc_eq_arc_iff _ _ _ ht₀ ht₁).1 h
    exact ⟨congrArg _ (d.pointEquiv.injective hq), rfl⟩

/-! ### The class of a cycle of arcs -/

/-- The class `[αᵢ]` in `H₁(X; ℤ)` of the `i`-th `α`-circle of a drawing. -/
abbrev alphaClass (i : Fin n) : ((singularChains ℤ).obj (TopCat.of X)).homology 1 :=
  d.curves.alpha.circuitClass d.continuous_alpha i

/-- The class `[βⱼ]` in `H₁(X; ℤ)` of the `j`-th `β`-circle of a drawing. -/
abbrev betaClass (j : Fin n) : ((singularChains ℤ).obj (TopCat.of X)).homology 1 :=
  d.curves.beta.circuitClass d.continuous_beta j

/-- The singular `1`-chain on `X` drawn by a `1`-chain of `α ∪ β`: every arc is replaced by the path
along its circle between consecutive intersection points. -/
def arcChain : (Point → ℤ) × (Point → ℤ) →+ ((singularChains ℤ).obj (TopCat.of X)).X 1 :=
  ((d.curves.alpha.arcChain d.continuous_alpha
      d.curves.intersectionPoints_subset_support_alpha).comp
      (AddEquiv.arrowCongr d.pointEquiv (AddEquiv.refl ℤ)).toAddMonoidHom).coprod
    ((d.curves.beta.arcChain d.continuous_beta d.curves.intersectionPoints_subset_support_beta).comp
      (AddEquiv.arrowCongr d.pointEquiv (AddEquiv.refl ℤ)).toAddMonoidHom)

/-- The chain drawn by `c` is the sum of the arc chains of its `α`-part and of its `β`-part. -/
theorem arcChain_apply (c : (Point → ℤ) × (Point → ℤ)) :
    d.arcChain c =
      d.curves.alpha.arcChain d.continuous_alpha d.curves.intersectionPoints_subset_support_alpha
        (c.1 ∘ d.pointEquiv.symm) +
        d.curves.beta.arcChain d.continuous_beta d.curves.intersectionPoints_subset_support_beta
          (c.2 ∘ d.pointEquiv.symm) := by
  have h (f : Point → ℤ) :
      AddEquiv.arrowCongr d.pointEquiv (AddEquiv.refl ℤ) f = f ∘ d.pointEquiv.symm := by
    ext q
    rw [AddEquiv.arrowCongr_apply, AddEquiv.refl_apply, Function.comp_apply]
  simp only [arcChain, AddMonoidHom.coprod_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, h]

/-- The chain drawn by `c` is the sum of the arcs of both families with the coefficients of `c`. -/
theorem arcChain_eq_sum_curveArc [Fintype Point] (c : (Point → ℤ) × (Point → ℤ)) :
    d.arcChain c =
      ∑ a, Sum.elim c.1 c.2 a • pathChain ℤ (X := TopCat.of X) (d.curveArc a) := by
  let := Fintype.ofEquiv Point d.pointEquiv
  rw [arcChain_apply, CircleSystem.arcChain_apply, CircleSystem.arcChain_apply,
    Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Fintype.sum_equiv d.pointEquiv.symm _ _ fun x ↦ by simp [alphaArc])
    (Fintype.sum_equiv d.pointEquiv.symm _ _ fun x ↦ by simp [betaArc])

/-- The intersection point before a given one on its `α`-circle is its predecessor in the region
system. -/
theorem pointEquiv_symm_alphaNext_symm (x : d.curves.intersectionPoints) :
    d.pointEquiv.symm (d.curves.alphaNext.symm x) = H.alphaNext.symm (d.pointEquiv.symm x) :=
  ((Function.Semiconj.inverse_left d.pointEquiv_alphaNext d.pointEquiv.left_inv
    d.pointEquiv.right_inv).inverses_right d.curves.alphaNext.right_inv H.alphaNext.left_inv).eq x

/-- The intersection point before a given one on its `β`-circle is its predecessor in the region
system. -/
theorem pointEquiv_symm_betaNext_symm (x : d.curves.intersectionPoints) :
    d.pointEquiv.symm (d.curves.betaNext.symm x) = H.betaNext.symm (d.pointEquiv.symm x) :=
  ((Function.Semiconj.inverse_left d.pointEquiv_betaNext d.pointEquiv.left_inv
    d.pointEquiv.right_inv).inverses_right d.curves.betaNext.right_inv H.betaNext.left_inv).eq x

/-- The chain drawn by a cycle of `α ∪ β` is a singular cycle. -/
theorem arcChain_mem_cycles₁ {c : (Point → ℤ) × (Point → ℤ)} (hcyc : c ∈ H.arcCycles) :
    d.arcChain c ∈ cycles₁ ℤ (TopCat.of X) := by
  let := Fintype.ofFinite d.curves.intersectionPoints
  refine mem_cycles₁ ?_
  rw [arcChain_apply, map_add, CircleSystem.singularChains_d_arcChain,
    CircleSystem.singularChains_d_arcChain, ← Finset.sum_add_distrib, ← d.curves.alphaNext_def,
    ← d.curves.betaNext_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have h := congrFun (mem_arcCycles_iff.1 hcyc) (d.pointEquiv.symm x)
  simp only [Pi.add_apply, alphaArcBoundary_apply, betaArcBoundary_apply, Pi.zero_apply,
    ← pointEquiv_symm_alphaNext_symm, ← pointEquiv_symm_betaNext_symm] at h
  rw [← add_zsmul]
  exact (congrArg (· • _) h).trans (zero_zsmul _)

/-- The class in `H₁(X; ℤ)` of a cycle of `α ∪ β`. -/
def arcClass : H.arcCycles →+ ((singularChains ℤ).obj (TopCat.of X)).homology 1 :=
  ((H₁AddEquivHomology ℤ (TopCat.of X)).toAddMonoidHom.comp H₁.mk).comp
    ((d.arcChain.comp H.arcCycles.subtype).codRestrict (cycles₁ ℤ (TopCat.of X)).toAddSubgroup
      fun c ↦ d.arcChain_mem_cycles₁ c.property)

/-- The class of a cycle of `α ∪ β` is the class of the singular cycle it draws. -/
theorem arcClass_apply (c : H.arcCycles) :
    d.arcClass c =
      H₁AddEquivHomology ℤ (TopCat.of X) (H₁.mk ⟨_, d.arcChain_mem_cycles₁ c.property⟩) :=
  (rfl)

/-- The class of a cycle whose `α`-part and `β`-part differ from chains `u` and `v` by singular
cycles is the sum of the classes of these cycles and of `u + v`. -/
private theorem arcClass_eq_add {c : H.arcCycles} {u v : ((singularChains ℤ).obj (TopCat.of X)).X 1}
    (hu : d.curves.alpha.arcChain d.continuous_alpha
      d.curves.intersectionPoints_subset_support_alpha (c.val.1 ∘ d.pointEquiv.symm) - u ∈
        cycles₁ ℤ (TopCat.of X))
    (hv : d.curves.beta.arcChain d.continuous_beta
      d.curves.intersectionPoints_subset_support_beta (c.val.2 ∘ d.pointEquiv.symm) - v ∈
        cycles₁ ℤ (TopCat.of X)) :
    ∃ h : u + v ∈ cycles₁ ℤ (TopCat.of X), d.arcClass c =
      H₁AddEquivHomology ℤ (TopCat.of X) (H₁.mk ⟨_, hu⟩) +
        H₁AddEquivHomology ℤ (TopCat.of X) (H₁.mk ⟨_, hv⟩) +
        H₁AddEquivHomology ℤ (TopCat.of X) (H₁.mk ⟨_, h⟩) := by
  have h : u + v ∈ cycles₁ ℤ (TopCat.of X) := by
    have := sub_mem (sub_mem (d.arcChain_mem_cycles₁ c.property) hu) hv
    rw [arcChain_apply] at this
    convert this using 1
    abel
  refine ⟨h, ?_⟩
  rw [arcClass_apply, ← map_add, ← map_add, ← map_add, ← map_add]
  refine congrArg _ (congrArg _ (Subtype.ext ?_))
  refine (d.arcChain_apply c).trans ?_
  simp only [Submodule.coe_add]
  abel

/-! ### Whole curves -/

/-- The `α`-circle through an intersection point is the `α`-label of the corresponding point. -/
theorem index_alpha_eq (x : d.curves.intersectionPoints) :
    d.curves.alpha.index ⟨x, d.curves.intersectionPoints_subset_support_alpha x.property⟩ =
      H.alpha (d.pointEquiv.symm x) := by
  rw [← d.alpha_pointEquiv, Equiv.apply_symm_apply, CircleSystem.index_eq_iff,
    ← HeegaardCurveSystem.toHeegaardIntersectionSystem_alpha_eq_iff]

/-- The `β`-circle through an intersection point is the `β`-label of the corresponding point. -/
theorem index_beta_eq (x : d.curves.intersectionPoints) :
    d.curves.beta.index ⟨x, d.curves.intersectionPoints_subset_support_beta x.property⟩ =
      H.beta (d.pointEquiv.symm x) := by
  rw [← d.beta_pointEquiv, Equiv.apply_symm_apply, CircleSystem.index_eq_iff,
    ← HeegaardCurveSystem.toHeegaardIntersectionSystem_beta_eq_iff]

/-- If every `α`-curve of the region system carries a point, then every `α`-circle of a drawing
carries an intersection point. -/
theorem nonempty_markedParams_alpha (hα : Function.Surjective H.alpha) (i : Fin n) :
    (d.curves.alpha.markedParams d.curves.intersectionPoints i).Nonempty := by
  obtain ⟨q, rfl⟩ := hα i
  obtain ⟨θ, hθ⟩ := d.curves.toHeegaardIntersectionSystem_alpha_eq_iff.1 (d.alpha_pointEquiv q)
  exact ⟨θ, CircleSystem.mem_markedParams _ |>.2 (hθ ▸ (d.pointEquiv q).property)⟩

/-- If every `β`-curve of the region system carries a point, then every `β`-circle of a drawing
carries an intersection point. -/
theorem nonempty_markedParams_beta (hβ : Function.Surjective H.beta) (j : Fin n) :
    (d.curves.beta.markedParams d.curves.intersectionPoints j).Nonempty := by
  obtain ⟨q, rfl⟩ := hβ j
  obtain ⟨θ, hθ⟩ := d.curves.toHeegaardIntersectionSystem_beta_eq_iff.1 (d.beta_pointEquiv q)
  exact ⟨θ, CircleSystem.mem_markedParams _ |>.2 (hθ ▸ (d.pointEquiv q).property)⟩

/-- If every `α`-curve and every `β`-curve carries an intersection point, the arcs of both families
make up all of the circles. -/
theorem iUnion_range_curveArc (hα : Function.Surjective H.alpha)
    (hβ : Function.Surjective H.beta) :
    ⋃ a, range (d.curveArc a) = d.curves.alpha.support ∪ d.curves.beta.support := by
  rw [← CircleSystem.iUnion_range_arc _ d.continuous_alpha
      d.curves.intersectionPoints_subset_support_alpha (d.nonempty_markedParams_alpha hα),
    ← CircleSystem.iUnion_range_arc _ d.continuous_beta
      d.curves.intersectionPoints_subset_support_beta (d.nonempty_markedParams_beta hβ),
    iUnion_sum, ← d.pointEquiv.surjective.iUnion_comp, ← d.pointEquiv.surjective.iUnion_comp]
  simp only [curveArc_inl, curveArc_inr]

/-- **The class of a combination of whole curves.** If every `α`-curve and every `β`-curve carries
an intersection point, the cycle `∑ aᵢ αᵢ + ∑ bⱼ βⱼ` of `α ∪ β` has class
`∑ aᵢ [αᵢ] + ∑ bⱼ [βⱼ]`. -/
theorem arcClass_eq_sum (hα : Function.Surjective H.alpha) (hβ : Function.Surjective H.beta)
    {c : H.arcCycles} {a b : Fin n → ℤ} (ha : ∀ q, c.val.1 q = a (H.alpha q))
    (hb : ∀ q, c.val.2 q = b (H.beta q)) :
    d.arcClass c = ∑ i, a i • d.alphaClass i + ∑ j, b j • d.betaClass j := by
  rw [← CircleSystem.H₁AddEquivHomology_mk_arcChain _ d.continuous_alpha _
      (d.nonempty_markedParams_alpha hα) (c := c.val.1 ∘ d.pointEquiv.symm) (fun x ↦ by
        rw [Function.comp_apply, ha, d.index_alpha_eq]),
    ← CircleSystem.H₁AddEquivHomology_mk_arcChain _ d.continuous_beta _
      (d.nonempty_markedParams_beta hβ) (c := c.val.2 ∘ d.pointEquiv.symm) (fun x ↦ by
        rw [Function.comp_apply, hb, d.index_beta_eq]), arcClass_apply, ← map_add, ← map_add]
  exact congrArg _ (congrArg _ (Subtype.ext (d.arcChain_apply c)))

/-- **Null-homologous combinations of whole curves.** If every `α`-curve and every `β`-curve carries
an intersection point, the cycle `∑ aᵢ αᵢ + ∑ bⱼ βⱼ` of `α ∪ β` is null-homologous exactly when
`(a, b)` is a relation `∑ aᵢ [αᵢ] + ∑ bⱼ [βⱼ] = 0` between the classes of the circles. -/
theorem arcClass_eq_zero_iff_mem_ker (hα : Function.Surjective H.alpha)
    (hβ : Function.Surjective H.beta) {a b : Fin n → ℤ} {c : H.arcCycles}
    (hc : c.val = (a ∘ H.alpha, b ∘ H.beta)) :
    d.arcClass c = 0 ↔ (a, b) ∈ LinearMap.ker
      ((Fintype.linearCombination ℤ d.alphaClass).coprod
        (Fintype.linearCombination ℤ d.betaClass)) := by
  rw [d.arcClass_eq_sum hα hβ (fun q ↦ congrFun (congrArg Prod.fst hc) q)
    (fun q ↦ congrFun (congrArg Prod.snd hc) q), LinearMap.mem_ker, LinearMap.coprod_apply,
    Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  -- `Fintype.linearCombination` uses the `ℤ`-module structure of homology and `arcClass_eq_sum` the
  -- integer multiples of the additive group: the two actions agree only propositionally.
  congr! 2 <;> exact Finset.sum_congr rfl fun _ _ ↦ (int_smul_eq_zsmul _ _ _).symm

/-- The subgroup `⟨[αᵢ], [βⱼ]⟩` of `H₁(X; ℤ)` generated by the classes of the circles of a
drawing. -/
abbrev circuitSpan : Submodule ℤ (((singularChains ℤ).obj (TopCat.of X)).homology 1) :=
  Submodule.span ℤ (range d.alphaClass ∪ range d.betaClass)

private theorem closure_alpha_le :
    AddSubgroup.closure (range d.alphaClass) ≤ d.circuitSpan.toAddSubgroup :=
  (AddSubgroup.closure_le _).2 (subset_union_left.trans Submodule.subset_span)

private theorem closure_beta_le :
    AddSubgroup.closure (range d.betaClass) ≤ d.circuitSpan.toAddSubgroup :=
  (AddSubgroup.closure_le _).2 (subset_union_right.trans Submodule.subset_span)

/-- The class of a combination of whole curves lies in the span of the classes of the circles. Here
curves without intersection points are allowed. -/
theorem arcClass_mem_circuitSpan {c : H.arcCycles} (hcurve : c.val ∈ H.curveCycles) :
    d.arcClass c ∈ d.circuitSpan := by
  classical
  obtain ⟨hu, hu'⟩ := d.curves.alpha.exists_arcChain_comp_symm_sub_sum_pathChain d.continuous_alpha
    d.curves.intersectionPoints_subset_support_alpha d.pointEquiv H.alphaNext
    (d.curves.alphaNext_def ▸ d.pointEquiv_alphaNext)
    (κ := Empty) (c := c.val.1) nofun (θ := nofun) (φ := nofun) (u := nofun) (v := nofun) nofun
    nofun nofun (fun q ↦ by simpa using congrFun (mem_curveCycles_iff.1 hcurve).1 q)
    d.closure_alpha_le
  obtain ⟨hv, hv'⟩ := d.curves.beta.exists_arcChain_comp_symm_sub_sum_pathChain d.continuous_beta
    d.curves.intersectionPoints_subset_support_beta d.pointEquiv H.betaNext
    (d.curves.betaNext_def ▸ d.pointEquiv_betaNext)
    (κ := Empty) (c := c.val.2) nofun (θ := nofun) (φ := nofun) (u := nofun) (v := nofun) nofun
    nofun nofun (fun q ↦ by simpa using congrFun (mem_curveCycles_iff.1 hcurve).2 q)
    d.closure_beta_le
  obtain ⟨h, hcl⟩ := d.arcClass_eq_add hu hv
  have h0 : H₁AddEquivHomology ℤ (TopCat.of X) (H₁.mk ⟨_, h⟩) = 0 := by
    rw [← map_zero (H₁AddEquivHomology ℤ (TopCat.of X)), ← map_zero H₁.mk]
    exact congrArg _ (congrArg _ (Subtype.ext (by simp)))
  rw [hcl, h0, add_zero]
  exact add_mem hu' hv'

/-! ### The map out of curve homology -/

section CurveHomologyMap

variable (hD : ∀ D : Region → ℤ, d.arcClass ⟨_, H.domainBoundary_mem_arcCycles D⟩ = 0)

/-- **Curve homology in the first homology of the surface modulo the attaching circles.** If the
boundaries of domains are null-homologous in `X`, the class of a cycle of `α ∪ β` in `H₁(X; ℤ)`
induces a homomorphism `CurveHomology → H₁(X; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩`. -/
def curveHomologyMap :
    H.CurveHomology →+ ((singularChains ℤ).obj (TopCat.of X)).homology 1 ⧸ d.circuitSpan :=
  CurveHomology.lift H (d.circuitSpan.mkQ.toAddMonoidHom.comp d.arcClass) fun c hc ↦ by
    obtain ⟨D, hcD⟩ := mem_arcRelations_iff.1 hc
    have hsub : c = (c - ⟨_, H.domainBoundary_mem_arcCycles D⟩) +
        ⟨_, H.domainBoundary_mem_arcCycles D⟩ := (sub_add_cancel _ _).symm
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [hsub, map_add, hD, add_zero]
    exact d.arcClass_mem_circuitSpan hcD

/-- The class of a cycle of `α ∪ β` goes to the class of the singular cycle it draws. -/
@[simp]
theorem curveHomologyMap_mk (c : H.arcCycles) :
    d.curveHomologyMap hD (CurveHomology.mk H c) = Submodule.Quotient.mk (d.arcClass c) := by
  rw [curveHomologyMap, CurveHomology.lift_mk, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply]

/-- **Curve homology embeds in the first homology of the surface modulo the attaching circles.**
Suppose that the boundaries of domains are exactly the cycles of `α ∪ β` that are null-homologous in
`X`, and that every `α`- and every `β`-curve carries an intersection point, as is the case when the
diagram has a generator. Then `CurveHomology → H₁(X; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩` is injective. -/
theorem curveHomologyMap_injective (hα : Function.Surjective H.alpha)
    (hβ : Function.Surjective H.beta)
    (hker : ∀ c : H.arcCycles, d.arcClass c = 0 → c.val ∈ H.domainBoundary.range) :
    Function.Injective (d.curveHomologyMap hD) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  obtain ⟨c, rfl⟩ := CurveHomology.mk_surjective H ξ
  rw [curveHomologyMap_mk, Submodule.Quotient.mk_eq_zero, circuitSpan, Submodule.span_union,
    Submodule.mem_sup] at hξ
  obtain ⟨_, hy, _, hz, hyz⟩ := hξ
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hz
  -- The combination of whole curves with the same class as `c`.
  have he : ((fun q ↦ a (H.alpha q), fun q ↦ b (H.beta q)) : (Point → ℤ) × (Point → ℤ)) ∈
      H.curveCycles := mem_curveCycles_iff_exists.2 ⟨⟨a, fun _ ↦ rfl⟩, b, fun _ ↦ rfl⟩
  let e : H.arcCycles := ⟨_, H.arcRelations_le_arcCycles (H.curveCycles_le_arcRelations he)⟩
  have hce : d.arcClass (c - e) = 0 := by
    rw [map_sub, d.arcClass_eq_sum hα hβ (c := e) (a := a) (b := b) (fun _ ↦ rfl) (fun _ ↦ rfl),
      sub_eq_zero]
    exact hyz.symm.trans (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ ↦ int_smul_eq_zsmul _ _ _)
      (Finset.sum_congr rfl fun _ _ ↦ int_smul_eq_zsmul _ _ _))
  obtain ⟨D, hcD⟩ := hker _ hce
  rw [CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff]
  exact ⟨D, by rw [hcD]; simpa using he⟩

/-- **The class `ε(x, y)` is the class of paths along `α` from `x` to `y` and along `β` from `y` to
`x`.** For generators `x` and `y` let `γ i` be a path in the `i`-th `α`-circle from the point of `x`
to the point of `y` on it, and `δ j` a path in the `j`-th `β`-circle from the point of `y` to the
point of `x` on it. The sum of these paths is a singular cycle of `X`, possibly with several
components, and its class modulo `⟨[αᵢ], [βⱼ]⟩` is the image of `ε(x, y)`, whichever paths are
chosen. -/
theorem curveHomologyMap_epsilon (x y : H.Generator) {θ θ' η η' : Fin n → AddCircle p}
    (hθ : ∀ i, d.curves.alpha.curve i (θ i) = d.pointEquiv (H.point x i))
    (hθ' : ∀ i, d.curves.alpha.curve i (θ' i) = d.pointEquiv (H.point y i))
    (hη : ∀ j, d.curves.beta.curve j (η j) = d.pointEquiv (H.betaPoint y j))
    (hη' : ∀ j, d.curves.beta.curve j (η' j) = d.pointEquiv (H.betaPoint x j))
    (γ : ∀ i, Path (θ i) (θ' i)) (δ : ∀ j, Path (η j) (η' j)) :
    ∃ h : ∑ i, pathChain ℤ (X := TopCat.of X)
          ((d.curves.alpha.curveMap d.continuous_alpha i).comp (γ i).toContinuousMap) +
        ∑ j, pathChain ℤ (X := TopCat.of X)
          ((d.curves.beta.curveMap d.continuous_beta j).comp (δ j).toContinuousMap) ∈
        cycles₁ ℤ (TopCat.of X),
      d.curveHomologyMap hD (H.epsilon x y) =
        Submodule.Quotient.mk (H₁AddEquivHomology ℤ (TopCat.of X) (H₁.mk ⟨_, h⟩)) := by
  classical
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  have hα : H.alphaArcBoundary c.1 =
      ∑ i, (Pi.single (H.point y i) 1 - Pi.single (H.point x i) 1) := by
    rw [(isConnectingChain_iff.1 hc).1, H.generatorChain_eq_sum_single,
      H.generatorChain_eq_sum_single, Finset.sum_sub_distrib]
  have hβ : H.betaArcBoundary c.2 =
      ∑ j, (Pi.single (H.betaPoint x j) 1 - Pi.single (H.betaPoint y j) 1) := by
    rw [(isConnectingChain_iff.1 hc).2, H.generatorChain_eq_sum_single_betaPoint,
      H.generatorChain_eq_sum_single_betaPoint, Finset.sum_sub_distrib]
  obtain ⟨hu, hu'⟩ := d.curves.alpha.exists_arcChain_comp_symm_sub_sum_pathChain d.continuous_alpha
    d.curves.intersectionPoints_subset_support_alpha d.pointEquiv H.alphaNext
    (d.curves.alphaNext_def ▸ d.pointEquiv_alphaNext)
    (c := c.1) _ hθ hθ' γ (fun q ↦ by simpa using congrFun hα q) d.closure_alpha_le
  obtain ⟨hv, hv'⟩ := d.curves.beta.exists_arcChain_comp_symm_sub_sum_pathChain d.continuous_beta
    d.curves.intersectionPoints_subset_support_beta d.pointEquiv H.betaNext
    (d.curves.betaNext_def ▸ d.pointEquiv_betaNext)
    (c := c.2) _ hη hη' δ (fun q ↦ by simpa using congrFun hβ q) d.closure_beta_le
  obtain ⟨h, hcl⟩ := d.arcClass_eq_add (c := ⟨c, hc.mem_arcCycles⟩) hu hv
  refine ⟨h, ?_⟩
  rw [hc.epsilon_eq, curveHomologyMap_mk, hcl, Submodule.Quotient.eq, add_sub_cancel_right]
  exact add_mem hu' hv'

end CurveHomologyMap

end Drawing

end HeegaardRegionSystem

end TauCeti

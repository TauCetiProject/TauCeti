/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.MapRegion
public import TauCeti.LowDimTopology.Heegaard.MaslovIndex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# The components of `Σ - β` in a Heegaard diagram

In a balanced multipointed Heegaard diagram `(Σ, α, β, z₁, …, z_b)` of a closed `3`-manifold,
each component of `Σ - β`, like each component of `Σ - α`, contains exactly one basepoint:
compressing `Σ` along the `β`-curves gives `b` spheres, one around each basepoint. This file
develops the components of `Σ - β` on the incidence data `TauCeti.HeegaardRegionSystem` and
computes the Maslov index `TauCeti.HeegaardRegionSystem.maslovIndex` of their domains, exactly as
`TauCeti.LowDimTopology.Heegaard.AlphaComponent` does for the components of `Σ - α` with the roles
of the two families of curves exchanged. The domains of the components of `Σ - α` and of `Σ - β`
around a common basepoint differ by a periodic domain, the class of the sphere of an `S¹ × S²`
summand (`TauCeti.LowDimTopology.Heegaard.PointStabilization`).

Two regions lie in the same component (`TauCeti.HeegaardRegionSystem.SameBetaComponent`) when
they are joined by a chain of regions, consecutive ones on the two sides of an `α`-arc. The domain
`B(r₀)` of the component of a region `r₀` (`TauCeti.HeegaardRegionSystem.betaComponentDomain`) has
no `α`-boundary, and its `β`-boundary is a combination of whole `β`-curves, since the regions on
one side of a `β`-curve all lie in the same component. So `B(r₀)` is a domain from every generator
to itself (`TauCeti.HeegaardRegionSystem.isDomainBetween_betaComponentDomain`). Its Maslov index is

`μ(B(r₀)) = χ(C) + k(C)`

(`TauCeti.HeegaardRegionSystem.maslovIndex_betaComponentDomain`), where `χ(C)` is the Euler
characteristic of the component `C` of `Σ` cut along the `β`-curves, assembled from its regions
and its `α`-arcs (`TauCeti.HeegaardRegionSystem.betaComponentEuler`), and `k(C)` is the number of
its boundary circles, a `β`-curve giving two boundary circles when the component lies on both of
its sides (`TauCeti.HeegaardRegionSystem.betaComponentBoundaryCount`). The point measure of
`B(r₀)` at every generator is `k(C) / 2`: the generator has one point on each `β`-curve, and that
point sees two of its four corners in `C` for each side of the curve lying in `C`. When `C` is a
sphere with holes, `μ(B(r₀)) = 2`
(`TauCeti.HeegaardRegionSystem.maslovIndex_betaComponentDomain_eq_two`).

When every region lies in the component of exactly one basepoint, the whole surface is the sum
of the domains `B(zᵢ)` (`TauCeti.HeegaardRegionSystem.sum_betaComponentDomain_basepoint`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.SameBetaComponent`: two regions lie in the same component of
  `Σ - β`.
* `TauCeti.HeegaardRegionSystem.betaComponentDomain`: the domain of the component of `Σ - β`
  containing a region.
* `TauCeti.HeegaardRegionSystem.betaComponentEuler`: the Euler characteristic of that component
  of `Σ` cut along the `β`-curves.
* `TauCeti.HeegaardRegionSystem.betaComponentBoundaryCount`: its number of boundary circles.

## Main results

* `TauCeti.HeegaardRegionSystem.eq_zero_of_alphaBoundary_eq_zero`: when every component of
  `Σ - β` contains a basepoint, a domain with no `α`-boundary and multiplicity zero at the
  basepoints vanishes.
* `TauCeti.HeegaardRegionSystem.isDomainBetween_betaComponentDomain`: the domain of a component
  of `Σ - β` connects every generator to itself.
* `TauCeti.HeegaardRegionSystem.maslovIndex_betaComponentDomain`: its Maslov index is
  `χ(C) + k(C)`, and `TauCeti.HeegaardRegionSystem.maslovIndex_betaComponentDomain_eq_two`: it is
  two when `C` is a sphere with holes.
* `TauCeti.HeegaardRegionSystem.sum_betaComponentDomain_basepoint`: in a balanced diagram the
  domains of the components of the basepoints add up to the whole surface.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3 (multipointed Heegaard diagrams).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §2
  (balanced multipointed diagrams, in which each component of `Σ - α` and of `Σ - β` contains
  exactly one basepoint).
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10**
  (2006), [arXiv:math/0502404](https://arxiv.org/abs/math/0502404), §4, for the index formula
  `μ(D) = e(D) + n_x(D) + n_y(D)`.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

open Finset

section BetaComponent

/-- Two regions lie in the same component of `Σ - β`: they are joined by a chain of regions,
consecutive ones on the two sides of an `α`-arc. -/
def SameBetaComponent (r r' : Region) : Prop :=
  Relation.EqvGen (fun a b => ∃ p, H.alphaLeft p = a ∧ H.alphaRight p = b) r r'

variable {H}

/-- Two regions lie in the same component of `Σ - β` when they are related by the equivalence
relation generated by the two sides of the `α`-arcs. -/
theorem sameBetaComponent_iff {r r' : Region} :
    H.SameBetaComponent r r' ↔
      Relation.EqvGen (fun a b => ∃ p, H.alphaLeft p = a ∧ H.alphaRight p = b) r r' :=
  Iff.rfl

/-- Moving the basepoints, along the identity relabelling of the regions, does not change the
components of `Σ - β`. -/
@[simp]
theorem sameBetaComponent_mapRegion_id_iff {Basepoint' : Type*} (b : Basepoint' → Region)
    {r r' : Region} :
    (H.mapRegion Function.surjective_id b).SameBetaComponent r r' ↔
      H.SameBetaComponent r r' := by
  simp only [sameBetaComponent_iff, Function.id_comp]

/-- Replacing the basepoints does not change the components of `Σ - β`. -/
@[simp]
theorem sameBetaComponent_withBasepoints_iff {B : Type*} (b : B → Region) {r r' : Region} :
    (H.withBasepoints b).SameBetaComponent r r' ↔ H.SameBetaComponent r r' :=
  Iff.rfl

/-- **Elimination principle for components of `Σ - β`.** A function of the regions taking the same
value on the two sides of every `α`-arc takes the same value on two regions of a common
component. -/
theorem SameBetaComponent.apply_eq {α : Sort*} {f : Region → α}
    (hf : ∀ p, f (H.alphaLeft p) = f (H.alphaRight p)) {r r' : Region}
    (h : H.SameBetaComponent r r') : f r = f r' :=
  Relation.eqvGen_le (r' := InvImage Eq f) (fun _ _ ⟨p, ha, hb⟩ => ha ▸ hb ▸ hf p) r r' h

@[refl]
theorem SameBetaComponent.refl (r : Region) : H.SameBetaComponent r r :=
  Relation.EqvGen.refl r

@[symm]
theorem SameBetaComponent.symm {r r' : Region} (h : H.SameBetaComponent r r') :
    H.SameBetaComponent r' r :=
  Relation.EqvGen.symm r r' h

@[trans]
theorem SameBetaComponent.trans {r r' r'' : Region} (h : H.SameBetaComponent r r')
    (h' : H.SameBetaComponent r' r'') : H.SameBetaComponent r r'' :=
  Relation.EqvGen.trans r r' r'' h h'

/-- **Transport of components of `Σ - β`.** A map of regions into another region system `H'`
sending the two sides of every `α`-arc of `H` into a common component of `Σ - β` of `H'` sends
two regions of a common component into a common component. -/
theorem SameBetaComponent.map {n' : ℕ} {Point' Region' Basepoint' : Type*}
    {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} {f : Region → Region'}
    (hf : ∀ p, H'.SameBetaComponent (f (H.alphaLeft p)) (f (H.alphaRight p))) {r r' : Region}
    (h : H.SameBetaComponent r r') : H'.SameBetaComponent (f r) (f r') := by
  rw [sameBetaComponent_iff] at h
  induction h with
  | rel a b hab =>
    obtain ⟨p, rfl, rfl⟩ := hab
    exact hf p
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A domain without `α`-boundary vanishes.** When every component of `Σ - β` contains a
basepoint, a domain with no `α`-boundary and multiplicity zero at the basepoints is zero: it is
constant on each component of `Σ - β`. -/
theorem eq_zero_of_alphaBoundary_eq_zero
    (hcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) {D : Region → ℤ}
    (hz : ∀ z, D (H.basepoint z) = 0) (hD : H.alphaBoundary D = 0) : D = 0 := by
  funext r
  obtain ⟨z, hr⟩ := hcover r
  rw [Pi.zero_apply, ← hz z]
  exact hr.apply_eq fun p => sub_eq_zero.mp (by simpa using congrFun hD p)

variable (H)

/-- The two sides of an `α`-arc lie in the same component of `Σ - β`. -/
theorem sameBetaComponent_alphaLeft_alphaRight (p : Point) :
    H.SameBetaComponent (H.alphaLeft p) (H.alphaRight p) :=
  Relation.EqvGen.rel _ _ ⟨p, rfl, rfl⟩

/-- The regions to the left of consecutive `β`-arcs lie in the same component of `Σ - β`: they
are the two sides of the `α`-arc through the point separating them. -/
theorem sameBetaComponent_betaLeft_betaNext_symm (q : Point) :
    H.SameBetaComponent (H.betaLeft q) (H.betaLeft (H.betaNext.symm q)) := by
  rcases isCrossingCompatible_iff.1 (H.crossingCompatible q) with ⟨h₁, h₂, -, -⟩ | ⟨-, -, h₃, h₄⟩
  · rw [← h₁, ← h₂]
    exact H.sameBetaComponent_alphaLeft_alphaRight _
  · rw [← h₃, ← h₄]
    exact (H.sameBetaComponent_alphaLeft_alphaRight q).symm

/-- The regions to the right of consecutive `β`-arcs lie in the same component of `Σ - β`. -/
theorem sameBetaComponent_betaRight_betaNext_symm (q : Point) :
    H.SameBetaComponent (H.betaRight q) (H.betaRight (H.betaNext.symm q)) := by
  rcases isCrossingCompatible_iff.1 (H.crossingCompatible q) with ⟨-, -, h₃, h₄⟩ | ⟨h₁, h₂, -, -⟩
  · rw [← h₃, ← h₄]
    exact H.sameBetaComponent_alphaLeft_alphaRight q
  · rw [← h₁, ← h₂]
    exact (H.sameBetaComponent_alphaLeft_alphaRight _).symm

/-- The domain `B(r₀)` of the component of `Σ - β` containing the region `r₀`: multiplicity one
on the regions of that component and zero elsewhere. -/
noncomputable def betaComponentDomain (r₀ : Region) : Region → ℤ :=
  {r | H.SameBetaComponent r r₀}.indicator 1

variable {H} {r r' r₀ r₁ : Region}

theorem betaComponentDomain_of_sameBetaComponent (h : H.SameBetaComponent r r₀) :
    H.betaComponentDomain r₀ r = 1 :=
  Set.indicator_of_mem (s := {r | H.SameBetaComponent r r₀}) h _

theorem betaComponentDomain_of_not_sameBetaComponent (h : ¬H.SameBetaComponent r r₀) :
    H.betaComponentDomain r₀ r = 0 :=
  Set.indicator_of_notMem (s := {r | H.SameBetaComponent r r₀}) h _

@[simp]
theorem betaComponentDomain_self (r₀ : Region) : H.betaComponentDomain r₀ r₀ = 1 :=
  betaComponentDomain_of_sameBetaComponent (.refl r₀)

/-- The domain of a component takes the same value at two regions of a common component. -/
theorem betaComponentDomain_eq_of_sameBetaComponent (h : H.SameBetaComponent r r') :
    H.betaComponentDomain r₀ r = H.betaComponentDomain r₀ r' := by
  by_cases hr : H.SameBetaComponent r r₀
  · rw [betaComponentDomain_of_sameBetaComponent hr,
      betaComponentDomain_of_sameBetaComponent (h.symm.trans hr)]
  · rw [betaComponentDomain_of_not_sameBetaComponent hr,
      betaComponentDomain_of_not_sameBetaComponent fun hr' => hr (h.trans hr')]

/-- Regions of a common component have the same component domain. -/
theorem betaComponentDomain_congr (h : H.SameBetaComponent r₀ r₁) :
    H.betaComponentDomain r₀ = H.betaComponentDomain r₁ := by
  ext r
  by_cases hr : H.SameBetaComponent r r₀
  · rw [betaComponentDomain_of_sameBetaComponent hr,
      betaComponentDomain_of_sameBetaComponent (hr.trans h)]
  · rw [betaComponentDomain_of_not_sameBetaComponent hr,
      betaComponentDomain_of_not_sameBetaComponent fun hr' => hr (hr'.trans h.symm)]

/-- Moving the basepoints, along the identity relabelling of the regions, does not change the
domains of the components of `Σ - β`. -/
@[simp]
theorem betaComponentDomain_mapRegion_id {Basepoint' : Type*} (b : Basepoint' → Region)
    (r₀ : Region) :
    (H.mapRegion Function.surjective_id b).betaComponentDomain r₀ =
      H.betaComponentDomain r₀ := by
  simp only [betaComponentDomain, sameBetaComponent_mapRegion_id_iff]

/-- Replacing the basepoints does not change the domains of the components of `Σ - β`. -/
@[simp]
theorem betaComponentDomain_withBasepoints {B : Type*} (b : B → Region) (r₀ : Region) :
    (H.withBasepoints b).betaComponentDomain r₀ = H.betaComponentDomain r₀ :=
  (rfl)

variable (H)

/-- The domain of a component of `Σ - β` has no `α`-boundary. -/
@[simp]
theorem alphaBoundary_betaComponentDomain (r₀ : Region) :
    H.alphaBoundary (H.betaComponentDomain r₀) = 0 := by
  ext p
  rw [alphaBoundary_apply, betaComponentDomain_eq_of_sameBetaComponent
    (H.sameBetaComponent_alphaLeft_alphaRight p), sub_self, Pi.zero_apply]

/-- The `β`-boundary of the domain of a component of `Σ - β` is a combination of whole
`β`-curves. -/
@[simp]
theorem betaArcBoundary_betaBoundary_betaComponentDomain (r₀ : Region) :
    H.betaArcBoundary (H.betaBoundary (H.betaComponentDomain r₀)) = 0 := by
  ext q
  rw [betaArcBoundary_apply, betaBoundary_apply, betaBoundary_apply,
    betaComponentDomain_eq_of_sameBetaComponent (H.sameBetaComponent_betaLeft_betaNext_symm q),
    betaComponentDomain_eq_of_sameBetaComponent (H.sameBetaComponent_betaRight_betaNext_symm q),
    sub_self, Pi.zero_apply]

/-- **The domain of a component of `Σ - β` connects every generator to itself.** -/
theorem isDomainBetween_betaComponentDomain (x : H.Generator) (r₀ : Region) :
    H.IsDomainBetween x x (H.betaComponentDomain r₀) :=
  isDomainBetween_self_iff_arcBoundary_eq_zero.mpr ⟨by simp, by simp⟩

/-- The domain of a component of `Σ - β` takes the same value on one side of any two arcs of a
common `β`-curve, for a choice `side` of a region along each `β`-arc whose values on consecutive
arcs lie in a common component, such as the region to the left or to the right of the arc. -/
theorem betaComponentDomain_side_eq {side : Point → Region}
    (hside : ∀ q, H.SameBetaComponent (side q) (side (H.betaNext.symm q))) {p q : Point}
    (h : H.beta p = H.beta q) (r₀ : Region) :
    H.betaComponentDomain r₀ (side p) = H.betaComponentDomain r₀ (side q) := by
  obtain ⟨a, ha⟩ := (H.betaNext.forall_comp_symm_sub_eq_zero_iff H.betaNext_isCycleOn
    fun p => H.betaComponentDomain r₀ (side p)).mp fun q => by
      rw [betaComponentDomain_eq_of_sameBetaComponent (hside q).symm, sub_self]
  rw [ha, ha, h]

/-- The domain of a component of `Σ - β` takes the same value to the left of any two arcs of a
common `β`-curve. -/
theorem betaComponentDomain_betaLeft_eq {p q : Point} (h : H.beta p = H.beta q) (r₀ : Region) :
    H.betaComponentDomain r₀ (H.betaLeft p) = H.betaComponentDomain r₀ (H.betaLeft q) :=
  H.betaComponentDomain_side_eq H.sameBetaComponent_betaLeft_betaNext_symm h r₀

/-- The domain of a component of `Σ - β` takes the same value to the right of any two arcs of a
common `β`-curve. -/
theorem betaComponentDomain_betaRight_eq {p q : Point} (h : H.beta p = H.beta q) (r₀ : Region) :
    H.betaComponentDomain r₀ (H.betaRight p) = H.betaComponentDomain r₀ (H.betaRight q) :=
  H.betaComponentDomain_side_eq H.sameBetaComponent_betaRight_betaNext_symm h r₀

/-- At every intersection point, the point measure of the domain of a component of `Σ - β` is
half the number of sides of the `β`-curve through it that lie in the component. -/
theorem pointMeasure_betaComponentDomain (r₀ : Region) (p : Point) :
    H.pointMeasure (H.betaComponentDomain r₀) p =
      ((H.betaComponentDomain r₀ (H.betaLeft p) : ℚ) +
        H.betaComponentDomain r₀ (H.betaRight p)) / 2 := by
  rw [pointMeasure_apply_beta,
    ← betaComponentDomain_eq_of_sameBetaComponent
      (H.sameBetaComponent_betaLeft_betaNext_symm p),
    ← betaComponentDomain_eq_of_sameBetaComponent
      (H.sameBetaComponent_betaRight_betaNext_symm p)]
  ring

/-- Read along `α`, the point measure of the domain of a component of `Σ - β` is half the number
of the two `α`-arcs at the point that lie in the component. -/
theorem pointMeasure_betaComponentDomain_alpha (r₀ : Region) (p : Point) :
    H.pointMeasure (H.betaComponentDomain r₀) p =
      ((H.betaComponentDomain r₀ (H.alphaLeft (H.alphaNext.symm p)) : ℚ) +
        H.betaComponentDomain r₀ (H.alphaLeft p)) / 2 := by
  rw [pointMeasure_apply,
    ← betaComponentDomain_eq_of_sameBetaComponent
      (H.sameBetaComponent_alphaLeft_alphaRight (H.alphaNext.symm p)),
    ← betaComponentDomain_eq_of_sameBetaComponent (H.sameBetaComponent_alphaLeft_alphaRight p)]
  ring

variable [Fintype Point]

/-- The total point measure of the domain of a component of `Σ - β` is the number of `α`-arcs
in the component. -/
theorem sum_pointMeasure_betaComponentDomain (r₀ : Region) :
    ∑ p, H.pointMeasure (H.betaComponentDomain r₀) p =
      ∑ p, (H.betaComponentDomain r₀ (H.alphaLeft p) : ℚ) := by
  simp_rw [pointMeasure_betaComponentDomain_alpha, ← sum_div, sum_add_distrib,
    Equiv.sum_comp H.alphaNext.symm fun p => (H.betaComponentDomain r₀ (H.alphaLeft p) : ℚ)]
  ring

/-- The number of boundary circles of the component `C` of `Σ` cut along the `β`-curves that
contains `r₀`: the number of `β`-curves with an arc having the component on its left, plus the
number with an arc having it on its right. A `β`-curve along which the component lies on both
sides counts twice. This counts the boundary circles when every `β`-curve meets the `α`-curves,
as it does in a diagram with a generator. -/
noncomputable def betaComponentBoundaryCount (r₀ : Region) : ℕ :=
  open scoped Classical in
  #{j | ∃ p, H.beta p = j ∧ H.SameBetaComponent (H.betaLeft p) r₀} +
    #{j | ∃ p, H.beta p = j ∧ H.SameBetaComponent (H.betaRight p) r₀}

open scoped Classical in
theorem betaComponentBoundaryCount_def (r₀ : Region) :
    H.betaComponentBoundaryCount r₀ =
      #{j | ∃ p, H.beta p = j ∧ H.SameBetaComponent (H.betaLeft p) r₀} +
        #{j | ∃ p, H.beta p = j ∧ H.SameBetaComponent (H.betaRight p) r₀} :=
  (rfl)

/-- Replacing the basepoints does not change the number of boundary circles of a component of
`Σ` cut along the `β`-curves. -/
@[simp]
theorem betaComponentBoundaryCount_withBasepoints {B : Type*} (b : B → Region) (r₀ : Region) :
    (H.withBasepoints b).betaComponentBoundaryCount r₀ = H.betaComponentBoundaryCount r₀ :=
  (rfl)

/-- The point measure of the domain of a component of `Σ - β` at every generator is half the
number of boundary circles of the component: the generator has one point on each `β`-curve, and
that point sees two of its four corners in the component for each side of the curve lying in the
component. -/
theorem generatorPointMeasure_betaComponentDomain (x : H.Generator) (r₀ : Region) :
    H.generatorPointMeasure x (H.betaComponentDomain r₀) =
      (H.betaComponentBoundaryCount r₀ : ℚ) / 2 := by
  have hxj (i : Fin n) : H.beta (H.point x i) = H.betaEquiv x i := (H.betaEquiv_apply x i).symm
  -- On the curve `β_{σ(i)}` through the point `xᵢ`, a side of `xᵢ` lies in the component exactly
  -- when the same side of some point of that curve does, since `B(r₀)` is constant along each
  -- side of a `β`-curve.
  have hside (side : Point → Region)
      (hc : ∀ q, H.SameBetaComponent (side q) (side (H.betaNext.symm q))) (i : Fin n) :
      H.betaComponentDomain r₀ (side (H.point x i)) =
        {j | ∃ p, H.beta p = j ∧ H.SameBetaComponent (side p) r₀}.indicator 1
          (H.betaEquiv x i) := by
    by_cases h : ∃ p, H.beta p = H.betaEquiv x i ∧ H.SameBetaComponent (side p) r₀
    · obtain ⟨p, hp, hpr⟩ := h
      rw [Set.indicator_of_mem (s := {j | ∃ p, H.beta p = j ∧ H.SameBetaComponent (side p) r₀})
        ⟨p, hp, hpr⟩, H.betaComponentDomain_side_eq hc (q := p) (by rw [hp, hxj]) r₀,
        betaComponentDomain_of_sameBetaComponent hpr, Pi.one_apply]
    · rw [Set.indicator_of_notMem h, betaComponentDomain_of_not_sameBetaComponent fun hx =>
        h ⟨H.point x i, hxj i, hx⟩]
  classical
  -- The points of `x` lie on distinct `β`-curves, one on each, so the sum over the points of `x`
  -- is a sum over the `β`-curves.
  rw [generatorPointMeasure_apply]
  simp only [pointMeasure_betaComponentDomain,
    hside _ H.sameBetaComponent_betaLeft_betaNext_symm,
    hside _ H.sameBetaComponent_betaRight_betaNext_symm]
  rw [Equiv.sum_comp (H.betaEquiv x) fun j =>
    ((({j | ∃ p, H.beta p = j ∧ H.SameBetaComponent (H.betaLeft p) r₀}.indicator 1 j : ℤ) : ℚ) +
      (({j | ∃ p, H.beta p = j ∧ H.SameBetaComponent (H.betaRight p) r₀}.indicator 1 j : ℤ) :
        ℚ)) / 2]
  simp only [betaComponentBoundaryCount, Nat.cast_add, natCast_card_filter, Set.indicator_apply,
    Set.mem_ofPred_eq, Pi.one_apply, ← sum_div, sum_add_distrib]
  push_cast
  -- The two sides differ only in the decidability instances of their conditions.
  congr

variable [Fintype Region]

/-- The Euler characteristic `χ(C)` of the component `C` of `Σ` cut along the `β`-curves that
contains `r₀`, for the Euler characteristics `χ` of the regions: the sum of `χ` over the regions
of the component minus the number of `α`-arcs in it. The arcs and points on the boundary of `C`,
which lies on the `β`-curves, are equal in number and cancel. -/
noncomputable def betaComponentEuler (χ : Region → ℤ) (r₀ : Region) : ℤ :=
  ∑ r, χ r * H.betaComponentDomain r₀ r - ∑ p, H.betaComponentDomain r₀ (H.alphaLeft p)

theorem betaComponentEuler_def (χ : Region → ℤ) (r₀ : Region) :
    H.betaComponentEuler χ r₀ =
      ∑ r, χ r * H.betaComponentDomain r₀ r - ∑ p, H.betaComponentDomain r₀ (H.alphaLeft p) :=
  (rfl)

/-- Replacing the basepoints does not change the Euler characteristic of a component of `Σ` cut
along the `β`-curves. -/
@[simp]
theorem betaComponentEuler_withBasepoints {B : Type*} (b : B → Region) (χ : Region → ℤ)
    (r₀ : Region) :
    (H.withBasepoints b).betaComponentEuler χ r₀ = H.betaComponentEuler χ r₀ :=
  (rfl)

variable [DecidableEq Region]

/-- The Euler measure of the domain of a component of `Σ - β` is the Euler characteristic of the
component of `Σ` cut along the `β`-curves. -/
theorem eulerMeasure_betaComponentDomain (χ : Region → ℤ) (r₀ : Region) :
    H.eulerMeasure χ (H.betaComponentDomain r₀) = H.betaComponentEuler χ r₀ := by
  rw [eulerMeasure_eq_sub_sum_pointMeasure, sum_pointMeasure_betaComponentDomain,
    betaComponentEuler_def]
  push_cast
  ring

/-- **The Maslov index of a component of `Σ - β`.** At any two generators, the domain of the
component of `Σ - β` containing `r₀` has Maslov index `χ(C) + k(C)`, the Euler characteristic of
the component `C` of `Σ` cut along the `β`-curves plus its number of boundary circles. -/
theorem maslovIndex_betaComponentDomain (χ : Region → ℤ) (x y : H.Generator) (r₀ : Region) :
    H.maslovIndex χ x y (H.betaComponentDomain r₀) =
      H.betaComponentEuler χ r₀ + H.betaComponentBoundaryCount r₀ := by
  rw [maslovIndex_apply, eulerMeasure_betaComponentDomain,
    generatorPointMeasure_betaComponentDomain, generatorPointMeasure_betaComponentDomain]
  ring

/-- **A sphere-with-holes component of `Σ - β` has Maslov index two.** When the component `C`
of `Σ` cut along the `β`-curves that contains `r₀` is a sphere with holes, `χ(C) = 2 - k(C)`,
its domain has Maslov index two at any two generators. -/
theorem maslovIndex_betaComponentDomain_eq_two {χ : Region → ℤ} {r₀ : Region}
    (hχ : H.betaComponentEuler χ r₀ = 2 - H.betaComponentBoundaryCount r₀) (x y : H.Generator) :
    H.maslovIndex χ x y (H.betaComponentDomain r₀) = 2 := by
  rw [maslovIndex_betaComponentDomain, hχ]
  push_cast
  ring

end BetaComponent

section Balanced

variable {H} [Fintype Basepoint]

/-- **The whole surface of a balanced diagram.** When every region lies in the component of
`Σ - β` of exactly one basepoint, the whole surface is the sum of the domains of the components of
the basepoints. -/
theorem sum_betaComponentDomain_basepoint
    (hz : ∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) :
    ∑ z, H.betaComponentDomain (H.basepoint z) = 1 := by
  ext r
  obtain ⟨z₀, hz₀⟩ := hcover r
  simp only [Finset.sum_apply]
  rw [sum_eq_single z₀ (fun z _ hzz₀ => betaComponentDomain_of_not_sameBetaComponent
      fun h => hzz₀ (hz _ _ (h.symm.trans hz₀))) (fun h => absurd (mem_univ z₀) h),
    betaComponentDomain_of_sameBetaComponent hz₀, Pi.one_apply]

end Balanced

end HeegaardRegionSystem

end TauCeti

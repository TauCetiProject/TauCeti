/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.MapRegion
public import TauCeti.LowDimTopology.Heegaard.MaslovIndex
public import TauCeti.LowDimTopology.Heegaard.Swap.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.Ring

/-!
# The components of `Σ - α` in a Heegaard diagram

A *balanced* multipointed Heegaard diagram `(Σ, α, β, z₁, …, z_b)` of a closed `3`-manifold has
`n = g + b - 1` attaching curves of each kind on a surface of genus `g`, and each component of
`Σ - α` (and of `Σ - β`) contains exactly one basepoint: compressing `Σ` along the `α`-curves
gives `b` spheres, one around each basepoint. This file develops the components of `Σ - α` on the
incidence data `TauCeti.HeegaardRegionSystem` and computes the Maslov index
`TauCeti.HeegaardRegionSystem.maslovIndex` of their domains. In a multipointed diagram they take
the role that the whole surface plays in the singly pointed case: two domains from `x` to `y`
differ by a periodic domain plus a combination of them.

Two regions lie in the same component
(`TauCeti.HeegaardRegionSystem.SameAlphaComponent`) when they are joined by a chain of regions,
consecutive ones on the two sides of a `β`-arc. The domain `A(r₀)` of the component of a region
`r₀` (`TauCeti.HeegaardRegionSystem.alphaComponentDomain`) has no `β`-boundary, and its
`α`-boundary is a combination of whole `α`-curves, since the regions on one side of an `α`-curve
all lie in the same component. So `A(r₀)` is a domain from every generator to itself
(`TauCeti.HeegaardRegionSystem.isDomainBetween_alphaComponentDomain`). Its Maslov index is

`μ(A(r₀)) = χ(C) + k(C)`

(`TauCeti.HeegaardRegionSystem.maslovIndex_alphaComponentDomain`), where `χ(C)` is the Euler
characteristic of the component `C` of `Σ` cut along the `α`-curves (the compact surface whose
interior is the component of `Σ - α`), assembled from its regions and its `β`-arcs
(`TauCeti.HeegaardRegionSystem.alphaComponentEuler`; the arcs and points on its boundary cancel),
and `k(C)` is the number of its boundary circles, an `α`-curve giving two boundary circles when
the component lies on both of its sides
(`TauCeti.HeegaardRegionSystem.alphaComponentBoundaryCount`). The Euler measure of `A(r₀)` is
`χ(C)`, and the point measure of `A(r₀)` at every generator is `k(C) / 2`, since each point of a
generator on a boundary circle of `C` sees two of its four corners in `C`. When `C` is a
sphere with holes, `χ(C) = 2 - k(C)`, so `μ(A(r₀)) = 2`
(`TauCeti.HeegaardRegionSystem.maslovIndex_alphaComponentDomain_eq_two`). The Euler
characteristics `χ` of the regions are not determined by the incidence data, so they are an
explicit argument.

When distinct basepoints lie in distinct components, a domain `E` connects a generator to itself
exactly when `E - ∑ᵢ n_{zᵢ}(E) A(zᵢ)` is periodic
(`TauCeti.HeegaardRegionSystem.isDomainBetween_self_iff_sub_sum_smul_mem_periodicDomains`). From
this `TauCeti.LowDimTopology.Heegaard.RelativeGrading` derives the normalization of the relative
Maslov grading `μ(D) - 2 ∑ᵢ n_{zᵢ}(D)` of a multipointed diagram. When every region also lies in
the component of a basepoint, the whole surface is the sum of the `A(zᵢ)` and has Maslov index
`2b` (`TauCeti.HeegaardRegionSystem.maslovIndex_one_eq_two_mul_card`): `2` for one basepoint and
`4` for two.

The components of `Σ - β` are the components of `Σ - α` of the diagram with the two kinds of
curves exchanged (`TauCeti.HeegaardRegionSystem.swap`), so the results above apply to them
through the exchange (`TauCeti.HeegaardRegionSystem.alphaBoundary_swap_alphaComponentDomain`,
`TauCeti.HeegaardRegionSystem.maslovIndex_swap_alphaComponentDomain`). Two regions lie in the same
component of the surface (`TauCeti.HeegaardRegionSystem.SameSurfaceComponent`) when they are
joined by a chain of regions, consecutive ones on the two sides of an `α`- or a `β`-arc, and the
surface is connected (`TauCeti.HeegaardRegionSystem.IsSurfaceConnected`) when any two regions are.

## Main definitions

* `TauCeti.HeegaardRegionSystem.SameAlphaComponent`: two regions lie in the same component of
  `Σ - α`.
* `TauCeti.HeegaardRegionSystem.alphaComponentDomain`: the domain of the component of `Σ - α`
  containing a region.
* `TauCeti.HeegaardRegionSystem.alphaComponentEuler`: the Euler characteristic of that component
  of `Σ` cut along the `α`-curves.
* `TauCeti.HeegaardRegionSystem.alphaComponentBoundaryCount`: its number of boundary circles.
* `TauCeti.HeegaardRegionSystem.SameSurfaceComponent`: two regions lie in the same component of
  `Σ`, and `TauCeti.HeegaardRegionSystem.IsSurfaceConnected`: any two regions do.

## Main results

* `TauCeti.HeegaardRegionSystem.eq_zero_of_betaBoundary_eq_zero`: when every component of
  `Σ - α` contains a basepoint, a domain with no `β`-boundary and multiplicity zero at the
  basepoints vanishes.
* `TauCeti.HeegaardRegionSystem.isDomainBetween_alphaComponentDomain`: the domain of a component
  of `Σ - α` connects every generator to itself.
* `TauCeti.HeegaardRegionSystem.maslovIndex_alphaComponentDomain`: its Maslov index is
  `χ(C) + k(C)`, and `TauCeti.HeegaardRegionSystem.maslovIndex_alphaComponentDomain_eq_two`: it is
  two when `C` is a sphere with holes.
* `TauCeti.HeegaardRegionSystem.basepoint_injective_of_sameAlphaComponent`: basepoints which lie in
  distinct components of `Σ - α` lie in distinct regions.
* `TauCeti.HeegaardRegionSystem.sum_smul_alphaComponentDomain_basepoint_apply_mem`: when the
  basepoints picked out by a family lie in distinct components of `Σ - α`, a combination of the
  domains of their components with coefficients in a set containing `0` has its values in that
  set.
* `TauCeti.HeegaardRegionSystem.isDomainBetween_self_iff_sub_sum_smul_mem_periodicDomains`: a
  domain from `x` to `x` is a periodic domain plus `∑ᵢ n_{zᵢ}(E) A(zᵢ)`.
* `TauCeti.HeegaardRegionSystem.maslovIndex_one_eq_two_mul_card`: in a balanced diagram the
  whole surface has Maslov index `2b`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3 (multipointed Heegaard diagrams
  and their relative Maslov grading).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §2
  (balanced multipointed diagrams, with `g + b - 1` curves of each kind).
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

section AlphaComponent

/-- Two regions lie in the same component of `Σ - α`: they are joined by a chain of regions,
consecutive ones on the two sides of a `β`-arc. -/
def SameAlphaComponent (r r' : Region) : Prop :=
  Relation.EqvGen (fun a b => ∃ p, H.betaLeft p = a ∧ H.betaRight p = b) r r'

variable {H}

/-- Two regions lie in the same component of `Σ - α` when they are related by the equivalence
relation generated by the two sides of the `β`-arcs. -/
theorem sameAlphaComponent_iff {r r' : Region} :
    H.SameAlphaComponent r r' ↔
      Relation.EqvGen (fun a b => ∃ p, H.betaLeft p = a ∧ H.betaRight p = b) r r' :=
  Iff.rfl

/-- Moving the basepoints, along the identity relabelling of the regions, does not change the
components of `Σ - α`. -/
@[simp]
theorem sameAlphaComponent_mapRegion_id_iff {Basepoint' : Type*} (b : Basepoint' → Region)
    {r r' : Region} :
    (H.mapRegion Function.surjective_id b).SameAlphaComponent r r' ↔
      H.SameAlphaComponent r r' := by
  simp only [sameAlphaComponent_iff, Function.id_comp]

/-- Replacing the basepoints does not change the components of `Σ - α`. -/
@[simp]
theorem sameAlphaComponent_withBasepoints_iff {B : Type*} (b : B → Region) {r r' : Region} :
    (H.withBasepoints b).SameAlphaComponent r r' ↔ H.SameAlphaComponent r r' :=
  Iff.rfl

/-- **Elimination principle for components of `Σ - α`.** A function of the regions taking the same
value on the two sides of every `β`-arc takes the same value on two regions of a common
component. For instance, two regions are in different components when some set of regions
containing exactly one of them contains both sides of every `β`-arc or neither. -/
theorem SameAlphaComponent.apply_eq {α : Sort*} {f : Region → α}
    (hf : ∀ p, f (H.betaLeft p) = f (H.betaRight p)) {r r' : Region}
    (h : H.SameAlphaComponent r r') : f r = f r' :=
  Relation.eqvGen_le (r' := InvImage Eq f) (fun _ _ ⟨p, ha, hb⟩ => ha ▸ hb ▸ hf p) r r' h

@[refl]
theorem SameAlphaComponent.refl (r : Region) : H.SameAlphaComponent r r :=
  Relation.EqvGen.refl r

@[symm]
theorem SameAlphaComponent.symm {r r' : Region} (h : H.SameAlphaComponent r r') :
    H.SameAlphaComponent r' r :=
  Relation.EqvGen.symm r r' h

@[trans]
theorem SameAlphaComponent.trans {r r' r'' : Region} (h : H.SameAlphaComponent r r')
    (h' : H.SameAlphaComponent r' r'') : H.SameAlphaComponent r r'' :=
  Relation.EqvGen.trans r r' r'' h h'

/-- **Transport of components of `Σ - α`.** A map of regions into another region system `H'`
sending the two sides of every `β`-arc of `H` into a common component of `Σ - α` of `H'` sends
two regions of a common component into a common component. -/
theorem SameAlphaComponent.map {n' : ℕ} {Point' Region' Basepoint' : Type*}
    {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} {f : Region → Region'}
    (hf : ∀ p, H'.SameAlphaComponent (f (H.betaLeft p)) (f (H.betaRight p))) {r r' : Region}
    (h : H.SameAlphaComponent r r') : H'.SameAlphaComponent (f r) (f r') := by
  rw [sameAlphaComponent_iff] at h
  induction h with
  | rel a b hab =>
    obtain ⟨p, rfl, rfl⟩ := hab
    exact hf p
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A domain without `β`-boundary vanishes.** When every component of `Σ - α` contains a
basepoint, a domain with no `β`-boundary and multiplicity zero at the basepoints is zero: it is
constant on each component of `Σ - α`. -/
theorem eq_zero_of_betaBoundary_eq_zero
    (hcover : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z)) {D : Region → ℤ}
    (hz : ∀ z, D (H.basepoint z) = 0) (hD : H.betaBoundary D = 0) : D = 0 := by
  funext r
  obtain ⟨z, hr⟩ := hcover r
  rw [Pi.zero_apply, ← hz z]
  exact hr.apply_eq fun p => sub_eq_zero.mp (by simpa using congrFun hD p)

variable (H)

/-- The two sides of a `β`-arc lie in the same component of `Σ - α`. -/
theorem sameAlphaComponent_betaLeft_betaRight (p : Point) :
    H.SameAlphaComponent (H.betaLeft p) (H.betaRight p) :=
  Relation.EqvGen.rel _ _ ⟨p, rfl, rfl⟩

/-- The regions to the left of consecutive `α`-arcs lie in the same component of `Σ - α`: they
are the two sides of the `β`-arc through the point separating them. -/
theorem sameAlphaComponent_alphaLeft_alphaNext_symm (q : Point) :
    H.SameAlphaComponent (H.alphaLeft q) (H.alphaLeft (H.alphaNext.symm q)) := by
  rcases isCrossingCompatible_iff.1 (H.crossingCompatible q) with ⟨h₁, -, h₃, -⟩ | ⟨h₁, -, h₃, -⟩
  · rw [h₁, h₃]
    exact (H.sameAlphaComponent_betaLeft_betaRight q).symm
  · rw [h₁, h₃]
    exact H.sameAlphaComponent_betaLeft_betaRight _

/-- The regions to the right of consecutive `α`-arcs lie in the same component of `Σ - α`. -/
theorem sameAlphaComponent_alphaRight_alphaNext_symm (q : Point) :
    H.SameAlphaComponent (H.alphaRight q) (H.alphaRight (H.alphaNext.symm q)) := by
  rcases isCrossingCompatible_iff.1 (H.crossingCompatible q) with ⟨-, h₂, -, h₄⟩ | ⟨-, h₂, -, h₄⟩
  · rw [h₂, h₄]
    exact (H.sameAlphaComponent_betaLeft_betaRight _).symm
  · rw [h₂, h₄]
    exact H.sameAlphaComponent_betaLeft_betaRight q

/-- The domain `A(r₀)` of the component of `Σ - α` containing the region `r₀`: multiplicity one
on the regions of that component and zero elsewhere. -/
noncomputable def alphaComponentDomain (r₀ : Region) : Region → ℤ :=
  {r | H.SameAlphaComponent r r₀}.indicator 1

variable {H} {r r' r₀ r₁ : Region}

theorem alphaComponentDomain_of_sameAlphaComponent (h : H.SameAlphaComponent r r₀) :
    H.alphaComponentDomain r₀ r = 1 :=
  Set.indicator_of_mem (s := {r | H.SameAlphaComponent r r₀}) h _

theorem alphaComponentDomain_of_not_sameAlphaComponent (h : ¬H.SameAlphaComponent r r₀) :
    H.alphaComponentDomain r₀ r = 0 :=
  Set.indicator_of_notMem (s := {r | H.SameAlphaComponent r r₀}) h _

theorem alphaComponentDomain_apply [Decidable (H.SameAlphaComponent r r₀)] :
    H.alphaComponentDomain r₀ r = if H.SameAlphaComponent r r₀ then 1 else 0 := by
  split_ifs with h
  exacts [alphaComponentDomain_of_sameAlphaComponent h,
    alphaComponentDomain_of_not_sameAlphaComponent h]

/-- The domain of a component of `Σ - α` is nonnegative. -/
theorem alphaComponentDomain_nonneg : 0 ≤ H.alphaComponentDomain r₀ :=
  Set.indicator_nonneg fun _ _ => zero_le_one

/-- The domain of a component of `Σ - α` has multiplicity at most one at every region. -/
theorem alphaComponentDomain_le_one : H.alphaComponentDomain r₀ ≤ 1 :=
  Set.indicator_le_self' fun _ _ => zero_le_one

@[simp]
theorem alphaComponentDomain_self (r₀ : Region) : H.alphaComponentDomain r₀ r₀ = 1 :=
  alphaComponentDomain_of_sameAlphaComponent (.refl r₀)

/-- The domain of a component takes the same value at two regions of a common component. -/
theorem alphaComponentDomain_eq_of_sameAlphaComponent (h : H.SameAlphaComponent r r') :
    H.alphaComponentDomain r₀ r = H.alphaComponentDomain r₀ r' := by
  by_cases hr : H.SameAlphaComponent r r₀
  · rw [alphaComponentDomain_of_sameAlphaComponent hr,
      alphaComponentDomain_of_sameAlphaComponent (h.symm.trans hr)]
  · rw [alphaComponentDomain_of_not_sameAlphaComponent hr,
      alphaComponentDomain_of_not_sameAlphaComponent fun hr' => hr (h.trans hr')]

/-- Regions of a common component have the same component domain. -/
theorem alphaComponentDomain_congr (h : H.SameAlphaComponent r₀ r₁) :
    H.alphaComponentDomain r₀ = H.alphaComponentDomain r₁ := by
  ext r
  by_cases hr : H.SameAlphaComponent r r₀
  · rw [alphaComponentDomain_of_sameAlphaComponent hr,
      alphaComponentDomain_of_sameAlphaComponent (hr.trans h)]
  · rw [alphaComponentDomain_of_not_sameAlphaComponent hr,
      alphaComponentDomain_of_not_sameAlphaComponent fun hr' => hr (hr'.trans h.symm)]

/-- Moving the basepoints, along the identity relabelling of the regions, does not change the
domains of the components of `Σ - α`. -/
@[simp]
theorem alphaComponentDomain_mapRegion_id {Basepoint' : Type*} (b : Basepoint' → Region)
    (r₀ : Region) :
    (H.mapRegion Function.surjective_id b).alphaComponentDomain r₀ =
      H.alphaComponentDomain r₀ := by
  simp only [alphaComponentDomain, sameAlphaComponent_mapRegion_id_iff]

/-- Replacing the basepoints does not change the domains of the components of `Σ - α`. -/
@[simp]
theorem alphaComponentDomain_withBasepoints {B : Type*} (b : B → Region) (r₀ : Region) :
    (H.withBasepoints b).alphaComponentDomain r₀ = H.alphaComponentDomain r₀ :=
  (rfl)

variable (H)

/-- The domain of a component of `Σ - α` has no `β`-boundary. -/
@[simp]
theorem betaBoundary_alphaComponentDomain (r₀ : Region) :
    H.betaBoundary (H.alphaComponentDomain r₀) = 0 := by
  ext p
  rw [betaBoundary_apply, alphaComponentDomain_eq_of_sameAlphaComponent
    (H.sameAlphaComponent_betaLeft_betaRight p), sub_self, Pi.zero_apply]

/-- The `α`-boundary of the domain of a component of `Σ - α` is a combination of whole
`α`-curves. -/
@[simp]
theorem alphaArcBoundary_alphaBoundary_alphaComponentDomain (r₀ : Region) :
    H.alphaArcBoundary (H.alphaBoundary (H.alphaComponentDomain r₀)) = 0 := by
  ext q
  rw [alphaArcBoundary_apply, alphaBoundary_apply, alphaBoundary_apply,
    alphaComponentDomain_eq_of_sameAlphaComponent (H.sameAlphaComponent_alphaLeft_alphaNext_symm q),
    alphaComponentDomain_eq_of_sameAlphaComponent
      (H.sameAlphaComponent_alphaRight_alphaNext_symm q), sub_self, Pi.zero_apply]

/-- **The domain of a component of `Σ - α` connects every generator to itself.** -/
theorem isDomainBetween_alphaComponentDomain (x : H.Generator) (r₀ : Region) :
    H.IsDomainBetween x x (H.alphaComponentDomain r₀) :=
  isDomainBetween_self_iff_arcBoundary_eq_zero.mpr ⟨by simp, by simp⟩

/-- The domain of a component of `Σ - α` is a periodic domain of the diagram with its basepoints
forgotten. -/
theorem alphaComponentDomain_mem_periodicDomains_unpointed (r₀ : Region) :
    H.alphaComponentDomain r₀ ∈ H.unpointed.periodicDomains :=
  -- `unpointed` changes only the basepoints, so the components of `Σ - α` agree definitionally.
  mem_periodicDomains_iff.mpr ⟨isEmptyElim,
    H.unpointed.alphaArcBoundary_alphaBoundary_alphaComponentDomain r₀,
    (congrArg _ (H.unpointed.betaBoundary_alphaComponentDomain r₀)).trans (map_zero _)⟩

/-- The domain of a component of `Σ - α` takes the same value on one side of any two arcs of a
common `α`-curve, for a choice `side` of a region along each `α`-arc whose values on consecutive
arcs lie in a common component, such as the region to the left or to the right of the arc. -/
theorem alphaComponentDomain_side_eq {side : Point → Region}
    (hside : ∀ q, H.SameAlphaComponent (side q) (side (H.alphaNext.symm q))) {p q : Point}
    (h : H.alpha p = H.alpha q) (r₀ : Region) :
    H.alphaComponentDomain r₀ (side p) = H.alphaComponentDomain r₀ (side q) := by
  obtain ⟨a, ha⟩ := (H.alphaNext.forall_comp_symm_sub_eq_zero_iff H.alphaNext_isCycleOn
    fun p => H.alphaComponentDomain r₀ (side p)).mp fun q => by
      rw [alphaComponentDomain_eq_of_sameAlphaComponent (hside q).symm, sub_self]
  rw [ha, ha, h]

/-- The domain of a component of `Σ - α` takes the same value to the left of any two arcs of a
common `α`-curve. -/
theorem alphaComponentDomain_alphaLeft_eq {p q : Point} (h : H.alpha p = H.alpha q)
    (r₀ : Region) :
    H.alphaComponentDomain r₀ (H.alphaLeft p) = H.alphaComponentDomain r₀ (H.alphaLeft q) :=
  H.alphaComponentDomain_side_eq H.sameAlphaComponent_alphaLeft_alphaNext_symm h r₀

/-- The domain of a component of `Σ - α` takes the same value to the right of any two arcs of a
common `α`-curve. -/
theorem alphaComponentDomain_alphaRight_eq {p q : Point} (h : H.alpha p = H.alpha q)
    (r₀ : Region) :
    H.alphaComponentDomain r₀ (H.alphaRight p) = H.alphaComponentDomain r₀ (H.alphaRight q) :=
  H.alphaComponentDomain_side_eq H.sameAlphaComponent_alphaRight_alphaNext_symm h r₀

/-- At every intersection point, the point measure of the domain of a component of `Σ - α` is
half the number of sides of the `α`-curve through it that lie in the component. -/
theorem pointMeasure_alphaComponentDomain (r₀ : Region) (p : Point) :
    H.pointMeasure (H.alphaComponentDomain r₀) p =
      ((H.alphaComponentDomain r₀ (H.alphaLeft p) : ℚ) +
        H.alphaComponentDomain r₀ (H.alphaRight p)) / 2 := by
  rw [pointMeasure_apply,
    ← alphaComponentDomain_eq_of_sameAlphaComponent
      (H.sameAlphaComponent_alphaLeft_alphaNext_symm p),
    ← alphaComponentDomain_eq_of_sameAlphaComponent
      (H.sameAlphaComponent_alphaRight_alphaNext_symm p)]
  ring

/-- Read along `β`, the point measure of the domain of a component of `Σ - α` is half the number
of the two `β`-arcs at the point that lie in the component. -/
theorem pointMeasure_alphaComponentDomain_beta (r₀ : Region) (p : Point) :
    H.pointMeasure (H.alphaComponentDomain r₀) p =
      ((H.alphaComponentDomain r₀ (H.betaLeft (H.betaNext.symm p)) : ℚ) +
        H.alphaComponentDomain r₀ (H.betaLeft p)) / 2 := by
  rw [pointMeasure_apply_beta,
    ← alphaComponentDomain_eq_of_sameAlphaComponent
      (H.sameAlphaComponent_betaLeft_betaRight (H.betaNext.symm p)),
    ← alphaComponentDomain_eq_of_sameAlphaComponent (H.sameAlphaComponent_betaLeft_betaRight p)]
  ring

variable [Fintype Point]

/-- The total point measure of the domain of a component of `Σ - α` is the number of `β`-arcs
in the component. -/
theorem sum_pointMeasure_alphaComponentDomain (r₀ : Region) :
    ∑ p, H.pointMeasure (H.alphaComponentDomain r₀) p =
      ∑ p, (H.alphaComponentDomain r₀ (H.betaLeft p) : ℚ) := by
  simp_rw [pointMeasure_alphaComponentDomain_beta, ← sum_div, sum_add_distrib,
    Equiv.sum_comp H.betaNext.symm fun p => (H.alphaComponentDomain r₀ (H.betaLeft p) : ℚ)]
  ring

/-- The number of boundary circles of the component `C` of `Σ` cut along the `α`-curves that
contains `r₀`:
the number of `α`-curves with an arc having the component on its left, plus the number with an
arc having it on its right. An `α`-curve along which the component lies on both sides counts
twice. This counts the boundary circles when every `α`-curve meets the `β`-curves, as it does in
a diagram with a generator. -/
noncomputable def alphaComponentBoundaryCount (r₀ : Region) : ℕ :=
  open scoped Classical in
  #{i | ∃ p, H.alpha p = i ∧ H.SameAlphaComponent (H.alphaLeft p) r₀} +
    #{i | ∃ p, H.alpha p = i ∧ H.SameAlphaComponent (H.alphaRight p) r₀}

open scoped Classical in
theorem alphaComponentBoundaryCount_def (r₀ : Region) :
    H.alphaComponentBoundaryCount r₀ =
      #{i | ∃ p, H.alpha p = i ∧ H.SameAlphaComponent (H.alphaLeft p) r₀} +
        #{i | ∃ p, H.alpha p = i ∧ H.SameAlphaComponent (H.alphaRight p) r₀} :=
  (rfl)

/-- Replacing the basepoints does not change the number of boundary circles of a component of
`Σ` cut along the `α`-curves. -/
@[simp]
theorem alphaComponentBoundaryCount_withBasepoints {B : Type*} (b : B → Region) (r₀ : Region) :
    (H.withBasepoints b).alphaComponentBoundaryCount r₀ = H.alphaComponentBoundaryCount r₀ :=
  (rfl)

/-- The point measure of the domain of a component of `Σ - α` at every generator is half the
number of boundary circles of the component: the point of the generator on a boundary circle sees
two of its four corners in the component. -/
theorem generatorPointMeasure_alphaComponentDomain (x : H.Generator) (r₀ : Region) :
    H.generatorPointMeasure x (H.alphaComponentDomain r₀) =
      (H.alphaComponentBoundaryCount r₀ : ℚ) / 2 := by
  have hxi (i : Fin n) : H.alpha (H.point x i) = i := by simp
  -- On the curve `αᵢ`, a side of the point `xᵢ` lies in the component exactly when the same side
  -- of some point of `αᵢ` does, since `A(r₀)` is constant along each side of `αᵢ`.
  have hside (side : Point → Region)
      (hc : ∀ q, H.SameAlphaComponent (side q) (side (H.alphaNext.symm q))) (i : Fin n) :
      H.alphaComponentDomain r₀ (side (H.point x i)) =
        {i | ∃ p, H.alpha p = i ∧ H.SameAlphaComponent (side p) r₀}.indicator 1 i := by
    by_cases h : ∃ p, H.alpha p = i ∧ H.SameAlphaComponent (side p) r₀
    · obtain ⟨p, hp, hpr⟩ := h
      rw [Set.indicator_of_mem (s := {i | ∃ p, H.alpha p = i ∧ H.SameAlphaComponent (side p) r₀})
        ⟨p, hp, hpr⟩, H.alphaComponentDomain_side_eq hc (q := p) (by rw [hp, hxi]) r₀,
        alphaComponentDomain_of_sameAlphaComponent hpr, Pi.one_apply]
    · rw [Set.indicator_of_notMem h, alphaComponentDomain_of_not_sameAlphaComponent fun hx =>
        h ⟨H.point x i, hxi i, hx⟩]
  classical
  simp only [alphaComponentBoundaryCount, Nat.cast_add, natCast_card_filter,
    generatorPointMeasure_apply, pointMeasure_alphaComponentDomain,
    hside _ H.sameAlphaComponent_alphaLeft_alphaNext_symm,
    hside _ H.sameAlphaComponent_alphaRight_alphaNext_symm, Set.indicator_apply,
    Set.mem_ofPred_eq, Pi.one_apply, ← sum_div, sum_add_distrib]
  push_cast
  -- The two sides differ only in the decidability instances of their conditions.
  congr

variable [Fintype Region]

/-- The Euler characteristic `χ(C)` of the component `C` of `Σ` cut along the `α`-curves that
contains `r₀`, for the Euler characteristics `χ` of the regions: the sum of `χ` over the regions
of the component minus the number of `β`-arcs in it. The arcs and points on the boundary of `C`,
which lies on the `α`-curves, are equal in number and cancel. -/
noncomputable def alphaComponentEuler (χ : Region → ℤ) (r₀ : Region) : ℤ :=
  ∑ r, χ r * H.alphaComponentDomain r₀ r - ∑ p, H.alphaComponentDomain r₀ (H.betaLeft p)

theorem alphaComponentEuler_def (χ : Region → ℤ) (r₀ : Region) :
    H.alphaComponentEuler χ r₀ =
      ∑ r, χ r * H.alphaComponentDomain r₀ r - ∑ p, H.alphaComponentDomain r₀ (H.betaLeft p) :=
  (rfl)

/-- Replacing the basepoints does not change the Euler characteristic of a component of `Σ` cut
along the `α`-curves. -/
@[simp]
theorem alphaComponentEuler_withBasepoints {B : Type*} (b : B → Region) (χ : Region → ℤ)
    (r₀ : Region) :
    (H.withBasepoints b).alphaComponentEuler χ r₀ = H.alphaComponentEuler χ r₀ :=
  (rfl)

variable [DecidableEq Region]

/-- The Euler measure of the domain of a component of `Σ - α` is the Euler characteristic of the
component of `Σ` cut along the `α`-curves. -/
theorem eulerMeasure_alphaComponentDomain (χ : Region → ℤ) (r₀ : Region) :
    H.eulerMeasure χ (H.alphaComponentDomain r₀) = H.alphaComponentEuler χ r₀ := by
  rw [eulerMeasure_eq_sub_sum_pointMeasure, sum_pointMeasure_alphaComponentDomain,
    alphaComponentEuler_def]
  push_cast
  ring

/-- **The Maslov index of a component of `Σ - α`.** At any two generators, the domain of the
component of `Σ - α` containing `r₀` has Maslov index `χ(C) + k(C)`, the Euler characteristic of
the component `C` of `Σ` cut along the `α`-curves plus its number of boundary circles. -/
theorem maslovIndex_alphaComponentDomain (χ : Region → ℤ) (x y : H.Generator) (r₀ : Region) :
    H.maslovIndex χ x y (H.alphaComponentDomain r₀) =
      H.alphaComponentEuler χ r₀ + H.alphaComponentBoundaryCount r₀ := by
  rw [maslovIndex_apply, eulerMeasure_alphaComponentDomain,
    generatorPointMeasure_alphaComponentDomain, generatorPointMeasure_alphaComponentDomain]
  ring

/-- **A sphere-with-holes component of `Σ - α` has Maslov index two.** When the component `C`
of `Σ` cut along the `α`-curves that contains `r₀` is a sphere with holes, `χ(C) = 2 - k(C)`,
its domain has Maslov index two at any two generators. -/
theorem maslovIndex_alphaComponentDomain_eq_two {χ : Region → ℤ} {r₀ : Region}
    (hχ : H.alphaComponentEuler χ r₀ = 2 - H.alphaComponentBoundaryCount r₀) (x y : H.Generator) :
    H.maslovIndex χ x y (H.alphaComponentDomain r₀) = 2 := by
  rw [maslovIndex_alphaComponentDomain, hχ]
  push_cast
  ring

end AlphaComponent

section Balanced

variable {H} [Fintype Basepoint]

omit [Fintype Basepoint] in
/-- When distinct basepoints lie in distinct components of `Σ - α`, they lie in distinct
regions. -/
theorem basepoint_injective_of_sameAlphaComponent
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z') :
    Function.Injective H.basepoint :=
  fun z z' h => hz z z' (h ▸ .refl _)

omit [Fintype Basepoint] in
/-- When the basepoints picked out by `ι` lie in distinct components of `Σ - α`, the combination
`∑ᵢ cᵢ A(z_{ι i})` of the domains of their components takes the value `cⱼ` on the component of the
basepoint `z_{ι j}`. -/
theorem sum_smul_alphaComponentDomain_basepoint_apply {W : Type*} [Fintype W] {ι : W → Basepoint}
    (hι : ∀ i j, H.SameAlphaComponent (H.basepoint (ι i)) (H.basepoint (ι j)) → i = j)
    (c : W → ℤ) {r : Region} {j : W} (hr : H.SameAlphaComponent r (H.basepoint (ι j))) :
    (∑ i, c i • H.alphaComponentDomain (H.basepoint (ι i))) r = c j := by
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [sum_eq_single j (fun i _ hij => by
      rw [alphaComponentDomain_of_not_sameAlphaComponent fun h => hij (hι _ _ (h.symm.trans hr)),
        smul_zero]) (fun h => absurd (mem_univ j) h),
    alphaComponentDomain_of_sameAlphaComponent hr, smul_eq_mul, mul_one]

omit [Fintype Basepoint] in
/-- When the basepoints picked out by `ι` lie in distinct components of `Σ - α`, a combination
`∑ᵢ cᵢ A(z_{ι i})` of the domains of their components, with coefficients in a set `s` containing
`0`, has its values in `s`. -/
theorem sum_smul_alphaComponentDomain_basepoint_apply_mem {W : Type*} [Fintype W]
    {ι : W → Basepoint}
    (hι : ∀ i j, H.SameAlphaComponent (H.basepoint (ι i)) (H.basepoint (ι j)) → i = j)
    {s : Set ℤ} (h0 : 0 ∈ s) {c : W → ℤ} (hc : ∀ i, c i ∈ s) (r : Region) :
    (∑ i, c i • H.alphaComponentDomain (H.basepoint (ι i))) r ∈ s := by
  by_cases h : ∃ i, H.SameAlphaComponent r (H.basepoint (ι i))
  · obtain ⟨i, hr⟩ := h
    rw [sum_smul_alphaComponentDomain_basepoint_apply hι c hr]
    exact hc i
  · rw [Finset.sum_apply, sum_eq_zero fun i _ => by
      rw [Pi.smul_apply, alphaComponentDomain_of_not_sameAlphaComponent fun hr => h ⟨i, hr⟩,
        smul_zero]]
    exact h0

omit [Fintype Basepoint] in
/-- When the basepoints picked out by `ι` lie in distinct components of `Σ - α`, the domains of the
components of these basepoints, weighted by the multiplicities of a domain `E` at them, have the
multiplicities of `E` at these basepoints. -/
theorem sum_smul_alphaComponentDomain_basepoint_apply_basepoint {W : Type*} [Fintype W]
    {ι : W → Basepoint}
    (hι : ∀ i j, H.SameAlphaComponent (H.basepoint (ι i)) (H.basepoint (ι j)) → i = j)
    (E : Region → ℤ) (j : W) :
    (∑ i, E (H.basepoint (ι i)) • H.alphaComponentDomain (H.basepoint (ι i))) (H.basepoint (ι j)) =
      E (H.basepoint (ι j)) :=
  sum_smul_alphaComponentDomain_basepoint_apply hι (fun i => E (H.basepoint (ι i))) (.refl _)

omit [Fintype Basepoint] in
/-- When distinct basepoints lie in distinct components of `Σ - α`, the domain of the component of
the basepoint `z` has multiplicity one at `z` and zero at the other basepoints. -/
theorem alphaComponentDomain_basepoint_apply_basepoint [DecidableEq Basepoint]
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (z z' : Basepoint) :
    H.alphaComponentDomain (H.basepoint z) (H.basepoint z') = if z' = z then 1 else 0 := by
  split_ifs with h
  · rw [h, alphaComponentDomain_self]
  · exact alphaComponentDomain_of_not_sameAlphaComponent fun h' => h (hz _ _ h')

/-- **Domains from a generator to itself in a multipointed diagram.** When distinct basepoints lie
in distinct components of `Σ - α`, a domain `E` connects a generator to itself exactly when
`E - ∑ᵢ n_{zᵢ}(E) A(zᵢ)` is periodic, where `A(zᵢ)` is the domain of the component of the
basepoint `zᵢ`. With a single basepoint whose component is everything this is
`TauCeti.HeegaardRegionSystem.isDomainBetween_self_iff_sub_smul_one_mem_periodicDomains`. -/
theorem isDomainBetween_self_iff_sub_sum_smul_mem_periodicDomains
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    {x : H.Generator} {E : Region → ℤ} :
    H.IsDomainBetween x x E ↔
      E - ∑ z, E (H.basepoint z) • H.alphaComponentDomain (H.basepoint z) ∈ H.periodicDomains := by
  simp only [mem_periodicDomains_iff, isDomainBetween_self_iff_arcBoundary_eq_zero, map_sub,
    map_sum, map_zsmul, alphaArcBoundary_alphaBoundary_alphaComponentDomain,
    betaBoundary_alphaComponentDomain, smul_zero, sum_const_zero, sub_zero, Pi.sub_apply,
    sum_smul_alphaComponentDomain_basepoint_apply_basepoint hz, sub_self, implies_true, true_and]

/-- **The whole surface of a balanced diagram.** When every region lies in the component of
`Σ - α` of exactly one basepoint, the whole surface is the sum of the domains of the components of
the basepoints. -/
theorem sum_alphaComponentDomain_basepoint
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hcover : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z)) :
    ∑ z, H.alphaComponentDomain (H.basepoint z) = 1 := by
  ext r
  obtain ⟨z₀, hz₀⟩ := hcover r
  simpa using sum_smul_alphaComponentDomain_basepoint_apply (ι := fun z => z) hz 1 hz₀

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}

/-- **The whole surface of a balanced diagram has Maslov index `2b`.** When every region lies in
the component of `Σ - α` of exactly one of the `b` basepoints and these components are spheres
with holes, the whole surface, which has multiplicity one at every basepoint, has Maslov index
`2b` at any two generators. -/
theorem maslovIndex_one_eq_two_mul_card
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hcover : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z))
    (hχ : ∀ z, H.alphaComponentEuler χ (H.basepoint z) =
      2 - H.alphaComponentBoundaryCount (H.basepoint z)) (x y : H.Generator) :
    H.maslovIndex χ x y 1 = 2 * Fintype.card Basepoint := by
  rw [← sum_alphaComponentDomain_basepoint hz hcover, map_sum,
    sum_congr rfl fun z _ => H.maslovIndex_alphaComponentDomain_eq_two (hχ z) x y, sum_const,
    card_univ, nsmul_eq_mul, mul_comm]

end Balanced

/-! ### The components of `Σ - β` -/

section BetaComponent

/-- The domain of a component of `Σ - β`, a component of `Σ - α` of the exchanged diagram, has no
`α`-boundary. -/
theorem alphaBoundary_swap_alphaComponentDomain (r₀ : Region) :
    H.alphaBoundary (H.swap.alphaComponentDomain r₀) = 0 := by
  rw [← betaBoundary_swap H]
  exact H.swap.betaBoundary_alphaComponentDomain r₀

/-- The `β`-boundary of the domain of a component of `Σ - β` is a combination of whole
`β`-curves. -/
theorem betaArcBoundary_betaBoundary_swap_alphaComponentDomain (r₀ : Region) :
    H.betaArcBoundary (H.betaBoundary (H.swap.alphaComponentDomain r₀)) = 0 := by
  rw [← alphaArcBoundary_swap H, ← alphaBoundary_swap H]
  exact H.swap.alphaArcBoundary_alphaBoundary_alphaComponentDomain r₀

/-- The two sides of an `α`-arc lie in the same component of `Σ - β`. -/
theorem sameAlphaComponent_swap_alphaLeft_alphaRight (p : Point) :
    H.swap.SameAlphaComponent (H.alphaLeft p) (H.alphaRight p) := by
  simpa using H.swap.sameAlphaComponent_betaLeft_betaRight p

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- **The Maslov index of a component of `Σ - β`.** At any two generators, the domain of the
component of `Σ - β` containing `r₀` has Maslov index `χ(C) + k(C)`, the Euler characteristic of
the component `C` of `Σ` cut along the `β`-curves plus its number of boundary circles. -/
theorem maslovIndex_swap_alphaComponentDomain (χ : Region → ℤ) (x y : H.Generator) (r₀ : Region) :
    H.maslovIndex χ x y (H.swap.alphaComponentDomain r₀) =
      H.swap.alphaComponentEuler χ r₀ + H.swap.alphaComponentBoundaryCount r₀ := by
  rw [← maslovIndex_swap, maslovIndex_alphaComponentDomain]

end BetaComponent

/-! ### The components of `Σ` -/

section SurfaceComponent

/-- Two regions lie in the same component of the surface `Σ`: they are joined by a chain of
regions, consecutive ones on the two sides of an `α`- or a `β`-arc. -/
def SameSurfaceComponent (r r' : Region) : Prop :=
  Relation.EqvGen (fun a b => (∃ p, H.alphaLeft p = a ∧ H.alphaRight p = b) ∨
    ∃ p, H.betaLeft p = a ∧ H.betaRight p = b) r r'

/-- The surface `Σ` is connected: any two regions lie in the same component. -/
def IsSurfaceConnected : Prop :=
  ∀ r r', H.SameSurfaceComponent r r'

variable {H}

/-- Two regions lie in the same component of `Σ` when they are related by the equivalence relation
generated by the two sides of the `α`- and `β`-arcs. -/
theorem sameSurfaceComponent_iff {r r' : Region} :
    H.SameSurfaceComponent r r' ↔
      Relation.EqvGen (fun a b => (∃ p, H.alphaLeft p = a ∧ H.alphaRight p = b) ∨
        ∃ p, H.betaLeft p = a ∧ H.betaRight p = b) r r' :=
  Iff.rfl

theorem isSurfaceConnected_iff : H.IsSurfaceConnected ↔ ∀ r r', H.SameSurfaceComponent r r' :=
  Iff.rfl

/-- **Elimination principle for components of `Σ`.** A function of the regions taking the same
value on the two sides of every `α`-arc and of every `β`-arc takes the same value on two regions
of a common component. -/
theorem SameSurfaceComponent.apply_eq {α : Sort*} {f : Region → α}
    (hα : ∀ p, f (H.alphaLeft p) = f (H.alphaRight p))
    (hβ : ∀ p, f (H.betaLeft p) = f (H.betaRight p)) {r r' : Region}
    (h : H.SameSurfaceComponent r r') : f r = f r' :=
  Relation.eqvGen_le (r' := InvImage Eq f)
    (by rintro a b (⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩); exacts [hα p, hβ p]) r r' h

@[refl]
theorem SameSurfaceComponent.refl (r : Region) : H.SameSurfaceComponent r r :=
  Relation.EqvGen.refl r

@[symm]
theorem SameSurfaceComponent.symm {r r' : Region} (h : H.SameSurfaceComponent r r') :
    H.SameSurfaceComponent r' r :=
  Relation.EqvGen.symm r r' h

@[trans]
theorem SameSurfaceComponent.trans {r r' r'' : Region} (h : H.SameSurfaceComponent r r')
    (h' : H.SameSurfaceComponent r' r'') : H.SameSurfaceComponent r r'' :=
  Relation.EqvGen.trans r r' r'' h h'

variable (H)

/-- The two sides of an `α`-arc lie in the same component of `Σ`. -/
theorem sameSurfaceComponent_alphaLeft_alphaRight (p : Point) :
    H.SameSurfaceComponent (H.alphaLeft p) (H.alphaRight p) :=
  Relation.EqvGen.rel _ _ (.inl ⟨p, rfl, rfl⟩)

/-- The two sides of a `β`-arc lie in the same component of `Σ`. -/
theorem sameSurfaceComponent_betaLeft_betaRight (p : Point) :
    H.SameSurfaceComponent (H.betaLeft p) (H.betaRight p) :=
  Relation.EqvGen.rel _ _ (.inr ⟨p, rfl, rfl⟩)

/-- Exchanging the two kinds of curves does not change the components of `Σ`. -/
@[simp]
theorem sameSurfaceComponent_swap_iff {r r' : Region} :
    H.swap.SameSurfaceComponent r r' ↔ H.SameSurfaceComponent r r' := by
  simp only [sameSurfaceComponent_iff, swap_alphaLeft, swap_alphaRight, swap_betaLeft,
    swap_betaRight, or_comm]

@[simp]
theorem isSurfaceConnected_swap_iff : H.swap.IsSurfaceConnected ↔ H.IsSurfaceConnected := by
  simp only [isSurfaceConnected_iff, sameSurfaceComponent_swap_iff]

variable {H}

/-- Two regions in the same component of `Σ - α` lie in the same component of `Σ`. -/
theorem SameAlphaComponent.sameSurfaceComponent {r r' : Region} (h : H.SameAlphaComponent r r') :
    H.SameSurfaceComponent r r' :=
  Relation.EqvGen.mono (fun _ _ => .inr) _ _ h

/-- Two regions in the same component of `Σ - β` lie in the same component of `Σ`. -/
theorem sameSurfaceComponent_of_swap_sameAlphaComponent {r r' : Region}
    (h : H.swap.SameAlphaComponent r r') : H.SameSurfaceComponent r r' :=
  (sameSurfaceComponent_swap_iff H).mp h.sameSurfaceComponent

/-- **A domain without boundary is constant on a connected surface.** This is the form of
connectedness taken by the relation theorems for the point-stabilization domains
(`TauCeti.HeegaardRegionSystem.sum_smul_pointStabilizationDomain_eq_zero_iff`). -/
theorem IsSurfaceConnected.apply_eq_of_boundary_eq_zero (hconn : H.IsSurfaceConnected)
    {D : Region → ℤ} (hα : H.alphaBoundary D = 0) (hβ : H.betaBoundary D = 0) (r r' : Region) :
    D r = D r' :=
  (hconn r r').apply_eq (fun p => sub_eq_zero.mp (by simpa using congrFun hα p))
    (fun p => sub_eq_zero.mp (by simpa using congrFun hβ p))

end SurfaceComponent

end HeegaardRegionSystem

end TauCeti

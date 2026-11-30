/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.LowDimTopology.Heegaard.AddBasepoint
public import TauCeti.LowDimTopology.Heegaard.AlphaComponent
public import TauCeti.LowDimTopology.Heegaard.Swap
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The point-stabilization classes of a multipointed Heegaard diagram

Let `(Σ, α, β, z₁, …, z_b)` be a balanced multipointed Heegaard diagram of a closed `3`-manifold
`Y`: each component of `Σ - α` and each component of `Σ - β` contains exactly one basepoint.
Besides the classes of `H₂(Y; ℤ)`, its periodic domains contain, for every basepoint `zᵢ`, the
difference

`P(zᵢ) = A(zᵢ) - B(zᵢ)` (`TauCeti.HeegaardRegionSystem.pointStabilizationDomain`)

of the domain `A(zᵢ)` of the component of `Σ - α` containing `zᵢ` and the domain `B(zᵢ)` of the
component of `Σ - β` containing `zᵢ`. Compressing `Σ` along the `α`-curves, `A(zᵢ)` caps off to a
sphere around `zᵢ` in one handlebody, and `B(zᵢ)` likewise in the other, so `P(zᵢ)` is the sphere
bounding a ball around the basepoint: in the singly pointed diagram of
`Y_b = Y # (b - 1) (S¹ × S²)` obtained by joining the basepoint regions
(`TauCeti.HeegaardRegionSystem.joinBasepoints`, whose periodic domains are those of the
multipointed diagram by `TauCeti.HeegaardRegionSystem.joinBasepointsPeriodicDomainsEquiv`), these
are the spheres of the `S¹ × S²` summands. That geometric identification is not formalized here;
this file identifies these classes, and the relations between them, on the incidence data
`TauCeti.HeegaardRegionSystem`.

The components of `Σ - β` are the components of `Σ - α` of the diagram `(Σ, β, α, z)` with the two
kinds of curves exchanged (`TauCeti.HeegaardRegionSystem.swap`), so `B(zᵢ)` is
`H.swap.alphaComponentDomain (H.basepoint zᵢ)`, and the results of
`TauCeti.LowDimTopology.Heegaard.AlphaComponent` apply to it through the exchange: it has no
`α`-boundary and its `β`-boundary is a combination of whole `β`-curves
(`TauCeti.HeegaardRegionSystem.alphaBoundary_swap_alphaComponentDomain`,
`TauCeti.HeegaardRegionSystem.betaArcBoundary_betaBoundary_swap_alphaComponentDomain`), and its
Maslov index is `χ + k` for the Euler characteristic `χ` and the number `k` of boundary circles
of the component of `Σ` cut along the `β`-curves
(`TauCeti.HeegaardRegionSystem.maslovIndex_swap_alphaComponentDomain`).

* **Periodicity.** When distinct basepoints lie in distinct components of `Σ - α` and of `Σ - β`,
  `P(zᵢ)` vanishes at every basepoint, and its boundary is a combination of whole curves, so it is
  a periodic domain (`TauCeti.HeegaardRegionSystem.pointStabilizationDomain_mem_periodicDomains`).
* **The relation.** When moreover every region lies in the component of some basepoint, the whole
  surface is both `∑ᵢ A(zᵢ)` and `∑ᵢ B(zᵢ)`, so `∑ᵢ P(zᵢ) = 0`
  (`TauCeti.HeegaardRegionSystem.sum_pointStabilizationDomain`). This is the only relation when
  `Σ` is connected: if `∑ᵢ cᵢ P(zᵢ) = 0`, the function `∑ᵢ cᵢ A(zᵢ) = ∑ᵢ cᵢ B(zᵢ)` is constant
  across every `β`-arc, as the left side is, and across every `α`-arc, as the right side is, so it
  is constant on the connected surface, and its value `cᵢ` at `zᵢ` does not depend on `i`
  (`TauCeti.HeegaardRegionSystem.eq_of_sum_smul_pointStabilizationDomain_eq_zero` and
  `TauCeti.HeegaardRegionSystem.sum_smul_pointStabilizationDomain_eq_zero_iff`). So the classes
  `P(zᵢ)` for `zᵢ ≠ z₀` are linearly independent
  (`TauCeti.HeegaardRegionSystem.linearIndependent_pointStabilizationDomain`): they span a free
  subgroup of rank `b - 1`, the rank of `H₂(Y_b; ℤ)` beyond that of `H₂(Y; ℤ)`.
* **Maslov index.** When the components of `zᵢ` in `Σ - α` and in `Σ - β` are spheres with holes,
  `A(zᵢ)` and `B(zᵢ)` both have Maslov index two, so `P(zᵢ)` has Maslov index zero
  (`TauCeti.HeegaardRegionSystem.maslovIndex_pointStabilizationDomain_eq_zero`): these classes do
  not change the relative Maslov grading.
* **Adding a basepoint.** For the basepoint added in a region by
  `TauCeti.HeegaardRegionSystem.addBasepoint`, the components of the lens containing it are the
  lens with the `α`-crescent in `Σ - α` and the lens with the `β`-crescent in `Σ - β`, so its class
  is the difference `C_α - C_β` of the two crescents, the new periodic domain of
  `TauCeti.HeegaardRegionSystem.addBasepointPeriodicDomainsEquiv`
  (`TauCeti.HeegaardRegionSystem.pointStabilizationDomain_addBasepoint_inr`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.pointStabilizationDomain`: the domain `A(z) - B(z)` of a
  basepoint.

## Main results

* `TauCeti.HeegaardRegionSystem.pointStabilizationDomain_mem_periodicDomains`: it is periodic.
* `TauCeti.HeegaardRegionSystem.sum_smul_pointStabilizationDomain_eq_zero_iff`: in a balanced
  diagram on a connected surface, `∑ᵢ cᵢ P(zᵢ) = 0` exactly when all `cᵢ` are equal.
* `TauCeti.HeegaardRegionSystem.linearIndependent_pointStabilizationDomain`: the classes of all
  basepoints but one are linearly independent.
* `TauCeti.HeegaardRegionSystem.maslovIndex_pointStabilizationDomain_eq_zero`: the classes have
  Maslov index zero.
* `TauCeti.HeegaardRegionSystem.pointStabilizationDomain_addBasepoint_inr`: the class of an added
  basepoint is the difference of the two crescents.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §10
  (the auxiliary diagram of `Y # (b - 1) (S¹ × S²)` and the twisted coefficients of multipointed
  diagrams).
* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3 (multipointed Heegaard diagrams
  and their periodic domains).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

open Finset

/-! ### The components of `Σ - β` -/

section BetaComponent

/-- The domain of a component of `Σ - β`, a component of `Σ - α` of the exchanged diagram, has no
`α`-boundary. -/
@[simp]
theorem alphaBoundary_swap_alphaComponentDomain (r₀ : Region) :
    H.alphaBoundary (H.swap.alphaComponentDomain r₀) = 0 := by
  rw [← betaBoundary_swap H]
  exact H.swap.betaBoundary_alphaComponentDomain r₀

/-- The `β`-boundary of the domain of a component of `Σ - β` is a combination of whole
`β`-curves. -/
@[simp]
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

/-! ### The point-stabilization domains -/

/-- The **point-stabilization domain** `P(z) = A(z) - B(z)` of the basepoint `z`: the domain of
the component of `Σ - α` containing `z` minus the domain of the component of `Σ - β` containing
`z`, which is the component of `Σ - α` of the exchanged diagram `H.swap`. In a balanced geometric
diagram it is the domain of the sphere bounding a ball around `z`. -/
noncomputable def pointStabilizationDomain (z : Basepoint) : Region → ℤ :=
  H.alphaComponentDomain (H.basepoint z) - H.swap.alphaComponentDomain (H.basepoint z)

theorem pointStabilizationDomain_def (z : Basepoint) :
    H.pointStabilizationDomain z =
      H.alphaComponentDomain (H.basepoint z) - H.swap.alphaComponentDomain (H.basepoint z) :=
  (rfl)

/-- The `α`-boundary of a point-stabilization domain is a combination of whole `α`-curves. -/
@[simp]
theorem alphaArcBoundary_alphaBoundary_pointStabilizationDomain (z : Basepoint) :
    H.alphaArcBoundary (H.alphaBoundary (H.pointStabilizationDomain z)) = 0 := by
  simp [pointStabilizationDomain_def]

/-- The `β`-boundary of a point-stabilization domain is a combination of whole `β`-curves. -/
@[simp]
theorem betaArcBoundary_betaBoundary_pointStabilizationDomain (z : Basepoint) :
    H.betaArcBoundary (H.betaBoundary (H.pointStabilizationDomain z)) = 0 := by
  simp [pointStabilizationDomain_def]

/-- A point-stabilization domain connects every generator to itself. -/
theorem isDomainBetween_pointStabilizationDomain (x : H.Generator) (z : Basepoint) :
    H.IsDomainBetween x x (H.pointStabilizationDomain z) :=
  isDomainBetween_self_iff_arcBoundary_eq_zero.mpr ⟨by simp, by simp⟩

variable {H}

/-- When distinct basepoints lie in distinct components of `Σ - α` and of `Σ - β`, the
point-stabilization domain of `z` has multiplicity zero at every basepoint: one at `z` in both
`A(z)` and `B(z)`, and zero at the other basepoints in both. -/
theorem pointStabilizationDomain_apply_basepoint
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβ : ∀ z z', H.swap.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (z z' : Basepoint) : H.pointStabilizationDomain z (H.basepoint z') = 0 := by
  rw [pointStabilizationDomain_def, Pi.sub_apply]
  by_cases h : z' = z
  · subst h
    simp
  · rw [alphaComponentDomain_of_not_sameAlphaComponent fun h' => h (hα _ _ h'),
      alphaComponentDomain_of_not_sameAlphaComponent fun h' => h (hβ _ _ h'), sub_zero]

/-- **The point-stabilization domains are periodic** when distinct basepoints lie in distinct
components of `Σ - α` and of `Σ - β`. -/
theorem pointStabilizationDomain_mem_periodicDomains
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβ : ∀ z z', H.swap.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (z : Basepoint) : H.pointStabilizationDomain z ∈ H.periodicDomains :=
  mem_periodicDomains_iff.mpr ⟨pointStabilizationDomain_apply_basepoint hα hβ z, by simp,
    by simp⟩

section Relation

variable [Fintype Basepoint]

/-- **The relation between the point-stabilization domains.** In a balanced diagram, where every
region lies in the component of `Σ - α` of exactly one basepoint and in the component of `Σ - β`
of exactly one basepoint, the point-stabilization domains sum to zero: both `∑ᵢ A(zᵢ)` and
`∑ᵢ B(zᵢ)` are the whole surface. -/
theorem sum_pointStabilizationDomain
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβ : ∀ z z', H.swap.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hαcover : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z))
    (hβcover : ∀ r, ∃ z, H.swap.SameAlphaComponent r (H.basepoint z)) :
    ∑ z, H.pointStabilizationDomain z = 0 := by
  have hB := H.swap.sum_alphaComponentDomain_basepoint (by simpa using hβ) (by simpa using hβcover)
  rw [swap_basepoint] at hB
  simp only [pointStabilizationDomain_def, sum_sub_distrib, sum_alphaComponentDomain_basepoint hα
    hαcover, hB, sub_self]

/-- **The point-stabilization domains satisfy no other relation** on a connected surface. Let
distinct basepoints lie in distinct components of `Σ - α`, and let any two regions be joined by a
chain of regions, consecutive ones on the two sides of an `α`- or a `β`-arc. If
`∑ᵢ cᵢ P(zᵢ) = 0`, then all `cᵢ` are equal. -/
theorem eq_of_sum_smul_pointStabilizationDomain_eq_zero
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hconn : ∀ r r', Relation.EqvGen (fun a b => (∃ p, H.alphaLeft p = a ∧ H.alphaRight p = b) ∨
      ∃ p, H.betaLeft p = a ∧ H.betaRight p = b) r r')
    {c : Basepoint → ℤ} (hc : ∑ z, c z • H.pointStabilizationDomain z = 0) (z z' : Basepoint) :
    c z = c z' := by
  -- The function `f = ∑ᵢ cᵢ A(zᵢ)` is also `∑ᵢ cᵢ B(zᵢ)`.
  set f : Region → ℤ := ∑ z, c z • H.alphaComponentDomain (H.basepoint z) with hf_def
  have hf : f = ∑ z, c z • H.swap.alphaComponentDomain (H.basepoint z) := by
    rw [← sub_eq_zero, ← hc]
    simp only [hf_def, pointStabilizationDomain_def, smul_sub, sum_sub_distrib]
  -- So `f` is constant across every `β`-arc, like each `A(zᵢ)`, and across every `α`-arc, like
  -- each `B(zᵢ)`, hence constant on the connected surface.
  have hβarc (p : Point) : f (H.betaLeft p) = f (H.betaRight p) := by
    simp only [hf_def, Finset.sum_apply, Pi.smul_apply]
    exact sum_congr rfl fun z _ => by
      rw [alphaComponentDomain_eq_of_sameAlphaComponent (H.sameAlphaComponent_betaLeft_betaRight p)]
  have hαarc (p : Point) : f (H.alphaLeft p) = f (H.alphaRight p) := by
    simp only [hf, Finset.sum_apply, Pi.smul_apply]
    exact sum_congr rfl fun z _ => by
      rw [alphaComponentDomain_eq_of_sameAlphaComponent
        (H.sameAlphaComponent_swap_alphaLeft_alphaRight p)]
  have hconst : f (H.basepoint z) = f (H.basepoint z') :=
    Relation.eqvGen_le (r' := InvImage Eq f)
      (by rintro a b (⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩); exacts [hαarc p, hβarc p]) _ _
      (hconn (H.basepoint z) (H.basepoint z'))
  -- Its value at the basepoint `zᵢ` is `cᵢ`.
  rwa [hf_def, sum_smul_alphaComponentDomain_basepoint_apply (ι := fun z => z) hα c (.refl _),
    sum_smul_alphaComponentDomain_basepoint_apply (ι := fun z => z) hα c (.refl _)] at hconst

/-- **The relations between the point-stabilization domains** of a balanced diagram on a
connected surface: `∑ᵢ cᵢ P(zᵢ) = 0` exactly when all the coefficients `cᵢ` are equal. -/
theorem sum_smul_pointStabilizationDomain_eq_zero_iff
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβ : ∀ z z', H.swap.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hαcover : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z))
    (hβcover : ∀ r, ∃ z, H.swap.SameAlphaComponent r (H.basepoint z))
    (hconn : ∀ r r', Relation.EqvGen (fun a b => (∃ p, H.alphaLeft p = a ∧ H.alphaRight p = b) ∨
      ∃ p, H.betaLeft p = a ∧ H.betaRight p = b) r r')
    {c : Basepoint → ℤ} :
    ∑ z, c z • H.pointStabilizationDomain z = 0 ↔ ∀ z z', c z = c z' := by
  refine ⟨eq_of_sum_smul_pointStabilizationDomain_eq_zero hα hconn, fun h => ?_⟩
  rcases isEmpty_or_nonempty Basepoint with hB | ⟨⟨z₀⟩⟩
  · simp
  · rw [sum_congr rfl fun z _ => by rw [h z z₀], ← smul_sum,
      sum_pointStabilizationDomain hα hβ hαcover hβcover, smul_zero]

omit [Fintype Basepoint] in
/-- **The point-stabilization domains of all basepoints but one are linearly independent** when
distinct basepoints lie in distinct components of `Σ - α` and the surface is connected. In a
balanced diagram with `b` basepoints they span a free subgroup of rank `b - 1` of the periodic
domains. -/
theorem linearIndependent_pointStabilizationDomain [Finite Basepoint]
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hconn : ∀ r r', Relation.EqvGen (fun a b => (∃ p, H.alphaLeft p = a ∧ H.alphaRight p = b) ∨
      ∃ p, H.betaLeft p = a ∧ H.betaRight p = b) r r')
    (z₀ : Basepoint) :
    LinearIndependent ℤ fun z : {z // z ≠ z₀} => H.pointStabilizationDomain z := by
  classical
  have := Fintype.ofFinite Basepoint
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  -- Extend the coefficients by `0` at `z₀`.
  set c : Basepoint → ℤ := fun z => if h : z = z₀ then 0 else g ⟨z, h⟩ with hc_def
  have hc : ∑ z : {z // z ≠ z₀}, c z • H.pointStabilizationDomain z = 0 := by
    rw [← hg]
    exact sum_congr rfl fun z _ => by simp [hc_def, z.property]
  rw [← Finset.sum_subtype (univ.erase z₀) (p := (· ≠ z₀)) (by simp)
    (fun z => c z • H.pointStabilizationDomain z), Finset.sum_erase univ (by simp [hc_def])] at hc
  simpa [hc_def, i.property] using eq_of_sum_smul_pointStabilizationDomain_eq_zero hα hconn hc i z₀

end Relation

/-! ### Maslov indices -/

section Maslov

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

variable (H) in
/-- **The Maslov index of a point-stabilization domain** is the difference `(χ_α + k_α) -
(χ_β + k_β)` of the Euler characteristics plus numbers of boundary circles of the components of
the basepoint in `Σ` cut along the `α`-curves and along the `β`-curves. -/
theorem maslovIndex_pointStabilizationDomain (χ : Region → ℤ) (x y : H.Generator)
    (z : Basepoint) :
    H.maslovIndex χ x y (H.pointStabilizationDomain z) =
      (H.alphaComponentEuler χ (H.basepoint z) + H.alphaComponentBoundaryCount (H.basepoint z)) -
        (H.swap.alphaComponentEuler χ (H.basepoint z) +
          H.swap.alphaComponentBoundaryCount (H.basepoint z)) := by
  rw [pointStabilizationDomain_def, map_sub, maslovIndex_alphaComponentDomain,
    maslovIndex_swap_alphaComponentDomain]

/-- **The point-stabilization domains have Maslov index zero** when the components of the
basepoint in `Σ` cut along the `α`-curves and along the `β`-curves are spheres with holes, as they
are in a balanced diagram: both `A(z)` and `B(z)` have Maslov index two. -/
theorem maslovIndex_pointStabilizationDomain_eq_zero {χ : Region → ℤ} {z : Basepoint}
    (hχα : H.alphaComponentEuler χ (H.basepoint z) =
      2 - H.alphaComponentBoundaryCount (H.basepoint z))
    (hχβ : H.swap.alphaComponentEuler χ (H.basepoint z) =
      2 - H.swap.alphaComponentBoundaryCount (H.basepoint z)) (x y : H.Generator) :
    H.maslovIndex χ x y (H.pointStabilizationDomain z) = 0 := by
  rw [maslovIndex_pointStabilizationDomain, hχα, hχβ]
  push_cast
  ring

end Maslov

/-! ### Adding a basepoint -/

section AddBasepoint

variable (H) (r₀ : Region)

/-- After adding a basepoint in the region `r₀`, the component of `Σ - α` containing the lens is
the lens together with the `α`-crescent. -/
theorem sameAlphaComponent_addBasepoint_lens_iff {r : Region ⊕ Fin 3} :
    (H.addBasepoint r₀).SameAlphaComponent r (Sum.inr 2) ↔ r = Sum.inr 0 ∨ r = Sum.inr 2 := by
  constructor
  · intro h
    have := h.apply_eq (f := fun r => r = Sum.inr 0 ∨ r = Sum.inr 2) fun p => by
      rcases p with p | k
      · simp
      · fin_cases k <;> simp
    simpa using this
  · rintro (rfl | rfl)
    · simpa using ((H.addBasepoint r₀).sameAlphaComponent_betaLeft_betaRight (Sum.inr 0)).symm
    · rfl

/-- After adding a basepoint in the region `r₀`, the component of `Σ - β` containing the lens is
the lens together with the `β`-crescent. -/
theorem sameAlphaComponent_swap_addBasepoint_lens_iff {r : Region ⊕ Fin 3} :
    (H.addBasepoint r₀).swap.SameAlphaComponent r (Sum.inr 2) ↔
      r = Sum.inr 1 ∨ r = Sum.inr 2 := by
  constructor
  · intro h
    have := h.apply_eq (f := fun r => r = Sum.inr 1 ∨ r = Sum.inr 2) fun p => by
      rcases p with p | k
      · simp
      · fin_cases k <;> simp
    simpa using this
  · rintro (rfl | rfl)
    · simpa using
        ((H.addBasepoint r₀).sameAlphaComponent_swap_alphaLeft_alphaRight (Sum.inr 1)).symm
    · rfl

/-- **The point-stabilization class of an added basepoint** is the difference `C_α - C_β` of the
`α`- and `β`-crescents, the new periodic domain of
`TauCeti.HeegaardRegionSystem.addBasepointPeriodicDomainsEquiv`: the components of the lens in
`Σ - α` and `Σ - β` are the lens with one crescent each. -/
theorem pointStabilizationDomain_addBasepoint_inr :
    (H.addBasepoint r₀).pointStabilizationDomain (Sum.inr ()) =
      (H.addBasepointPeriodicDomainsEquiv r₀ (0, 1) : Region ⊕ Fin 3 → ℤ) := by
  classical
  have hA (r : Region ⊕ Fin 3) : (H.addBasepoint r₀).alphaComponentDomain (Sum.inr 2) r =
      if r = Sum.inr 0 ∨ r = Sum.inr 2 then 1 else 0 := by
    split_ifs with h
    · exact alphaComponentDomain_of_sameAlphaComponent
        ((H.sameAlphaComponent_addBasepoint_lens_iff r₀).mpr h)
    · exact alphaComponentDomain_of_not_sameAlphaComponent
        (mt (H.sameAlphaComponent_addBasepoint_lens_iff r₀).mp h)
  have hB (r : Region ⊕ Fin 3) : (H.addBasepoint r₀).swap.alphaComponentDomain (Sum.inr 2) r =
      if r = Sum.inr 1 ∨ r = Sum.inr 2 then 1 else 0 := by
    split_ifs with h
    · exact alphaComponentDomain_of_sameAlphaComponent
        ((H.sameAlphaComponent_swap_addBasepoint_lens_iff r₀).mpr h)
    · exact alphaComponentDomain_of_not_sameAlphaComponent
        (mt (H.sameAlphaComponent_swap_addBasepoint_lens_iff r₀).mp h)
  ext (r | k)
  · simp [pointStabilizationDomain_def, hA, hB]
  · fin_cases k <;> simp [pointStabilizationDomain_def, hA, hB]

end AddBasepoint

end HeegaardRegionSystem

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.LowDimTopology.Heegaard.AddBasepoint
public import TauCeti.LowDimTopology.Heegaard.AlphaComponent
public import TauCeti.LowDimTopology.Heegaard.BetaComponent

/-!
# The point-stabilization periodic domains of a multipointed Heegaard diagram

Let `(Σ, α, β, z₁, …, z_b)` be a balanced multipointed Heegaard diagram of a closed `3`-manifold
`Y`: each component of `Σ - α` and each component of `Σ - β` contains exactly one basepoint. Its
periodic domains, the domains with multiplicity zero at every basepoint whose boundary is a
combination of whole curves, represent `H₂(Y_b; ℤ)`, where `Y_b = Y # (S¹ × S²) # ⋯ # (S¹ × S²)`
has `b - 1` copies of `S¹ × S²`; this is also the group of periodic domains of the singly pointed
diagram of `Y_b` obtained by joining the basepoint regions
(`TauCeti.HeegaardRegionSystem.joinBasepointsPeriodicDomainsEquiv`). Besides the classes of
`H₂(Y; ℤ)`, it contains explicit classes coming from the basepoints. For a basepoint `z`, let
`A(z)` and `B(z)` be the domains of the components of `Σ - α` and of `Σ - β` containing it
(`TauCeti.HeegaardRegionSystem.alphaComponentDomain`,
`TauCeti.HeegaardRegionSystem.betaComponentDomain`). The **point-stabilization domain**

`S(z) = A(z) - B(z)`

(`TauCeti.HeegaardRegionSystem.pointStabilizationDomain`) has boundary a combination of whole
`α`- and `β`-curves, and multiplicity `1 - 1 = 0` at `z` and `0 - 0 = 0` at every other
basepoint, so it is a periodic domain
(`TauCeti.HeegaardRegionSystem.pointStabilizationDomain_mem_periodicDomains`). Geometrically,
capped off by the compression discs, it is the sphere of an `S¹ × S²` summand of `Y_b`; this
identification is not formalized here. Accordingly it pairs to zero with the first Chern class:
when both components are spheres with holes, as in a diagram of a closed `3`-manifold, its Maslov
index vanishes at every generator
(`TauCeti.HeegaardRegionSystem.maslovIndex_pointStabilizationDomain_eq_zero`). When a basepoint
is added inside a small `α`-circle and a small `β`-circle, the point-stabilization domain of the
new basepoint is the difference of the two crescents
(`TauCeti.HeegaardRegionSystem.pointStabilizationDomain_addBasepoint_inr`), the class by which
`TauCeti.HeegaardRegionSystem.addBasepointPeriodicDomainsEquiv` enlarges the periodic domains.

These classes satisfy exactly one relation. Their sum is the difference of two decompositions of
the whole surface, `∑ᵢ A(zᵢ) = Σ = ∑ᵢ B(zᵢ)`, so it vanishes
(`TauCeti.HeegaardRegionSystem.sum_pointStabilizationDomain`). Conversely, when `Σ` is connected,
that is, when every domain without boundary is a multiple of the whole surface, a combination
`∑ᵢ cᵢ S(zᵢ)` vanishes only when all the `cᵢ` are equal
(`TauCeti.HeegaardRegionSystem.sum_smul_pointStabilizationDomain_eq_zero_iff`): the domain
`∑ᵢ cᵢ A(zᵢ) = ∑ᵢ cᵢ B(zᵢ)` then has no boundary, so it is constant, and its value at `zᵢ` is
`cᵢ`. Connectedness in this sense follows when any two regions are joined by a chain of regions
across `α`- and `β`-arcs
(`TauCeti.HeegaardRegionSystem.IsSurfaceConnected.apply_eq_of_boundary_eq_zero`). So the
point-stabilization domains of all basepoints but one are linearly independent
(`TauCeti.HeegaardRegionSystem.linearIndependent_pointStabilizationDomain`), and they span a
free subgroup of rank `b - 1` of the periodic domains, the classes of the `b - 1` spheres of the
`S¹ × S²` summands of `Y_b`. On the incidence data this subgroup is named explicitly; the
complementary classes of `H₂(Y; ℤ)` are not singled out here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.pointStabilizationDomain`: the difference `A(z) - B(z)` of the
  domains of the components of `Σ - α` and of `Σ - β` containing the basepoint `z`.

## Main results

* `TauCeti.HeegaardRegionSystem.pointStabilizationDomain_swap`: exchanging the two kinds of
  curves (`TauCeti.HeegaardRegionSystem.swap`) negates it.
* `TauCeti.HeegaardRegionSystem.pointStabilizationDomain_mem_periodicDomains`: in a diagram whose
  basepoints lie in distinct components of `Σ - α` and of `Σ - β`, it is a periodic domain.
* `TauCeti.HeegaardRegionSystem.maslovIndex_pointStabilizationDomain_eq_zero`: its Maslov index
  vanishes when both components are spheres with holes.
* `TauCeti.HeegaardRegionSystem.sum_pointStabilizationDomain`: in a balanced diagram the
  point-stabilization domains add up to zero.
* `TauCeti.HeegaardRegionSystem.sum_smul_pointStabilizationDomain_eq_zero_iff`: on a connected
  surface this is their only relation.
* `TauCeti.HeegaardRegionSystem.linearIndependent_pointStabilizationDomain`: the
  point-stabilization domains of all basepoints but one are linearly independent.
* `TauCeti.HeegaardRegionSystem.pointStabilizationDomain_addBasepoint_inr`: for an added
  basepoint it is the difference of the two crescents.
* `TauCeti.HeegaardRegionSystem.sameAlphaComponent_addBasepoint_lens_iff`,
  `TauCeti.HeegaardRegionSystem.sameAlphaComponent_addBasepoint_inl_iff` and their `Σ - β`
  counterparts: after adding a basepoint, the component of the lens is the disc bounded by the
  new circle, and two old regions share a component exactly when they did before.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §10
  (multipointed diagrams of `Y` as singly pointed diagrams of `Y # (S¹ × S²) # ⋯ # (S¹ × S²)`,
  and the twisted coefficients in `𝔽[H₂]`).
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

/-! ### Exchanging the two kinds of curves -/

/-- The components of `Σ - α` of the exchanged diagram `H.swap` are the components of `Σ - β`. -/
@[simp]
theorem sameAlphaComponent_swap_iff {r r' : Region} :
    H.swap.SameAlphaComponent r r' ↔ H.SameBetaComponent r r' := by
  simp only [sameAlphaComponent_iff, sameBetaComponent_iff, swap_betaLeft, swap_betaRight]

/-- The components of `Σ - β` of the exchanged diagram `H.swap` are the components of `Σ - α`. -/
@[simp]
theorem sameBetaComponent_swap_iff {r r' : Region} :
    H.swap.SameBetaComponent r r' ↔ H.SameAlphaComponent r r' := by
  simp only [sameAlphaComponent_iff, sameBetaComponent_iff, swap_alphaLeft, swap_alphaRight]

/-- The domain of a component of `Σ - α` of the exchanged diagram is the domain of the component
of `Σ - β`. -/
@[simp]
theorem alphaComponentDomain_swap (r₀ : Region) :
    H.swap.alphaComponentDomain r₀ = H.betaComponentDomain r₀ := by
  ext r
  by_cases h : H.SameBetaComponent r r₀
  · rw [alphaComponentDomain_of_sameAlphaComponent ((H.sameAlphaComponent_swap_iff).2 h),
      betaComponentDomain_of_sameBetaComponent h]
  · rw [alphaComponentDomain_of_not_sameAlphaComponent (mt (H.sameAlphaComponent_swap_iff).1 h),
      betaComponentDomain_of_not_sameBetaComponent h]

/-- The domain of a component of `Σ - β` of the exchanged diagram is the domain of the component
of `Σ - α`. -/
@[simp]
theorem betaComponentDomain_swap (r₀ : Region) :
    H.swap.betaComponentDomain r₀ = H.alphaComponentDomain r₀ := by
  simpa using (H.swap.alphaComponentDomain_swap r₀).symm

/-! ### The point-stabilization domains -/

/-- The **point-stabilization domain** `S(z) = A(z) - B(z)` at the basepoint `z`: the domain of
the component of `Σ - α` containing `z` minus the domain of the component of `Σ - β` containing
it. In a balanced diagram of `Y` it is the periodic domain of the sphere of an `S¹ × S²` summand
of `Y_b`. -/
noncomputable def pointStabilizationDomain (z : Basepoint) : Region → ℤ :=
  H.alphaComponentDomain (H.basepoint z) - H.betaComponentDomain (H.basepoint z)

theorem pointStabilizationDomain_def (z : Basepoint) :
    H.pointStabilizationDomain z =
      H.alphaComponentDomain (H.basepoint z) - H.betaComponentDomain (H.basepoint z) :=
  (rfl)

/-- Exchanging the two kinds of curves negates a point-stabilization domain: `B(z) - A(z)`. -/
@[simp]
theorem pointStabilizationDomain_swap (z : Basepoint) :
    H.swap.pointStabilizationDomain z = -H.pointStabilizationDomain z := by
  simp [pointStabilizationDomain_def]

/-- **The point-stabilization domains of a subfamily of the basepoints.** Keeping only the
basepoints `ι i` of a diagram, by moving its basepoints along the identity relabelling of the
regions, does not change the point-stabilization domains of the kept basepoints. -/
@[simp]
theorem pointStabilizationDomain_mapRegion_id {Basepoint' : Type*} (ι : Basepoint' → Basepoint)
    (i : Basepoint') :
    (H.mapRegion Function.surjective_id (H.basepoint ∘ ι)).pointStabilizationDomain i =
      H.pointStabilizationDomain (ι i) := by
  simp [pointStabilizationDomain_def]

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

/-- When distinct basepoints lie in distinct components of `Σ - α` and of `Σ - β`, every
point-stabilization domain has multiplicity zero at every basepoint: at its own basepoint both
components have multiplicity one, and at the others both have multiplicity zero. -/
theorem pointStabilizationDomain_apply_basepoint
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβ : ∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (z z' : Basepoint) : H.pointStabilizationDomain z (H.basepoint z') = 0 := by
  rw [pointStabilizationDomain_def, Pi.sub_apply]
  obtain rfl | hzz' := eq_or_ne z' z
  · rw [alphaComponentDomain_self, betaComponentDomain_self, sub_self]
  · rw [alphaComponentDomain_of_not_sameAlphaComponent fun h => hzz' (hα _ _ h),
      betaComponentDomain_of_not_sameBetaComponent fun h => hzz' (hβ _ _ h), sub_self]

/-- **Point-stabilization domains are periodic.** When distinct basepoints lie in distinct
components of `Σ - α` and of `Σ - β`, as in a balanced diagram, the difference of the domains of
the components of `Σ - α` and of `Σ - β` containing a basepoint is a periodic domain. -/
theorem pointStabilizationDomain_mem_periodicDomains
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβ : ∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (z : Basepoint) : H.pointStabilizationDomain z ∈ H.periodicDomains :=
  mem_periodicDomains_iff.2 ⟨pointStabilizationDomain_apply_basepoint hα hβ z, by simp, by simp⟩

section Maslov

variable [Fintype Point] [Fintype Region] [DecidableEq Region]

variable (H) in
/-- The Maslov index of a point-stabilization domain is the difference `χ(C) + k(C) - χ(C') - k(C')`
of the Euler characteristics plus numbers of boundary circles of the components `C` of `Σ` cut
along the `α`-curves and `C'` of `Σ` cut along the `β`-curves containing the basepoint. -/
theorem maslovIndex_pointStabilizationDomain (χ : Region → ℤ) (x y : H.Generator)
    (z : Basepoint) :
    H.maslovIndex χ x y (H.pointStabilizationDomain z) =
      H.alphaComponentEuler χ (H.basepoint z) + H.alphaComponentBoundaryCount (H.basepoint z) -
        (H.betaComponentEuler χ (H.basepoint z) +
          H.betaComponentBoundaryCount (H.basepoint z)) := by
  rw [pointStabilizationDomain_def, map_sub, maslovIndex_alphaComponentDomain,
    maslovIndex_betaComponentDomain]

/-- **Point-stabilization domains have Maslov index zero.** When the components of `Σ` cut along
the `α`-curves and along the `β`-curves containing the basepoint are spheres with holes, as in a
balanced diagram of a closed `3`-manifold, both component domains have Maslov index two, so the
point-stabilization domain has Maslov index zero at any two generators. -/
theorem maslovIndex_pointStabilizationDomain_eq_zero {χ : Region → ℤ} {z : Basepoint}
    (hχα : H.alphaComponentEuler χ (H.basepoint z) =
      2 - H.alphaComponentBoundaryCount (H.basepoint z))
    (hχβ : H.betaComponentEuler χ (H.basepoint z) =
      2 - H.betaComponentBoundaryCount (H.basepoint z))
    (x y : H.Generator) :
    H.maslovIndex χ x y (H.pointStabilizationDomain z) = 0 := by
  rw [pointStabilizationDomain_def, map_sub, H.maslovIndex_alphaComponentDomain_eq_two hχα,
    H.maslovIndex_betaComponentDomain_eq_two hχβ, sub_self]

end Maslov

section Relation

variable [Fintype Basepoint]

/-- **The relation among the point-stabilization domains.** In a balanced diagram, where every
region lies in the component of `Σ - α` of exactly one basepoint and in the component of `Σ - β`
of exactly one basepoint, the point-stabilization domains add up to zero: both the domains of the
components of `Σ - α` and those of the components of `Σ - β` add up to the whole surface. -/
theorem sum_pointStabilizationDomain
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hαcover : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z))
    (hβ : ∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) :
    ∑ z, H.pointStabilizationDomain z = 0 := by
  simp only [pointStabilizationDomain_def, sum_sub_distrib,
    sum_alphaComponentDomain_basepoint hα hαcover, sum_betaComponentDomain_basepoint hβ hβcover,
    sub_self]

/-- On a connected surface, a vanishing combination of the point-stabilization domains has equal
coefficients, when the basepoints lie in distinct components of `Σ - α`. Connectedness is the
condition that a domain without boundary is constant. -/
theorem eq_of_sum_smul_pointStabilizationDomain_eq_zero
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hconn : ∀ D : Region → ℤ, H.alphaBoundary D = 0 → H.betaBoundary D = 0 → ∀ r r', D r = D r')
    {c : Basepoint → ℤ} (hc : ∑ z, c z • H.pointStabilizationDomain z = 0) (z z' : Basepoint) :
    c z = c z' := by
  set D := ∑ w, c w • H.alphaComponentDomain (H.basepoint w) with hD
  have hDβ : D = ∑ w, c w • H.betaComponentDomain (H.basepoint w) := by
    rw [← sub_eq_zero, hD, ← sum_sub_distrib, ← hc]
    simp only [pointStabilizationDomain_def, smul_sub]
  have hconst := hconn D
    (by simp only [hDβ, map_sum, map_zsmul, alphaBoundary_betaComponentDomain, smul_zero,
      sum_const_zero])
    (by simp only [hD, map_sum, map_zsmul, betaBoundary_alphaComponentDomain, smul_zero,
      sum_const_zero])
    (H.basepoint z) (H.basepoint z')
  have happly (w : Basepoint) : D (H.basepoint w) = c w := by
    rw [hD, Finset.sum_apply, sum_eq_single w (fun v _ hvw => by
        rw [Pi.smul_apply, alphaComponentDomain_of_not_sameAlphaComponent
          fun h => hvw (hα _ _ h).symm, smul_zero]) (by simp), Pi.smul_apply,
      alphaComponentDomain_self, smul_eq_mul, mul_one]
  rwa [happly, happly] at hconst

/-- **The point-stabilization domains satisfy only one relation.** In a balanced diagram on a
connected surface, a combination `∑ᵢ cᵢ S(zᵢ)` of the point-stabilization domains vanishes
exactly when all the coefficients `cᵢ` are equal. Connectedness is the condition that a domain
without boundary is constant. -/
theorem sum_smul_pointStabilizationDomain_eq_zero_iff
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hαcover : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z))
    (hβ : ∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z))
    (hconn : ∀ D : Region → ℤ, H.alphaBoundary D = 0 → H.betaBoundary D = 0 → ∀ r r', D r = D r')
    {c : Basepoint → ℤ} :
    ∑ z, c z • H.pointStabilizationDomain z = 0 ↔ ∀ z z', c z = c z' := by
  refine ⟨eq_of_sum_smul_pointStabilizationDomain_eq_zero hα hconn, fun hc => ?_⟩
  rcases isEmpty_or_nonempty Basepoint with hB | ⟨⟨z₀⟩⟩
  · simp
  · rw [sum_congr rfl fun z _ => by rw [hc z z₀], ← smul_sum,
      sum_pointStabilizationDomain hα hαcover hβ hβcover, smul_zero]

end Relation

/-- **The point-stabilization domains of all basepoints but one are linearly independent.** When
the basepoints lie in distinct components of `Σ - α` and the surface is connected, that is, a
domain without boundary is constant, the point-stabilization domains of the basepoints other than
`z₀` are linearly independent, so they span a free abelian group of rank `b - 1`. When the
basepoints also lie in distinct components of `Σ - β`, these are periodic domains, the classes of
the spheres of the `S¹ × S²` summands of `Y_b`. -/
theorem linearIndependent_pointStabilizationDomain
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hconn : ∀ D : Region → ℤ, H.alphaBoundary D = 0 → H.betaBoundary D = 0 → ∀ r r', D r = D r')
    (z₀ : Basepoint) :
    LinearIndependent ℤ fun z : {z // z ≠ z₀} => H.pointStabilizationDomain z := by
  classical
  have := H.finite_basepoint (basepoint_injective_of_sameAlphaComponent hα)
  have := Fintype.ofFinite Basepoint
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  -- Extend the coefficients by zero at `z₀`; the extended combination is the given one.
  let c : Basepoint → ℤ := fun z => if h : z = z₀ then 0 else g ⟨z, h⟩
  have hc : ∑ z, c z • H.pointStabilizationDomain z = 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun z => z = z₀), ← hg]
    refine (congrArg₂ (· + ·) (sum_eq_zero fun i _ => ?_) (sum_congr rfl fun i _ => ?_)).trans
      (zero_add _)
    · simp [c, i.property]
    · simp [c, i.property]
  have h := eq_of_sum_smul_pointStabilizationDomain_eq_zero hα hconn hc i z₀
  simpa [c, i.property] using h

section AddBasepoint

variable (r₀ : Region)

/-- After adding a basepoint in the lens inside a small `α`-circle and a small `β`-circle, the
component of `Σ - α` of the lens is the disc bounded by the `α`-circle: the lens and the
`α`-crescent. -/
theorem sameAlphaComponent_addBasepoint_lens_iff {r : Region ⊕ Fin 3} :
    (H.addBasepoint r₀).SameAlphaComponent r (Sum.inr 2) ↔ r = Sum.inr 0 ∨ r = Sum.inr 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · refine (h.apply_eq (f := fun r => r = Sum.inr 0 ∨ r = Sum.inr 2) fun p => ?_).mpr (.inr rfl)
    rcases p with p | k
    · simp
    · fin_cases k <;> simp
  · rintro (rfl | rfl)
    · simpa using ((H.addBasepoint r₀).sameAlphaComponent_betaLeft_betaRight (Sum.inr 0)).symm
    · rfl

/-- After adding a basepoint, the component of `Σ - β` of the lens is the disc bounded by the
`β`-circle: the lens and the `β`-crescent. -/
theorem sameBetaComponent_addBasepoint_lens_iff {r : Region ⊕ Fin 3} :
    (H.addBasepoint r₀).SameBetaComponent r (Sum.inr 2) ↔ r = Sum.inr 1 ∨ r = Sum.inr 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · refine (h.apply_eq (f := fun r => r = Sum.inr 1 ∨ r = Sum.inr 2) fun p => ?_).mpr (.inr rfl)
    rcases p with p | k
    · simp
    · fin_cases k <;> simp
  · rintro (rfl | rfl)
    · simpa using ((H.addBasepoint r₀).sameBetaComponent_alphaLeft_alphaRight (Sum.inr 1)).symm
    · rfl

/-- After adding a basepoint, two old regions lie in a common component of `Σ - α` exactly when
they did before. The new `β`-arcs only join the lens to the `α`-crescent and the `β`-crescent to
the remainder of `r₀`. -/
@[simp]
theorem sameAlphaComponent_addBasepoint_inl_iff {r r' : Region} :
    (H.addBasepoint r₀).SameAlphaComponent (Sum.inl r) (Sum.inl r') ↔
      H.SameAlphaComponent r r' := by
  refine ⟨fun h => ?_, fun h => h.map fun p => ?_⟩
  · -- Send an old region to its old component, the `β`-crescent to the component of `r₀`, and
    -- the lens and the `α`-crescent to `∅`; this is constant across every `β`-arc.
    have key := h.apply_eq (f := Sum.elim (fun s => {t | H.SameAlphaComponent s t})
      ![∅, {t | H.SameAlphaComponent r₀ t}, ∅]) fun p => ?_
    · exact (Set.ext_iff.mp key r').mpr (SameAlphaComponent.refl (H := H) r')
    · rcases p with p | k
      · ext t
        simpa using ⟨(H.sameAlphaComponent_betaLeft_betaRight p).symm.trans,
          (H.sameAlphaComponent_betaLeft_betaRight p).trans⟩
      · fin_cases k <;> simp
  · simpa using (H.addBasepoint r₀).sameAlphaComponent_betaLeft_betaRight (Sum.inl p)

/-- After adding a basepoint, two old regions lie in a common component of `Σ - β` exactly when
they did before. The new `α`-arcs only join the lens to the `β`-crescent and the `α`-crescent to
the remainder of `r₀`. -/
@[simp]
theorem sameBetaComponent_addBasepoint_inl_iff {r r' : Region} :
    (H.addBasepoint r₀).SameBetaComponent (Sum.inl r) (Sum.inl r') ↔
      H.SameBetaComponent r r' := by
  refine ⟨fun h => ?_, fun h => h.map fun p => ?_⟩
  · -- Send an old region to its old component, the `α`-crescent to the component of `r₀`, and
    -- the lens and the `β`-crescent to `∅`; this is constant across every `α`-arc.
    have key := h.apply_eq (f := Sum.elim (fun s => {t | H.SameBetaComponent s t})
      ![{t | H.SameBetaComponent r₀ t}, ∅, ∅]) fun p => ?_
    · exact (Set.ext_iff.mp key r').mpr (SameBetaComponent.refl (H := H) r')
    · rcases p with p | k
      · ext t
        simpa using ⟨(H.sameBetaComponent_alphaLeft_alphaRight p).symm.trans,
          (H.sameBetaComponent_alphaLeft_alphaRight p).trans⟩
      · fin_cases k <;> simp
  · simpa using (H.addBasepoint r₀).sameBetaComponent_alphaLeft_alphaRight (Sum.inl p)

/-- After adding a basepoint, the domain of the component of `Σ - α` of the lens is the sum of the
lens and the `α`-crescent. -/
theorem alphaComponentDomain_addBasepoint_lens [DecidableEq Region] (r : Region ⊕ Fin 3) :
    (H.addBasepoint r₀).alphaComponentDomain (Sum.inr 2) r =
      if r = Sum.inr 0 ∨ r = Sum.inr 2 then 1 else 0 := by
  split_ifs with h
  · exact alphaComponentDomain_of_sameAlphaComponent
      ((H.sameAlphaComponent_addBasepoint_lens_iff r₀).2 h)
  · exact alphaComponentDomain_of_not_sameAlphaComponent
      (mt (H.sameAlphaComponent_addBasepoint_lens_iff r₀).1 h)

open scoped Classical in
/-- After adding a basepoint, the domain of the component of `Σ - β` of the lens is the sum of the
lens and the `β`-crescent. -/
private theorem betaComponentDomain_addBasepoint_lens (r : Region ⊕ Fin 3) :
    (H.addBasepoint r₀).betaComponentDomain (Sum.inr 2) r =
      if r = Sum.inr 1 ∨ r = Sum.inr 2 then 1 else 0 := by
  split_ifs with h
  · exact betaComponentDomain_of_sameBetaComponent
      ((H.sameBetaComponent_addBasepoint_lens_iff r₀).2 h)
  · exact betaComponentDomain_of_not_sameBetaComponent
      (mt (H.sameBetaComponent_addBasepoint_lens_iff r₀).1 h)

/-- **The point-stabilization domain of an added basepoint** is the difference `C_α - C_β` of the
`α`-crescent and the `β`-crescent, the class of the sphere bounding the ball around the new
basepoint, which `TauCeti.HeegaardRegionSystem.addBasepointPeriodicDomainsEquiv` attaches to the
generator of its `ℤ` factor. -/
theorem pointStabilizationDomain_addBasepoint_inr :
    (H.addBasepoint r₀).pointStabilizationDomain (Sum.inr ()) =
      H.addBasepointPeriodicDomainsEquiv r₀ (0, 1) := by
  classical
  ext (r | k)
  · simp [pointStabilizationDomain_def, alphaComponentDomain_addBasepoint_lens,
      betaComponentDomain_addBasepoint_lens]
  · fin_cases k <;> simp [pointStabilizationDomain_def, alphaComponentDomain_addBasepoint_lens,
      betaComponentDomain_addBasepoint_lens]

end AddBasepoint

end HeegaardRegionSystem

end TauCeti

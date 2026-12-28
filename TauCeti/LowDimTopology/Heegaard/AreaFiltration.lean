/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Admissibility
public import TauCeti.LowDimTopology.Heegaard.Twisted.Basic

/-!
# The area filtration of a weakly admissible Heegaard diagram

A pointed Heegaard diagram is weakly admissible exactly when its regions carry strictly positive
areas `A` for which every periodic domain has signed area zero
(`TauCeti.HeegaardRegionSystem.weaklyAdmissible_iff_exists_pos_forall_sum_mul_eq_zero`). Then all
domains from `x` to `y` avoiding the basepoints have the same area
(`TauCeti.HeegaardRegionSystem.IsDomainBetween.sum_mul_eq`), and this file turns that area into a
function `𝒜` on the generators: every domain from `x` to `y` avoiding the basepoints has area
`𝒜 x - 𝒜 y`. To build it, measure each generator by minus the area of its reference domain
(`TauCeti.HeegaardRegionSystem.ReferenceDomains`); a domain from `x` to `y` differs from the
reference domains of `x` and `y` by a periodic domain, its label.

Since the areas of the regions are positive, `𝒜` strictly decreases along every nonzero nonnegative
domain avoiding the basepoints. This is the *area filtration* of Ozsváth and Szabó. The domains
counted by the differential of `CF̂` are of this kind, and so are the restrictions of the triangle
domains counted off the diagonal by the triangle map comparing a diagram with a small isotopic
translate of it (`TauCeti.LowDimTopology.Heegaard.Triple.PushOff.TriangleMap`).

## Main results

* `TauCeti.HeegaardRegionSystem.exists_sub_eq_sum_mul_of_isDomainBetween`: the areas of the
  generators for an area form vanishing on the periodic domains.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.exists_lt_of_isDomainBetween`: the area
  filtration of a weakly admissible diagram.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.2 (area forms on weakly admissible
  diagrams) and §9 (the filtration of the generators by area).
-/

public section

open Finset

namespace TauCeti

namespace HeegaardRegionSystem

variable {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}
  {H : HeegaardRegionSystem n Point Region Basepoint}

/-- **The areas of the generators.** If an area form `A` vanishes on the periodic domains, the
generators carry areas `𝒜` such that every domain from `x` to `y` with multiplicity zero at every
basepoint has area `𝒜 x - 𝒜 y`. -/
theorem exists_sub_eq_sum_mul_of_isDomainBetween [Fintype Region] {A : Region → ℝ}
    (hA : ∀ P ∈ H.periodicDomains, ∑ r, A r * P r = 0) :
    ∃ 𝒜 : H.Generator → ℝ, ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      (∀ z, D (H.basepoint z) = 0) → 𝒜 x - 𝒜 y = ∑ r, A r * D r := by
  -- Measure each generator by minus the area of its reference domain: a domain `D` from `x` to
  -- `y` avoiding the basepoints differs from the reference domains by the periodic label
  -- `D_x + D - D_y`, whose area vanishes.
  obtain ⟨ρ⟩ := (inferInstance : Nonempty H.ReferenceDomains)
  refine ⟨fun x => -∑ r, A r * ρ.domain x r, fun {x y D} hD hz => ?_⟩
  have h := hA _ (ρ.label_mem_periodicDomains hD hz)
  simp only [ReferenceDomains.label_def, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
    mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at h
  linarith

/-- **The area filtration.** The generators of a weakly admissible diagram carry areas `𝒜`,
those of a strictly positive area form vanishing on the periodic domains
(`weaklyAdmissible_iff_exists_pos_forall_sum_mul_eq_zero`), which strictly decrease along every
nonzero nonnegative domain with multiplicity zero at every basepoint. -/
theorem WeaklyAdmissible.exists_lt_of_isDomainBetween [Finite Region] (hH : H.WeaklyAdmissible) :
    ∃ 𝒜 : H.Generator → ℝ, ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      (∀ z, D (H.basepoint z) = 0) → 0 ≤ D → D ≠ 0 → 𝒜 y < 𝒜 x := by
  have := Fintype.ofFinite Region
  obtain ⟨A, hA₀, hA⟩ := (weaklyAdmissible_iff_exists_pos_forall_sum_mul_eq_zero H).mp hH
  obtain ⟨𝒜, h𝒜⟩ := exists_sub_eq_sum_mul_of_isDomainBetween hA
  refine ⟨𝒜, fun {x y D} hD hz hD₀ hne => ?_⟩
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ∑ r, A r * D r :=
    sum_pos' (fun r _ => mul_nonneg (hA₀ r).le (by exact_mod_cast hD₀ r))
      ⟨r, mem_univ r, mul_pos (hA₀ r) (by exact_mod_cast (hD₀ r).lt_of_ne' hr)⟩
  linarith [h𝒜 hD hz]

end HeegaardRegionSystem

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlexanderGrading
public import TauCeti.LowDimTopology.Heegaard.AlphaComponent
public import TauCeti.LowDimTopology.Heegaard.Knot.Full.Basic
public import TauCeti.LowDimTopology.Heegaard.Periodic.PointStabilization

/-!
# Integrality and differentials of the Alexander multigrading of a link diagram

A link `L = L₁ ∪ ⋯ ∪ L_ℓ` in a closed three-manifold is presented by a multi-pointed Heegaard
diagram `(Σ, α, β, w, z)`, in which every basepoint is a `w` or a `z` of one of the components
`L_q`. The generators of the link Floer complex carry one Alexander grading for each component.
For generators `x`, `y` joined by a Whitney disk `φ`, the `q`-th grading changes by the
multiplicities of `φ` at the basepoints of `L_q`:

`A_q(x) - A_q(y) = ∑_{z ∈ zs q} n_z(φ) - ∑_{w ∈ ws q} n_w(φ)`.

The relative multigrading `TauCeti.HeegaardRegionSystem.relativeComponentAlexanderGrading ws zs`,
its periodic values `TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues ws zs` and
its additivity, antisymmetry and filtration properties, and the Alexander function for the `w`'s
given by the total grading `∑_q A_q`
(`TauCeti.HeegaardRegionSystem.isAlexanderFunction_sum_relativeComponentAlexanderGrading`), are in
`TauCeti.LowDimTopology.Heegaard.AlexanderGrading`, where the relative Alexander grading of a knot
is its case of a single component with one `w` and one `z`. This file proves the results that use
the components of `Σ - α` and the full multi-pointed differential.

In a link diagram in the sense of Ozsváth and Szabó, each component of `Σ - α` contains exactly
one `w` and one `z`, both on the same component of the link, so the domain of that component of
`Σ - α` has vanishing multiplicity vector. Every domain from a generator to itself is a combination
of these components plus a domain with multiplicity zero at the `w`'s, so the periodic values
vanish, and the multigrading is a vector of integers, as soon as the multiplicity vector vanishes
on the latter domains
(`TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_eq_bot_of_forall_eq_zero`). With
two or more `w`'s these need not be zero: if `A` and `B` are the components of `Σ - α` and of
`Σ - β` through the same `w`, then `A - B` is one of them, the point-stabilization domain of `w`
(`TauCeti.HeegaardRegionSystem.pointStabilizationDomain`).

For a link in a rational homology sphere these are all of them. The diagram `(Σ, α, β, w)`, keeping
only the `w`'s, is a balanced diagram of `Y`, and its periodic domains, the domains with
multiplicity zero at the `w`'s whose boundary is a combination of whole curves, represent
`H₂(Y; ℤ) ⊕ ℤ^(ℓ' - 1)`, where `ℓ'` is the number of `w`'s. When `H₂(Y; ℤ) = 0` they are the
combinations of the point-stabilization domains of the `w`'s. Since each component of `Σ - β` also
contains exactly one `w` and one `z` of the same component of the link, these have vanishing
multiplicity vector, and the multigrading is integral
(`TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_eq_bot_of_forall_mem_closure`).
The condition `H₂(Y; ℤ) = 0` takes the combinatorial form that the periodic domains of
`(Σ, α, β, w)` have rank at most `ℓ' - 1`, that is `b₁(Y) = 0`
(`TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_eq_bot_of_finrank_le`). That
result asks each component of `Σ - α` and of `Σ - β` to contain at most one `w`; on a connected
surface the rank condition then forces exactly one, so `(Σ, α, β, w)` is balanced.

* A term `∏_b X_b ^ m b · y` of the full multi-pointed differential of `x`
  (`TauCeti.LowDimTopology.Heegaard.Knot.Full.Basic`) has
  `A_q(x, y) = ∑_{z ∈ zs q} m z - ∑_{w ∈ ws q} m w`
  (`relativeComponentAlexanderGrading_eq_of_coeff_fullCoefficient_ne_zero`), so grading the
  variable `X_z` of a `z` on `L_q` by `+1` in the `q`-th grading and that of a `w` on `L_q` by
  `-1`, the full differential preserves every Alexander grading.

As for the knot grading, the comparison of domains with Whitney disks and of the multigrading with
relative spin^c structures is geometric and is not formalized here.

## Main results

* `TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_eq_bot_of_forall_eq_zero`:
  the periodic values vanish for a link diagram when the multiplicity vector vanishes on the
  domains with multiplicity zero at the `w`'s whose boundary is a combination of whole curves.
* `TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_eq_bot_of_forall_mem_closure`
  and `TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_eq_bot_of_finrank_le`: they
  vanish for a link diagram of a link in a rational homology sphere, stated as the condition that
  the periodic domains of `(Σ, α, β, w)` are spanned by the point-stabilization domains of the
  `w`'s, or that they have rank at most the number of `w`'s minus one.
* In the namespace `TauCeti.HeegaardRegionSystem`,
  `relativeComponentAlexanderGrading_eq_of_coeff_fullCoefficient_ne_zero` and its version modulo
  the periodic values: the gradings of the terms of the full differential.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3: multi-pointed diagrams of links
  and the Alexander multigrading.
* C. Manolescu, P. Ozsváth, Z. Szabó and D. Thurston, *On combinatorial link Floer homology*,
  Geom. Topol. **11** (2007), [arXiv:math/0610559](https://arxiv.org/abs/math/0610559), §2: the
  multigrading computed from several basepoints on each component.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {K : Type*} {ws zs : K → Finset Basepoint}
  {x y : H.Generator}

/-- **A criterion for an integral Alexander multigrading.** Let `ι` pick out the `w`'s of a link
diagram, lying in distinct components of `Σ - α`, and suppose that the domain of each of these
components has vanishing Alexander multiplicity vector, as when it contains exactly one `w` and
one `z`, both on the same component of the link. If every domain with multiplicity zero at the
`w`'s whose boundary is a combination of whole curves has vanishing Alexander multiplicity vector,
then the periodic values vanish: a domain whose boundary is a combination of whole curves is such
a domain plus a combination of these components of `Σ - α`. With two or more `w`'s, the domains
with multiplicity zero at the `w`'s include the differences `A - B` of the components of `Σ - α`
and `Σ - β` through the same `w`, so `hP` does not ask them to be zero. -/
theorem periodicComponentAlexanderValues_eq_bot_of_forall_eq_zero {W : Type*}
    {ι : W → Basepoint}
    (hι : ∀ i j, H.SameAlphaComponent (H.basepoint (ι i)) (H.basepoint (ι j)) → i = j)
    (hP : ∀ P : Region → ℤ, H.alphaArcBoundary (H.alphaBoundary P) = 0 →
      H.betaArcBoundary (H.betaBoundary P) = 0 → (∀ i, P (H.basepoint (ι i)) = 0) →
        H.componentAlexanderMultiplicity ws zs P = 0)
    (hA : ∀ i, H.componentAlexanderMultiplicity ws zs
      (H.alphaComponentDomain (H.basepoint (ι i))) = 0) :
    H.periodicComponentAlexanderValues ws zs = ⊥ := by
  have := H.finite_region
  have := Finite.of_injective (H.basepoint ∘ ι) fun i j (h : H.basepoint (ι i) = _) =>
    hι i j (h ▸ .refl _)
  have := Fintype.ofFinite W
  refine periodicComponentAlexanderValues_eq_bot_iff.mpr fun E hα hβ => ?_
  -- `E` minus its components of `Σ - α` through the `w`'s vanishes at the `w`'s
  have hE : H.componentAlexanderMultiplicity ws zs E = H.componentAlexanderMultiplicity ws zs
      (∑ i, E (H.basepoint (ι i)) • H.alphaComponentDomain (H.basepoint (ι i))) := by
    rw [← sub_eq_zero, ← map_sub]
    refine hP _ (by simp only [map_sub, map_sum, map_zsmul, hα, smul_zero, Finset.sum_const_zero,
        alphaArcBoundary_alphaBoundary_alphaComponentDomain, sub_zero])
      (by simp only [map_sub, map_sum, map_zsmul, hβ, betaBoundary_alphaComponentDomain,
        smul_zero, Finset.sum_const_zero, sub_zero]) fun j => ?_
    rw [Pi.sub_apply, sum_smul_alphaComponentDomain_basepoint_apply_basepoint hι, sub_self]
  rw [hE, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_zsmul, hA i, smul_zero]

/-- **The Alexander multigrading of a link in a rational homology sphere is integral.** Let `ι`
pick out the `w`'s of a link diagram, lying in distinct components of `Σ - α`, and suppose that the
domains of the components of `Σ - α` and of `Σ - β` through the `w`'s have vanishing Alexander
multiplicity vectors, as when each of them contains exactly one `w` and one `z`, both on the same
component of the link. If every domain with multiplicity zero at the `w`'s whose boundary is a
combination of whole curves is a combination of the point-stabilization domains of the `w`'s, the
combinatorial form of `H₂(Y; ℤ) = 0`, then the periodic values vanish. -/
theorem periodicComponentAlexanderValues_eq_bot_of_forall_mem_closure {W : Type*}
    {ι : W → Basepoint}
    (hι : ∀ i j, H.SameAlphaComponent (H.basepoint (ι i)) (H.basepoint (ι j)) → i = j)
    (hY : ∀ P : Region → ℤ, H.alphaArcBoundary (H.alphaBoundary P) = 0 →
      H.betaArcBoundary (H.betaBoundary P) = 0 → (∀ i, P (H.basepoint (ι i)) = 0) →
        P ∈ AddSubgroup.closure (Set.range fun i => H.pointStabilizationDomain (ι i)))
    (hA : ∀ i, H.componentAlexanderMultiplicity ws zs
      (H.alphaComponentDomain (H.basepoint (ι i))) = 0)
    (hB : ∀ i, H.componentAlexanderMultiplicity ws zs
      (H.betaComponentDomain (H.basepoint (ι i))) = 0) :
    H.periodicComponentAlexanderValues ws zs = ⊥ := by
  -- The point-stabilization domains of the `w`'s lie in the kernel of the multiplicity vector.
  have hS : AddSubgroup.closure (Set.range fun i => H.pointStabilizationDomain (ι i)) ≤
      (H.componentAlexanderMultiplicity ws zs).ker :=
    (AddSubgroup.closure_le _).mpr <| Set.range_subset_iff.mpr fun i => by
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, pointStabilizationDomain_def, map_sub, hA, hB,
        sub_zero]
  exact periodicComponentAlexanderValues_eq_bot_of_forall_eq_zero hι
    (fun P hα hβ hw => hS (hY P hα hβ hw)) hA

/-- **The Alexander multigrading of a link in a rational homology sphere is integral**, with the
condition `b₁(Y) = 0` stated as a rank. Let `ι` pick out the `w`'s of a link diagram, on a
connected surface, such that every component of `Σ - α` and every component of `Σ - β` contains at
most one `w`. Suppose that the domains of the components
through the `w`'s have vanishing Alexander multiplicity vectors, as when each of them contains
exactly one `w` and one `z`, both on the same component of the link. If the periodic domains of
`(Σ, α, β, w)` have rank at most the number of `w`'s minus one, then the periodic values vanish.
Connectedness is the condition that a domain without boundary is constant. Together with the rank
bound it forces each component to contain exactly one `w`, so `(Σ, α, β, w)` is a balanced
diagram. -/
theorem periodicComponentAlexanderValues_eq_bot_of_finrank_le {W : Type*}
    [Fintype W] {ι : W → Basepoint}
    (hα : ∀ i j, H.SameAlphaComponent (H.basepoint (ι i)) (H.basepoint (ι j)) → i = j)
    (hβ : ∀ i j, H.SameBetaComponent (H.basepoint (ι i)) (H.basepoint (ι j)) → i = j)
    (hconn : ∀ D : Region → ℤ, H.alphaBoundary D = 0 → H.betaBoundary D = 0 → ∀ r r', D r = D r')
    (hrank : Module.finrank ℤ
      (H.mapRegion Function.surjective_id (H.basepoint ∘ ι)).periodicDomains ≤ Fintype.card W - 1)
    (hA : ∀ i, H.componentAlexanderMultiplicity ws zs
      (H.alphaComponentDomain (H.basepoint (ι i))) = 0)
    (hB : ∀ i, H.componentAlexanderMultiplicity ws zs
      (H.betaComponentDomain (H.basepoint (ι i))) = 0) :
    H.periodicComponentAlexanderValues ws zs = ⊥ := by
  -- The diagram keeping only the `w`'s, whose periodic domains are spanned by the
  -- point-stabilization domains.
  have hspan := closure_range_pointStabilizationDomain_eq_periodicDomains_of_finrank_le
    (H := H.mapRegion Function.surjective_id (H.basepoint ∘ ι)) (by simpa using hα)
    (by simpa using hβ)
    (fun D hDα hDβ => hconn D (by simpa using hDα) (by simpa using hDβ)) hrank
  refine periodicComponentAlexanderValues_eq_bot_of_forall_mem_closure hα
    (fun P hPα hPβ hw => ?_) hA hB
  have hP : P ∈ (H.mapRegion Function.surjective_id (H.basepoint ∘ ι)).periodicDomains :=
    (H.mem_periodicDomains_mapRegion_iff Function.surjective_id _).mpr
      ⟨hw, by simpa using hPα, by simpa using hPβ⟩
  rwa [← hspan, funext (H.pointStabilizationDomain_mapRegion_id ι)] at hP

section Differentials

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ}

/-- **The full differential preserves the Alexander multigrading**, modulo the periodic values. A
term `∏_b X_b ^ m b` of the full coefficient from `x` to `y` has relative Alexander multigrading
`A_q(x, y) = ∑_{z ∈ zs q} m z - ∑_{w ∈ ws q} m w`. -/
theorem coe_relativeComponentAlexanderGrading_eq_of_coeff_fullCoefficient_ne_zero
    {m : Basepoint →₀ ℕ} (h : (H.fullCoefficient χ x y).coeff m ≠ 0) :
    (H.relativeComponentAlexanderGrading ws zs x y :
        (K → ℤ) ⧸ H.periodicComponentAlexanderValues ws zs) =
      ((fun q => ∑ b ∈ zs q, (m b : ℤ) - ∑ b ∈ ws q, (m b : ℤ) : K → ℤ) :
        (K → ℤ) ⧸ H.periodicComponentAlexanderValues ws zs) := by
  obtain ⟨D, hD, hm⟩ := exists_mem_minusDomains_of_coeff_fullCoefficient_ne_zero h
  rw [(mem_minusDomains_iff.mp hD).1.coe_relativeComponentAlexanderGrading_eq]
  congr 1
  ext q
  simp [hm]

/-- **The full differential preserves the Alexander multigrading.** When the periodic values
vanish, a term `∏_b X_b ^ m b` of the full coefficient from `x` to `y` has
relative Alexander multigrading `A_q(x, y) = ∑_{z ∈ zs q} m z - ∑_{w ∈ ws q} m w`. Grading
`∏_b X_b ^ m b · y` by `A_q(y) + ∑_{z ∈ zs q} m z - ∑_{w ∈ ws q} m w` in the `q`-th grading, the
full differential preserves every Alexander grading. -/
theorem relativeComponentAlexanderGrading_eq_of_coeff_fullCoefficient_ne_zero
    (hA : H.periodicComponentAlexanderValues ws zs = ⊥) {m : Basepoint →₀ ℕ}
    (h : (H.fullCoefficient χ x y).coeff m ≠ 0) (q : K) :
    H.relativeComponentAlexanderGrading ws zs x y q =
      ∑ b ∈ zs q, (m b : ℤ) - ∑ b ∈ ws q, (m b : ℤ) := by
  obtain ⟨D, hD, hm⟩ := exists_mem_minusDomains_of_coeff_fullCoefficient_ne_zero h
  simp [(mem_minusDomains_iff.mp hD).1.relativeComponentAlexanderGrading_eq hA, hm]

end Differentials

end HeegaardRegionSystem

end TauCeti

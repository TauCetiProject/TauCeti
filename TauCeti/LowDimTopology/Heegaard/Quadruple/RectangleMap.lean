/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LowDimTopology.Heegaard.Quadruple.Admissibility
public import TauCeti.LowDimTopology.Heegaard.Quadruple.MaslovIndex

/-!
# The combinatorial hat rectangle map of a Heegaard quadruple

Let `(Σ, α, β, γ, δ, z)` be a pointed Heegaard quadruple diagram. The associativity of the
holomorphic triangle maps of Heegaard Floer homology (Ozsváth–Szabó, §8.4) says that the two
composites

`F_{αγδ}(F_{αβγ}(x ⊗ y) ⊗ v)` and `F_{αβδ}(x ⊗ F_{βγδ}(y ⊗ v))`

are chain homotopic, for generators `x ∈ T_α ∩ T_β`, `y ∈ T_β ∩ T_γ` and `v ∈ T_γ ∩ T_δ`. The
homotopy is the **rectangle map** `H`, sending `x ⊗ y ⊗ v` to the sum over the generators
`u ∈ T_α ∩ T_δ` and the Whitney rectangles from `x`, `y`, `v` to `u` of Maslov index `-1` of the
number of holomorphic representatives (with a varying conformal structure on the rectangle); the
hat version keeps the rectangles with multiplicity zero at the basepoints.

This file defines the corresponding count of **domains**, as
`TauCeti.HeegaardTripleRegionSystem.hatTriangleMap` does for triangles, for the incidence data
`TauCeti.HeegaardQuadrupleRegionSystem` of a quadruple with region Euler characteristics `χ` and
Sarkar's Maslov index of rectangle domains
(`TauCeti.HeegaardQuadrupleRegionSystem.rectangleMaslovIndex`).

* The domains counted by the hat rectangle map from `x`, `y` and `v` to `u`,
  `Q.hatRectangleDomains χ x y v u`, are the nonnegative rectangle domains with these corners, of
  Maslov index `-1` and with multiplicity zero at every basepoint.
* The coefficient `Q.hatRectangleCoefficient χ x y v u : ZMod 2` is their number modulo two.
* The **hat rectangle map** `Q.hatRectangleMap χ` is the trilinear map
  `CF(α, β) × CF(β, γ) × CF(γ, δ) → CF(α, δ)` over `ZMod 2` with these coefficients.

**Finiteness.** Two rectangle domains with the same corners and basepoint multiplicities differ by
a quadruply periodic domain (`IsRectangleDomain.sub_mem_quadruplyPeriodicDomains_iff`). So when
every quadruply periodic domain is a sum of doubly periodic domains, the nonnegative rectangle
domains with given corners and basepoint multiplicities lie in one class modulo the doubly
periodic domains, and a weakly admissible quadruple has only finitely many of them
(`WeaklyAdmissible.finite_setOf_isRectangleDomain`), whatever their Maslov index. In particular
the hat count is finite (`WeaklyAdmissible.finite_hatRectangleDomains`). Otherwise the count may
be infinite, and the coefficient is `0` by the convention of `Set.ncard`.

As for the triangle maps, these are counts of domains, not of holomorphic rectangles. They agree
with the holomorphic counts when, for instance, every counted domain carries exactly one
holomorphic rectangle, for some conformal structure on the rectangle; no such agreement is
formalized here, and neither is the homotopy identity between the two composites of triangle
maps.

## Main definitions

In the namespace `TauCeti.HeegaardQuadrupleRegionSystem`:

* `hatRectangleDomains`: the counted rectangle domains.
* `hatRectangleCoefficient`: their number modulo two.
* `hatRectangleMap`: the trilinear hat rectangle map with these coefficients.

## Main results

In the namespace `TauCeti.HeegaardQuadrupleRegionSystem`:

* `WeaklyAdmissible.finite_setOf_isRectangleDomain` and
  `WeaklyAdmissible.finite_hatRectangleDomains`: finiteness of the nonnegative rectangle domains
  with given corners and basepoint multiplicities, and of the hat count.
* `hatRectangleCoefficient_eq_one_iff_of_quadruplyPeriodicDomains_eq_bot`: without nonzero
  quadruply periodic domains, a hat coefficient is `1` exactly when a domain is counted.
* `hatRectangleMap_single_single_single_apply` and `hatRectangleMap_apply`: the coefficients of
  the hat rectangle map, and `hatRectangleMap_eq_zero_iff`: it vanishes exactly when all of its
  coefficients vanish.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8.4 (Heegaard quadruples, the
  rectangle counts and the associativity of the triangle maps).
* S. Sarkar, *Maslov index formulas for Whitney n-gons*, J. Symplectic Geom. **9** (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673), for the domains of Whitney rectangles
  and their Maslov index.
-/

public section

namespace TauCeti

namespace HeegaardQuadrupleRegionSystem

universe u₁ u₂ u₃ u₄ u₅ u₆ v w

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointCD : Type u₃} {PointAD : Type u₄}
  {PointAC : Type u₅} {PointBD : Type u₆} {Region : Type v} {Basepoint : Type w}
  {Q : HeegaardQuadrupleRegionSystem n PointAB PointBC PointCD PointAD PointAC PointBD Region
    Basepoint}
  [Fintype PointAB] [Fintype PointBC] [Fintype PointCD] [Fintype PointAD] [Fintype PointAC]
  [Fintype PointBD] [Fintype Region]

section Domains

variable (Q) in
/-- The domains counted by the hat rectangle map from the generators `x ∈ T_α ∩ T_β`,
`y ∈ T_β ∩ T_γ` and `v ∈ T_γ ∩ T_δ` to `u ∈ T_α ∩ T_δ`: the nonnegative rectangle domains with
corners `x`, `y`, `v`, `u`, with multiplicity zero at every basepoint and Sarkar's Maslov index
`-1`, for the region Euler characteristics `χ`. -/
def hatRectangleDomains (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (y : Q.betaGamma.Generator) (v : Q.gammaDelta.Generator) (u : Q.alphaDelta.Generator) :
    Set (Region → ℤ) :=
  {D | Q.IsRectangleDomain x y v u D ∧ (∀ z, D (Q.basepoint z) = 0) ∧ 0 ≤ D ∧
    Q.rectangleMaslovIndex χ x u D = -1}

variable {χ : Region → ℤ} {x : Q.alphaBeta.Generator} {y : Q.betaGamma.Generator}
  {v : Q.gammaDelta.Generator} {u : Q.alphaDelta.Generator} {D : Region → ℤ}

@[simp]
theorem mem_hatRectangleDomains_iff : D ∈ Q.hatRectangleDomains χ x y v u ↔
    Q.IsRectangleDomain x y v u D ∧ (∀ z, D (Q.basepoint z) = 0) ∧ 0 ≤ D ∧
      Q.rectangleMaslovIndex χ x u D = -1 :=
  Iff.rfl

/-- Without nonzero quadruply periodic domains at most one domain is counted by the hat rectangle
map with given corners: two of them differ by a quadruply periodic domain. -/
theorem subsingleton_hatRectangleDomains_of_quadruplyPeriodicDomains_eq_bot
    (hP : Q.quadruplyPeriodicDomains = ⊥) (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (y : Q.betaGamma.Generator) (v : Q.gammaDelta.Generator) (u : Q.alphaDelta.Generator) :
    (Q.hatRectangleDomains χ x y v u).Subsingleton := by
  rintro D ⟨hD, hz, -⟩ D' ⟨hD', hz', -⟩
  have h := hD.sub_mem_quadruplyPeriodicDomains_iff.mpr ⟨hD', fun z => by rw [hz z, hz' z]⟩
  rw [hP, AddSubgroup.mem_bot, sub_eq_zero] at h
  exact h.symm

/-- **Finiteness of the hat count.** In a weakly admissible quadruple whose quadruply periodic
domains are sums of doubly periodic domains, only finitely many domains are counted by the hat
rectangle map between any generators. -/
theorem WeaklyAdmissible.finite_hatRectangleDomains (hQ : Q.WeaklyAdmissible)
    (hle : Q.quadruplyPeriodicDomains ≤ Q.doublyPeriodicDomains) (χ : Region → ℤ)
    (x : Q.alphaBeta.Generator) (y : Q.betaGamma.Generator) (v : Q.gammaDelta.Generator)
    (u : Q.alphaDelta.Generator) : (Q.hatRectangleDomains χ x y v u).Finite :=
  (hQ.finite_setOf_isRectangleDomain hle x y v u 0).subset
    fun _ ⟨hD, hz, hD0, _⟩ => ⟨hD, hz, hD0⟩

end Domains

section Coefficient

variable (Q) in
/-- The coefficient of `u` in the image of `x ⊗ y ⊗ v` under the hat rectangle map: the number,
modulo two, of nonnegative rectangle domains with corners `x`, `y`, `v`, `u`, Maslov index `-1` and
multiplicity zero at every basepoint. This is meaningful when the set
`Q.hatRectangleDomains χ x y v u` of these domains is finite
(`WeaklyAdmissible.finite_hatRectangleDomains`); for an infinite set the coefficient is `0`. -/
noncomputable def hatRectangleCoefficient (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (y : Q.betaGamma.Generator) (v : Q.gammaDelta.Generator) (u : Q.alphaDelta.Generator) :
    ZMod 2 :=
  (Q.hatRectangleDomains χ x y v u).ncard

variable {χ : Region → ℤ} {x : Q.alphaBeta.Generator} {y : Q.betaGamma.Generator}
  {v : Q.gammaDelta.Generator} {u : Q.alphaDelta.Generator}

theorem hatRectangleCoefficient_def :
    Q.hatRectangleCoefficient χ x y v u = (Q.hatRectangleDomains χ x y v u).ncard :=
  (rfl)

/-- The hat rectangle coefficient vanishes when no domain is counted. -/
theorem hatRectangleCoefficient_eq_zero_of_hatRectangleDomains_eq_empty
    (h : Q.hatRectangleDomains χ x y v u = ∅) : Q.hatRectangleCoefficient χ x y v u = 0 := by
  simp [hatRectangleCoefficient_def, h]

/-- A nonzero hat rectangle coefficient comes from a counted domain. -/
theorem nonempty_hatRectangleDomains_of_hatRectangleCoefficient_ne_zero
    (h : Q.hatRectangleCoefficient χ x y v u ≠ 0) : (Q.hatRectangleDomains χ x y v u).Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun he =>
    h (hatRectangleCoefficient_eq_zero_of_hatRectangleDomains_eq_empty he)

/-- Without nonzero quadruply periodic domains, a hat rectangle coefficient is `1` exactly when
some domain is counted. -/
theorem hatRectangleCoefficient_eq_one_iff_of_quadruplyPeriodicDomains_eq_bot
    (hP : Q.quadruplyPeriodicDomains = ⊥) :
    Q.hatRectangleCoefficient χ x y v u = 1 ↔ (Q.hatRectangleDomains χ x y v u).Nonempty := by
  refine ⟨fun h => nonempty_hatRectangleDomains_of_hatRectangleCoefficient_ne_zero
    (h ▸ one_ne_zero), fun ⟨D, hD⟩ => ?_⟩
  rw [hatRectangleCoefficient_def,
    (subsingleton_hatRectangleDomains_of_quadruplyPeriodicDomains_eq_bot hP χ x y v
      u).eq_singleton_of_mem hD, Set.ncard_singleton, Nat.cast_one]

end Coefficient

section Map

variable (Q) in
/-- The hat rectangle map of a Heegaard quadruple with region Euler characteristics `χ`: the
`ZMod 2`-trilinear map `CF(α, β) × CF(β, γ) × CF(γ, δ) → CF(α, δ)` on the free modules on
generators whose coefficient of `u` on `x ⊗ y ⊗ v` is the number, modulo two, of nonnegative
rectangle domains with corners `x`, `y`, `v`, `u`, Maslov index `-1` and multiplicity zero at every
basepoint (`TauCeti.HeegaardQuadrupleRegionSystem.hatRectangleCoefficient`). -/
noncomputable def hatRectangleMap (χ : Region → ℤ) :
    (Q.alphaBeta.Generator →₀ ZMod 2) →ₗ[ZMod 2] (Q.betaGamma.Generator →₀ ZMod 2) →ₗ[ZMod 2]
      (Q.gammaDelta.Generator →₀ ZMod 2) →ₗ[ZMod 2] Q.alphaDelta.Generator →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    Finsupp.linearCombination (ZMod 2) fun y => Finsupp.linearCombination (ZMod 2) fun v =>
      Finsupp.equivFunOnFinite.symm (Q.hatRectangleCoefficient χ x y v)

theorem hatRectangleMap_def (χ : Region → ℤ) :
    Q.hatRectangleMap χ = Finsupp.linearCombination (ZMod 2) fun x =>
      Finsupp.linearCombination (ZMod 2) fun y => Finsupp.linearCombination (ZMod 2) fun v =>
        Finsupp.equivFunOnFinite.symm (Q.hatRectangleCoefficient χ x y v) :=
  (rfl)

variable {χ : Region → ℤ}

/-- The matrix coefficients of the hat rectangle map are the counts
`TauCeti.HeegaardQuadrupleRegionSystem.hatRectangleCoefficient`. -/
@[simp]
theorem hatRectangleMap_single_single_single_apply (x : Q.alphaBeta.Generator)
    (y : Q.betaGamma.Generator) (v : Q.gammaDelta.Generator) (u : Q.alphaDelta.Generator)
    (a b c : ZMod 2) :
    Q.hatRectangleMap χ (Finsupp.single x a) (Finsupp.single y b) (Finsupp.single v c) u =
      a * b * c * Q.hatRectangleCoefficient χ x y v u := by
  simp [hatRectangleMap_def, mul_assoc]

/-- The coefficient of `u` in the image of a triple of chains under the hat rectangle map. -/
theorem hatRectangleMap_apply (c : Q.alphaBeta.Generator →₀ ZMod 2)
    (d : Q.betaGamma.Generator →₀ ZMod 2) (e : Q.gammaDelta.Generator →₀ ZMod 2)
    (u : Q.alphaDelta.Generator) :
    Q.hatRectangleMap χ c d e u = c.sum fun x a => d.sum fun y b => e.sum fun v c' =>
      a * b * c' * Q.hatRectangleCoefficient χ x y v u := by
  simp [hatRectangleMap_def, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
    mul_assoc]

/-- The hat rectangle map vanishes exactly when all of its coefficients vanish. -/
theorem hatRectangleMap_eq_zero_iff :
    Q.hatRectangleMap χ = 0 ↔ ∀ x y v u, Q.hatRectangleCoefficient χ x y v u = 0 := by
  refine ⟨fun h x y v u => ?_, fun h => ?_⟩
  · simpa using DFunLike.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.congr_fun h (Finsupp.single x 1)) (Finsupp.single y 1)) (Finsupp.single v 1)) u
  · ext x y v u
    simp [h]

end Map

end HeegaardQuadrupleRegionSystem

end TauCeti

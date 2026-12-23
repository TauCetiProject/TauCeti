/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Polynomial.Coeff.Finsum
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.LowDimTopology.Heegaard.Triple.Grading
import Mathlib.Tactic.Linarith

/-!
# The combinatorial triangle maps of a Heegaard triple

Let `(Σ, α, β, γ, z)` be a pointed Heegaard triple diagram. Its holomorphic triangle map sends
`x ⊗ y`, for generators `x ∈ T_α ∩ T_β` and `y ∈ T_β ∩ T_γ`, to the sum over the generators
`w ∈ T_α ∩ T_γ` and the Whitney triangles `ψ` from `x`, `y` to `w` of Maslov index zero of the
number of holomorphic representatives of `ψ`, times `U ^ n_z(ψ) w`. The domain of a holomorphic
triangle is nonnegative. The hat map keeps the triangles with `n_z(ψ) = 0` and sets `U = 0`
(Ozsváth–Szabó, §8). These maps give the handleslide and isotopy invariance of Heegaard Floer
homology and the maps induced by cobordisms.

This file defines the corresponding counts of **domains**, as
`TauCeti.HeegaardRegionSystem.hatDifferential` and
`TauCeti.HeegaardRegionSystem.minusDifferential` do for the differentials, for the incidence data
`TauCeti.HeegaardTripleRegionSystem` of a triple with region Euler characteristics `χ` and
Sarkar's Maslov index of triangle domains (`TauCeti.HeegaardTripleRegionSystem.maslovIndex`).

* The domains counted by the hat triangle map from `x` and `y` to `w`,
  `T.hatTriangleDomains χ x y w`, are the nonnegative triangle domains with these corners, of
  Maslov index zero and with multiplicity zero at every basepoint; the minus triangle map counts
  `T.minusTriangleDomains χ x y w`, those with any multiplicities at the basepoints.
* The coefficient `T.hatTriangleCoefficient χ x y w : ZMod 2` is the number of hat domains modulo
  two, and `T.minusTriangleCoefficient χ x y w : (ZMod 2)[X]` is the sum of `U ^ n_z(D)`, `U = X`,
  over the minus domains. Its coefficient of `U ^ k` counts the minus domains with `n_z(D) = k`
  (`coeff_minusTriangleCoefficient`), and its constant coefficient is the hat coefficient
  (`coeff_zero_minusTriangleCoefficient`).
* The **triangle maps** `T.hatTriangleMap χ` and `T.minusTriangleMap χ` are the bilinear maps
  `CF(α, β) × CF(β, γ) → CF(α, γ)` with these coefficients, over `ZMod 2` and over `(ZMod 2)[X]`.
  When the counts are finite, setting `U = 0` turns the minus map into the hat map
  (`mapRange_constantCoeff_minusTriangleMap`).

**Finiteness.** Two triangle domains with the same corners and basepoint multiplicities differ by
a triply periodic domain (`IsTriangleDomain.sub_mem_triplyPeriodicDomains_iff`). The admissibility
conditions of triples control the sums of doubly periodic domains, which on a geometric triple
are the differences of triangle classes in one spin^c structure of the four-manifold `X_{αβγ}`.
So when every triply periodic domain is a sum of doubly periodic domains, as for the push-off
triple of `TauCeti.LowDimTopology.Heegaard.Triple.PushOff.Torus`, the counts are finite: the hat
count under weak admissibility (`WeaklyAdmissibleAt.finite_hatTriangleDomains`), and the minus
count of a singly pointed triple under strong admissibility, which also controls the copies of the
whole surface by which minus domains can differ (`StronglyAdmissible.finite_minusTriangleDomains`).
Otherwise the counts may be infinite, and the coefficients are `0` by the convention of
`Set.ncard` and `finsum`.

**Gradings.** For Maslov gradings of the three diagrams, a counted domain `D` contributes the term
`U ^ n_z(D) w` of degree `gr(w) - 2 n_z(D)` to the image of `x ⊗ y`, so that the map has degree
`gr(w) - 2 n_z(D) - gr(x) - gr(y)` on it, its grading shift
(`TauCeti.HeegaardTripleRegionSystem.gradingShift`). When every triply periodic domain is a sum
of doubly periodic domains, these degrees agree for two counted domains whose corners are joined
by disk domains `D₁`, `D₂`, `D₃`: for the hat map when the multiplicities of `D₁ + D₂ + D₃` vanish
at every basepoint (`sub_sub_eq_of_hatTriangleCoefficient_ne_zero`), and for the minus map of a
singly pointed triple, at terms `U ^ k w` and `U ^ k' w'`, when the total basepoint multiplicity of
`D₁ + D₂ + D₃` is `k - k'` (`sub_sub_eq_of_coeff_minusTriangleCoefficient_ne_zero`). In this sense
the triangle maps are homogeneous.

As for the differentials, these are counts of domains, not of holomorphic triangles. They agree
with the holomorphic counts when, for instance, every counted domain carries exactly one
holomorphic triangle (as for the small triangles of the push-off triple); no such agreement is
formalized here, and neither is the statement that the maps are chain maps.

## Main definitions

In the namespace `TauCeti.HeegaardTripleRegionSystem`:

* `hatTriangleDomains`, `minusTriangleDomains`: the counted triangle domains.
* `hatTriangleCoefficient`, `minusTriangleCoefficient`: their counts.
* `hatTriangleMap`, `minusTriangleMap`: the bilinear triangle maps with these coefficients.

## Main results

In the namespace `TauCeti.HeegaardTripleRegionSystem`:

* `WeaklyAdmissibleAt.finite_hatTriangleDomains`, `WeaklyAdmissible.finite_hatTriangleDomains`
  and `StronglyAdmissible.finite_minusTriangleDomains`: finiteness of the counts.
* `hatTriangleCoefficient_eq_one_iff_of_triplyPeriodicDomains_eq_bot`: without nonzero triply
  periodic domains, a hat coefficient is `1` exactly when a domain is counted.
* `coeff_minusTriangleCoefficient` and `coeff_zero_minusTriangleCoefficient`: the coefficients of
  the minus count.
* `hatTriangleMap_single_single_apply`, `minusTriangleMap_single_single_apply`: the matrix
  coefficients of the triangle maps.
* `mapRange_constantCoeff_minusTriangleMap`: setting `U = 0` gives the hat triangle map.
* `sub_sub_eq_of_hatTriangleCoefficient_ne_zero` and
  `sub_sub_eq_of_coeff_minusTriangleCoefficient_ne_zero`: homogeneity of the triangle maps.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8 (Heegaard triples, the triangle
  maps `F̂` and `F⁻` and the finiteness of their counts in Lemmas 8.9–8.11) and §9
  (handleslide invariance through the triangle maps).
* S. Sarkar, *Maslov index formulas for Whitney n-gons*, J. Symplectic Geom. **9** (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673), for the domains of Whitney triangles
  and their Maslov index.
-/

public section

open Polynomial

namespace TauCeti

namespace HeegaardTripleRegionSystem

variable {n : ℕ} {PointAB PointBC PointAC Region Basepoint : Type*}
  {T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint}
  [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [Fintype Region]

section Domains

variable (T) in
/-- The domains counted by the hat triangle map from the generators `x ∈ T_α ∩ T_β` and
`y ∈ T_β ∩ T_γ` to `w ∈ T_α ∩ T_γ`: the nonnegative triangle domains with corners `x`, `y`, `w`,
with multiplicity zero at every basepoint and Sarkar's Maslov index zero, for the region Euler
characteristics `χ`. -/
def hatTriangleDomains (χ : Region → ℤ) (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) : Set (Region → ℤ) :=
  {D | T.IsTriangleDomain x y w D ∧ (∀ z, D (T.basepoint z) = 0) ∧ 0 ≤ D ∧
    T.maslovIndex χ x w D = 0}

variable (T) in
/-- The domains counted by the minus triangle map from the generators `x ∈ T_α ∩ T_β` and
`y ∈ T_β ∩ T_γ` to `w ∈ T_α ∩ T_γ`: the nonnegative triangle domains with corners `x`, `y`, `w`
and Sarkar's Maslov index zero, with any multiplicities at the basepoints. -/
def minusTriangleDomains (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) : Set (Region → ℤ) :=
  {D | T.IsTriangleDomain x y w D ∧ 0 ≤ D ∧ T.maslovIndex χ x w D = 0}

variable {χ : Region → ℤ} {x x' : T.alphaBeta.Generator} {y y' : T.betaGamma.Generator}
  {w w' : T.alphaGamma.Generator} {D E : Region → ℤ}

@[simp]
theorem mem_hatTriangleDomains_iff : D ∈ T.hatTriangleDomains χ x y w ↔
    T.IsTriangleDomain x y w D ∧ (∀ z, D (T.basepoint z) = 0) ∧ 0 ≤ D ∧
      T.maslovIndex χ x w D = 0 :=
  Iff.rfl

@[simp]
theorem mem_minusTriangleDomains_iff : D ∈ T.minusTriangleDomains χ x y w ↔
    T.IsTriangleDomain x y w D ∧ 0 ≤ D ∧ T.maslovIndex χ x w D = 0 :=
  Iff.rfl

/-- The domains counted by the hat triangle map are those counted by the minus triangle map with
multiplicity zero at every basepoint. -/
theorem hatTriangleDomains_eq_setOf_mem_minusTriangleDomains :
    T.hatTriangleDomains χ x y w =
      {D ∈ T.minusTriangleDomains χ x y w | ∀ z, D (T.basepoint z) = 0} := by
  ext D
  simp only [mem_hatTriangleDomains_iff, Set.mem_ofPred_eq, mem_minusTriangleDomains_iff]
  tauto

theorem hatTriangleDomains_subset_minusTriangleDomains :
    T.hatTriangleDomains χ x y w ⊆ T.minusTriangleDomains χ x y w := by
  rw [hatTriangleDomains_eq_setOf_mem_minusTriangleDomains]
  exact Set.sep_subset _ _

theorem basepoint_nonneg_of_mem_minusTriangleDomains (hD : D ∈ T.minusTriangleDomains χ x y w)
    (z : Basepoint) : 0 ≤ D (T.basepoint z) :=
  hD.2.1 _

/-- A domain counted by the hat triangle map of `T` avoids all the basepoints, so it is counted by
the hat triangle map of the triple that keeps only some of them. -/
theorem hatTriangleDomains_subset_hatTriangleDomains_withBasepoints {W : Type*}
    (ι : W → Basepoint) (χ : Region → ℤ) (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) :
    T.hatTriangleDomains χ x y w ⊆
      (T.withBasepoints (T.basepoint ∘ ι)).hatTriangleDomains χ x y w :=
  fun _ hD =>
    have ⟨hD, hz, hD0, hμ⟩ := mem_hatTriangleDomains_iff.mp hD
    mem_hatTriangleDomains_iff.mpr ⟨isTriangleDomain_withBasepoints.mpr hD, fun _ => hz _, hD0,
      by rwa [maslovIndex_withBasepoints]⟩

/-- The domains counted by the minus triangle map do not involve the basepoints. -/
@[simp]
theorem minusTriangleDomains_withBasepoints {B : Type*} (b : B → Region) (χ : Region → ℤ)
    (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) :
    (T.withBasepoints b).minusTriangleDomains χ x y w = T.minusTriangleDomains χ x y w := by
  ext D
  simp only [mem_minusTriangleDomains_iff, isTriangleDomain_withBasepoints,
    maslovIndex_withBasepoints]

/-- Without nonzero triply periodic domains at most one domain is counted by the hat triangle map
with given corners: two of them differ by a triply periodic domain. -/
theorem subsingleton_hatTriangleDomains_of_triplyPeriodicDomains_eq_bot
    (hP : T.triplyPeriodicDomains = ⊥) (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) :
    (T.hatTriangleDomains χ x y w).Subsingleton := by
  rintro D ⟨hD, hz, -⟩ D' ⟨hD', hz', -⟩
  have h := hD.sub_mem_triplyPeriodicDomains_iff.mpr ⟨hD', fun z => by rw [hz z, hz' z]⟩
  rw [hP, AddSubgroup.mem_bot, sub_eq_zero] at h
  exact h.symm

/-- **Finiteness of the hat count.** If every triply periodic domain is a sum of doubly periodic
domains and the triple is weakly admissible at some triangle domain `E` with corners `x`, `y`, `w`,
then only finitely many domains are counted by the hat triangle map from `x` and `y` to `w`. -/
theorem WeaklyAdmissibleAt.finite_hatTriangleDomains
    (hle : T.triplyPeriodicDomains ≤ T.doublyPeriodicDomains) (hT : T.WeaklyAdmissibleAt χ x w E)
    (hE : T.IsTriangleDomain x y w E) : (T.hatTriangleDomains χ x y w).Finite := by
  rcases (T.hatTriangleDomains χ x y w).eq_empty_or_nonempty with h | ⟨D₀, hD₀, hz₀, -⟩
  · rw [h]
    exact Set.finite_empty
  have hT₀ := (hE.weaklyAdmissibleAt_iff_of_isTriangleDomain hD₀).mpr hT
  refine (hT₀.finite_setOf_nonneg_sub_mem_maslovIndex_eq hD₀ 0).subset ?_
  rintro D ⟨hD, hz, hD0, hμ⟩
  exact ⟨hD0, hD₀.sub_mem_doublyPeriodicDomains_of_triplyPeriodicDomains_le hle hD
    fun z => by rw [hz z, hz₀ z], hμ⟩

/-- **Finiteness of the hat count in a weakly admissible triple.** If the triple is weakly
admissible and every triply periodic domain is a sum of doubly periodic domains, then only
finitely many domains are counted by the hat triangle map between any generators. -/
theorem WeaklyAdmissible.finite_hatTriangleDomains (hT : T.WeaklyAdmissible)
    (hle : T.triplyPeriodicDomains ≤ T.doublyPeriodicDomains) (χ : Region → ℤ)
    (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) :
    (T.hatTriangleDomains χ x y w).Finite := by
  rcases (T.hatTriangleDomains χ x y w).eq_empty_or_nonempty with h | ⟨D₀, hD₀, -⟩
  · rw [h]
    exact Set.finite_empty
  exact (hT.weaklyAdmissibleAt χ x w D₀).finite_hatTriangleDomains hle hD₀

/-- **Finiteness of the minus count.** If a singly pointed triple on a closed surface of genus `n`
is strongly admissible at some triangle domain `E` with corners `x`, `y`, `w`, and every triply
periodic domain is a sum of doubly periodic domains, then only finitely many domains are counted
by the minus triangle map from `x` and `y` to `w`, whatever their basepoint multiplicity. -/
theorem StronglyAdmissible.finite_minusTriangleDomains [Subsingleton Basepoint]
    (hχ : ∑ r, χ r - Fintype.card PointAB - Fintype.card PointBC - Fintype.card PointAC =
      2 - 2 * (n : ℤ))
    (hle : T.triplyPeriodicDomains ≤ T.doublyPeriodicDomains)
    (hT : T.StronglyAdmissible χ x w E) (hE : T.IsTriangleDomain x y w E) :
    (T.minusTriangleDomains χ x y w).Finite := by
  rcases (T.minusTriangleDomains χ x y w).eq_empty_or_nonempty with h | ⟨D₀, hD₀, -⟩
  · rw [h]
    exact Set.finite_empty
  have hT₀ := (hE.stronglyAdmissible_iff_of_isTriangleDomain hD₀).mpr hT
  refine (hT₀.finite_setOf_nonneg_sub_mem_maslovIndex_eq hχ hD₀ 0).subset ?_
  rintro D ⟨hD, hD0, hμ⟩
  exact ⟨hD0, hD₀.sub_mem_doublyPeriodicDomains_sup_zmultiples_one hle hD, hμ⟩

end Domains

section Hat

section Coefficient

variable (T) in
/-- The coefficient of `w` in the image of `x ⊗ y` under the hat triangle map: the number, modulo
two, of nonnegative triangle domains with corners `x`, `y`, `w`, Maslov index zero and multiplicity
zero at every basepoint. This is meaningful when the set `T.hatTriangleDomains χ x y w` of these
domains is finite (`WeaklyAdmissibleAt.finite_hatTriangleDomains`); for an infinite set the
coefficient is `0`. -/
noncomputable def hatTriangleCoefficient (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) : ZMod 2 :=
  (T.hatTriangleDomains χ x y w).ncard

variable {χ : Region → ℤ} {x x' : T.alphaBeta.Generator} {y y' : T.betaGamma.Generator}
  {w w' : T.alphaGamma.Generator}

theorem hatTriangleCoefficient_def :
    T.hatTriangleCoefficient χ x y w = (T.hatTriangleDomains χ x y w).ncard :=
  (rfl)

/-- The hat triangle coefficient vanishes when no domain is counted. -/
theorem hatTriangleCoefficient_eq_zero_of_hatTriangleDomains_eq_empty
    (h : T.hatTriangleDomains χ x y w = ∅) : T.hatTriangleCoefficient χ x y w = 0 := by
  simp [hatTriangleCoefficient_def, h]

/-- A nonzero hat triangle coefficient comes from a counted domain. -/
theorem nonempty_hatTriangleDomains_of_hatTriangleCoefficient_ne_zero
    (h : T.hatTriangleCoefficient χ x y w ≠ 0) : (T.hatTriangleDomains χ x y w).Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun he =>
    h (hatTriangleCoefficient_eq_zero_of_hatTriangleDomains_eq_empty he)

/-- Without nonzero triply periodic domains, a hat triangle coefficient is `1` exactly when some
domain is counted. -/
theorem hatTriangleCoefficient_eq_one_iff_of_triplyPeriodicDomains_eq_bot
    (hP : T.triplyPeriodicDomains = ⊥) :
    T.hatTriangleCoefficient χ x y w = 1 ↔ (T.hatTriangleDomains χ x y w).Nonempty := by
  refine ⟨fun h => nonempty_hatTriangleDomains_of_hatTriangleCoefficient_ne_zero
    (h ▸ one_ne_zero), fun ⟨D, hD⟩ => ?_⟩
  rw [hatTriangleCoefficient_def,
    (subsingleton_hatTriangleDomains_of_triplyPeriodicDomains_eq_bot hP χ x y w).eq_singleton_of_mem
      hD, Set.ncard_singleton, Nat.cast_one]

end Coefficient

section Map

variable (T) in
/-- The hat triangle map of a Heegaard triple with region Euler characteristics `χ`: the
`ZMod 2`-bilinear map `CF(α, β) × CF(β, γ) → CF(α, γ)` on the free modules on generators whose
coefficient of `w` on `x ⊗ y` is the number, modulo two, of nonnegative triangle domains with
corners `x`, `y`, `w`, Maslov index zero and multiplicity zero at every basepoint
(`TauCeti.HeegaardTripleRegionSystem.hatTriangleCoefficient`). -/
noncomputable def hatTriangleMap (χ : Region → ℤ) :
    (T.alphaBeta.Generator →₀ ZMod 2) →ₗ[ZMod 2] (T.betaGamma.Generator →₀ ZMod 2) →ₗ[ZMod 2]
      T.alphaGamma.Generator →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun x => Finsupp.linearCombination (ZMod 2) fun y =>
    Finsupp.equivFunOnFinite.symm (T.hatTriangleCoefficient χ x y)

theorem hatTriangleMap_def (χ : Region → ℤ) :
    T.hatTriangleMap χ = Finsupp.linearCombination (ZMod 2) fun x =>
      Finsupp.linearCombination (ZMod 2) fun y =>
        Finsupp.equivFunOnFinite.symm (T.hatTriangleCoefficient χ x y) :=
  (rfl)

variable {χ : Region → ℤ}

/-- The matrix coefficients of the hat triangle map are the counts
`TauCeti.HeegaardTripleRegionSystem.hatTriangleCoefficient`. -/
@[simp]
theorem hatTriangleMap_single_single_apply (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) (a b : ZMod 2) :
    T.hatTriangleMap χ (Finsupp.single x a) (Finsupp.single y b) w =
      a * b * T.hatTriangleCoefficient χ x y w :=
  Finsupp.linearCombination_linearCombination_equivFunOnFinite_symm_single_single_apply _ x y w a b

/-- The coefficient of `w` in the image of a pair of chains under the hat triangle map. -/
theorem hatTriangleMap_apply (c : T.alphaBeta.Generator →₀ ZMod 2)
    (d : T.betaGamma.Generator →₀ ZMod 2) (w : T.alphaGamma.Generator) :
    T.hatTriangleMap χ c d w =
      c.sum fun x a => d.sum fun y b => a * b * T.hatTriangleCoefficient χ x y w :=
  Finsupp.linearCombination_linearCombination_equivFunOnFinite_symm_apply _ c d w

/-- The hat triangle map vanishes exactly when all of its coefficients vanish. -/
theorem hatTriangleMap_eq_zero_iff :
    T.hatTriangleMap χ = 0 ↔ ∀ x y w, T.hatTriangleCoefficient χ x y w = 0 :=
  Finsupp.linearCombination_linearCombination_equivFunOnFinite_symm_eq_zero_iff

/-- The hat triangle map sends chains supported on `s` and on `t` to a chain supported on `u` when
no nonzero coefficient from `s × t` leads out of `u`. -/
theorem hatTriangleMap_mem_supported {s : Set T.alphaBeta.Generator}
    {t : Set T.betaGamma.Generator} {u : Set T.alphaGamma.Generator}
    (h : ∀ x ∈ s, ∀ y ∈ t, ∀ w, T.hatTriangleCoefficient χ x y w ≠ 0 → w ∈ u)
    {c : T.alphaBeta.Generator →₀ ZMod 2} (hc : c ∈ Finsupp.supported (ZMod 2) (ZMod 2) s)
    {d : T.betaGamma.Generator →₀ ZMod 2} (hd : d ∈ Finsupp.supported (ZMod 2) (ZMod 2) t) :
    T.hatTriangleMap χ c d ∈ Finsupp.supported (ZMod 2) (ZMod 2) u := by
  rw [Finsupp.mem_supported']
  intro w hw
  rw [hatTriangleMap_apply]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  dsimp only
  rw [not_ne_iff.mp (mt (h x ((Finsupp.mem_supported _ _).mp hc hx) y
    ((Finsupp.mem_supported _ _).mp hd hy) w) hw), mul_zero]

end Map

end Hat

section Minus

variable [Fintype Basepoint]

section Coefficient

variable (T) in
/-- The coefficient of `w` in the image of `x ⊗ y` under the minus triangle map: the sum of
`U ^ n_z(D)`, with `U = X`, over the nonnegative triangle domains `D` with corners `x`, `y`, `w`
and Maslov index zero, where `n_z(D)` is the total multiplicity of `D` at the basepoints. This is
meaningful when the set `T.minusTriangleDomains χ x y w` of these domains is finite
(`StronglyAdmissible.finite_minusTriangleDomains`); for an infinite set the coefficient is `0`. -/
noncomputable def minusTriangleCoefficient (χ : Region → ℤ) (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) : (ZMod 2)[X] :=
  ∑ᶠ D ∈ T.minusTriangleDomains χ x y w, X ^ (∑ z, D (T.basepoint z)).toNat

variable {χ : Region → ℤ} {x x' : T.alphaBeta.Generator} {y y' : T.betaGamma.Generator}
  {w w' : T.alphaGamma.Generator} {D : Region → ℤ}

theorem minusTriangleCoefficient_def : T.minusTriangleCoefficient χ x y w =
    ∑ᶠ D ∈ T.minusTriangleDomains χ x y w, X ^ (∑ z, D (T.basepoint z)).toNat :=
  (rfl)

/-- A counted domain has nonnegative total multiplicity at the basepoints. -/
theorem sum_basepoint_nonneg_of_mem_minusTriangleDomains
    (hD : D ∈ T.minusTriangleDomains χ x y w) : 0 ≤ ∑ z, D (T.basepoint z) :=
  Finset.sum_nonneg fun z _ => basepoint_nonneg_of_mem_minusTriangleDomains hD z

/-- When finitely many domains are counted, the minus triangle coefficient is a finite sum. -/
theorem minusTriangleCoefficient_eq_sum (hfin : (T.minusTriangleDomains χ x y w).Finite) :
    T.minusTriangleCoefficient χ x y w =
      ∑ D ∈ hfin.toFinset, X ^ (∑ z, D (T.basepoint z)).toNat :=
  finsum_mem_eq_finite_toFinset_sum _ hfin

/-- The coefficient of `U ^ k` in the minus triangle coefficient is the number, modulo two, of
counted domains with total multiplicity `k` at the basepoints. -/
theorem coeff_minusTriangleCoefficient (hfin : (T.minusTriangleDomains χ x y w).Finite) (k : ℕ) :
    (T.minusTriangleCoefficient χ x y w).coeff k =
      {D ∈ T.minusTriangleDomains χ x y w | ∑ z, D (T.basepoint z) = k}.ncard :=
  coeff_finsum_mem_X_pow_toNat hfin _
    (fun _ hD => sum_basepoint_nonneg_of_mem_minusTriangleDomains hD) k

/-- The constant coefficient of the minus triangle coefficient is the hat triangle coefficient: the
counted domains with multiplicity zero at the basepoints are those counted by the hat map. -/
theorem coeff_zero_minusTriangleCoefficient (hfin : (T.minusTriangleDomains χ x y w).Finite) :
    (T.minusTriangleCoefficient χ x y w).coeff 0 = T.hatTriangleCoefficient χ x y w := by
  rw [hatTriangleCoefficient_def, hatTriangleDomains_eq_setOf_mem_minusTriangleDomains]
  exact coeff_zero_finsum_mem_X_pow_sum_toNat hfin _
    fun _ hD => basepoint_nonneg_of_mem_minusTriangleDomains hD

/-- When infinitely many domains are counted, the minus triangle coefficient is `0`. -/
theorem minusTriangleCoefficient_eq_zero_of_infinite
    (h : (T.minusTriangleDomains χ x y w).Infinite) : T.minusTriangleCoefficient χ x y w = 0 :=
  finsum_mem_X_pow_eq_zero_of_infinite h _

/-- The minus triangle coefficient vanishes when no domain is counted. -/
theorem minusTriangleCoefficient_eq_zero_of_minusTriangleDomains_eq_empty
    (h : T.minusTriangleDomains χ x y w = ∅) : T.minusTriangleCoefficient χ x y w = 0 := by
  simp [minusTriangleCoefficient_def, h]

/-- A nonzero coefficient of `U ^ k` in the minus triangle coefficient comes from a counted domain
with total multiplicity `k` at the basepoints. -/
theorem exists_mem_minusTriangleDomains_of_coeff_minusTriangleCoefficient_ne_zero {k : ℕ}
    (h : (T.minusTriangleCoefficient χ x y w).coeff k ≠ 0) :
    ∃ D ∈ T.minusTriangleDomains χ x y w, ∑ z, D (T.basepoint z) = k :=
  exists_mem_of_coeff_finsum_mem_X_pow_toNat_ne_zero _
    (fun _ hD => sum_basepoint_nonneg_of_mem_minusTriangleDomains hD) h

end Coefficient

section Map

variable (T) in
/-- The minus triangle map of a Heegaard triple with region Euler characteristics `χ`: the
`(ZMod 2)[X]`-bilinear map `CF⁻(α, β) × CF⁻(β, γ) → CF⁻(α, γ)` on the free `(ZMod 2)[X]`-modules
on generators whose coefficient of `w` on `x ⊗ y` is the sum of `U ^ n_z(D)`, with `U = X`, over the
nonnegative triangle domains `D` with corners `x`, `y`, `w` and Maslov index zero
(`TauCeti.HeegaardTripleRegionSystem.minusTriangleCoefficient`). -/
noncomputable def minusTriangleMap (χ : Region → ℤ) :
    (T.alphaBeta.Generator →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]]
      (T.betaGamma.Generator →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]]
        T.alphaGamma.Generator →₀ (ZMod 2)[X] :=
  Finsupp.linearCombination (ZMod 2)[X] fun x => Finsupp.linearCombination (ZMod 2)[X] fun y =>
    Finsupp.equivFunOnFinite.symm (T.minusTriangleCoefficient χ x y)

theorem minusTriangleMap_def (χ : Region → ℤ) :
    T.minusTriangleMap χ = Finsupp.linearCombination (ZMod 2)[X] fun x =>
      Finsupp.linearCombination (ZMod 2)[X] fun y =>
        Finsupp.equivFunOnFinite.symm (T.minusTriangleCoefficient χ x y) :=
  (rfl)

variable {χ : Region → ℤ}

/-- The matrix coefficients of the minus triangle map are the polynomials
`TauCeti.HeegaardTripleRegionSystem.minusTriangleCoefficient`. -/
@[simp]
theorem minusTriangleMap_single_single_apply (x : T.alphaBeta.Generator)
    (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator) (a b : (ZMod 2)[X]) :
    T.minusTriangleMap χ (Finsupp.single x a) (Finsupp.single y b) w =
      a * b * T.minusTriangleCoefficient χ x y w :=
  Finsupp.linearCombination_linearCombination_equivFunOnFinite_symm_single_single_apply _ x y w a b

/-- The coefficient of `w` in the image of a pair of chains under the minus triangle map. -/
theorem minusTriangleMap_apply (c : T.alphaBeta.Generator →₀ (ZMod 2)[X])
    (d : T.betaGamma.Generator →₀ (ZMod 2)[X]) (w : T.alphaGamma.Generator) :
    T.minusTriangleMap χ c d w =
      c.sum fun x a => d.sum fun y b => a * b * T.minusTriangleCoefficient χ x y w :=
  Finsupp.linearCombination_linearCombination_equivFunOnFinite_symm_apply _ c d w

/-- The minus triangle map vanishes exactly when all of its coefficients vanish. -/
theorem minusTriangleMap_eq_zero_iff :
    T.minusTriangleMap χ = 0 ↔ ∀ x y w, T.minusTriangleCoefficient χ x y w = 0 :=
  Finsupp.linearCombination_linearCombination_equivFunOnFinite_symm_eq_zero_iff

/-- **Setting `U = 0` gives the hat triangle map.** When the counts are finite, reducing the
coefficients of chains modulo `U` (taking constant coefficients) intertwines the minus triangle map
with the hat triangle map. -/
theorem mapRange_constantCoeff_minusTriangleMap
    (hfin : ∀ x y w, (T.minusTriangleDomains χ x y w).Finite)
    (c : T.alphaBeta.Generator →₀ (ZMod 2)[X]) (d : T.betaGamma.Generator →₀ (ZMod 2)[X]) :
    Finsupp.mapRange constantCoeff (map_zero _) (T.minusTriangleMap χ c d) =
      T.hatTriangleMap χ (Finsupp.mapRange constantCoeff (map_zero _) c)
        (Finsupp.mapRange constantCoeff (map_zero _) d) := by
  ext w
  rw [Finsupp.mapRange_apply, minusTriangleMap_apply, hatTriangleMap_apply,
    Finsupp.sum_mapRange_index fun _ => by simp, map_finsuppSum]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.sum_mapRange_index fun _ => by simp, map_finsuppSum]
  refine Finsupp.sum_congr fun y _ => ?_
  rw [map_mul, map_mul, constantCoeff_apply (p := T.minusTriangleCoefficient χ x y w),
    coeff_zero_minusTriangleCoefficient (hfin x y w)]

end Map

end Minus

section Grading

variable [Fintype Basepoint] {χ : Region → ℤ} {grAB : T.alphaBeta.Generator → ℚ}
  {grBC : T.betaGamma.Generator → ℚ} {grAC : T.alphaGamma.Generator → ℚ}
  {x x' : T.alphaBeta.Generator} {y y' : T.betaGamma.Generator} {w w' : T.alphaGamma.Generator}
  {D₁ D₂ D₃ E E' : Region → ℤ}

/-- **Homogeneity on counted domains.** For Maslov gradings of the three diagrams, when every
triply periodic domain is a sum of doubly periodic domains, two triangle domains `E` with corners
`x`, `y`, `w` and `E'` with corners `x'`, `y'`, `w'`, both of Maslov index zero, contribute terms of
the same degree `gr(w) - 2 n_z(E) - gr(x) - gr(y)` to the triangle maps, provided their corners are
joined by disk domains `D₁` from `x` to `x'`, `D₂` from `y` to `y'` and `D₃` from `w'` to `w` whose
basepoint multiplicities make up the difference of those of `E` and `E'`. -/
theorem IsTriangleDomain.sub_sub_eq_of_triplyPeriodicDomains_le
    (hle : T.triplyPeriodicDomains ≤ T.doublyPeriodicDomains)
    (hAB : T.IsAlphaBetaMaslovGrading χ grAB) (hBC : T.IsBetaGammaMaslovGrading χ grBC)
    (hAC : T.IsAlphaGammaMaslovGrading χ grAC) (hE : T.IsTriangleDomain x y w E)
    (hE' : T.IsTriangleDomain x' y' w' E') (hD₁ : T.IsAlphaBetaDomainBetween x x' D₁)
    (hD₂ : T.IsBetaGammaDomainBetween y y' D₂) (hD₃ : T.IsAlphaGammaDomainBetween w' w D₃)
    (hz : ∀ z, E (T.basepoint z) = (D₁ + D₂ + E' + D₃) (T.basepoint z))
    (hμ : T.maslovIndex χ x w E = 0) (hμ' : T.maslovIndex χ x' w' E' = 0) :
    grAC w - 2 * ∑ z, (E (T.basepoint z) : ℚ) - grAB x - grBC y =
      grAC w' - 2 * ∑ z, (E' (T.basepoint z) : ℚ) - grAB x' - grBC y' := by
  have hF : T.IsTriangleDomain x y w (D₁ + D₂ + E' + D₃) := by
    have h := hD₁.add_isTriangleDomain (hD₂.add_isTriangleDomain
      (hE'.add_isAlphaGammaDomainBetween hD₃))
    rwa [show D₁ + (D₂ + (E' + D₃)) = D₁ + D₂ + E' + D₃ by abel] at h
  exact hE'.sub_sub_eq_of_sub_mem_of_maslovIndex_eq_zero hAB hBC hAC hD₁ hD₂ hD₃
    (hF.sub_mem_doublyPeriodicDomains_of_triplyPeriodicDomains_le hle hE hz) hμ hμ'

omit [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [Fintype Region] in
/-- The multiplicities at the basepoints of a sum of four domains add up. -/
private theorem sum_add_add_add_apply_basepoint (D₁ D₂ E' D₃ : Region → ℤ) :
    ∑ z, (D₁ + D₂ + E' + D₃) (T.basepoint z) = ∑ z, D₁ (T.basepoint z) +
      ∑ z, D₂ (T.basepoint z) + ∑ z, E' (T.basepoint z) + ∑ z, D₃ (T.basepoint z) := by
  simp only [Pi.add_apply, Finset.sum_add_distrib]

/-- **Homogeneity of the hat triangle map.** For Maslov gradings of the three diagrams, when every
triply periodic domain is a sum of doubly periodic domains, two nonzero coefficients of the hat
triangle map, on `x ⊗ y` at `w` and on `x' ⊗ y'` at `w'`, have the same degree
`gr(w) - gr(x) - gr(y)`, provided the corners are joined by disk domains `D₁` from `x` to `x'`, `D₂`
from `y` to `y'` and `D₃` from `w'` to `w` whose multiplicities add up to zero at every
basepoint. -/
theorem sub_sub_eq_of_hatTriangleCoefficient_ne_zero
    (hle : T.triplyPeriodicDomains ≤ T.doublyPeriodicDomains)
    (hAB : T.IsAlphaBetaMaslovGrading χ grAB) (hBC : T.IsBetaGammaMaslovGrading χ grBC)
    (hAC : T.IsAlphaGammaMaslovGrading χ grAC) (h : T.hatTriangleCoefficient χ x y w ≠ 0)
    (h' : T.hatTriangleCoefficient χ x' y' w' ≠ 0) (hD₁ : T.IsAlphaBetaDomainBetween x x' D₁)
    (hD₂ : T.IsBetaGammaDomainBetween y y' D₂) (hD₃ : T.IsAlphaGammaDomainBetween w' w D₃)
    (hz : ∀ z, D₁ (T.basepoint z) + D₂ (T.basepoint z) + D₃ (T.basepoint z) = 0) :
    grAC w - grAB x - grBC y = grAC w' - grAB x' - grBC y' := by
  obtain ⟨E, hE, hzE, -, hμ⟩ := nonempty_hatTriangleDomains_of_hatTriangleCoefficient_ne_zero h
  obtain ⟨E', hE', hzE', -, hμ'⟩ :=
    nonempty_hatTriangleDomains_of_hatTriangleCoefficient_ne_zero h'
  have := hE.sub_sub_eq_of_triplyPeriodicDomains_le hle hAB hBC hAC hE' hD₁ hD₂ hD₃
    (fun z => by simp only [Pi.add_apply, hzE z, hzE' z]; linarith [hz z]) hμ hμ'
  simpa [hzE, hzE'] using this

/-- **Homogeneity of the minus triangle map.** For Maslov gradings of the three diagrams, when
every triply periodic domain is a sum of doubly periodic domains, a nonzero term `U ^ k w` of the
image of `x ⊗ y` and a nonzero term `U ^ k' w'` of the image of `x' ⊗ y'` under the minus triangle
map have the same degree relative to their sources, `gr(w) - 2 k - gr(x) - gr(y)`, provided the
corners are joined by disk domains `D₁` from `x` to `x'`, `D₂` from `y` to `y'` and `D₃` from `w'`
to `w` whose total multiplicity at the basepoints is `k - k'`, in a singly pointed triple. -/
theorem sub_sub_eq_of_coeff_minusTriangleCoefficient_ne_zero [Subsingleton Basepoint] {k k' : ℕ}
    (hle : T.triplyPeriodicDomains ≤ T.doublyPeriodicDomains)
    (hAB : T.IsAlphaBetaMaslovGrading χ grAB) (hBC : T.IsBetaGammaMaslovGrading χ grBC)
    (hAC : T.IsAlphaGammaMaslovGrading χ grAC)
    (h : (T.minusTriangleCoefficient χ x y w).coeff k ≠ 0)
    (h' : (T.minusTriangleCoefficient χ x' y' w').coeff k' ≠ 0)
    (hD₁ : T.IsAlphaBetaDomainBetween x x' D₁) (hD₂ : T.IsBetaGammaDomainBetween y y' D₂)
    (hD₃ : T.IsAlphaGammaDomainBetween w' w D₃)
    (hz : ∑ z, D₁ (T.basepoint z) + ∑ z, D₂ (T.basepoint z) + ∑ z, D₃ (T.basepoint z) =
      (k : ℤ) - k') :
    grAC w - 2 * k - grAB x - grBC y = grAC w' - 2 * k' - grAB x' - grBC y' := by
  obtain ⟨E, ⟨hE, -, hμ⟩, hkE⟩ :=
    exists_mem_minusTriangleDomains_of_coeff_minusTriangleCoefficient_ne_zero h
  obtain ⟨E', ⟨hE', -, hμ'⟩, hkE'⟩ :=
    exists_mem_minusTriangleDomains_of_coeff_minusTriangleCoefficient_ne_zero h'
  -- In a singly pointed triple, the multiplicity at each basepoint is the total multiplicity.
  have hsum : ∀ (F : Region → ℤ) (z : Basepoint), F (T.basepoint z) = ∑ z, F (T.basepoint z) :=
    fun F z => (Fintype.sum_subsingleton (fun z => F (T.basepoint z)) z).symm
  have := hE.sub_sub_eq_of_triplyPeriodicDomains_le hle hAB hBC hAC hE' hD₁ hD₂ hD₃
    (fun z => by
      rw [hsum E z, hsum (D₁ + D₂ + E' + D₃) z, sum_add_add_add_apply_basepoint, hkE, hkE']
      linarith) hμ hμ'
  have hkE_q : ∑ z, (E (T.basepoint z) : ℚ) = k := by exact_mod_cast hkE
  have hkE'_q : ∑ z, (E' (T.basepoint z) : ℚ) = k' := by exact_mod_cast hkE'
  rwa [hkE_q, hkE'_q] at this

end Grading

end HeegaardTripleRegionSystem

end TauCeti

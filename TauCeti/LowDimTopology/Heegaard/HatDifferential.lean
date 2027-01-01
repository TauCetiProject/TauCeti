/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Order.Pi
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.LinearAlgebra.Finsupp.Supported
public import TauCeti.LowDimTopology.Heegaard.Admissibility
public import TauCeti.LowDimTopology.Heegaard.Nice
public import TauCeti.LowDimTopology.Heegaard.RelativeGrading
public import TauCeti.LowDimTopology.Heegaard.SpincAdmissibility

/-!
# The combinatorial hat differential of a Heegaard diagram

The hat chain group `\widehat{CF}` of a pointed Heegaard diagram is the `𝔽₂`-vector space on its
generators. Its differential sends a generator `x` to the sum over generators `y` of the number,
modulo two, of holomorphic disks from `x` to `y` of Maslov index one avoiding the basepoints. The
domain of such a disk is a nonnegative domain from `x` to `y` with multiplicity zero at every
basepoint and Maslov index one. Sarkar and Wang show that in a genuine nice Heegaard diagram,
one on a surface in which every region containing no basepoint is an embedded disk with two or
four corners, every such domain is an empty embedded bigon or an empty embedded rectangle, and
each of those is the domain of exactly one holomorphic disk modulo translation. So in a genuine
nice diagram the differential counts these domains themselves, which is the combinatorial chain
complex of Sarkar–Wang and Ozsváth–Stipsicz–Szabó.

This file defines that count for the abstract region incidence data
`TauCeti.HeegaardRegionSystem` with region Euler characteristics `χ`. The counted domains from
`x` to `y` form the set `H.hatDomains χ x y`. It is finite when the diagram is weakly admissible,
or merely weakly admissible at `y`, and the matrix coefficient `H.hatCoefficient χ x y` is its
cardinality modulo two. The linear map `H.hatDifferential χ` on `H.Generator →₀ ZMod 2` has
these coefficients. The abstract condition `TauCeti.HeegaardRegionSystem.IsNice` only records
that every region containing no basepoint has Euler characteristic one and two or four corners;
it does not say that `H` and `χ` come from regions of an actual surface. The agreement of this
count with the holomorphic differential therefore applies only to incidence data realized by a
genuine nice Heegaard diagram with these region Euler characteristics, and neither that
realization nor the agreement is formalized here. Otherwise the count of domains need not be the
count of holomorphic disks. In a diagram that is not weakly admissible at `y` the set can be
infinite, in which case the coefficient is `0` by the convention of `Set.ncard`; the results below
carry the combinatorial hypotheses under which the count is finite and has the properties listed
next. That the differential squares to zero is proved in
`TauCeti.LowDimTopology.Heegaard.Nice.DifferentialSquared` for nice diagrams whose regions without
basepoints have connected boundary and in which every component of the complement of the
`α`-curves and of the `β`-curves contains a basepoint.

The basic properties of the count are the following. In a weakly admissible diagram nothing is
counted from a generator to itself, since a nonnegative periodic domain vanishes. Without nonzero
periodic domains at most one domain is counted between two generators, so each coefficient is `1`
exactly when a counted domain exists. In a nice weakly admissible diagram a counted domain
changes the points of `x` on exactly one or two `α`-curves, as a bigon or a rectangle does. In a
singly pointed diagram the differential lowers the relative grading by one, modulo the Maslov
indices of the periodic domains, and on the nose when those vanish.

## Main definitions

* `TauCeti.HeegaardRegionSystem.hatDomains`: the nonnegative domains of Maslov index one from `x`
  to `y` avoiding the basepoints.
* `TauCeti.HeegaardRegionSystem.hatCoefficient`: their number modulo two.
* `TauCeti.HeegaardRegionSystem.hatDifferential`: the `ZMod 2`-linear map on the free module on
  generators with these matrix coefficients.

## Main results

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt.finite_hatDomains` and
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.finite_hatDomains`: in a diagram weakly
  admissible at the terminal generator, in particular in a weakly admissible diagram, only
  finitely many domains are counted.
* `TauCeti.HeegaardRegionSystem.IsNice.weaklyAdmissibleAt` and
  `TauCeti.HeegaardRegionSystem.IsNice.finite_hatDomains`: a nice diagram is weakly admissible at
  every generator, so only finitely many domains are counted.
* `TauCeti.HeegaardRegionSystem.hatDomains_eq_image_of_isDomainBetween_iff`: when the domains of
  a second diagram between two generators are the images, under a transport preserving the
  multiplicities at the basepoints and the Maslov index, of the domains between two generators of
  `H`, the counted domains of the second diagram are the images of the counted domains of `H`
  whose image is nonnegative.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCoefficient_self`: in a weakly admissible
  diagram the differential has no diagonal terms.
* `TauCeti.HeegaardRegionSystem.hatCoefficient_eq_one_iff_of_periodicDomains_eq_bot`: without
  nonzero periodic domains, a coefficient is `1` exactly when some domain is counted.
* `TauCeti.HeegaardRegionSystem.hatDifferential_single_apply`: the matrix coefficients of the
  differential.
* `TauCeti.HeegaardRegionSystem.hatDifferential_eq_zero_iff`: the differential vanishes exactly
  when all of its coefficients do.
* `TauCeti.HeegaardRegionSystem.hatDifferential_mem_supported`: the differential preserves the
  chains supported on a set of generators that no nonzero coefficient leaves.
* `TauCeti.HeegaardRegionSystem.IsNice.hammingDist_eq_one_or_eq_two_of_hatCoefficient_ne_zero`:
  in a nice weakly admissible diagram the differential only joins generators differing on one
  or two `α`-curves.
* `TauCeti.HeegaardRegionSystem.relativeGrading_eq_one_of_hatCoefficient_ne_zero`: the
  differential lowers the relative Maslov grading by one.
* `TauCeti.HeegaardRegionSystem.coe_relativeGrading_eq_one_of_hatCoefficient_ne_zero`: without
  any hypothesis on the periodic domains, it lowers the relative Maslov grading by one modulo
  the periodic Maslov indices.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the hat chain complex).
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), [arXiv:math/0607777](https://arxiv.org/abs/math/0607777), §3 (in a genuine
  nice diagram the differential counts the positive index-one domains avoiding the basepoints,
  each of which is an empty embedded bigon or rectangle).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830)
  (the combinatorial chain complex of a nice diagram with several basepoints).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

section Domains

variable (H) in
/-- The domains counted by the hat differential from the generator `x` to the generator `y`:
the nonnegative domains from `x` to `y` with multiplicity zero at every basepoint and Maslov
index one, for the region Euler characteristics `χ`. -/
def hatDomains (χ : Region → ℤ) (x y : H.Generator) : Set (Region → ℤ) :=
  {D | H.IsDomainBetween x y D ∧ (∀ z, D (H.basepoint z) = 0) ∧ 0 ≤ D ∧
    H.maslovIndex χ x y D = 1}

variable {χ : Region → ℤ} {x y : H.Generator} {D : Region → ℤ}

@[simp]
theorem mem_hatDomains_iff : D ∈ H.hatDomains χ x y ↔
    H.IsDomainBetween x y D ∧ (∀ z, D (H.basepoint z) = 0) ∧ 0 ≤ D ∧
      H.maslovIndex χ x y D = 1 :=
  Iff.rfl

/-- A domain counted by the hat differential is not zero, since the zero domain has Maslov index
zero. -/
theorem ne_zero_of_mem_hatDomains (hD : D ∈ H.hatDomains χ x y) : D ≠ 0 := by
  rintro rfl
  simpa using (mem_hatDomains_iff.mp hD).2.2.2

/-- A domain counted by the hat differential of `H` avoids all the basepoints, so it is counted
by the hat differential of the diagram that keeps only some of them. -/
theorem hatDomains_subset_hatDomains_withBasepoints {W : Type*} (ι : W → Basepoint)
    (χ : Region → ℤ) (x y : H.Generator) :
    H.hatDomains χ x y ⊆ (H.withBasepoints (H.basepoint ∘ ι)).hatDomains χ x y :=
  fun _ hD =>
    have ⟨hD, hz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
    mem_hatDomains_iff.mpr ⟨(isDomainBetween_withBasepoints _).mpr hD, fun _ => hz _, hD0,
      by rwa [maslovIndex_withBasepoints]⟩

/-- In a diagram weakly admissible at `y` only finitely many domains are counted by the hat
differential from any generator to `y`. -/
theorem WeaklyAdmissibleAt.finite_hatDomains (hW : H.WeaklyAdmissibleAt χ y) (x : H.Generator) :
    (H.hatDomains χ x y).Finite :=
  hW.finite_setOf_isDomainBetween_basepoint_eq_nonneg_index x 0 1

/-- In a weakly admissible diagram only finitely many domains are counted by the hat
differential between two generators. -/
theorem WeaklyAdmissible.finite_hatDomains (hW : H.WeaklyAdmissible) (χ : Region → ℤ)
    (x y : H.Generator) : (H.hatDomains χ x y).Finite :=
  (hW.weaklyAdmissibleAt χ y).finite_hatDomains x

/-- A nice diagram is weakly admissible at every generator: a nonnegative periodic domain avoids
the basepoints, so it is zero if its Maslov index is zero. -/
theorem IsNice.weaklyAdmissibleAt (h : H.IsNice χ) (y : H.Generator) : H.WeaklyAdmissibleAt χ y :=
  weaklyAdmissibleAt_iff.mpr fun _ hP hμ hP0 =>
    have hP' := isDomainBetween_self_iff.mpr hP
    h.eq_zero_of_maslovIndex_nonpos hP'.1 hP0 hP'.2 hμ.le

/-- In a nice diagram only finitely many domains are counted by the hat differential between two
generators, with no admissibility hypothesis. -/
theorem IsNice.finite_hatDomains (h : H.IsNice χ) (x y : H.Generator) :
    (H.hatDomains χ x y).Finite :=
  (h.weaklyAdmissibleAt y).finite_hatDomains x

/-- In a weakly admissible diagram no domain is counted by the hat differential from a generator
to itself: such a domain is a nonnegative periodic domain, hence zero, and the zero domain has
Maslov index zero. -/
@[simp]
theorem WeaklyAdmissible.hatDomains_self (hW : H.WeaklyAdmissible) (χ : Region → ℤ)
    (x : H.Generator) : H.hatDomains χ x x = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D ⟨hD, hz, hD0, hμ⟩ => ?_
  obtain rfl := weaklyAdmissible_iff.mp hW D (isDomainBetween_self_iff.mp ⟨hD, hz⟩) hD0
  simp at hμ

/-- In a diagram weakly admissible at `y`, a domain counted by the hat differential from `x` to `y`
which is at least another one is equal to it: their difference is a nonnegative periodic domain of
Maslov index zero. -/
theorem WeaklyAdmissibleAt.eq_of_mem_hatDomains_of_le (hW : H.WeaklyAdmissibleAt χ y)
    {E : Region → ℤ} (hD : D ∈ H.hatDomains χ x y) (hE : E ∈ H.hatDomains χ x y) (hle : E ≤ D) :
    D = E := by
  obtain ⟨hD, hDz, -, hDμ⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨hE, hEz, -, hEμ⟩ := mem_hatDomains_iff.mp hE
  have h := hE.sub_mem_periodicDomains_inf_ker_maslovIndex hD (fun z => by rw [hDz z, hEz z])
    (hDμ.trans hEμ.symm)
  exact sub_eq_zero.mp (weaklyAdmissibleAt_iff.mp hW _ h.1 h.2 (sub_nonneg.mpr hle))

/-- The difference of two comparable domains counted by the hat differential from the same generator
is a nonnegative domain of Maslov index zero avoiding the basepoints. -/
private theorem neg_add_of_mem_hatDomains_of_le {z : H.Generator} {E : Region → ℤ}
    (hD : D ∈ H.hatDomains χ x y) (hE : E ∈ H.hatDomains χ x z) (hle : E ≤ D) :
    H.IsDomainBetween z y (-E + D) ∧ 0 ≤ -E + D ∧ (∀ b, (-E + D) (H.basepoint b) = 0) ∧
      H.maslovIndex χ z y (-E + D) = 0 := by
  obtain ⟨hD, hDz, -, hDμ⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨hE, hEz, -, hEμ⟩ := mem_hatDomains_iff.mp hE
  refine ⟨hE.neg.add hD, fun r => by simpa using hle r, fun b => by simp [hDz b, hEz b], ?_⟩
  rw [hE.neg.maslovIndex_add χ hD, maslovIndex_neg, hEμ, hDμ, neg_add_cancel]

/-- In a nice diagram, two comparable domains counted by the hat differential from the same
generator end at the same generator: their difference is a nonnegative domain of Maslov index
zero. -/
theorem IsNice.right_eq_of_mem_hatDomains_of_le (h : H.IsNice χ) {z : H.Generator}
    {E : Region → ℤ} (hD : D ∈ H.hatDomains χ x y) (hE : E ∈ H.hatDomains χ x z) (hle : E ≤ D) :
    z = y := by
  obtain ⟨hd, hd0, hdz, hμ⟩ := neg_add_of_mem_hatDomains_of_le hD hE hle
  exact h.eq_of_maslovIndex_nonpos hd hd0 hdz hμ.le

/-- In a nice diagram, two comparable domains counted by the hat differential to the same generator
start at the same generator: their difference is a nonnegative domain of Maslov index zero. -/
theorem IsNice.left_eq_of_mem_hatDomains_of_le (h : H.IsNice χ) {x' : H.Generator}
    {E : Region → ℤ} (hD : D ∈ H.hatDomains χ x y) (hE : E ∈ H.hatDomains χ x' y) (hle : E ≤ D) :
    x = x' := by
  obtain ⟨hD, hDz, -, hDμ⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨hE, hEz, -, hEμ⟩ := mem_hatDomains_iff.mp hE
  have hμ := hD.maslovIndex_add χ hE.neg
  rw [maslovIndex_neg, hEμ, hDμ, add_neg_cancel] at hμ
  exact h.eq_of_maslovIndex_nonpos (hD.add hE.neg) (fun r => by simpa using hle r)
    (fun b => by simp [hDz b, hEz b]) hμ.le

/-- A domain counted by the hat differential which covers the region `r` is at least `r`. -/
theorem single_le_of_mem_hatDomains {r : Region} (hD : D ∈ H.hatDomains χ x y) (hr : D r ≠ 0) :
    Pi.single r 1 ≤ D :=
  have hD0 := (mem_hatDomains_iff.mp hD).2.2.1
  (Pi.single_le_iff_of_nonneg hD0).mpr ((hD0 r).lt_of_ne' hr)

/-- In a diagram without nonzero periodic domains at most one domain is counted by the hat
differential between two generators: two of them differ by a periodic domain. -/
theorem subsingleton_hatDomains_of_periodicDomains_eq_bot (hP : H.periodicDomains = ⊥)
    (χ : Region → ℤ) (x y : H.Generator) : (H.hatDomains χ x y).Subsingleton := by
  rintro D ⟨hD, hz, -⟩ D' ⟨hD', hz', -⟩
  have h := hD.sub_mem_periodicDomains_iff.mpr ⟨hD', fun z => by rw [hz z, hz' z]⟩
  rw [hP, AddSubgroup.mem_bot, sub_eq_zero] at h
  exact h.symm

/-- **Transport of the counted domains.** Let `T` send the domains of `H` to the domains of a
diagram `H'` with the same basepoints so that, for generators `x, y` of `H` and `x', y'` of `H'`,
every domain of `H'` from `x'` to `y'` is some `T D`, and `T D` is a domain from `x'` to `y'`
exactly when `D` is a domain from `x` to `y`, with the same multiplicities at the basepoints and
the same Maslov index, and is nonnegative only if `D` is. Then the domains counted by the hat
differential of `H'` from `x'` to `y'` are the images of the domains counted from `x` to `y`
whose image is nonnegative. This is the situation of a Heegaard move whose new regions carry
multiplicities determined by the old ones. -/
theorem hatDomains_eq_image_of_isDomainBetween_iff {Point' Region' : Type*} [Fintype Point']
    [DecidableEq Region'] [Fintype Region'] {H' : HeegaardRegionSystem n Point' Region' Basepoint}
    {χ' : Region' → ℤ} {x' y' : H'.Generator} (T : (Region → ℤ) → Region' → ℤ)
    (hT : ∀ D, H'.IsDomainBetween x' y' (T D) ↔ H.IsDomainBetween x y D)
    (hrange : ∀ D', H'.IsDomainBetween x' y' D' → D' ∈ Set.range T)
    (hz : ∀ D z, T D (H'.basepoint z) = D (H.basepoint z))
    (hμ : ∀ D, H.IsDomainBetween x y D → H'.maslovIndex χ' x' y' (T D) = H.maslovIndex χ x y D)
    (hnonneg : ∀ D, 0 ≤ T D → 0 ≤ D) :
    H'.hatDomains χ' x' y' = T '' {D ∈ H.hatDomains χ x y | 0 ≤ T D} := by
  ext D'
  constructor
  · rintro ⟨hD', hz', hD'0, hμ'⟩
    obtain ⟨D, rfl⟩ := hrange D' hD'
    have hD := (hT D).mp hD'
    exact ⟨D, ⟨⟨hD, fun z => (hz D z).symm.trans (hz' z), hnonneg D hD'0,
      (hμ D hD).symm.trans hμ'⟩, hD'0⟩, rfl⟩
  · rintro ⟨D, ⟨⟨hD, hzD, -, hμD⟩, hD0⟩, rfl⟩
    exact ⟨(hT D).mpr hD, fun z => (hz D z).trans (hzD z), hD0, (hμ D hD).trans hμD⟩

/-- A domain counted by the hat differential has nonpositive coefficient in its boundary on an
`α`-arc having a region containing a basepoint to its left, since the domain is nonnegative and
vanishes on that region; so this coefficient is at most the multiplicity of the domain on any
region. -/
theorem alphaBoundary_le_of_mem_hatDomains (hD : D ∈ H.hatDomains χ x y) {p : Point}
    (hp : H.alphaLeft p ∈ Set.range H.basepoint) (r : Region) : H.alphaBoundary D p ≤ D r := by
  obtain ⟨-, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨z, hz'⟩ := hp
  have h₁ := hD0 (H.alphaRight p)
  have h₂ := hD0 r
  simp only [Pi.zero_apply] at h₁ h₂
  rw [alphaBoundary_apply, ← hz', hz z]
  omega

end Domains

section Coefficient

variable (H) in
/-- The coefficient of the generator `y` in the hat differential of the generator `x`: the
number, modulo two, of nonnegative domains of Maslov index one from `x` to `y` avoiding the
basepoints. This is meaningful when the set `H.hatDomains χ x y` of these domains is finite, for
instance in a weakly admissible diagram (`WeaklyAdmissible.finite_hatDomains`); for an infinite
set the coefficient is `0`. -/
noncomputable def hatCoefficient (χ : Region → ℤ) (x y : H.Generator) : ZMod 2 :=
  (H.hatDomains χ x y).ncard

variable {χ : Region → ℤ} {x y : H.Generator} {D : Region → ℤ}

theorem hatCoefficient_def : H.hatCoefficient χ x y = (H.hatDomains χ x y).ncard :=
  (rfl)

/-- The hat differential has coefficient zero from `x` to `y` when no domain from `x` to `y` is
counted. -/
theorem hatCoefficient_eq_zero_of_hatDomains_eq_empty (h : H.hatDomains χ x y = ∅) :
    H.hatCoefficient χ x y = 0 := by
  simp [hatCoefficient_def, h]

/-- A nonzero coefficient of the hat differential from `x` to `y` comes from a counted domain
from `x` to `y`. -/
theorem nonempty_hatDomains_of_hatCoefficient_ne_zero (h : H.hatCoefficient χ x y ≠ 0) :
    (H.hatDomains χ x y).Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun he => h (hatCoefficient_eq_zero_of_hatDomains_eq_empty he)

/-- In a weakly admissible diagram the hat differential has no diagonal terms. -/
@[simp]
theorem WeaklyAdmissible.hatCoefficient_self (hW : H.WeaklyAdmissible) (χ : Region → ℤ)
    (x : H.Generator) : H.hatCoefficient χ x x = 0 :=
  hatCoefficient_eq_zero_of_hatDomains_eq_empty (hW.hatDomains_self χ x)

/-- In a diagram without nonzero periodic domains, the hat differential has coefficient one from
`x` to `y` exactly when some domain from `x` to `y` is counted. -/
theorem hatCoefficient_eq_one_iff_of_periodicDomains_eq_bot (hP : H.periodicDomains = ⊥) :
    H.hatCoefficient χ x y = 1 ↔ (H.hatDomains χ x y).Nonempty := by
  refine ⟨fun h => nonempty_hatDomains_of_hatCoefficient_ne_zero (h ▸ one_ne_zero),
    fun ⟨D, hD⟩ => ?_⟩
  rw [hatCoefficient_def,
    (subsingleton_hatDomains_of_periodicDomains_eq_bot hP χ x y).eq_singleton_of_mem hD,
    Set.ncard_singleton, Nat.cast_one]

/-- In a nice weakly admissible diagram, the hat differential only joins generators whose points
differ on exactly one `α`-curve, as across a bigon, or on exactly two, as across a rectangle. -/
theorem IsNice.hammingDist_eq_one_or_eq_two_of_hatCoefficient_ne_zero [DecidableEq Point]
    (h : H.IsNice χ) (hW : H.WeaklyAdmissible) (hc : H.hatCoefficient χ x y ≠ 0) :
    hammingDist (H.point x) (H.point y) = 1 ∨ hammingDist (H.point x) (H.point y) = 2 := by
  obtain ⟨D, hD, hz, hD0, hμ⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero hc
  exact h.hammingDist_eq_one_or_eq_two_of_maslovIndex_eq_one hW hD hD0 hz hμ

/-- When the relative Maslov grading is normalized, as in a singly pointed diagram of a closed
surface of genus `n`
(`maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton`),
and the periodic domains have Maslov index zero at `x`, the hat differential lowers the relative
Maslov grading by one: a nonzero coefficient from `x` to `y` forces `gr(x, y) = 1`. -/
theorem relativeGrading_eq_one_of_hatCoefficient_ne_zero [Fintype Basepoint]
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (hP : ∀ P ∈ H.periodicDomains, H.maslovIndex χ x x P = 0)
    (hc : H.hatCoefficient χ x y ≠ 0) : H.relativeGrading χ x y = 1 := by
  obtain ⟨D, hD, hz, -, hμ⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero hc
  simp [hD.relativeGrading_eq hself hP, hμ, hz]

/-- When the relative Maslov grading is normalized, as in a singly pointed diagram of a closed
surface of genus `n`, the hat differential lowers the relative Maslov grading by one modulo the
periodic Maslov indices at `x`: a nonzero coefficient from `x` to `y` forces `gr(x, y) = 1`
there. -/
theorem coe_relativeGrading_eq_one_of_hatCoefficient_ne_zero [Fintype Basepoint]
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (hc : H.hatCoefficient χ x y ≠ 0) :
    (H.relativeGrading χ x y : ℚ ⧸ H.periodicMaslovIndices χ x) = (1 : ℚ) := by
  obtain ⟨D, hD, hz, -, hμ⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero hc
  simp [hD.coe_relativeGrading_eq hself, hμ, hz]

end Coefficient

section Differential

variable (H) in
/-- The hat differential of a Heegaard diagram with region Euler characteristics `χ`: the
`ZMod 2`-linear endomorphism of the free module on generators whose coefficient from `x` to `y`
is the number, modulo two, of nonnegative domains of Maslov index one from `x` to `y` avoiding
the basepoints (`TauCeti.HeegaardRegionSystem.hatCoefficient`). -/
noncomputable def hatDifferential (χ : Region → ℤ) :
    (H.Generator →₀ ZMod 2) →ₗ[ZMod 2] H.Generator →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    Finsupp.equivFunOnFinite.symm (H.hatCoefficient χ x)

/-- The hat differential is the linear map on the free module on generators with matrix
coefficients `TauCeti.HeegaardRegionSystem.hatCoefficient`. -/
theorem hatDifferential_def (χ : Region → ℤ) :
    H.hatDifferential χ = Finsupp.linearCombination (ZMod 2) fun x =>
      Finsupp.equivFunOnFinite.symm (H.hatCoefficient χ x) :=
  (rfl)

variable {χ : Region → ℤ}

/-- The matrix coefficients of the hat differential are the counts
`TauCeti.HeegaardRegionSystem.hatCoefficient`. -/
@[simp]
theorem hatDifferential_single_apply (x y : H.Generator) (a : ZMod 2) :
    H.hatDifferential χ (Finsupp.single x a) y = a * H.hatCoefficient χ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_single_apply _ x y a

/-- The coefficient of `y` in the hat differential of a chain `c`. -/
theorem hatDifferential_apply (c : H.Generator →₀ ZMod 2) (y : H.Generator) :
    H.hatDifferential χ c y = c.sum fun x a => a * H.hatCoefficient χ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_apply _ c y

/-- A bijection between the generators of two diagrams which preserves the coefficients of the hat
differentials intertwines the hat differentials. -/
theorem _root_.Equiv.domLCongr_comp_hatDifferential {n' : ℕ} {Point' Region' Basepoint' : Type*}
    [Fintype Point'] [DecidableEq Region'] [Fintype Region']
    {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} {χ' : Region' → ℤ}
    (E : H.Generator ≃ H'.Generator)
    (hE : ∀ x y, H'.hatCoefficient χ' (E x) (E y) = H.hatCoefficient χ x y) :
    (Finsupp.domLCongr E).toLinearMap ∘ₗ H.hatDifferential χ =
      H'.hatDifferential χ' ∘ₗ (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) E).toLinearMap := by
  ext x g
  obtain ⟨y, rfl⟩ := E.surjective g
  simp [Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply, hE]

/-- The hat differential vanishes exactly when all of its coefficients vanish. -/
theorem hatDifferential_eq_zero_iff :
    H.hatDifferential χ = 0 ↔ ∀ x y, H.hatCoefficient χ x y = 0 :=
  Finsupp.linearCombination_equivFunOnFinite_symm_eq_zero_iff

/-- The hat differential maps the chains supported on a set `s` of generators to chains supported
on `s`, when no nonzero coefficient leads out of `s`. -/
theorem hatDifferential_mem_supported {s : Set H.Generator}
    (hs : ∀ x ∈ s, ∀ y, H.hatCoefficient χ x y ≠ 0 → y ∈ s) {c : H.Generator →₀ ZMod 2}
    (hc : c ∈ Finsupp.supported (ZMod 2) (ZMod 2) s) :
    H.hatDifferential χ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) s :=
  Finsupp.mem_supported_of_apply_eq_sum hatDifferential_apply hs hc

end Differential

end HeegaardRegionSystem

end TauCeti

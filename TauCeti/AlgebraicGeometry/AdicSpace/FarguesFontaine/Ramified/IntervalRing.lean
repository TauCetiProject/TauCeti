/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform
import TauCeti.AlgebraicGeometry.PerfectoidSpace.RationalLocalization
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Sousperfectoid

/-!
# The ramified interval rings are sheafy

Let `A` be an algebra over the residue field of `O` with a power-multiplicative seminorm, and let
`B_[r,s]` be the interval ring of the ramified Witt vectors of `A`, the ring of functions on the
relative period annulus with exponents in `[r, s]`. Let `q` be the cardinality of the residue field,
and assume that every element of `A` is a `q`-th power, for instance that `A` is perfect. The ring
`B_[r,s]` is sousperfectoid (`TauCeti.RamifiedWittVector.isSousperfectoid_intervalRing`), hence
stably uniform, and hence sheafy by the criterion of Buzzard and Verberkmoes.

No noetherian hypothesis is involved, so this covers the relative case, in which `A` is not a field
and `B_[r,s]` need not be strongly noetherian. For the Witt vectors of a perfect ring of integers of
a nontrivially valued field of characteristic `p`, and radii `0 < ρ₁ ≤ ρ₂ < 1`, the unramified
interval rings are stably sheafy by strong noetherianness
(`TauCeti.WittVector.isStablySheafyRing_intervalRing`).

## Main results

* `TauCeti.RamifiedWittVector.isStablyUniform_intervalRing`: `B_[r,s]` is stably uniform.
* `TauCeti.RamifiedWittVector.isSheafyRing_intervalRing`: `B_[r,s]` is sheafy, for every ring of
  integral elements.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.1.1.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §5.3.
* K. Buzzard, A. Verberkmoes, *Stably uniform affinoids are sheafy*, J. reine angew. Math. 740
  (2018), 25–39.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing TauCeti.Huber

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r) (hs : 0 < s)
  (hA : Function.Surjective fun a : A ↦ a ^ Nat.card (ResidueField O))

include hA

/-- **The interval ring `B_[r,s]` is stably uniform**, that is, all its rational localizations are
uniform, if every element of `A` is a `q`-th power, for instance if `A` is perfect. -/
theorem isStablyUniform_intervalRing : IsStablyUniform (IntervalRing hpow hπ hc hr hs) := by
  obtain ⟨p, _⟩ := CharP.exists (ResidueField O)
  have : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField O) p⟩
  have := isSousperfectoid_intervalRing hpow hπ hc hr hs p hA
  exact IsSousperfectoid.isStablyUniform p

/-- **The interval ring `B_[r,s]` is sheafy**, that is, the structure presheaf of `Spa(B_[r,s], B⁺)`
is a sheaf for every ring of integral elements `B⁺`, if every element of `A` is a `q`-th power, for
instance if `A` is perfect. -/
theorem isSheafyRing_intervalRing : IsSheafyRing (IntervalRing hpow hπ hc hr hs) :=
  have := isStablyUniform_intervalRing hpow hπ hc hr hs hA
  isSheafyRing_of_isStablyUniform

end TauCeti.RamifiedWittVector

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.OpenSubgroup

/-!
# Cohomological dimension of a field under algebraic extensions

For a prime `p` and a field `K`, write `cd_p K` for the `p`-cohomological dimension
`TauCeti.cohomologicalDimensionAt p` of Mathlib's absolute Galois group
`Field.absoluteGaloisGroup K`. This file compares `cd_p L` with `cd_p K` for an algebraic
extension `L/K`.

Let `Lₛ` be the separable closure of `K` in `L`. Then `L/Lₛ` is purely inseparable, so it does not
change the absolute Galois group (`TauCeti.absoluteGaloisGroupMapOfAlgebraEquiv`), and a
`K`-embedding of `Lₛ` into a separable closure `Kˢ` of `K` identifies the absolute Galois group of
`Lₛ` with the closed subgroup of `Gal(Kˢ/K)` fixing its image
(`TauCeti.absoluteGaloisGroupEquivFixingSubgroup`). Hence:

* `cd_p L = cd_p K` for `L/K` purely inseparable;
* `cd_p L ≤ cd_p K` for every algebraic `L/K`, since the cohomological dimension does not increase
  on closed subgroups;
* `cd_p L = cd_p K` for a finite `L/K` when `cd_p K` is finite, since `Lₛ/K` is then finite, its
  subgroup is open, and an open subgroup of a profinite group of finite `cd_p` has the same `cd_p`.

No hypothesis on the characteristic is needed. The equality for finite `L/K` can fail when
`cd_p K = ∞`: `cd₂ ℝ = ∞` while `cd₂ ℂ = 0`. By the Artin–Schreier theorem this happens only for
`p = 2` and `K` formally real, where the absolute Galois group has elements of order two
(`Field.absoluteGaloisGroup.isFormallyReal_of_isOfFinOrder`); outside that case, the equality for
`cd_p K = ∞` is Serre's theorem that an open subgroup of a profinite group without elements of
order `p` has the same `p`-cohomological dimension.

Applied to finite extensions of residue fields, the last two results enter the lower bound in
Gabber's formula for the cohomological dimension of the fraction field of a henselian
quasi-excellent local domain (SGA 4, Exposé X, Corollaire 2.4).

## Main results

* `TauCeti.cohomologicalDimensionAt_absoluteGaloisGroup_eq_of_isPurelyInseparable`:
  `cd_p L = cd_p K` for `L/K` purely inseparable.
* `TauCeti.cohomologicalDimensionAt_absoluteGaloisGroup_le_of_isAlgebraic`: `cd_p L ≤ cd_p K` for
  `L/K` algebraic.
* `TauCeti.cohomologicalDimensionAt_absoluteGaloisGroup_eq_of_finiteDimensional_of_ne_top`:
  `cd_p L = cd_p K` for `L/K` finite and `cd_p K < ∞`.

## References

* J.-P. Serre, *Galois Cohomology*, Ch. II, §4.1, Prop. 10.
* M. Artin, A. Grothendieck and J.-L. Verdier, *Théorie des topos et cohomologie étale des schémas
  (SGA 4), tome 3*, Lecture Notes in Mathematics 305, Exposé X, Théorème 2.1 and Corollaire 2.4.
-/

public section

namespace TauCeti

open IntermediateField

universe u v

variable (p : ℕ) {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- **A purely inseparable extension does not change the `p`-cohomological dimension**:
`cd_p L = cd_p K` for `L/K` purely inseparable, as the two absolute Galois groups are isomorphic
topological groups (`absoluteGaloisGroupMapOfAlgebraEquiv`). -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_eq_of_isPurelyInseparable
    [IsPurelyInseparable K L] :
    cohomologicalDimensionAt.{v} p (Field.absoluteGaloisGroup L) =
      cohomologicalDimensionAt.{v} p (Field.absoluteGaloisGroup K) :=
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toAlgebra
  cohomologicalDimensionAt_congr (absoluteGaloisGroupMapOfAlgebraEquiv K L)

/-- `cd_p L` is the `p`-cohomological dimension of the subgroup of `Gal(Kˢ/K)` fixing the image of
the separable closure of `K` in `L`, for an algebraic `L/K` and any `K`-embedding `σ` of that
separable closure into `Kˢ`. -/
private theorem cohomologicalDimensionAt_absoluteGaloisGroup_eq_fixingSubgroup
    [Algebra.IsAlgebraic K L] (σ : separableClosure K L →ₐ[K] SeparableClosure K) :
    cohomologicalDimensionAt.{u} p (Field.absoluteGaloisGroup L) =
      cohomologicalDimensionAt.{u} p σ.fieldRange.fixingSubgroup := by
  rw [cohomologicalDimensionAt_absoluteGaloisGroup_eq_of_isPurelyInseparable p
      (K := separableClosure K L) (L := L),
    cohomologicalDimensionAt_congr (absoluteGaloisGroupRestrictEquiv (separableClosure K L)),
    cohomologicalDimensionAt_congr (absoluteGaloisGroupEquivFixingSubgroup K _ σ)]

/-- **The `p`-cohomological dimension does not increase along an algebraic extension**:
`cd_p L ≤ cd_p K` for `L/K` algebraic. The absolute Galois group of `L` is that of the separable
closure `Lₛ` of `K` in `L`, which is a closed subgroup of the absolute Galois group of `K`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_of_isAlgebraic [Algebra.IsAlgebraic K L] :
    cohomologicalDimensionAt.{u} p (Field.absoluteGaloisGroup L) ≤
      cohomologicalDimensionAt.{u} p (Field.absoluteGaloisGroup K) := by
  let σ : separableClosure K L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [cohomologicalDimensionAt_absoluteGaloisGroup_eq_fixingSubgroup p σ,
    cohomologicalDimensionAt_congr (absoluteGaloisGroupRestrictEquiv K)]
  exact cohomologicalDimensionAt_le_of_isClosed (InfiniteGalois.fixingSubgroup_isClosed _)

/-- **A finite extension has the same `p`-cohomological dimension when `cd_p K` is finite**:
`cd_p L = cd_p K` for `L/K` finite and `cd_p K < ∞`. The absolute Galois group of `L` is that of
the separable closure `Lₛ` of `K` in `L`, which is an open subgroup of the absolute Galois group of
`K` because `Lₛ/K` is finite. The finiteness of `cd_p K` is needed: `cd₂ ℂ = 0` while
`cd₂ ℝ = ∞`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_eq_of_finiteDimensional_of_ne_top
    [FiniteDimensional K L]
    (h : cohomologicalDimensionAt.{u} p (Field.absoluteGaloisGroup K) ≠ ⊤) :
    cohomologicalDimensionAt.{u} p (Field.absoluteGaloisGroup L) =
      cohomologicalDimensionAt.{u} p (Field.absoluteGaloisGroup K) := by
  let σ : separableClosure K L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [cohomologicalDimensionAt_congr (absoluteGaloisGroupRestrictEquiv K)] at h ⊢
  rw [cohomologicalDimensionAt_absoluteGaloisGroup_eq_fixingSubgroup p σ]
  have : FiniteDimensional K σ.fieldRange := σ.toLinearMap.finiteDimensional_range
  exact cohomologicalDimensionAt_eq_of_isOpen_of_ne_top σ.fieldRange.fixingSubgroup_isOpen h

end TauCeti

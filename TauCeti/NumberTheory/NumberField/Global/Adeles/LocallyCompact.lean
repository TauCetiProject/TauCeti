/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.Topology.Instances.Matrix

/-!
# Local compactness of adeles

The adele ring of a number field is locally compact: its archimedean part is a finite product of
local fields, while its finite part is a restricted product with compact open integer rings.
It is also second countable, hence σ-compact, which is what the open mapping theorem for
topological groups needs: the archimedean part is homeomorphic to the finite-dimensional mixed
space, and the finite part is second countable when there are countably many finite places.

## Main results

* `NumberField.AdeleRing.instLocallyCompactSpace`: the full adele ring is locally compact.
* `NumberField.InfiniteAdeleRing.instSecondCountableTopology`,
  `NumberField.AdeleRing.instSecondCountableTopology`: the infinite and full adele rings are second
  countable, hence σ-compact.
* `TauCeti.isCompact_matrix_univ_pi_closedBall`: the matrices over the infinite adele ring with
  entries in closed balls form a compact set.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §14.
-/

public section
noncomputable section

open IsDedekindDomain

namespace NumberField

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [NumberField K] [Algebra R K] [IsFractionRing R K]
variable [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]

/-- The adele ring of a number field is locally compact. -/
instance AdeleRing.instLocallyCompactSpace : LocallyCompactSpace (AdeleRing R K) :=
  inferInstanceAs <| LocallyCompactSpace
    (InfiniteAdeleRing K × FiniteAdeleRing R K)

/-- The infinite adele ring of a number field is second countable, being homeomorphic to the
finite-dimensional mixed space. -/
instance InfiniteAdeleRing.instSecondCountableTopology :
    SecondCountableTopology (InfiniteAdeleRing K) :=
  (InfiniteAdeleRing.homeomorphMixedSpace K).secondCountableTopology

/-- The adele ring of a number field is second countable when its Dedekind domain has countably
many places. -/
instance AdeleRing.instSecondCountableTopology [Countable (HeightOneSpectrum R)] :
    SecondCountableTopology (AdeleRing R K) :=
  inferInstanceAs <| SecondCountableTopology (InfiniteAdeleRing K × FiniteAdeleRing R K)

end NumberField

namespace TauCeti

open NumberField

/-- The matrices over `K_∞` whose entries have absolute value at most `r` at every infinite place
form a compact set. -/
theorem isCompact_matrix_univ_pi_closedBall (K p : Type*) [Field K] (r : ℝ) :
    IsCompact ((Set.univ.pi fun w : InfinitePlace K ↦
      Metric.closedBall (0 : w.Completion) r).matrix : Set (Matrix p p (InfiniteAdeleRing K))) :=
  (isCompact_univ_pi fun w ↦ by
    have : ProperSpace w.Completion := ProperSpace.of_locallyCompactSpace w.Completion
    exact isCompact_closedBall _ _).matrix

end TauCeti

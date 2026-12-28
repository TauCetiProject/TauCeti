/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.LocallyContractible
public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification
import TauCeti.Analysis.Normed.Field.ULift
import TauCeti.Topology.Algebra.PointTopology.Scheme.LocallyCompact
import TauCeti.Topology.Algebra.PointTopology.Scheme.LocallyContractible
import TauCeti.Topology.Algebra.PointTopology.Scheme.SecondCountable

/-!
# The topology of the analytification of a complex scheme

Let `X` be a scheme locally of finite type over `ℂ`. The points of `X^an` are the complex points of
`X` with their classical topology (`TauCeti.complexSchemeAnalytification.complexPointHomeomorph`),
so `X^an` inherits the following properties.

* `X^an` is locally compact.
* If `X` is quasi-compact, `X^an` is second-countable.
* If `X` is quasi-compact and separated, every open subset of `X^an` is paracompact.
* If `X` is smooth, `X^an` is strongly locally contractible, hence locally contractible.

These are the hypotheses under which the sheaf cohomology of a constant sheaf on `X^an` is computed
by singular cochains.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé XII, §1.
-/

public section

universe u

open AlgebraicGeometry TopologicalSpace Topology
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

namespace TauCeti.complexSchemeAnalytification

variable (X : LocallyOfFiniteTypeComplexScheme.{u})

/-- The analytification of a complex scheme locally of finite type is locally compact. -/
instance locallyCompactSpace :
    LocallyCompactSpace (complexSchemeAnalytification.obj X).obj.left :=
  have : LocallyCompactSpace (ULift.{u} ℂ) := IsClosedEmbedding.uliftDown.locallyCompactSpace
  have := SchemePointTopology.locallyCompactSpace_of_locallyOfFiniteType (R := ULift.{u} ℂ)
    X.obj.hom
  (complexPointHomeomorph X).isClosedEmbedding.locallyCompactSpace

/-- The analytification of a complex scheme of finite type is second-countable. -/
instance secondCountableTopology [QuasiCompact X.obj.hom] :
    SecondCountableTopology (complexSchemeAnalytification.obj X).obj.left :=
  have : SecondCountableTopology (ULift.{u} ℂ) := IsEmbedding.uliftDown.secondCountableTopology
  have := SchemePointTopology.secondCountableTopology_of_quasiCompact (R := ULift.{u} ℂ) X.obj.hom
  (complexPointHomeomorph X).secondCountableTopology

/-- Every open subset of the analytification of a separated complex scheme of finite type is
paracompact. -/
instance paracompactSpace_opens [QuasiCompact X.obj.hom] [IsSeparated X.obj.hom]
    (U : Opens (complexSchemeAnalytification.obj X).obj.left) : ParacompactSpace U :=
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  inferInstance

/-- The analytification of a smooth complex scheme is strongly locally contractible. -/
instance stronglyLocallyContractibleSpace [Smooth X.obj.hom] :
    StronglyLocallyContractibleSpace (complexSchemeAnalytification.obj X).obj.left :=
  have := SchemePointTopology.stronglyLocallyContractibleSpace_of_smooth X.obj.hom
  (complexPointHomeomorph X).isOpenEmbedding.stronglyLocallyContractibleSpace

/-- The analytification of a smooth complex scheme is locally contractible: every neighbourhood of
a point contains a neighbourhood whose inclusion is null-homotopic. -/
theorem locallyContractibleSpace [Smooth X.obj.hom] :
    LocallyContractibleSpace (complexSchemeAnalytification.obj X).obj.left :=
  StronglyLocallyContractibleSpace.locallyContractible

end TauCeti.complexSchemeAnalytification

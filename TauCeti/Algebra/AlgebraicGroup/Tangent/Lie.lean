/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Infinitesimal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Commutator
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map

/-!
# The Lie algebra of the tangent space

Directory aggregator: importing this module provides the Lie algebra structure
on counit-valued derivations (`Lie.Basic`), the differential as a Lie algebra
morphism (`Lie.Map`), and the compatibility of the adjoint action with the bracket
(`Lie.Adjoint.Basic` and `Lie.Adjoint.Cotangent`), the cotangent-dual model (`Lie.Cotangent`),
change of coefficient algebra (`Lie.Naturality`), base change of the coordinate
algebra with invariance of Lie dimension (`Lie.BaseChange`), the identification
of the infinitesimal adjoint action with the Lie bracket (`Lie.Adjoint.Infinitesimal`), and
the bracket as a commutator of dual-number points (`Lie.Commutator`).
-/

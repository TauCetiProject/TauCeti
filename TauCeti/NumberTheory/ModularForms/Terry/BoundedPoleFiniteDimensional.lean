/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.BoundedPoleFiniteDimensional.Carrier
public import TauCeti.NumberTheory.ModularForms.Terry.BoundedPoleFiniteDimensional.CuspClearing
public import TauCeti.NumberTheory.ModularForms.Terry.BoundedPoleFiniteDimensional.Embedding
public import TauCeti.NumberTheory.ModularForms.Terry.BoundedPoleFiniteDimensional.FiniteDimensionality
public import TauCeti.NumberTheory.ModularForms.Terry.BoundedPoleFiniteDimensional.WeightZero
public import TauCeti.NumberTheory.ModularForms.Terry.BoundedPoleFiniteDimensional.Sharpness
public import TauCeti.NumberTheory.ModularForms.FiniteDimensional
public import TauCeti.NumberTheory.ModularForms.MulDiscriminant
public import TauCeti.NumberTheory.ModularForms.WeakForm
public import TauCeti.NumberTheory.ModularForms.BoundedAtCusp
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Uniformly bounded poles for finite-image vector-valued modular forms

This file proves the bounded finite-dimensional consequence of
`TauCetiRoadmap/VectorValuedModularFunctions/README.md` §§1.1 and 4.1–4.2.  The representation
kernel is only assumed to arise from a finite-image representation; it is not assumed to be a
congruence subgroup.  Scalar finite dimensionality and the Sturm coefficient injection are
reused from the native finite-index theory.

The construction keeps a single pole bound at every cusp, clears it by one uniform power of the
discriminant, and embeds the resulting carrier into a finite product of scalar modular-form
spaces.  In particular, it does not assert a principal-part bijection or a free polynomial
description of vector-valued forms.
-/

public noncomputable section

open UpperHalfPlane Complex Function Subgroup
open scoped MatrixGroups ModularForm Topology

namespace TauCeti
namespace BoundedPoleFiniteDimensional

end BoundedPoleFiniteDimensional
end TauCeti


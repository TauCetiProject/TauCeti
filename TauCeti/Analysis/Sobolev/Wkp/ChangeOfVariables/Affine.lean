/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Affine.Basic
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Affine.Scaling

/-!
# Affine transport and order-by-order seminorm scaling in `W^{k,p}`

This module re-exports the affine transport and order-by-order seminorm scaling API for
`TauCeti.Wkp`:

* `TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Affine.Basic`: affine pullback
  `TauCeti.Wkp.compAffineL`, preimage isomorphism `TauCeti.Wkp.compAffineEquiv`, `W1p`
  specializations, and invariance of `W^{k,p}_0` (`TauCeti.Wkp0.compAffineEquiv`).
* `TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Affine.Scaling`: two-space and same-space
  order-by-order seminorm scaling, Ciarlet geometric bounds, and exact dilation identities for
  homotheties.

It declares nothing of its own.
-/

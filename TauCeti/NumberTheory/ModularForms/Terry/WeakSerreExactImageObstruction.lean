/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.WeakSerreExactImageObstruction.Core
public import TauCeti.NumberTheory.ModularForms.Terry.WeakSerreExactImageObstruction.Results

/-!
# Exact image of the level-one Serre derivative

This module determines the kernel, image, cokernel, and explicit preimages of the native Serre
derivative on every integral-weight full-group weak scalar form. The longer coordinate construction
and its full-space consequences are split into the two public imports to satisfy the stock long-file
limit without weakening the theorem scope.

Primary roadmap path: `TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, §§1.2 and
2.1. Accepted roadmap PR: #5007. Accepted file packet SHA-256:
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.
-/

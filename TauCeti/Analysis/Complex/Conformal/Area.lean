/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Area.Basic
public import TauCeti.Analysis.Complex.Conformal.Area.Exterior

/-!
# Conformal area (compatibility module)

This module re-exports the split conformal-area modules.  It keeps the historical
`TauCeti.Analysis.Complex.Conformal.Area` import path available so existing downstream
importers continue to see the same declarations after the split into `Area/Basic` and
`Area/Exterior`.
-/

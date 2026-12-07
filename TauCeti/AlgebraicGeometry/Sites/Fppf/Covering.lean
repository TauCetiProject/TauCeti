/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Covering families of the fppf precoverage

Isomorphisms form singleton coverings in `AlgebraicGeometry.Scheme.fppfPrecoverage`
(`AlgebraicGeometry.Scheme.hasIsos_fppfPrecoverage`).
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- Singletons of isomorphisms are fppf coverings. -/
instance hasIsos_fppfPrecoverage : fppfPrecoverage.{u}.HasIsos :=
  ⟨fun f _ ↦ f.singleton_mem_fppfPrecoverage⟩

end AlgebraicGeometry.Scheme

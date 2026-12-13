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
(`AlgebraicGeometry.Scheme.hasIsos_fppfPrecoverage`), and the fppf precoverage of `Scheme.{u}` is
`u`-small (`AlgebraicGeometry.Scheme.small_fppfPrecoverage`).
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- Singletons of isomorphisms are fppf coverings. -/
instance hasIsos_fppfPrecoverage : fppfPrecoverage.{u}.HasIsos :=
  ⟨fun f _ ↦ f.singleton_mem_fppfPrecoverage⟩

/-- The fppf precoverage is `u`-small: its covering families can be indexed by the points of the
target. Instance search does not see `fppfPrecoverage` as `precoverage _`. -/
instance small_fppfPrecoverage : Precoverage.Small.{u} fppfPrecoverage.{u} :=
  inferInstanceAs (Precoverage.Small.{u} (precoverage _))

end AlgebraicGeometry.Scheme

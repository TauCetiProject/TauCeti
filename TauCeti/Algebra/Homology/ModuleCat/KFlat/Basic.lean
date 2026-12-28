/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Category.ModuleCat.AB
import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Homology.Monoidal.KFlat.Total

/-!
# K-flat complexes of flat modules

Over a commutative ring `R`, the stalk and bounded-above criteria specialize via `Module.Flat`.
A module in a single cohomological degree is K-flat precisely when it is flat
(`ModuleCat.isKFlat_single_iff_flat`), and any bounded-above cochain complex of flat
`R`-modules is K-flat (`CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat`).

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
* [Stacks Project, Tag 064K](https://stacks.math.columbia.edu/tag/064K).
-/

public section

open CategoryTheory HomologicalComplex

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R]

/-- A flat `R`-module placed in a single cohomological degree `n` is K-flat. -/
instance isKFlat_single_of_flat_moduleCat (M : ModuleCat.{u} R) [Module.Flat R M] (n : ℤ) :
    IsKFlat ((single (ModuleCat.{u} R) (.up ℤ) n).obj M) :=
  isKFlat_single_of_flat M n

open MonoidalCategory in
/-- A module concentrated in any cohomological degree is K-flat if and only if it is flat.
For the converse, apply tensor product to the cone resolution of a cokernel. Its cohomology
in degree `-1` detects whether tensoring preserves the original monomorphism. -/
@[simp] theorem _root_.ModuleCat.isKFlat_single_iff_flat (M : ModuleCat.{u} R) (n : ℤ) :
    IsKFlat ((single (ModuleCat.{u} R) (.up ℤ) n).obj M) ↔ Module.Flat R M := by
  refine ⟨fun hK ↦ ?_, fun _ ↦ isKFlat_single_of_flat_moduleCat M n⟩
  have := hK.preservesMonomorphisms_tensorLeft
  exact (Module.Flat.iff_preservesFiniteLimits_tensorLeft M).mpr
    (Functor.preservesFiniteLimits_of_preservesMonomorphisms (tensorLeft M))

/-- A bounded-above cochain complex of flat `R`-modules is K-flat. -/
theorem isKFlat_of_boundedAbove_flat_moduleCat (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ)
    [P.IsStrictlyLE b] (hP : ∀ n, Module.Flat R (P.X n)) : P.IsKFlat :=
  letI := hP
  isKFlat_of_boundedAbove_flat P b

end CochainComplex

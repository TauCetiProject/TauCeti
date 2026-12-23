/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.NumberTheory.LocalField.Topology

/-!
# `GL_n` over the ring of integers of a nonarchimedean local field

Let `F` be a nonarchimedean local field with ring of integers `𝒪[F]`. This file records that
`GL_n(𝒪[F])`, as the subgroup `HeckeRing.GLn.integralGL 𝒪[F] F n` of `GL_n(F)`, is open and
compact, and that it has invertible pro-order in every `ℚ`-algebra. These are the hypotheses on a
level in the theory of smooth representations and their Hecke algebras. The remaining ones are
instances: `𝒪[F]` is a discrete valuation ring with finite residue field, so `GL_n(𝒪[F])` is
commensurated by `GL_n(F)` (`HeckeRing.GLn.instIsHeckeTripleTopIntegralGL`), and its Hecke algebra
is commutative (`Valuation.isMulCommutative_heckeAlgebraLevel_integralGL_integer`).

## Main results

* `HeckeRing.GLn.isOpen_integralGL_integer`: `GL_n(𝒪[F])` is open in `GL_n(F)`.
* `HeckeRing.GLn.compactSpace_integralGL_integer`: `GL_n(𝒪[F])` is compact.
* `HeckeRing.GLn.hasUnitProOrder_integralGL_integer`: `GL_n(𝒪[F])` has invertible pro-order in
  every `ℚ`-algebra.
-/

public section

open Matrix TauCeti ValuativeRel

universe u

namespace HeckeRing.GLn

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : Type u) [Fintype n] [DecidableEq n]

/-- `GL_n(𝒪[F])` is open in `GL_n(F)` for a nonarchimedean local field `F`. -/
theorem isOpen_integralGL_integer : IsOpen (integralGL 𝒪[F] F n : Set (GL n F)) := by
  rw [(valuation F).integralGL_integer_eq]
  exact (valuation F).valuationSubring.isOpen_integralGL n (valuation F).isOpen_valuationSubring

/-- `GL_n(𝒪[F])` is compact for a nonarchimedean local field `F`. -/
instance compactSpace_integralGL_integer : CompactSpace (integralGL 𝒪[F] F n) := by
  rw [(valuation F).integralGL_integer_eq]
  exact (valuation F).valuationSubring.compactSpace_integralGL n
    (valuation F).isOpen_valuationSubring

/-- `GL_n(𝒪[F])` has invertible pro-order in every `ℚ`-algebra, for instance in every field of
characteristic zero, for a nonarchimedean local field `F`. -/
theorem hasUnitProOrder_integralGL_integer (A : Type*) [Semiring A] [Algebra ℚ A] :
    HasUnitProOrder A (integralGL 𝒪[F] F n) :=
  hasUnitProOrder_of_algebra ℚ

end HeckeRing.GLn

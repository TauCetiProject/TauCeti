/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.NumberTheory.HeckeRing.GLn.Topology
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

/-!
# `GL_n` over the ring of integers of a nonarchimedean local field

Let `F` be a nonarchimedean local field with ring of integers `𝒪[F]`. This file records that
`GL_n(𝒪[F])`, as the subgroup `HeckeRing.GLn.integralGL 𝒪[F] F n` of `GL_n(F)`, is open and
compact. These are hypotheses on a level in the theory of smooth representations and their Hecke
algebras. The remaining ones need no further statement here. A compact group has invertible
pro-order in every `ℚ`-algebra (`TauCeti.hasUnitProOrder_of_algebra`). As `𝒪[F]` is a discrete
valuation ring with finite residue field, `GL_n(𝒪[F])` is commensurated by `GL_n(F)`
(`HeckeRing.GLn.instIsHeckeTripleTopIntegralGL`), and its Hecke algebra is commutative
(`Valuation.isMulCommutative_heckeAlgebraLevel_integralGL_integer`).

The Iwahori subgroup of `GL_n(F)`, the matrices in `GL_n(𝒪[F])` that are upper triangular modulo the
maximal ideal, is open and compact as well.

## Main results

* `HeckeRing.GLn.isOpen_integralGL_integer`: `GL_n(𝒪[F])` is open in `GL_n(F)`.
* `HeckeRing.GLn.compactSpace_integralGL_integer`: `GL_n(𝒪[F])` is compact.
* `HeckeRing.GLn.map_iwahori_le_integralGL`: the Iwahori subgroup is contained in `GL_n(R)`, for
  every local ring `R`.
* `HeckeRing.GLn.isOpen_map_iwahori_integer`, `HeckeRing.GLn.isCompact_map_iwahori_integer`: the
  Iwahori subgroup of `GL_n(F)` is open and compact.
-/

public section

open Matrix TauCeti ValuativeRel

universe u

namespace HeckeRing.GLn

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : Type u) [Fintype n] [DecidableEq n]

/-- `GL_n(𝒪[F])` is open in `GL_n(F)` for a nonarchimedean local field `F`. -/
theorem isOpen_integralGL_integer : IsOpen (integralGL 𝒪[F] F n : Set (GL n F)) :=
  isOpen_integralGL n (valuation F).isOpen_integer.isOpenEmbedding_subtypeVal

/-- `GL_n(𝒪[F])` is compact for a nonarchimedean local field `F`. -/
instance compactSpace_integralGL_integer : CompactSpace (integralGL 𝒪[F] F n) :=
  compactSpace_integralGL n continuous_subtypeVal

section Iwahori

/-- The Iwahori subgroup of a local ring `R` is contained in `GL_m(R)`, as subgroups of `GL_m(K)`
for an `R`-algebra `K`. -/
theorem map_iwahori_le_integralGL {R K m : Type*} [CommRing R] [IsLocalRing R] [CommRing K]
    [Algebra R K] [Fintype m] [LinearOrder m] :
    (iwahori m R).map (GeneralLinearGroup.map (algebraMap R K)) ≤ integralGL R K m :=
  Subgroup.map_le_range _ _

variable (m : Type*) [Fintype m] [LinearOrder m]

/-- The Iwahori subgroup of `GL_m(F)` is open for a nonarchimedean local field `F`. -/
theorem isOpen_map_iwahori_integer :
    IsOpen ((iwahori m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) :
      Set (GL m F)) := by
  -- For the uniform structure of `F` as a topological group, `Valued.v` is by definition the
  -- canonical valuation of `F`, and its valuation subring has the elements of `𝒪[F]`.
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  exact isOpen_map_iwahori (K := F) (m := m)

/-- The Iwahori subgroup of `GL_m(F)` is compact for a nonarchimedean local field `F`. -/
theorem isCompact_map_iwahori_integer :
    IsCompact ((iwahori m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) :
      Set (GL m F)) := by
  -- See `HeckeRing.GLn.isOpen_map_iwahori_integer` for the uniform structure.
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  have : CompactSpace (Valued.v (R := F)).valuationSubring :=
    inferInstanceAs (CompactSpace 𝒪[F])
  exact isCompact_map_iwahori (K := F) (m := m)

/-- The Iwahori subgroup of `GL_m(F)` is a compact space for a nonarchimedean local field `F`. -/
instance compactSpace_map_iwahori_integer :
    CompactSpace ((iwahori m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) :=
  isCompact_iff_compactSpace.1 (isCompact_map_iwahori_integer F m)

end Iwahori

end HeckeRing.GLn

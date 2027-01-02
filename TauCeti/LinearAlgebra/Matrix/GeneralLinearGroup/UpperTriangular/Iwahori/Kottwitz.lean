/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.KottwitzInvariant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

/-!
# The Kottwitz homomorphism on the Iwahori subgroup

Let `K` be a field with a `ℤᵐ⁰`-valued valuation `v`, and let `ι` be a finite linear order. The
Kottwitz homomorphism of `GL_ι(K)`, the order of the determinant, is trivial on the Iwahori
subgroup, because the matrices of the Iwahori subgroup and their inverses are integral.

## Main results

* `Valuation.map_iwahori_le_ker_kottwitzHom`: the Iwahori subgroup lies in the kernel of the
  Kottwitz homomorphism.
-/

public section

open Matrix TauCeti

open scoped WithZero

/-- The Iwahori subgroup lies in the kernel of the Kottwitz homomorphism. -/
theorem Valuation.map_iwahori_le_ker_kottwitzHom {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
    (ι : Type*) [Fintype ι] [LinearOrder ι] :
    (iwahori ι v.valuationSubring).map (GeneralLinearGroup.map (algebraMap v.valuationSubring K)) ≤
      (GeneralLinearGroup.kottwitzHom v).ker :=
  (Subgroup.map_le_range _ _).trans <| GeneralLinearGroup.range_map_le_ker_kottwitzHom fun x ↦
    (v.mem_valuationSubring_iff _).1 x.property

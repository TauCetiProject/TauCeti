/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Rescale
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Difference cohomology over the constant field

For a dilation module of meromorphic germs, the differential `Φ - 1` is linear over the
constant field since dilation fixes the constants. Its kernel and cokernel compute the
degree-zero and degree-one difference cohomology.
-/

public noncomputable section

open scoped ModuleCat.Algebra
open TauCeti.FrobeniusModuleCat

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] (q : 𝕜ˣ)

local notation "K" => meromorphicGerms 𝕜 0
local notation "Frob" => FrobeniusModuleCat (AlgEquiv.toRingEquiv (rescale q) : K →+* K)

/-- The cohomology differential over the ground field of constants. -/
def difference (M : Frob) : Module.End 𝕜 M.carrier where
  toFun := M.frobeniusSubOne
  map_add' := map_add _
  -- The action from ModuleCat.Algebra is restriction along the constant embedding.
  -- Its value at t agrees definitionally with the fixed-subring action at the pair below.
  map_smul' t x := M.frobeniusSubOne.map_smul
    ⟨algebraMap 𝕜 K t, (rescale q).commutes t⟩ x

@[simp]
theorem difference_apply (M : Frob) (x : M.carrier) :
    difference q M x = M.frobenius x - x := frobeniusSubOne_apply _ _

/-- The kernel consists of the horizontal vectors. -/
theorem mem_ker_difference {M : Frob} {x : M.carrier} :
    x ∈ LinearMap.ker (difference q M) ↔ M.frobenius x = x := by
  rw [LinearMap.mem_ker, difference_apply, sub_eq_zero]

end TauCeti.meromorphicGerms

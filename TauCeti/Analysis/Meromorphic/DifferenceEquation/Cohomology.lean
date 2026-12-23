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
abbrev rescaleFrobeniusSubOne (M : Frob) : Module.End 𝕜 M.carrier :=
  M.frobeniusSubOneOfAlgebra (k := 𝕜) (rescale q).commutes

@[simp]
theorem rescaleFrobeniusSubOne_apply (M : Frob) (x : M.carrier) :
    rescaleFrobeniusSubOne q M x = M.frobenius x - x :=
  M.frobeniusSubOneOfAlgebra_apply (k := 𝕜) (rescale q).commutes x

/-- The kernel consists of the horizontal vectors. -/
theorem mem_ker_rescaleFrobeniusSubOne {M : Frob} {x : M.carrier} :
    x ∈ LinearMap.ker (rescaleFrobeniusSubOne q M) ↔ M.frobenius x = x :=
  M.mem_ker_frobeniusSubOneOfAlgebra (k := 𝕜) (rescale q).commutes

end TauCeti.meromorphicGerms

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Derivatives of plane coordinate lines

The two lines obtained by varying one coordinate in the Euclidean plane have velocities
given by the corresponding coordinate basis vectors.
-/

public section

namespace TauCeti

/-- The horizontal coordinate line in the plane has velocity the first basis vector. -/
theorem hasDerivAt_euclideanPlaneEquivProdL_symm_fst (x y : ℝ) :
    HasDerivAt (fun t ↦ euclideanPlaneEquivProdL.symm (t, y)) (EuclideanSpace.single 0 1) x := by
  simpa only [id_eq, Function.comp_def, ContinuousLinearEquiv.coe_coe,
    euclideanPlaneEquivProdL_symm_one_zero] using!
    euclideanPlaneEquivProdL.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

/-- The vertical coordinate line in the plane has velocity the second basis vector. -/
theorem hasDerivAt_euclideanPlaneEquivProdL_symm_snd (x y : ℝ) :
    HasDerivAt (fun t ↦ euclideanPlaneEquivProdL.symm (x, t)) (EuclideanSpace.single 1 1) y := by
  simpa only [id_eq, Function.comp_def, ContinuousLinearEquiv.coe_coe,
    euclideanPlaneEquivProdL_symm_zero_one] using!
    euclideanPlaneEquivProdL.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

end TauCeti

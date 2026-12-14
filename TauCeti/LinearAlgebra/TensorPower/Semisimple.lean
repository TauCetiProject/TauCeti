/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Semisimple endomorphisms of tensor powers

The action induced by a semisimple endomorphism on a tensor power is semisimple in finite
dimension over a perfect field. This gives the corresponding preservation result for induced
tensor-power actions and for their quotients, including symmetric powers.
-/

public section

open scoped TensorProduct

namespace Module.End

variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {f : End K V}

/-- A semisimple endomorphism over a perfect field acts semisimply on each tensor power of its
finite-dimensional domain. -/
theorem IsSemisimple.tensorPower (hf : f.IsSemisimple) (m : ℕ) :
    IsSemisimple (PiTensorProduct.map (fun _ : Fin m ↦ f)) := by
  induction m with
  | zero =>
    simpa only [TauCeti.PiTensorProduct.map_of_isEmpty] using
      (isSemisimple_id (R := K) (M := ⨂[K] _ : Fin 0, V))
  | succ m ih =>
    let e := PiTensorProduct.finConsEquiv K (fun _ : Fin (m + 1) ↦ V)
    refine (e.isSemisimple_iff (TensorProduct.map f (PiTensorProduct.map fun _ : Fin m ↦ f))
      (PiTensorProduct.map fun _ : Fin (m + 1) ↦ f) ?_).mp (hf.tensorProduct ih)
    exact TensorProduct.ext (LinearMap.ext fun x ↦
      PiTensorProduct.ext (MultilinearMap.ext fun v ↦ by
        simpa only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
          TensorProduct.mk_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
          Function.comp_def,
          TensorProduct.map_tmul, PiTensorProduct.map_tprod, e, PiTensorProduct.finConsEquiv_tmul]
          using congrArg (PiTensorProduct.tprod K) (Fin.comp_cons f x v).symm))

end Module.End

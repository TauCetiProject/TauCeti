/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.Basic
public import Mathlib.LinearAlgebra.Semisimple
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Semisimple endomorphisms of symmetric powers

Over a perfect field, a semisimple endomorphism of a finite-dimensional vector space acts
semisimply on each symmetric power. First take the tensor power, using the compatibility of
semisimplicity with tensor products. Its squarefree minimal polynomial then annihilates the
endomorphism of the symmetric quotient.
-/

public section

open scoped TensorProduct
open Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {f : End K V}

private theorem IsSemisimple.tensorPower (hf : f.IsSemisimple) (m : ℕ) :
    IsSemisimple (PiTensorProduct.map (fun _ : Fin m ↦ f)) := by
  induction m with
  | zero =>
    convert isSemisimple_id (R := K) (M := ⨂[K] _ : Fin 0, V) using 1
    exact PiTensorProduct.ext (MultilinearMap.ext fun v ↦ by
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
        LinearMap.id_apply]
      congr
      funext i
      exact Fin.elim0 i)
  | succ m ih =>
    let e := PiTensorProduct.finConsEquiv K (fun _ : Fin (m + 1) ↦ V)
    refine (e.isSemisimple_iff (TensorProduct.map f (PiTensorProduct.map fun _ : Fin m ↦ f))
      (PiTensorProduct.map fun _ : Fin (m + 1) ↦ f) ?_).mp (hf.tensorProduct ih)
    exact TensorProduct.ext (LinearMap.ext fun x ↦
      PiTensorProduct.ext (MultilinearMap.ext fun v ↦ by
        simpa only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
          TensorProduct.mk_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_def,
          TensorProduct.map_tmul, PiTensorProduct.map_tprod, e, PiTensorProduct.finConsEquiv_tmul]
          using congrArg (PiTensorProduct.tprod K) (Fin.comp_cons f x v).symm))

/-- A semisimple endomorphism over a perfect field acts semisimply on every symmetric power. -/
theorem IsSemisimple.symmetricPower (hf : f.IsSemisimple) (m : ℕ) :
    IsSemisimple (SymmetricPower.map (ι := Fin m) f) := by
  let g : End K (⨂[K] _ : Fin m, V) := PiTensorProduct.map fun _ ↦ f
  let π := SymmetricPower.mk K (Fin m) V
  have hπ : Function.Surjective π :=
    LinearMap.range_eq_top.mp (SymmetricPower.range_mk K (Fin m) V)
  have hcomp : (SymmetricPower.map (ι := Fin m) f).comp π = π.comp g :=
    LinearMap.ext fun x ↦ SymmetricPower.map_mk f x
  refine isSemisimple_of_squarefree_aeval_eq_zero (p := minpoly K g)
    (hf.tensorPower m).minpoly_squarefree ?_
  apply (LinearMap.cancel_right hπ).mp
  rw [aeval_comp_of_comp_eq hcomp, minpoly.aeval, LinearMap.comp_zero, LinearMap.zero_comp]

end Module.End

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.Basic
public import Mathlib.LinearAlgebra.Semisimple
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.SymmetricPower.Derivation
import TauCeti.LinearAlgebra.TensorPower.Semisimple
import TauCeti.RingTheory.Nilpotent.Log

/-!
# Semisimple endomorphisms of symmetric powers

Over a perfect field, a semisimple endomorphism of a finite-dimensional vector space acts
semisimply on each symmetric power. This yields semisimplicity of induced symmetric-power
actions of individual group elements, including Frobenius actions in Weil–Deligne parameters. In
characteristic zero, a unipotent endomorphism acts unipotently on each symmetric power.
-/

public section

open scoped TensorProduct
open Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {f : End K V}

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

/-- In characteristic zero, a unipotent endomorphism acts unipotently on every symmetric power:
if `f - 1` is nilpotent, so is `Symᵐ f - 1`. -/
theorem IsNilpotent.symmetricPower_map_sub_one {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {f : Module.End K V} (hf : IsNilpotent (f - 1)) (m : ℕ) :
    IsNilpotent (SymmetricPower.map (ι := Fin m) f - 1) := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ K)
  let : Module ℚ (Sym[K]^m V) := Module.compHom _ (algebraMap ℚ K)
  let : Algebra ℚ (Module.End K V) := Algebra.compHom _ (algebraMap ℚ K)
  -- `f` is `exp (log f)`, so `Symᵐ f` is the exponential of a nilpotent.
  rw [← IsNilpotent.exp_log hf, SymmetricPower.map_exp (n := m) (IsNilpotent.isNilpotent_log hf)]
  exact IsNilpotent.isNilpotent_exp_sub_one
    (SymmetricPower.isNilpotent_differential m (IsNilpotent.isNilpotent_log hf))

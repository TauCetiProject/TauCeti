/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import TauCeti.CategoryTheory.Abelian.StabilityFunction.Basic
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace

/-!
# Stability functions on finite-dimensional vector spaces

Let `k` be a division ring. For a complex number `w` with `0 < arg w`, the charge
`Z(V) = dim V · w` is a stability function on finite-dimensional `k`-vector spaces. All nonzero
spaces have the same phase `arg w / π`, so all of them are semistable.

## Main definitions

* `CategoryTheory.StabilityFunction.finrankMul k w hw`: the stability function `V ↦ dim V · w`.

## Main results

* `CategoryTheory.StabilityFunction.phase_finrankMul`: every nonzero space has phase `arg w / π`.
* `CategoryTheory.StabilityFunction.isSemistable_finrankMul`: every nonzero space is semistable.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace CategoryTheory.StabilityFunction

universe u v

variable (k : Type u) [DivisionRing k]

/-- The stability function `V ↦ dim V · w` on finite-dimensional vector spaces, for `0 < arg w`:
dimension on `K₀` (`TauCeti.AbelianK0.finrank`) followed by `n ↦ n • w`. -/
def finrankMul (w : ℂ) (hw : 0 < w.arg) :
    StabilityFunction.{u} (FGModuleCat.{v} k) where
  centralCharge := (zmultiplesHom ℂ w).comp (AbelianK0.finrank k)
  arg_pos V h := by
    have : Nontrivial V := not_subsingleton_iff_nontrivial.1
      (fun hs ↦ h (FGModuleCat.isZero_iff_subsingleton.2 hs))
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AbelianK0.finrank_of,
      zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul]
    rwa [Complex.arg_natCast_mul Module.finrank_pos.ne']

variable {k} {w : ℂ} {hw : 0 < w.arg}

/-- The charge of `V` is `dim V · w`. -/
@[simp]
theorem finrankMul_centralCharge_of (V : FGModuleCat.{v} k) :
    (finrankMul k w hw).centralCharge (AbelianK0.of V) = Module.finrank k V * w := by
  simp [finrankMul]

/-- Every nonzero space has phase `arg w / π`. -/
theorem phase_finrankMul {V : FGModuleCat.{v} k} (hV : ¬ IsZero V) :
    (finrankMul k w hw).phase V = w.arg / Real.pi := by
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1
    (fun hs ↦ hV (FGModuleCat.isZero_iff_subsingleton.2 hs))
  rw [phase_apply, finrankMul_centralCharge_of, Complex.arg_natCast_mul Module.finrank_pos.ne']

/-- Every nonzero space is semistable. -/
theorem isSemistable_finrankMul {V : FGModuleCat.{v} k} (hV : ¬ IsZero V) :
    (finrankMul k w hw).IsSemistable V :=
  ⟨hV, fun _ _ _ hY ↦ (phase_finrankMul hY).trans_le (phase_finrankMul hV).ge⟩

end CategoryTheory.StabilityFunction

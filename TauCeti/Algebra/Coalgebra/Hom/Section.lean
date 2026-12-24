/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.Coalgebra.Hom

/-!
# Colinear sections of a morphism of coalgebras

Let `f : C → D` be a morphism of coalgebras. Then `C` is a left `D`-comodule with the coaction
`(f ⊗ id) ∘ Δ`. This file proves that a morphism of left `D`-comodules `j : D → C` that commutes
with the counits is a section of `f`.

## Main results

* `CoalgHom.comp_eq_id_of_rTensor_comp_comul_comp_eq`: such a `j` satisfies `f ∘ j = id`.
-/

public section

open scoped TensorProduct

namespace CoalgHom

variable {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- Let `f : C → D` be a morphism of coalgebras. A linear map `j : D → C` that commutes with the
left coactions of `D` and with the counits is a section of `f`. -/
theorem comp_eq_id_of_rTensor_comp_comul_comp_eq {f : C →ₗc[R] D} {j : D →ₗ[R] C}
    (hl : (f : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul ∘ₗ j = j.lTensor D ∘ₗ Coalgebra.comul)
    (hc : Coalgebra.counit ∘ₗ j = Coalgebra.counit (R := R) (A := D)) :
    (f : C →ₗ[R] D) ∘ₗ j = LinearMap.id := by
  -- Apply the counit to the second factor of both sides of `hl`.
  have h₁ (c : C) : Coalgebra.counit.lTensor D
      ((f : C →ₗ[R] D).rTensor C (Coalgebra.comul (R := R) c)) = f c ⊗ₜ[R] (1 : R) := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]
    simpa using LinearMap.congr_fun
      (CoassocSimps.map_counit_comp_comul_right (f : C →ₗ[R] D)) c
  have h₂ (d : D) : Coalgebra.counit.lTensor D (j.lTensor D (Coalgebra.comul (R := R) d)) =
      d ⊗ₜ[R] (1 : R) := by
    rw [← LinearMap.lTensor_comp_apply, hc, Coalgebra.lTensor_counit_comul]
  ext d
  have h : f (j d) ⊗ₜ[R] (1 : R) = d ⊗ₜ[R] (1 : R) := by
    rw [← h₁, ← h₂]
    exact congrArg _ (by simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hl d)
  simpa using congrArg (TensorProduct.rid R D) h

end CoalgHom

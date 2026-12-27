/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Linear maps fixed by the stabilizer of a linear form

Let `H` be a commutative Hopf algebra over a commutative ring `R`, and let `q` be a linear form on
an `H`-comodule. Assume that the matrix coefficients of `q` form a subalgebra `B` of `H` over which
`H` is faithfully flat. If `q` is the evaluation at a point, then `B` is the coordinate ring of its
orbit. A linear map `π` on a comodule that is fixed by the stabilizer of `q` has its coefficients
in `B`.

## Main statements

* `TauCeti.Comodule.rTensor_coact_mem_range_of_forall_endOfPoint`: if all points of `H` that fix
  `q` fix `π : M → N`, and `N` is flat, then all `∑ π m₍₀₎ ⊗ m₍₁₎` lie in `N ⊗ B`.
-/

public section

universe v

open TensorProduct WithConv

namespace TauCeti

namespace Comodule

variable {R : Type*} {H : Type v} {A M N : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid A] [Module R A] [Comodule R H A] [AddCommMonoid M] [Module R M] [Comodule R H M]
  [AddCommGroup N] [Module R N]

/-- Let `B` be a subalgebra of `H` over which `H` is faithfully flat and which contains the matrix
coefficients of a linear form `q`. If the points that fix `q` also fix the linear map `π` to a flat
module `N`, then all `∑ π m₍₀₎ ⊗ m₍₁₎` lie in `N ⊗ B`. -/
theorem rTensor_coact_mem_range_of_forall_endOfPoint [Module.Flat R N] (q : A →ₗ[R] R)
    {B : Subalgebra R H} [Module.FaithfullyFlat B H]
    (hB : LinearMap.range (matrixCoefficientLinear (R := R) (C := H) q) ≤ B.toSubmodule)
    (π : M →ₗ[R] N)
    (h : ∀ (T : Type v) [CommRing T] [Algebra R T] (c : H →ₐ[R] T),
      q.baseChange T ∘ₗ endOfPoint A c = q.baseChange T →
        π.baseChange T ∘ₗ endOfPoint M c = π.baseChange T) (m : M) :
    π.rTensor H (coact (R := R) (C := H) m) ∈
      LinearMap.range (B.toSubmodule.subtype.lTensor N) := by
  let T := H ⊗[B] H
  let g₁ : H →ₐ[R] T := Algebra.TensorProduct.includeLeft
  let g₂ : H →ₐ[R] T := (Algebra.TensorProduct.includeRight : H →ₐ[B] T).restrictScalars R
  -- The points `g₁` and `g₂` agree on `B`, so `g₁ g₂⁻¹` fixes `q`.
  have hq : q.baseChange T ∘ₗ endOfPoint A g₁ = q.baseChange T ∘ₗ endOfPoint A g₂ := by
    refine LinearMap.ext_one_tmul fun a ↦ (AlgebraTensorModule.rid R T T).injective ?_
    have hb : matrixCoefficient (R := R) (C := H) q a ∈ B := by
      exact hB ⟨a, by simp⟩
    -- By definition, `g₁ b = b ⊗ 1` and `g₂ b = 1 ⊗ b`.
    have h₂ : g₁ (matrixCoefficient (R := R) (C := H) q a) =
        g₂ (matrixCoefficient (R := R) (C := H) q a) :=
      Algebra.TensorProduct.tmul_one_eq_one_tmul (⟨_, hb⟩ : B)
    have hdual : Module.Dual.baseChange T q =
        (AlgebraTensorModule.rid R T T).toLinearMap ∘ₗ q.baseChange T :=
      AlgebraTensorModule.ext fun _ _ ↦ by simp
    refine (LinearMap.congr_fun hdual _).symm.trans (Eq.trans ?_ (LinearMap.congr_fun hdual _))
    rw [baseChange_endOfPoint_one_tmul, baseChange_endOfPoint_one_tmul, h₂]
  have hπ : π.baseChange T ∘ₗ endOfPoint M g₁ = π.baseChange T ∘ₗ endOfPoint M g₂ :=
    (baseChange_comp_endOfPoint_mul_inv_eq_iff π (toConv g₁) (toConv g₂)).mp
      (h T _ ((baseChange_comp_endOfPoint_mul_inv_eq_iff q (toConv g₁) (toConv g₂)).mpr hq))
  -- So the two images of `∑ π m₍₀₎ ⊗ m₍₁₎` in `N ⊗ (H ⊗[B] H)` are equal, and descent applies.
  -- As maps to `H`, the inclusion of `B` and the structure map of the `B`-algebra `H` are equal by
  -- definition.
  have hex : Function.Exact (B.toSubmodule.subtype.lTensor N)
      (((Algebra.TensorProduct.includeLeftSubRight B H).restrictScalars R).lTensor N) :=
    Module.Flat.lTensor_exact N fun x ↦ Algebra.IsEffective.of_faithfullyFlat B H x
  refine (hex _).mp ?_
  have hd : (Algebra.TensorProduct.includeLeftSubRight B H).restrictScalars R =
      g₁.toLinearMap - g₂.toLinearMap := by
    ext x
    simp [T, g₁, g₂]
  rw [hd, LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero]
  apply (TensorProduct.comm R N T).injective
  rw [← pointCochain_apply, ← pointCochain_apply, pointCochain_rTensor, pointCochain_rTensor,
    ← endOfPoint_one_tmul, ← endOfPoint_one_tmul]
  exact LinearMap.congr_fun hπ (1 ⊗ₜ m)

end Comodule

end TauCeti

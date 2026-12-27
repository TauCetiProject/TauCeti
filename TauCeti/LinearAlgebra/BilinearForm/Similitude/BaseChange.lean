/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.End.ScalarExtension.Automorphism
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Similitudes of a bilinear form and change of scalars

Let `B` be a bilinear form on an `R`-module `M`. For a commutative `R`-algebra `A`, the similitudes
of the base change of `B` to `A` are the `A`-points of the similitude group functor of `B`. This
file proves that the functor is well defined on morphisms: along an `R`-algebra map `f : A → A'`,
the `A'`-linear extension of a similitude with multiplier `r` is a similitude with multiplier
`f r`.

## Main statements

* `LinearMap.BilinForm.mapValueAut_mem_similitudeGroup_baseChange`: the extension of a similitude
  along a map of algebras is a similitude.
-/

public section

open scoped TensorProduct

namespace LinearMap.BilinForm

variable {R A A' M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [CommSemiring A']
  [Algebra R A'] [AddCommMonoid M] [Module R M]

/-- **Similitudes extend along maps of algebras.** If `(g, r)` is a similitude of the base change of
`B` to `A`, then the `A'`-linear extension of `g` along `f : A → A'` is a similitude of the base
change of `B` to `A'`, with multiplier `f r`. -/
theorem mapValueAut_mem_similitudeGroup_baseChange (B : LinearMap.BilinForm R M) (f : A →ₐ[R] A')
    {p : (A ⊗[R] M ≃ₗ[A] A ⊗[R] M) × Aˣ} (hp : p ∈ (B.baseChange A).similitudeGroup A) :
    (Module.End.mapValueAut f p.1, Units.map (f : A →* A') p.2) ∈
      (B.baseChange A').similitudeGroup A' := by
  -- The vectors `1 ⊗ x`, on which linear maps out of `A' ⊗ M` are determined, come from `A ⊗ M`.
  have h1 (x : M) : (1 : A') ⊗ₜ[R] x = f.toLinearMap.rTensor M (1 ⊗ₜ[R] x) := by simp
  refine LinearMap.mem_similitudeGroup_iff.mpr <| LinearMap.congr_fun₂ <|
    LinearMap.ext_one_tmul₂
      (g₁ := (B.baseChange A').compl₁₂ (Module.End.mapValueAut f p.1).toLinearMap
        (Module.End.mapValueAut f p.1).toLinearMap)
      (g₂ := f p.2 • B.baseChange A') fun x y ↦ ?_
  rw [h1, h1]
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, Module.End.mapValueAut_rTensor,
    LinearMap.smul_apply, smul_eq_mul, baseChange_rTensor_rTensor]
  rw [LinearMap.mem_similitudeGroup_iff.mp hp, Units.smul_def, smul_eq_mul, map_mul]

end LinearMap.BilinForm

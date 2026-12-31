/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.Module.BigOperators

/-!
# Scalar extension along a tower of algebras

For an extension of scalars in two steps, `cancelBaseChange` removes the intermediate
algebra. Given a split system of coordinates on that algebra, one can compute the result
as a finite sum of images of the coordinate projections. This also works for a projective
algebra with a generating family that need not be a basis.

Let `K` and `L` be commutative semirings, `Ω` a commutative semiring which is an algebra over both,
and `B` an `Ω`-algebra. An `Ω`-linear equivalence `ε : Ω ⊗[K] D ≃ Ω ⊗[L] M` between the scalar
extensions of a `K`-module `D` and of an `L`-module `M` extends to a `B`-linear equivalence
`B ⊗[K] D ≃ B ⊗[L] M`: extend the scalars of `ε` along `Ω → B`, and identify
`B ⊗[Ω] (Ω ⊗[K] D)` with `B ⊗[K] D` (`TensorProduct.AlgebraTensorModule.cancelBaseChange`).

The extension restricts to `ε` along the maps `Ω ⊗ D → B ⊗ D` and `Ω ⊗ M → B ⊗ M` induced by
`Ω → B`, and it is natural: linear maps `f : D → D'` and `g : M → M'` whose scalar extensions
commute with `ε` and `ε'` over `Ω` also commute with the extensions over `B`.

Such equivalences arise from semilinear Galois descent. For a `(φ, N, G_K)`-module `M` over the
maximal unramified extension `L` of `ℚ_p`, a `p`-adic field `K` and `Ω` an algebraic closure of
`K`, the space `D = (Ω ⊗[L] M)^{G_K}` comes with the descent isomorphism `Ω ⊗[K] D ≃ Ω ⊗[L] M`.
Its extension to `B = B_dR` is the period comparison along which the de Rham lattice
`Fil⁰ (B_dR ⊗[K] D)` of a filtration of `D` lies in `B_dR ⊗[L] M`.

## Main definitions

* `LinearEquiv.baseChangeOfTower B ε`: the `B`-linear equivalence `B ⊗[K] D ≃ B ⊗[L] M`.

## Main results

* `TensorProduct.AlgebraTensorModule.eventually_cancelBaseChange_eq_sum` evaluates
  cancellation of the intermediate algebra in a split system of coordinates.
* `LinearEquiv.baseChangeOfTower_rTensor`: on the image of `Ω ⊗[K] D`, it is `ε`.
* `LinearEquiv.baseChangeOfTower_tmul`: its value on a pure tensor `b ⊗ d`.
* `LinearEquiv.baseChangeOfTower_symm`: its inverse is the extension of `ε.symm`.
* `LinearEquiv.baseChange_baseChangeOfTower_apply`: naturality in `D` and `M`.
-/

public section

open TensorProduct

namespace TensorProduct.AlgebraTensorModule

open Filter in
/-- Suppose `s` gives finitely supported coordinates on `S` with respect to a family `b`.
For `x : C ⊗[F] (S ⊗[R] V)`, project to `C ⊗[S] (S ⊗[R] V)` and cancel `S`.
The resulting element of `C ⊗[R] V` is the sum over `i ∈ t` of `b i` times the image
of the `i`-th coordinate of `x`, for every sufficiently large finite set `t`. -/
theorem eventually_cancelBaseChange_eq_sum
    {F R S V : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R]
    [CommSemiring S] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
    [AddCommMonoid V] [Module R V] [Module F V] [IsScalarTower F R V]
    (C : Type*) [CommSemiring C] [Algebra F C] [Algebra R C] [Algebra S C]
    [IsScalarTower F R C] [IsScalarTower F S C] [IsScalarTower R S C]
    {ι : Type*} (b : ι → S) (s : S →ₗ[R] ι →₀ R)
    (hs : Function.LeftInverse (Finsupp.linearCombination R b) s)
    (x : C ⊗[F] (S ⊗[R] V)) :
    let P := fun i ↦ (((TensorProduct.lid R V).toLinearMap.comp
      (((FunLike.evalLinearMap R (ι →₀ R) i).comp s).rTensor V)).restrictScalars F).baseChange C
    ∀ᶠ t : Finset ι in atTop,
      cancelBaseChange R S C C V (mapOfCompatibleSMul S F C C (S ⊗[R] V) x) =
        ∑ i ∈ t, b i • mapOfCompatibleSMul R F C C V (P i x) := by
  intro P
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    filter_upwards [hx, hy] with t ht hu
    simp only [map_add, smul_add, Finset.sum_add_distrib, ht, hu]
  | tmul c w =>
    induction w using TensorProduct.inductionOn with
    | add _ _ hx hy =>
      filter_upwards [hx, hy] with t ht hu
      simp only [tmul_add, map_add, smul_add, Finset.sum_add_distrib, ht, hu]
    | tmul a v =>
      filter_upwards [eventually_ge_atTop (s a).support] with t ht
      have ha : ∑ i ∈ t, s a i • b i = a := by
        simpa only [Finsupp.linearCombination_apply,
          Finsupp.sum_of_support_subset (s a) ht (fun i r ↦ r • b i) (by simp)] using hs a
      have hP (i : ι) : P i (c ⊗ₜ[F] (a ⊗ₜ[R] v)) = c ⊗ₜ[F] (s a i • v) := by simp [P]
      simp only [hP, mapOfCompatibleSMul_tmul, cancelBaseChange_tmul, tmul_smul,
        smul_comm _ (_ : R), ← smul_assoc, smul_tmul', ← sum_tmul, ← Finset.sum_smul, ha]

end TensorProduct.AlgebraTensorModule

namespace LinearEquiv

variable {K L Ω : Type*} (B : Type*) [CommSemiring K] [CommSemiring L] [CommSemiring Ω]
  [Semiring B] [Algebra K Ω] [Algebra L Ω] [Algebra Ω B] [Algebra K B] [Algebra L B]
  [IsScalarTower K Ω B] [IsScalarTower L Ω B]
  {D M : Type*} [AddCommMonoid D] [Module K D] [AddCommMonoid M] [Module L M]

/-- Extend an `Ω`-linear equivalence `Ω ⊗[K] D ≃ Ω ⊗[L] M` to the `B`-linear equivalence
`B ⊗[K] D ≃ B ⊗[L] M`, for an `Ω`-algebra `B`: extend scalars along `Ω → B` and cancel `Ω` on both
sides. -/
noncomputable def baseChangeOfTower (ε : Ω ⊗[K] D ≃ₗ[Ω] Ω ⊗[L] M) :
    B ⊗[K] D ≃ₗ[B] B ⊗[L] M :=
  (AlgebraTensorModule.cancelBaseChange K Ω B B D).symm ≪≫ₗ ε.baseChange Ω B _ _ ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange L Ω B B M

variable {B}

/-- On the image of `Ω ⊗[K] D` in `B ⊗[K] D`, the extension of `ε` is `ε` followed by the map
`Ω ⊗[L] M → B ⊗[L] M`. -/
@[simp]
theorem baseChangeOfTower_rTensor (ε : Ω ⊗[K] D ≃ₗ[Ω] Ω ⊗[L] M) (z : Ω ⊗[K] D) :
    ε.baseChangeOfTower B ((IsScalarTower.toAlgHom K Ω B).toLinearMap.rTensor D z) =
      (IsScalarTower.toAlgHom L Ω B).toLinearMap.rTensor M (ε z) := by
  -- Both sides are `K`-linear in `z`; on `ω ⊗ d`, move `ω` across `B ⊗[Ω] (Ω ⊗[L] M)`.
  have hcancel (y : Ω ⊗[L] M) : AlgebraTensorModule.cancelBaseChange L Ω B B M (1 ⊗ₜ y) =
      (IsScalarTower.toAlgHom L Ω B).toLinearMap.rTensor M y := by
    induction y with
    | add y y' hy hy' => rw [tmul_add, map_add, map_add, hy, hy']
    | tmul ω m => simp [Algebra.algebraMap_eq_smul_one]
  induction z with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
  | tmul ω d =>
    have h : ε (ω ⊗ₜ[K] d) = ω • ε (1 ⊗ₜ[K] d) := by
      rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
    simp only [baseChangeOfTower, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', trans_apply, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      baseChange_tmul]
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul, ← h, hcancel]

/-- The extension of `ε` on a pure tensor `b ⊗ d`: the image of `ε (1 ⊗ d)` in `B ⊗[L] M`, scaled
by `b`. -/
@[simp]
theorem baseChangeOfTower_tmul (ε : Ω ⊗[K] D ≃ₗ[Ω] Ω ⊗[L] M) (b : B) (d : D) :
    ε.baseChangeOfTower B (b ⊗ₜ d) =
      b • (IsScalarTower.toAlgHom L Ω B).toLinearMap.rTensor M (ε (1 ⊗ₜ d)) := by
  rw [← baseChangeOfTower_rTensor, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
    ← map_smul, smul_tmul', smul_eq_mul, mul_one]

/-- The inverse of the extension of `ε` is the extension of `ε.symm`. -/
@[simp]
theorem baseChangeOfTower_symm (ε : Ω ⊗[K] D ≃ₗ[Ω] Ω ⊗[L] M) :
    (ε.baseChangeOfTower B).symm = ε.symm.baseChangeOfTower B := by
  rw [baseChangeOfTower, baseChangeOfTower, trans_symm, trans_symm, symm_symm, baseChange_symm,
    trans_assoc]

variable {D' M' : Type*} [AddCommMonoid D'] [Module K D'] [AddCommMonoid M'] [Module L M']

/-- **Naturality.** If the scalar extensions of `f : D → D'` and `g : M → M'` to `Ω` commute with
`ε` and `ε'`, then their scalar extensions to `B` commute with the extensions of `ε` and `ε'`. -/
theorem baseChange_baseChangeOfTower_apply {ε : Ω ⊗[K] D ≃ₗ[Ω] Ω ⊗[L] M}
    {ε' : Ω ⊗[K] D' ≃ₗ[Ω] Ω ⊗[L] M'} {f : D →ₗ[K] D'} {g : M →ₗ[L] M'}
    (h : ∀ z, g.baseChange Ω (ε z) = ε' (f.baseChange Ω z)) (y : B ⊗[K] D) :
    g.baseChange B (ε.baseChangeOfTower B y) =
      ε'.baseChangeOfTower B (f.baseChange B y) := by
  induction y with
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]
  | tmul b d =>
    simp only [baseChangeOfTower_tmul, LinearMap.map_smul, ← LinearMap.rTensor_baseChange, h,
      LinearMap.baseChange_tmul]

end LinearEquiv

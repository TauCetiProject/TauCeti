/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import Mathlib.Tactic.Ring

/-!
# The map `z ⊗ 1 - 1 ⊗ z` on an extension of scalars

Let `B` be a commutative algebra over a commutative ring `R`, `z ∈ B` and `Q` a `B`-module. The
`B`-linear map `z ⊗ 1 - 1 ⊗ z` on `B ⊗[R] Q` (`TauCeti.koszulDiff`) composes to zero with the
multiplication map `B ⊗[R] Q → Q`. The resulting sequence `0 → B ⊗[R] Q → B ⊗[R] Q → Q → 0` is exact
for `B = R[X]` and `z = X`
(`TauCeti.Polynomial.koszulDiff_injective`, `TauCeti.Polynomial.range_koszulDiff`), and for
`B = R⟦X⟧` and `z = X` when a power of `X` kills `Q`
(`TauCeti.PowerSeries.koszulDiff_injective`, `TauCeti.PowerSeries.range_koszulDiff`). This file
contains the part of these arguments that does not depend on `B`, and the consequence of exactness
for projectivity of submodules.

## Main declarations

* `TauCeti.koszulDiff`: the map `z ⊗ 1 - 1 ⊗ z`.
* `TauCeti.aeval_tmul_sub_mem_range_koszulDiff`: for a polynomial `b` in `z`, the range contains
  `b ⊗ q - 1 ⊗ b q`.
* `TauCeti.range_koszulDiff_eq_ker`: the range is the kernel of the multiplication map if it
  contains `b ⊗ q - 1 ⊗ b q` for all `b` and `q`.
* `TauCeti.projective_of_koszulDiff_injective`: when the sequence above is exact for `Q = F ⧸ Λ`,
  with `F` projective over `B` and `Q` projective over `R`, the submodule `Λ` is projective over
  `B`.
-/

public section

open TensorProduct

namespace TauCeti

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (z : B)
  (Q : Type*) [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]

variable (R) in
/-- The map `z ⊗ 1 - 1 ⊗ z` on `B ⊗[R] Q`, for an element `z` of an `R`-algebra `B` and a
`B`-module `Q`. -/
noncomputable def koszulDiff : B ⊗[R] Q →ₗ[B] B ⊗[R] Q :=
  z • LinearMap.id - ((LinearMap.lsmul B Q z).restrictScalars R).baseChange B

variable {z Q}

@[simp]
theorem koszulDiff_tmul (b : B) (q : Q) :
    koszulDiff R z Q (b ⊗ₜ q) = (z * b) ⊗ₜ q - b ⊗ₜ (z • q) := by
  simp [koszulDiff, smul_tmul']

/-- The multiplication map `B ⊗[R] Q → Q` kills the image of `z ⊗ 1 - 1 ⊗ z`. -/
theorem liftBaseChange_comp_koszulDiff_eq_zero :
    (LinearMap.id : Q →ₗ[R] Q).liftBaseChange B ∘ₗ koszulDiff R z Q = 0 :=
  AlgebraTensorModule.curry_injective <| LinearMap.ext₂ fun b q ↦ by
    simp [mul_smul, smul_comm b]

/-- If `b` is a polynomial in `z`, then `b ⊗ q - 1 ⊗ b q` lies in the image of `z ⊗ 1 - 1 ⊗ z`. -/
theorem aeval_tmul_sub_mem_range_koszulDiff (p : Polynomial R) (q : Q) :
    Polynomial.aeval z p ⊗ₜ q - 1 ⊗ₜ (Polynomial.aeval z p • q) ∈
      LinearMap.range (koszulDiff R z Q) := by
  induction p using Polynomial.induction_on generalizing q with
  | C a => simp [Algebra.algebraMap_eq_smul_one, smul_tmul]
  | add p p' hp hp' =>
    simpa [add_tmul, add_smul, tmul_add, add_sub_add_comm] using add_mem (hp q) (hp' q)
  | monomial n a h =>
    -- Add the image of `b ⊗ q` to the relation for `b = a z ^ n` and `z q`.
    set b := Polynomial.aeval z (.C a * .X ^ n)
    have hb : Polynomial.aeval z (.C a * .X ^ (n + 1)) = z * b := by
      simp only [b, map_mul, map_pow, Polynomial.aeval_X]
      ring
    simpa [hb, mul_smul, smul_comm z b] using
      add_mem (LinearMap.mem_range_self (koszulDiff R z Q) (b ⊗ₜ q)) (h (z • q))

/-- The image of `z ⊗ 1 - 1 ⊗ z` is the kernel of the multiplication map `B ⊗[R] Q → Q` as soon as
it contains `b ⊗ q - 1 ⊗ b q` for all `b` and `q`. -/
theorem range_koszulDiff_eq_ker
    (h : ∀ (b : B) (q : Q), b ⊗ₜ q - 1 ⊗ₜ (b • q) ∈ LinearMap.range (koszulDiff R z Q)) :
    LinearMap.range (koszulDiff R z Q) =
      LinearMap.ker ((LinearMap.id : Q →ₗ[R] Q).liftBaseChange B) := by
  refine le_antisymm (LinearMap.range_le_ker_iff.mpr liftBaseChange_comp_koszulDiff_eq_zero)
    fun x hx ↦ ?_
  have hsub (x : B ⊗[R] Q) : x - 1 ⊗ₜ ((LinearMap.id : Q →ₗ[R] Q).liftBaseChange B x) ∈
      LinearMap.range (koszulDiff R z Q) := by
    induction x with
    | tmul b q => simpa using h b q
    | add x y hx hy => simpa [tmul_add, add_sub_add_comm] using add_mem hx hy
  simpa [LinearMap.mem_ker.mp hx] using hsub x

/-- **Projectivity of a submodule with projective quotient.** Let `F` be a projective `B`-module and
`Λ ⊆ F` a submodule with `Q = F ⧸ Λ` projective over `R`. If, for some `z : B`, the sequence
`0 → B ⊗[R] Q → B ⊗[R] Q → Q → 0` given by `z ⊗ 1 - 1 ⊗ z` and multiplication is exact, then `Λ` is
projective over `B`. -/
theorem projective_of_koszulDiff_injective {F : Type*} [AddCommGroup F] [Module B F] [Module R F]
    [IsScalarTower R B F] [Module.Projective B F] {Λ : Submodule B F} [Module.Projective R (F ⧸ Λ)]
    (hinj : Function.Injective (koszulDiff R z (F ⧸ Λ)))
    (hrange : LinearMap.range (koszulDiff R z (F ⧸ Λ)) =
      LinearMap.ker ((LinearMap.id : (F ⧸ Λ) →ₗ[R] F ⧸ Λ).liftBaseChange B)) :
    Module.Projective B Λ := by
  have : Module.Projective B
      (LinearMap.ker ((LinearMap.id : (F ⧸ Λ) →ₗ[R] F ⧸ Λ).liftBaseChange B)) :=
    .of_equiv ((LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange))
  have := Λ.mkQ.projective_ker_of_range_eq ((LinearMap.id : (F ⧸ Λ) →ₗ[R] F ⧸ Λ).liftBaseChange B)
    (by rw [LinearMap.range_eq_top.mpr Λ.mkQ_surjective,
      LinearMap.range_eq_top.mpr (LinearMap.liftBaseChange_surjective B
        (l := (LinearMap.id : (F ⧸ Λ) →ₗ[R] F ⧸ Λ)) Function.surjective_id)])
  exact .of_equiv (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ Λ))

end TauCeti

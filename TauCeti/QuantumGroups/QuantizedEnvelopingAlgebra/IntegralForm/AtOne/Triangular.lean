/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Classical.Relations
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization.Triangular
import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Flat
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Projective

/-!
# The triangular decomposition of the integral form at `v = 1`

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form of the quantized enveloping algebra of a
Cartan datum with lattices `X` and `Y`, with negative and positive parts `U_A⁻` and `U_A⁺`, and let
`R` be a commutative `A`-algebra. This file studies the quotient `IntegralFormAtOne D R` of
`R ⊗ U_A` by the relations `K_y = 1`, for `y ∈ Y`. Let `T` be the torus at `v = 1`, that is, the
quotient `ToralAtOne` of the toral part by the same relations.

If `v = 1` in `R` and `U_A⁺` is flat over `A`, then multiplication is an isomorphism of `R`-modules
from `(R ⊗ U_A⁻) ⊗ (T ⊗ (R ⊗ U_A⁺))` to `IntegralFormAtOne D R`. So the relations `K_y = 1` change
only the toral factor of the triangular decomposition of `R ⊗ U_A`. This holds because the `K_y` are
central in `R ⊗ U_A` when `v = 1` in `R`. If moreover `Y` is free, then the quotient is flat over
`R`, and it is projective if `U_A⁺` is projective over `A`, in particular in finite type. For
example, for `R = ℤ` the quotient then has no torsion.

No comparison with the enveloping algebra of a Lie algebra is made here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne.triangularEquiv`: the isomorphism.

## Main results

* `IntegralFormAtOne.triangularMap_surjective`: multiplication is surjective for every `R`, without
  a flatness hypothesis.
* `IntegralFormAtOne.triangularMap_bijective`: multiplication is bijective when `v = 1` in `R` and
  `U_A⁺` is flat over `A`.
* `IntegralFormAtOne.triangularEquiv_tmul`, `IntegralFormAtOne.triangularEquiv_symm_mul`: the values
  of the isomorphism and of its inverse on products.
* `IntegralFormAtOne.flat`, `IntegralFormAtOne.projective`: the quotient is flat or projective over
  `R`, when `v = 1` in `R`, `Y` is free and `U_A⁺` is flat or projective over `A`.
* `TauCeti.CartanDatum.IsFiniteType.projective_integralFormAtOne`: the quotient is projective in
  finite type, when `v = 1` in `R` and `Y` is free.

## References

* G. Lusztig, *Finite dimensional Hopf algebras arising from quantized universal enveloping
  algebras*, J. Amer. Math. Soc. 3 (1990), 257--296, §6.7, for the specialization at `v = 1`.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

local notation "𝕂" => FractionRing ℤ[T;T⁻¹]

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-! ### Tensor products of three modules

Instance search does not find these two statements for the three factors below, where it has to
unfold the torus at `v = 1`. -/

section Tensor

variable (R N T P : Type*) [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T]
  [AddCommGroup P] [Module R P]

private theorem flat_tensor [Module.Flat R N] [Module.Free R T] [Module.Flat R P] :
    Module.Flat R (N ⊗[R] (T ⊗[R] P)) :=
  inferInstance

private theorem projective_tensor [Module.Projective R N] [Module.Free R T]
    [Module.Projective R P] : Module.Projective R (N ⊗[R] (T ⊗[R] P)) :=
  inferInstance

end Tensor

/-! ### The toral factor -/

/-- The quotient map from the toral part `R ⊗ U_A⁰` to the torus at `v = 1`. -/
private noncomputable def torusQuotient : TorusBaseChange D R →ₐ[R] ToralAtOne 𝕂 Y R :=
  (Ideal.Quotient.mkₐ R _).comp
    (Algebra.TensorProduct.map (AlgHom.id R R) (integralToralEquiv D 𝕂).symm.toAlgHom)

private theorem torusQuotient_tmul (r : R) (t : integralFormTorus D 𝕂) :
    torusQuotient D R (r ⊗ₜ t) = r • ToralAtOne.ofToral R ((integralToralEquiv D 𝕂).symm t) := by
  rw [torusQuotient, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk]
  exact ToralAtOne.mk_tmul ..

private theorem torusQuotient_torusK (y : Y) : torusQuotient D R (torusK D R y) = 1 := by
  have h : (integralToralEquiv D 𝕂).symm ⟨_, k_mem_integralFormTorus D y⟩ =
      ⟨_, single_mem_integralToralSubalgebra y⟩ :=
    (AlgEquiv.symm_apply_eq _).2 (Subtype.ext (by simp))
  rw [torusK_def, torusQuotient_tmul, h, ToralAtOne.ofToral_single, one_smul]

private theorem torusQuotient_surjective : Function.Surjective (torusQuotient D R) := fun x => by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  | tmul r t =>
    exact ⟨r ⊗ₜ integralToralEquiv D 𝕂 t, by
      rw [torusQuotient_tmul, AlgEquiv.symm_apply_apply, ToralAtOne.mk_tmul]⟩

private theorem toralAtOneHom_comp_torusQuotient :
    (toralAtOneHom D R).comp (torusQuotient D R) = (mk D R).comp (torusToForm D R R) :=
  torus_algHom_ext D R
    (fun y => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, torusQuotient_torusK, map_one, torusToForm_torusK,
        mk_specializedK])
    (fun y c m => by
      have h : (integralToralEquiv D 𝕂).symm ⟨_, toralBinomial_mem_integralFormTorus D y c m⟩ =
          ⟨_, groupAlgebraEval_toralBinomialPolynomial_mem_integralToralSubalgebra y c m⟩ :=
        (AlgEquiv.symm_apply_eq _).2 (Subtype.ext (by simp [toralBinomial_def]))
      rw [AlgHom.comp_apply, AlgHom.comp_apply, torusToForm_torusBinomial, torusBinomial_def,
        torusQuotient_tmul, h, one_smul, ← ToralAtOne.binomial_def, toralAtOneHom_binomial])

/-! ### The triangular decomposition -/

/-- The products `x t y`, with `x` and `y` in the images of `R ⊗ U_A⁻` and `R ⊗ U_A⁺` and `t` in the
image of the torus at `v = 1`, span the quotient of `R ⊗ U_A` by the relations `K_y = 1`. Neither
`v = 1` in `R` nor flatness is needed. -/
theorem triangularMap_surjective : Function.Surjective
    (((mk D R).comp (negativeToForm D R R)).triangularMap (toralAtOneHom D R)
      ((mk D R).comp (positiveToForm D R R))) :=
  (triangularMap_toForm_surjective D R).triangularMap_of_comp_eq (mk_surjective D R)
    (toralAtOneHom_comp_torusQuotient D R)

section Flat

variable [Module.Flat ℤ[T;T⁻¹] (integralFormPositive D 𝕂)]

variable {R}

/-- Multiplication `(R ⊗ U_A⁻) ⊗ (T ⊗ (R ⊗ U_A⁺)) → IntegralFormAtOne D R` is bijective when `v = 1`
in `R` and `U_A⁺` is flat over `A = ℤ[v, v⁻¹]`. Here `T` is the torus at `v = 1`. -/
theorem triangularMap_bijective (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) : Function.Bijective
    (((mk D R).comp (negativeToForm D R R)).triangularMap (toralAtOneHom D R)
      ((mk D R).comp (positiveToForm D R R))) := by
  refine (triangularMap_toForm_bijective D R).triangularMap_of_ker_le_span
    (W' := IntegralFormAtOne D R) (mk_surjective D R)
    (torusQuotient_surjective D R) (toralAtOneHom_comp_torusQuotient D R)
    (S := Set.range fun y => torusK D R y - 1) ?_ ?_ ?_
  · rintro _ ⟨y, rfl⟩
    rw [map_sub, map_one, torusQuotient_torusK, sub_self]
  · rintro _ ⟨y, rfl⟩ p
    rw [map_sub, map_one, torusToForm_torusK]
    exact (commute_specializedK D hR y _).sub_left (Commute.one_left _)
  · refine (ker_mk D hR).le.trans (Ideal.span_mono ?_)
    rintro _ ⟨y, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, by rw [map_sub, map_one, torusToForm_torusK]⟩

/-- **The triangular decomposition at `v = 1`.** When `v = 1` in `R` and `U_A⁺` is flat over
`A = ℤ[v, v⁻¹]`, multiplication is an isomorphism of `R`-modules from
`(R ⊗ U_A⁻) ⊗ (T ⊗ (R ⊗ U_A⁺))` to the quotient of `R ⊗ U_A` by the relations `K_y = 1`, where `T`
is the torus at `v = 1`. -/
noncomputable def triangularEquiv (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) :
    NegativeBaseChange D R ⊗[R] (ToralAtOne 𝕂 Y R ⊗[R] PositiveBaseChange D R) ≃ₗ[R]
      IntegralFormAtOne D R :=
  .ofBijective _ (triangularMap_bijective D hR)

variable (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1)

/-- The linear map underlying the triangular decomposition is the multiplication map. -/
@[simp]
theorem triangularEquiv_toLinearMap : (triangularEquiv D hR).toLinearMap =
    ((mk D R).comp (negativeToForm D R R)).triangularMap (toralAtOneHom D R)
      ((mk D R).comp (positiveToForm D R R)) :=
  LinearMap.ext fun x => by
    rw [LinearEquiv.coe_toLinearMap, triangularEquiv, LinearEquiv.ofBijective_apply]

@[simp]
theorem triangularEquiv_tmul (x : NegativeBaseChange D R) (t : ToralAtOne 𝕂 Y R)
    (y : PositiveBaseChange D R) :
    triangularEquiv D hR (x ⊗ₜ (t ⊗ₜ y)) =
      mk D R (negativeToForm D R R x) *
        (toralAtOneHom D R t * mk D R (positiveToForm D R R y)) := by
  rw [triangularEquiv, LinearEquiv.ofBijective_apply, AlgHom.triangularMap_tmul,
    AlgHom.comp_apply, AlgHom.comp_apply]

/-- The triangular coordinates of an ordered product `x t y` are `x ⊗ (t ⊗ y)`. -/
@[simp]
theorem triangularEquiv_symm_mul (x : NegativeBaseChange D R) (t : ToralAtOne 𝕂 Y R)
    (y : PositiveBaseChange D R) :
    (triangularEquiv D hR).symm (mk D R (negativeToForm D R R x) *
      (toralAtOneHom D R t * mk D R (positiveToForm D R R y))) = x ⊗ₜ (t ⊗ₜ y) := by
  rw [LinearEquiv.symm_apply_eq, triangularEquiv_tmul]

include hR in
/-- The quotient of `R ⊗ U_A` by the relations `K_y = 1` is flat over `R`, when `v = 1` in `R`, the
lattice `Y` is free and `U_A⁺` is flat over `ℤ[v, v⁻¹]`. -/
theorem flat [Module.Free ℤ Y] : Module.Flat R (IntegralFormAtOne D R) := by
  have : Module.Free R (ToralAtOne 𝕂 Y R) :=
    .of_basis (ToralAtOne.basis 𝕂 (Module.Free.chooseBasis ℤ Y) hR)
  have := flat_tensor R (NegativeBaseChange D R) (ToralAtOne 𝕂 Y R) (PositiveBaseChange D R)
  exact .of_linearEquiv (triangularEquiv D hR).symm

end Flat

variable {R} in
/-- The quotient of `R ⊗ U_A` by the relations `K_y = 1` is projective over `R`, when `v = 1` in
`R`, the lattice `Y` is free and `U_A⁺` is projective over `ℤ[v, v⁻¹]`. -/
theorem projective [Module.Projective ℤ[T;T⁻¹] (integralFormPositive D 𝕂)] [Module.Free ℤ Y]
    (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) : Module.Projective R (IntegralFormAtOne D R) := by
  have : Module.Projective ℤ[T;T⁻¹] (integralFormNegative D 𝕂) :=
    .of_equiv (integralFormPositiveEquivNegative D 𝕂).toLinearEquiv
  have : Module.Free R (ToralAtOne 𝕂 Y R) :=
    .of_basis (ToralAtOne.basis 𝕂 (Module.Free.chooseBasis ℤ Y) hR)
  have := projective_tensor R (NegativeBaseChange D R) (ToralAtOne 𝕂 Y R) (PositiveBaseChange D R)
  exact .of_equiv (triangularEquiv D hR)

end TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

namespace TauCeti.CartanDatum.IsFiniteType

/-- **The integral form at `v = 1` is projective in finite type**: for a Cartan datum of finite type
whose lattice `Y` is free, and a commutative ring `R` in which `v = 1`, the quotient of `R ⊗ U_A` by
the relations `K_y = 1` is a projective `R`-module. -/
theorem projective_integralFormAtOne {ι X Y : Type*} [Fintype ι]
    [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ Y] {D : CartanDatum ι X Y}
    (hD : D.IsFiniteType) {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) :
    Module.Projective R (QuantizedEnvelopingAlgebra.IntegralFormAtOne D R) :=
  have := hD.projective_integralFormPositive (FractionRing ℤ[T;T⁻¹])
  QuantizedEnvelopingAlgebra.IntegralFormAtOne.projective D hR

end TauCeti.CartanDatum.IsFiniteType

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Specialization

import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# The base change of the toral part of the integral form

For a commutative `ℤ[v, v⁻¹]`-algebra `R` this file studies the algebra `R ⊗ U_A⁰`, where `U_A⁰` is
the toral part of Lusztig's integral form `U_A`. The elements `1 ⊗ [K_y; c choose m]` generate
`R ⊗ U_A⁰`, and there is a map from `R ⊗ U_A⁰` to `S ⊗ U_A` for every `R`-algebra `S`. The
map from the integral toral part of the group algebra of `Y` to `R ⊗ U_A` is `specializedTorusHom`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.TorusBaseChange`: the algebra `R ⊗ U_A⁰`.
* `TauCeti.QuantizedEnvelopingAlgebra.torusK`, `torusBinomial`: the elements `1 ⊗ K_y` and
  `1 ⊗ [K_y; c choose m]`, with the binomial in `v`.
* `TauCeti.QuantizedEnvelopingAlgebra.torusBinomialPow`: the element `1 ⊗ [K_(d y); c choose m]`,
  with the binomial in `v^d`.
* `TauCeti.QuantizedEnvelopingAlgebra.torusToForm`: the map `R ⊗ U_A⁰ → S ⊗ U_A`, for an
  `R`-algebra `S`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.adjoin_range_torusBinomial`: the `[K_y; c choose m]`
  generate `R ⊗ U_A⁰`.
* `TauCeti.QuantizedEnvelopingAlgebra.torus_algHom_ext`: homomorphisms from `R ⊗ U_A⁰` are
  determined by the images of the `[K_y; c choose m]`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

local notation "K₀" => FractionRing ℤ[T;T⁻¹]

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- The toral part `R ⊗ U_A⁰` of the specialized integral form. -/
abbrev TorusBaseChange : Type _ := R ⊗[ℤ[T;T⁻¹]] integralFormTorus D K₀

/-- The element `1 ⊗ K_y` of `R ⊗ U_A⁰`. -/
noncomputable def torusK (y : Y) : TorusBaseChange D R := 1 ⊗ₜ ⟨_, k_mem_integralFormTorus D y⟩

/-- The element `1 ⊗ [K_y; c choose m]` of `R ⊗ U_A⁰`, with the binomial in `v`. -/
noncomputable def torusBinomial (y : Y) (c : ℤ) (m : ℕ) : TorusBaseChange D R :=
  1 ⊗ₜ ⟨_, toralBinomial_mem_integralFormTorus D y c m⟩

/-- The element `1 ⊗ [K_(d y); c choose m]` of `R ⊗ U_A⁰`, with the binomial in `v^d`. -/
noncomputable def torusBinomialPow (d : ℕ) (y : Y) (c : ℤ) (m : ℕ) : TorusBaseChange D R :=
  1 ⊗ₜ ⟨_, toralBinomial_pow_mem_integralFormTorus D
    (isGenericQuantumParameter_laurentParameter K₀) d y c m⟩

theorem torusK_def (y : Y) : torusK D R y = 1 ⊗ₜ ⟨_, k_mem_integralFormTorus D y⟩ := (rfl)

theorem torusBinomial_def (y : Y) (c : ℤ) (m : ℕ) :
    torusBinomial D R y c m = 1 ⊗ₜ ⟨_, toralBinomial_mem_integralFormTorus D y c m⟩ := (rfl)

theorem torusBinomialPow_def (d : ℕ) (y : Y) (c : ℤ) (m : ℕ) :
    torusBinomialPow D R d y c m = 1 ⊗ₜ ⟨_, toralBinomial_pow_mem_integralFormTorus D
      (isGenericQuantumParameter_laurentParameter K₀) d y c m⟩ := (rfl)

@[simp]
theorem torusK_zero : torusK D R 0 = 1 := by
  rw [torusK_def, Algebra.TensorProduct.one_def]
  exact congrArg _ (Subtype.ext (by simp))

@[simp]
theorem torusK_mul_torusK (y z : Y) : torusK D R y * torusK D R z = torusK D R (y + z) := by
  rw [torusK_def, torusK_def, torusK_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  exact congrArg _ (Subtype.ext (by simp))

theorem torusK_add (y z : Y) : torusK D R (y + z) = torusK D R y * torusK D R z :=
  (torusK_mul_torusK D R y z).symm

@[simp]
theorem torusBinomial_zero (y : Y) (c : ℤ) : torusBinomial D R y c 0 = 1 := by
  rw [torusBinomial_def, Algebra.TensorProduct.one_def]
  exact congrArg _ (Subtype.ext (toralBinomial_zero D _ _ _ c))

/-- For `d = 1` the element `1 ⊗ [K_(d y); c choose m]`, with the binomial in `v^d`, is
`1 ⊗ [K_y; c choose m]`, with the binomial in `v`. -/
@[simp]
theorem torusBinomialPow_one_left (y : Y) (c : ℤ) (m : ℕ) :
    torusBinomialPow D R 1 y c m = torusBinomial D R y c m := by
  rw [torusBinomialPow_def, torusBinomial_def]
  exact congrArg _ (Subtype.ext (by simp only [pow_one, one_smul]))

@[simp]
theorem torusBinomialPow_zero (d : ℕ) (y : Y) (c : ℤ) : torusBinomialPow D R d y c 0 = 1 := by
  rw [torusBinomialPow_def, Algebra.TensorProduct.one_def]
  exact congrArg _ (Subtype.ext (toralBinomial_zero D _ _ _ c))

/-! ### The map to the specialized integral form -/

section ToForm

variable (S : Type*) [CommRing S] [Algebra ℤ[T;T⁻¹] S] [Algebra R S] [IsScalarTower ℤ[T;T⁻¹] R S]

/-- The map `R ⊗ U_A⁰ → S ⊗ U_A`, for an `R`-algebra `S`. -/
noncomputable def torusToForm : TorusBaseChange D R →ₐ[R] IntegralFormBaseChange D S :=
  Algebra.TensorProduct.map (Algebra.ofId R S)
    (Subalgebra.inclusion (integralFormTorus_le_integralForm D))

@[simp]
theorem torusToForm_tmul (r : R) (x : integralFormTorus D K₀) :
    torusToForm D R S (r ⊗ₜ x) = algebraMap R S r ⊗ₜ
      Subalgebra.inclusion (integralFormTorus_le_integralForm D) x := by
  simp [torusToForm, Algebra.ofId_apply]

/-- For `S = R`, the map `R ⊗ U_A⁰ → R ⊗ U_A` is the base change of the inclusion
`U_A⁰ → U_A`. -/
theorem torusToForm_self : torusToForm D R R = Algebra.TensorProduct.map (.id R R)
    (Subalgebra.inclusion (integralFormTorus_le_integralForm (K := K₀) D)) :=
  Algebra.TensorProduct.ext' fun r x => by simp

@[simp]
theorem torusToForm_torusK (y : Y) : torusToForm D R S (torusK D R y) = specializedK D S y := by
  rw [torusK_def, torusToForm_tmul, map_one, specializedK_def, Subalgebra.inclusion_mk]

@[simp]
theorem torusToForm_torusBinomial (y : Y) (c : ℤ) (m : ℕ) :
    torusToForm D R S (torusBinomial D R y c m) = specializedToralBinomial D S y c m := by
  rw [torusBinomial_def, torusToForm_tmul, map_one, specializedToralBinomial_def,
    Subalgebra.inclusion_mk]

@[simp]
theorem torusToForm_torusBinomialPow (d : ℕ) (y : Y) (c : ℤ) (m : ℕ) :
    torusToForm D R S (torusBinomialPow D R d y c m) = specializedToralBinomialPow D S d y c m := by
  rw [torusBinomialPow_def, torusToForm_tmul, map_one, specializedToralBinomialPow_def,
    Subalgebra.inclusion_mk]

end ToForm

/-! ### Generation and homomorphisms -/

/-- The `[K_y; c choose m]` generate `R ⊗ U_A⁰`. The `K_y` are not needed, because
`K_y = [K_(-y); 1 choose 1] - v [K_(-y); 0 choose 1]`. -/
theorem adjoin_range_torusBinomial :
    Algebra.adjoin R (Set.range fun p : Y × ℤ × ℕ => torusBinomial D R p.1 p.2.1 p.2.2) = ⊤ := by
  have h := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := R) _
    (Algebra.adjoin_range_eq_top_of_adjoin_range_coe_eq (S := integralFormTorus D K₀)
      (fun p : Y × ℤ × ℕ => ⟨_, toralBinomial_mem_integralFormTorus D p.1 p.2.1 p.2.2⟩)
      (le_antisymm
        (Algebra.adjoin_le (Set.range_subset_iff.2 fun p =>
          toralBinomial_mem_integralFormTorus D p.1 p.2.1 p.2.2))
        (integralFormTorus_le_of_toralBinomial_mem
          (isGenericQuantumParameter_laurentParameter K₀).sub_inv_ne_zero
          fun y c m => Algebra.subset_adjoin ⟨(y, c, m), rfl⟩)))
  rw [← Set.range_comp] at h
  simpa only [torusBinomial_def, Function.comp_def] using h

/-- The `K_y` and the `[K_y; c choose m]` generate `R ⊗ U_A⁰`. -/
theorem adjoin_range_torusK_union_range_torusBinomial :
    Algebra.adjoin R (Set.range (torusK D R) ∪
      Set.range fun p : Y × ℤ × ℕ => torusBinomial D R p.1 p.2.1 p.2.2) = ⊤ :=
  top_unique ((adjoin_range_torusBinomial D R).ge.trans
    (Algebra.adjoin_mono Set.subset_union_right))

/-- Algebra homomorphisms from `R ⊗ U_A⁰` are determined by the images of the
`[K_y; c choose m]`. -/
theorem torus_algHom_ext {B : Type*} [Semiring B] [Algebra R B] {f g : TorusBaseChange D R →ₐ[R] B}
    (h : ∀ y c m, f (torusBinomial D R y c m) = g (torusBinomial D R y c m)) : f = g := by
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_torusBinomial D R) ?_
  rintro _ ⟨p, rfl⟩
  exact h _ _ _

end TauCeti.QuantizedEnvelopingAlgebra

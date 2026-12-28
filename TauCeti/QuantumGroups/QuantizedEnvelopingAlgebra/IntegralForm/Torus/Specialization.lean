/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Basic

/-!
# The torus of the specialized integral form

Let `A = ℤ[v, v⁻¹]` and let `U_R = R ⊗_A U_A` be the specialization of Lusztig's integral form at a
commutative `A`-algebra `R`. The map `e_y ↦ K_y` from the group algebra of the coweight lattice `Y`
restricts to a map from its integral toral part `integralToralSubalgebra` to `U_A`, and so gives a
map to `U_R`. Besides the `[K_y; c choose m]` in `v`, its image contains the toral binomials
`[K_(d y); c choose m]` in the parameters `v^d`. For `d = dᵢ` and `y = hᵢ` these are the
`[Kᵢ; c choose m]` in `vᵢ`, which are the toral factors of the commutation formula of divided
powers.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.specializedTorusHom D R`: the map `e_y ↦ K_y` from the
  integral toral part of the group algebra of `Y` to `U_R`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedToralBinomialPow D R d y c m`: the image in `U_R`
  of `[K_(d y); c choose m]` in `v^d`. For `d = 1` it is `specializedToralBinomial D R y c m`, and
  for `d = dᵢ`, `y = hᵢ`, `c = 0` it is `specializedSimpleToralBinomial D R i m`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.one_tmul_mem_of_toralBinomial_mem`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedToral_mem_of_toralBinomial_mem`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedToralBinomialPow_mem_of_toralBinomial_mem`: a
  subalgebra of `U_R` that contains the `[K_y; c choose m]` contains the image of the toral part of
  `U_A`, so all toral generators and the toral binomials in the `v^d`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "v₀" => laurentParameter (FractionRing ℤ[T;T⁻¹])

/-! ### Toral binomials in `v^d` -/

/-- The image `1 ⊗ [K_(d y); c choose m] ∈ U_R` of the toral binomial in the parameter `v^d`. -/
noncomputable def specializedToralBinomialPow (d : ℕ) (y : Y) (c : ℤ) (m : ℕ) :
    IntegralFormBaseChange D R :=
  1 ⊗ₜ ⟨_, toralBinomial_pow_mem_integralForm D
    (isGenericQuantumParameter_laurentParameter K₀) d y c m⟩

theorem specializedToralBinomialPow_def (d : ℕ) (y : Y) (c : ℤ) (m : ℕ) :
    specializedToralBinomialPow D R d y c m =
      1 ⊗ₜ ⟨_, toralBinomial_pow_mem_integralForm D
        (isGenericQuantumParameter_laurentParameter K₀) d y c m⟩ :=
  (rfl)

@[simp] theorem specializedToralBinomialPow_zero (d : ℕ) (y : Y) (c : ℤ) :
    specializedToralBinomialPow D R d y c 0 = 1 := by
  rw [specializedToralBinomialPow_def, Algebra.TensorProduct.one_def]
  exact congrArg _ (Subtype.ext (toralBinomial_zero D _ _ _ c))

/-- For `d = 1` the toral binomial in `v^d` is the full-lattice toral binomial. -/
@[simp] theorem specializedToralBinomialPow_one_left (y : Y) (c : ℤ) (m : ℕ) :
    specializedToralBinomialPow D R 1 y c m = specializedToralBinomial D R y c m := by
  rw [specializedToralBinomialPow_def, specializedToralBinomial_def]
  exact congrArg _ (Subtype.ext (by simp only [pow_one, one_smul]))

/-- `[K_(dᵢ hᵢ); 0 choose m]` in `v^(dᵢ)` is the simple-coroot toral binomial `[Kᵢ; 0 choose m]` in
`vᵢ`. -/
@[simp] theorem specializedToralBinomialPow_symmetrizer_coroot (i : ι) (m : ℕ) :
    specializedToralBinomialPow D R (D.symmetrizer i) (D.coroot i) 0 m =
      specializedSimpleToralBinomial D R i m := by
  rw [specializedToralBinomialPow_def, specializedSimpleToralBinomial_def]
  exact congrArg _ (Subtype.ext (by simp only [simpleToralBinomial_def, D.simpleTorus_def]))

/-! ### The map from the group algebra -/

/-- The map `e_y ↦ K_y` from the integral toral part of the group algebra of `Y` to `U_R`. -/
noncomputable def specializedTorusHom :
    integralToralSubalgebra K₀ Y →ₐ[ℤ[T;T⁻¹]] IntegralFormBaseChange D R :=
  Algebra.TensorProduct.includeRight.comp
    ((((torusAlgHom D v₀).restrictScalars ℤ[T;T⁻¹]).comp
      (integralToralSubalgebra K₀ Y).val).codRestrict (integralForm D K₀)
        fun z => torusAlgHom_mem_integralForm D z.property)

theorem specializedTorusHom_apply (z : integralToralSubalgebra K₀ Y) :
    specializedTorusHom D R z = 1 ⊗ₜ ⟨_, torusAlgHom_mem_integralForm D z.property⟩ :=
  (rfl)

@[simp] theorem specializedTorusHom_single (y : Y) :
    specializedTorusHom D R ⟨_, single_mem_integralToralSubalgebra y⟩ = specializedK D R y := by
  rw [specializedTorusHom_apply, specializedK_def]
  exact congrArg _ (Subtype.ext (by simp))

@[simp] theorem specializedTorusHom_toralBinomial (y : Y) (c : ℤ) (m : ℕ) :
    specializedTorusHom D R
      ⟨_, groupAlgebraEval_toralBinomialPolynomial_mem_integralToralSubalgebra y c m⟩ =
        specializedToralBinomial D R y c m := by
  rw [specializedTorusHom_apply, specializedToralBinomial_def]
  exact congrArg _ (Subtype.ext
    ((torusAlgHom_groupAlgebraEval D y _).trans (toralBinomial_def ..).symm))

@[simp] theorem specializedTorusHom_toralBinomial_pow (d : ℕ) (y : Y) (c : ℤ) (m : ℕ) :
    specializedTorusHom D R
      ⟨_, groupAlgebraEval_toralBinomialPolynomial_pow_mem_integralToralSubalgebra
        (isGenericQuantumParameter_laurentParameter K₀) d y c m⟩ =
          specializedToralBinomialPow D R d y c m := by
  rw [specializedTorusHom_apply, specializedToralBinomialPow_def]
  exact congrArg _ (Subtype.ext
    ((torusAlgHom_groupAlgebraEval D (d • y) _).trans (toralBinomial_def ..).symm))

/-! ### Subalgebras that contain the toral generators -/

section Mem

variable {D R} {S : Subalgebra R (IntegralFormBaseChange D R)}
  (h : ∀ y c m, specializedToralBinomial D R y c m ∈ S)

include h

/-- A subalgebra of `U_R` that contains the binomials `[K_y; c choose m]` contains the image of the
toral part `U_A⁰`. -/
theorem one_tmul_mem_of_toralBinomial_mem {u : QuantizedEnvelopingAlgebra D v₀}
    (hu : u ∈ integralFormTorus D K₀) :
    (1 ⊗ₜ ⟨u, integralFormTorus_le_integralForm D hu⟩ : IntegralFormBaseChange D R) ∈ S := by
  have hv := isGenericQuantumParameter_laurentParameter K₀
  have hmem (x : integralForm D K₀) :
      x ∈ (S.restrictScalars ℤ[T;T⁻¹]).comap (toSpecialized D R) ↔
        (1 ⊗ₜ x : IntegralFormBaseChange D R) ∈ S := by
    rw [Subalgebra.mem_comap, Subalgebra.mem_restrictScalars, toSpecialized_apply]
  have hle : integralFormTorus D K₀ ≤
      ((S.restrictScalars ℤ[T;T⁻¹]).comap (toSpecialized D R)).map (integralForm D K₀).val :=
    integralFormTorus_le_of_toralBinomial_mem hv.sub_inv_ne_zero fun y c m =>
      ⟨⟨_, toralBinomial_mem_integralForm y c m⟩,
        (hmem _).2 (by rw [← specializedToralBinomial_def]; exact h y c m), rfl⟩
  obtain ⟨x, hx, hxu⟩ := hle hu
  rw [← show x = ⟨u, integralFormTorus_le_integralForm D hu⟩ from Subtype.ext hxu]
  exact (hmem x).1 hx

/-- A subalgebra of `U_R` that contains the binomials `[K_y; c choose m]` contains all toral
generators. -/
theorem specializedToral_mem_of_toralBinomial_mem (a : ToralIndex ι Y) :
    specializedToral D R a ∈ S := by
  have hv := isGenericQuantumParameter_laurentParameter K₀
  rcases a with y | ⟨y, c, m⟩ | ⟨i, m⟩
  · rw [specializedToral_inl, specializedK_def]
    exact one_tmul_mem_of_toralBinomial_mem h (k_mem_integralFormTorus D y)
  · rw [specializedToral_inr_inl]
    exact h y c m
  · rw [specializedToral_inr_inr, specializedSimpleToralBinomial_def]
    exact one_tmul_mem_of_toralBinomial_mem h
      (simpleToralBinomial_mem_integralFormTorus D (.inl hv) m)

/-- A subalgebra of `U_R` that contains the binomials `[K_y; c choose m]` in `v` contains the
binomials `[K_(d y); c choose m]` in `v^d`. -/
theorem specializedToralBinomialPow_mem_of_toralBinomial_mem (d : ℕ) (y : Y) (c : ℤ) (m : ℕ) :
    specializedToralBinomialPow D R d y c m ∈ S := by
  rw [specializedToralBinomialPow_def]
  exact one_tmul_mem_of_toralBinomial_mem h (toralBinomial_pow_mem_integralFormTorus D
    (isGenericQuantumParameter_laurentParameter K₀) d y c m)

end Mem

end QuantizedEnvelopingAlgebra

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Bar
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Chevalley
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.FractionRing
import TauCeti.Algebra.Polynomial.Laurent.AlgebraMap
import TauCeti.Algebra.TensorProduct.RingHom

/-!
# Lusztig's bar involution on the specialized integral form

Let `A = ℤ[v, v⁻¹]`, let `R` be a commutative `A`-algebra and `U_R = R ⊗_A U_A` the specialization
of Lusztig's integral form. Let `τ` be an involution of the ring `R` which maps the image of `v` to
the image of `v⁻¹`. This file defines Lusztig's bar involution `ψ` of `U_R`, the ring automorphism
`r ⊗ x ↦ τ r ⊗ ψ x`, where `ψ x` is the bar involution of `U_A`. It is semilinear along `τ`.

Examples are `R = A` and `R = ℚ(v)` with `v ↦ v⁻¹`, and every `R` in which `v² = 1`, with `τ` the
identity.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.specializedLusztigBar`: the bar involution of `U_R`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.specializedLusztigBar_tmul`: the formula on pure tensors.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedLusztigBar_specializedDividedE`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedLusztigBar_specializedDividedF`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedLusztigBar_specializedToralBinomial`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedLusztigBar_specializedK`: it fixes `Eᵢ^(n)`,
  `Fᵢ^(n)` and `[K_y; c choose n]`, and maps `K_y` to `K_(-y)`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedMap_specializedLusztigBar`: compatibility with base
  change.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedLusztigBar_mem_range_specializedMap_iff`: the bar
  involution of `U_S` preserves the image of `U_R`, if `τ'` preserves the image of `R` in `S`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1.
-/

public section

noncomputable section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] {τ : R →+* R}
  (hτ : τ (algebraMap ℤ[T;T⁻¹] R (T 1)) = algebraMap ℤ[T;T⁻¹] R (T (-1)))
  (hτ₂ : Function.Involutive τ)

local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "inv₀" => ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])

/-- The bar involution of `U_A`, for the automorphism `v ↦ v⁻¹` of `ℚ(v)`. -/
local notation "ψ₀" => integralFormLusztigBar D
  (toRingHom_laurentFractionInvert_laurentParameter K₀)
  (toRingHom_laurentFractionInvert_involutive K₀)

private theorem baseBar_algebraMap (a : ℤ[T;T⁻¹]) :
    (ψ₀ : integralForm D K₀ →+* integralForm D K₀) (algebraMap ℤ[T;T⁻¹] _ a) =
      algebraMap ℤ[T;T⁻¹] _ (inv₀ a) := by
  rw [RingHom.coe_coe, RingHom.coe_coe, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, integralFormLusztigBar_smul, map_one]

/-- The ring homomorphism `r ⊗ x ↦ τ r ⊗ ψ x`. -/
private def specializedBarAux : IntegralFormBaseChange D R →+* IntegralFormBaseChange D R :=
  Algebra.TensorProduct.semilinearMapRingHom (σ := inv₀) τ
    (ψ₀ : integralForm D K₀ →+* integralForm D K₀)
    (fun a => by
      rw [RingHom.coe_coe]
      exact map_algebraMap_eq_algebraMap_invert (fun r => by simp) hτ a)
    (baseBar_algebraMap D)

private theorem specializedBarAux_tmul (r : R) (x : integralForm D K₀) :
    specializedBarAux D hτ (r ⊗ₜ x) = τ r ⊗ₜ ψ₀ x := by
  rw [specializedBarAux, Algebra.TensorProduct.semilinearMapRingHom_tmul, RingHom.coe_coe]

include hτ₂ in
private theorem specializedBarAux_specializedBarAux (u : IntegralFormBaseChange D R) :
    specializedBarAux D hτ (specializedBarAux D hτ u) = u := by
  induction u using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, hu, hw]
  | tmul r x =>
    rw [specializedBarAux_tmul, specializedBarAux_tmul, hτ₂ r,
      integralFormLusztigBar_integralFormLusztigBar]

/-- **Lusztig's bar involution of `U_R`**, `r ⊗ x ↦ τ r ⊗ ψ x`, for an involution `τ` of the ring
`R` which maps the image of `v` to the image of `v⁻¹`. -/
def specializedLusztigBar : IntegralFormBaseChange D R ≃+* IntegralFormBaseChange D R where
  toFun := specializedBarAux D hτ
  invFun := specializedBarAux D hτ
  left_inv := specializedBarAux_specializedBarAux D hτ hτ₂
  right_inv := specializedBarAux_specializedBarAux D hτ hτ₂
  map_mul' := map_mul _
  map_add' := map_add _

/-- The bar involution of `U_R` sends `r ⊗ x` to `τ r ⊗ ψ x`, for the bar involution `ψ` of `U_A`,
formed with the automorphism `laurentFractionInvert ℤ ℚ(v)`. -/
@[simp]
theorem specializedLusztigBar_tmul (r : R) (x : integralForm D K₀) :
    specializedLusztigBar D hτ hτ₂ (r ⊗ₜ x) = τ r ⊗ₜ ψ₀ x :=
  specializedBarAux_tmul D hτ r x

/-- The formula `specializedLusztigBar_tmul` for any endomorphism `σ` of `ℚ(v)` with `σ v = v⁻¹`. It
is equal to `laurentFractionInvert ℤ ℚ(v)`. -/
theorem specializedLusztigBar_tmul_of_map_laurentParameter {σ : K₀ →+* K₀}
    (hσ : σ (laurentParameter K₀) = (laurentParameter K₀)⁻¹) (hσ₂ : Function.Involutive σ)
    (r : R) (x : integralForm D K₀) :
    specializedLusztigBar D hτ hτ₂ (r ⊗ₜ x) = τ r ⊗ₜ integralFormLusztigBar D hσ hσ₂ x := by
  obtain rfl := eq_laurentFractionInvert hσ
  exact specializedLusztigBar_tmul D hτ hτ₂ r x

private theorem specializedLusztigBar_one_tmul (x y : integralForm D K₀)
    (h : (ψ₀ x : QuantizedEnvelopingAlgebra D (laurentParameter K₀)) = y) :
    specializedLusztigBar D hτ hτ₂ (1 ⊗ₜ x) = 1 ⊗ₜ y := by
  rw [specializedLusztigBar_tmul, map_one, Subtype.ext h]

/-- On scalars, the bar involution of `U_R` is `τ`. -/
theorem specializedLusztigBar_algebraMap (r : R) :
    specializedLusztigBar D hτ hτ₂ (algebraMap R _ r) = algebraMap R _ (τ r) := by
  simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    specializedLusztigBar_tmul, map_one]

/-- The bar involution of `U_R` is semilinear along `τ`. -/
@[simp]
theorem specializedLusztigBar_smul (r : R) (u : IntegralFormBaseChange D R) :
    specializedLusztigBar D hτ hτ₂ (r • u) = τ r • specializedLusztigBar D hτ hτ₂ u := by
  refine (congrArg _ (Algebra.smul_def r u)).trans ?_
  rw [map_mul, specializedLusztigBar_algebraMap]
  exact (Algebra.smul_def _ _).symm

/-- Applying the bar involution of `U_R` twice gives the identity. -/
@[simp]
theorem specializedLusztigBar_specializedLusztigBar (u : IntegralFormBaseChange D R) :
    specializedLusztigBar D hτ hτ₂ (specializedLusztigBar D hτ hτ₂ u) = u :=
  specializedBarAux_specializedBarAux D hτ hτ₂ u

/-- The bar involution of `U_R` is its own inverse. -/
@[simp]
theorem specializedLusztigBar_symm :
    (specializedLusztigBar D hτ hτ₂).symm = specializedLusztigBar D hτ hτ₂ :=
  RingEquiv.ext fun u => (specializedLusztigBar D hτ hτ₂).symm_apply_eq.2 (by simp)

/-- The bar involution of `U_R` fixes `Eᵢ^(n)`. -/
@[simp]
theorem specializedLusztigBar_specializedDividedE (i : ι) (n : ℕ) :
    specializedLusztigBar D hτ hτ₂ (specializedDividedE D R i n) = specializedDividedE D R i n := by
  rw [specializedDividedE_def]
  exact specializedLusztigBar_one_tmul D hτ hτ₂ _ _ (by simp)

/-- The bar involution of `U_R` fixes `Fᵢ^(n)`. -/
@[simp]
theorem specializedLusztigBar_specializedDividedF (i : ι) (n : ℕ) :
    specializedLusztigBar D hτ hτ₂ (specializedDividedF D R i n) = specializedDividedF D R i n := by
  rw [specializedDividedF_def]
  exact specializedLusztigBar_one_tmul D hτ hτ₂ _ _ (by simp)

/-- The bar involution of `U_R` sends `K_y` to `K_(-y)`. -/
@[simp]
theorem specializedLusztigBar_specializedK (y : Y) :
    specializedLusztigBar D hτ hτ₂ (specializedK D R y) = specializedK D R (-y) := by
  rw [specializedK_def, specializedK_def]
  exact specializedLusztigBar_one_tmul D hτ hτ₂ _ _ (by simp)

/-- The bar involution of `U_R` fixes `[K_y; c choose n]`. -/
@[simp]
theorem specializedLusztigBar_specializedToralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    specializedLusztigBar D hτ hτ₂ (specializedToralBinomial D R y c n) =
      specializedToralBinomial D R y c n := by
  rw [specializedToralBinomial_def]
  refine specializedLusztigBar_one_tmul D hτ hτ₂ _ _ ?_
  rw [coe_integralFormLusztigBar]
  exact lusztigBar_toralBinomial D _ _ _
    (toRingHom_laurentFractionInvert_laurentParameter K₀) y c n

/-- The bar involution of `U_R` fixes `[Kᵢ; 0 choose n]`, formed with `vᵢ`. -/
@[simp]
theorem specializedLusztigBar_specializedSimpleToralBinomial (i : ι) (n : ℕ) :
    specializedLusztigBar D hτ hτ₂ (specializedSimpleToralBinomial D R i n) =
      specializedSimpleToralBinomial D R i n := by
  rw [specializedSimpleToralBinomial_def]
  exact specializedLusztigBar_one_tmul D hτ hτ₂ _ _ (by simp)

/-- The bar involution of `U_R` commutes with its Chevalley involution. -/
theorem specializedLusztigBar_specializedChevalleyInvolution (u : IntegralFormBaseChange D R) :
    specializedLusztigBar D hτ hτ₂ (specializedChevalleyInvolution D R u) =
      specializedChevalleyInvolution D R (specializedLusztigBar D hτ hτ₂ u) := by
  induction u using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, hu, hw]
  | tmul r x =>
    rw [specializedChevalleyInvolution_tmul, specializedLusztigBar_tmul, specializedLusztigBar_tmul,
      specializedChevalleyInvolution_tmul, integralFormLusztigBar_integralFormChevalleyInvolution]

/-- **Base change.** Let `S` be an `R`-algebra with an involution `τ'` that extends `τ`. The map
`U_R → U_S` commutes with the bar involutions. -/
theorem specializedMap_specializedLusztigBar {S : Type*} [CommRing S] [Algebra ℤ[T;T⁻¹] S]
    [Algebra R S] [IsScalarTower ℤ[T;T⁻¹] R S] {τ' : S →+* S}
    (hτ' : τ' (algebraMap ℤ[T;T⁻¹] S (T 1)) = algebraMap ℤ[T;T⁻¹] S (T (-1)))
    (hτ'₂ : Function.Involutive τ')
    (h : ∀ r, τ' (algebraMap R S r) = algebraMap R S (τ r)) (u : IntegralFormBaseChange D R) :
    specializedMap D R S (specializedLusztigBar D hτ hτ₂ u) =
      specializedLusztigBar D hτ' hτ'₂ (specializedMap D R S u) := by
  induction u using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, hu, hw]
  | tmul r x =>
    rw [specializedLusztigBar_tmul, specializedMap_tmul, specializedMap_tmul,
      specializedLusztigBar_tmul, h]

/-- The bar involution of `U_S` preserves the image of `U_R`, if the involution `τ'` of `S` maps the
image of `R` to itself. An involution of `R` is not needed. -/
theorem specializedLusztigBar_mem_range_specializedMap_iff {S : Type*} [CommRing S]
    [Algebra ℤ[T;T⁻¹] S] [Algebra R S] [IsScalarTower ℤ[T;T⁻¹] R S] {τ' : S →+* S}
    (hτ' : τ' (algebraMap ℤ[T;T⁻¹] S (T 1)) = algebraMap ℤ[T;T⁻¹] S (T (-1)))
    (hτ'₂ : Function.Involutive τ')
    (h : Set.MapsTo τ' (Set.range (algebraMap R S)) (Set.range (algebraMap R S)))
    {u : IntegralFormBaseChange D S} :
    specializedLusztigBar D hτ' hτ'₂ u ∈ (specializedMap D R S).range ↔
      u ∈ (specializedMap D R S).range := by
  have key (w : IntegralFormBaseChange D R) :
      specializedLusztigBar D hτ' hτ'₂ (specializedMap D R S w) ∈ (specializedMap D R S).range := by
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simpa only [map_add] using add_mem hw hw'
    | tmul r x =>
      obtain ⟨r', hr'⟩ := h ⟨r, rfl⟩
      exact (AlgHom.mem_range _).2 ⟨r' ⊗ₜ ψ₀ x, by
        rw [specializedMap_tmul, specializedMap_tmul, specializedLusztigBar_tmul, hr']⟩
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · obtain ⟨w, hw⟩ := (AlgHom.mem_range _).1 hu
    simpa only [hw, specializedLusztigBar_specializedLusztigBar] using key w
  · obtain ⟨w, rfl⟩ := (AlgHom.mem_range _).1 hu
    exact key w

end TauCeti.QuantizedEnvelopingAlgebra

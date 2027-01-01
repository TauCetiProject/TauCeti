/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ModifiedForm.BaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Quotient.Bar
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ModifiedForm.Module

/-!
# The bar involution on the modified form

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra with a ring involution `τ` which maps the image of `v`
to the image of `v⁻¹`, and let `ψ` be Lusztig's bar involution of the specialization `U_R` of the
integral form. This file defines the bar involution `u 1_μ ↦ ψ(u) 1_μ` of the modified form
`⨁_μ U_R 1_μ`, a ring automorphism which is semilinear along `τ`.

Let `M` and `N` be `U_R`-modules with weight gradings, and let `g : M → N` be additive with
`g (u m) = ψ(u) g m` for `u ∈ U_R`. Then `g (x m) = ψ(x) g m` for `x` in the modified form. For the
modified form itself, as a module, this is the multiplicativity of its bar involution.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.lusztigBar`: the bar involution.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.lusztigBar_idem`,
  `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.lusztigBar_specializedDividedE_smul_idem`,
  `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.lusztigBar_specializedDividedF_smul_idem`: it
  fixes the generators `1_μ`, `Eᵢ^(n) 1_μ` and `Fᵢ^(n) 1_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.map_act_lusztigBar`: compatibility of
  `g` with the actions of the modified form.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.map_lusztigBar`,
  `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.lusztigBar_mem_range_map_iff`: compatibility
  with base change. For `ℤ[v, v⁻¹] → ℚ(v)` the second says that the bar involution of the modified
  form over `ℚ(v)` preserves Lusztig's integral form of it.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 23.
-/

public section

open DirectSum LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] {τ : R →+* R}
  (hτ : τ (algebraMap ℤ[T;T⁻¹] R (T 1)) = algebraMap ℤ[T;T⁻¹] R (T (-1)))
  (hτ₂ : Function.Involutive τ)

/-! ### The underlying additive map -/

/-- The map `u 1_μ ↦ ψ(u) 1_μ`, on each summand. -/
private noncomputable def barAux : ModifiedForm D R →+ ModifiedForm D R :=
  (ModifiedForm.toDirectSum D R).symm.toAddEquiv.toAddMonoidHom.comp <|
    (DirectSum.map fun μ => (weightQuotientLusztigBar (D := D) hτ hτ₂ μ).toAddMonoidHom).comp
      (ModifiedForm.toDirectSum D R).toAddEquiv.toAddMonoidHom

omit [DecidableEq X] in
private theorem proj_barAux (x : ModifiedForm D R) (μ : X) :
    ModifiedForm.proj D R μ (barAux hτ hτ₂ x) =
      weightQuotientLusztigBar hτ hτ₂ μ (ModifiedForm.proj D R μ x) := by
  refine (ModifiedForm.proj_toDirectSum_symm _ μ).trans ?_
  refine (DirectSum.map_apply _ μ _).trans ?_
  exact congrArg (weightQuotientLusztigBar hτ hτ₂ μ) (ModifiedForm.toDirectSum_apply x μ)

private theorem barAux_smul (u : IntegralFormBaseChange D R) (x : ModifiedForm D R) :
    barAux hτ hτ₂ (u • x) = specializedLusztigBar D hτ hτ₂ u • barAux hτ hτ₂ x :=
  ModifiedForm.ext_proj fun μ => by
    rw [proj_barAux, (ModifiedForm.proj D R μ).map_smul, (ModifiedForm.proj D R μ).map_smul,
      (weightQuotientLusztigBar hτ hτ₂ μ).map_smulₛₗ, proj_barAux, RingHom.coe_coe]

private theorem barAux_idem (μ : X) :
    barAux hτ hτ₂ (ModifiedForm.idem D R μ) = ModifiedForm.idem D R μ :=
  ModifiedForm.ext_proj fun ν => by
    rw [proj_barAux, ModifiedForm.idem_def]
    rcases eq_or_ne μ ν with rfl | h
    · rw [ModifiedForm.proj_of_same, weightQuotientLusztigBar_weightGenerator]
    · rw [ModifiedForm.proj_of_ne h, map_zero]

omit [DecidableEq X] in
private theorem barAux_barAux (x : ModifiedForm D R) : barAux hτ hτ₂ (barAux hτ hτ₂ x) = x :=
  ModifiedForm.ext_proj fun μ => by
    rw [proj_barAux, proj_barAux, weightQuotientLusztigBar_weightQuotientLusztigBar]

/-- The map `u 1_μ ↦ ψ(u) 1_μ`, as a map which is semilinear along `ψ`. -/
private noncomputable def barSemilinear : ModifiedForm D R
    →ₛₗ[(specializedLusztigBar D hτ hτ₂ :
      IntegralFormBaseChange D R →+* IntegralFormBaseChange D R)]
      ModifiedForm D R where
  __ := barAux hτ hτ₂
  map_smul' := barAux_smul hτ hτ₂

section Action

variable {M N : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M] [AddCommGroup N] [Module R N]
  [Module (IntegralFormBaseChange D R) N] [IsScalarTower R (IntegralFormBaseChange D R) N]
  {G : InternalGrading R M X} {G' : InternalGrading R N X}

variable {hτ hτ₂} in
private theorem map_act_barAux (hG : IsWeightGrading D G) (hG' : IsWeightGrading D G')
    (g : M →ₛₗ[(specializedLusztigBar D hτ hτ₂ :
      IntegralFormBaseChange D R →+* IntegralFormBaseChange D R)] N) (m : M)
    (x : ModifiedForm D R) : g (hG.act m x) = hG'.act (g m) (barAux hτ hτ₂ x) :=
  hG.map_act_semilinear hG' g
    (fun μ _ hm => hG'.piece_eq μ ▸ g.map_mem_toralWeightSpace_lusztigBar (hG.piece_le μ hm))
    (fun u μ => by rw [barAux_smul, barAux_idem, RingHom.coe_coe]) m x

end Action

/-! ### The bar involution -/

namespace ModifiedForm

/-- **The bar involution of the modified form**, `u 1_μ ↦ ψ(u) 1_μ`, where `ψ` is Lusztig's bar
involution of `U_R` for an involution `τ` of the ring `R` which maps the image of `v` to the image
of `v⁻¹`. -/
noncomputable def lusztigBar : ModifiedForm D R ≃+* ModifiedForm D R where
  toFun := barAux hτ hτ₂
  invFun := barAux hτ hτ₂
  left_inv := barAux_barAux hτ hτ₂
  right_inv := barAux_barAux hτ hτ₂
  map_mul' x y := by
    rw [mul_def, mul_def]
    exact map_act_barAux (isWeightGrading_grading D R) (isWeightGrading_grading D R)
      (barSemilinear hτ hτ₂) y x
  map_add' := map_add _

/-- The bar involution of the modified form is semilinear along that of `U_R`. -/
@[simp]
theorem lusztigBar_smul (u : IntegralFormBaseChange D R) (x : ModifiedForm D R) :
    lusztigBar hτ hτ₂ (u • x) = specializedLusztigBar D hτ hτ₂ u • lusztigBar hτ hτ₂ x :=
  barAux_smul hτ hτ₂ u x

/-- The bar involution of the modified form is semilinear along `τ`. -/
@[simp]
theorem lusztigBar_base_smul (r : R) (x : ModifiedForm D R) :
    lusztigBar hτ hτ₂ (r • x) = τ r • lusztigBar hτ hτ₂ x := by
  rw [← algebraMap_smul (IntegralFormBaseChange D R) r x, lusztigBar_smul,
    specializedLusztigBar_algebraMap, algebraMap_smul]

/-- On each summand, the bar involution of the modified form is that of `U_R 1_μ`. -/
@[simp]
theorem proj_lusztigBar (x : ModifiedForm D R) (μ : X) :
    proj D R μ (lusztigBar hτ hτ₂ x) = weightQuotientLusztigBar hτ hτ₂ μ (proj D R μ x) :=
  proj_barAux hτ hτ₂ x μ

/-- The bar involution of the modified form fixes `1_μ`. -/
@[simp]
theorem lusztigBar_idem (μ : X) : lusztigBar hτ hτ₂ (idem D R μ) = idem D R μ :=
  barAux_idem hτ hτ₂ μ

/-- The bar involution of the modified form fixes `Eᵢ^(n) 1_μ`. -/
theorem lusztigBar_specializedDividedE_smul_idem (i : ι) (n : ℕ) (μ : X) :
    lusztigBar hτ hτ₂ (specializedDividedE D R i n • idem D R μ) =
      specializedDividedE D R i n • idem D R μ := by
  rw [lusztigBar_smul, specializedLusztigBar_specializedDividedE, lusztigBar_idem]

/-- The bar involution of the modified form fixes `Fᵢ^(n) 1_μ`. -/
theorem lusztigBar_specializedDividedF_smul_idem (i : ι) (n : ℕ) (μ : X) :
    lusztigBar hτ hτ₂ (specializedDividedF D R i n • idem D R μ) =
      specializedDividedF D R i n • idem D R μ := by
  rw [lusztigBar_smul, specializedLusztigBar_specializedDividedF, lusztigBar_idem]

/-- Applying the bar involution of the modified form twice gives the identity. -/
@[simp]
theorem lusztigBar_lusztigBar (x : ModifiedForm D R) :
    lusztigBar hτ hτ₂ (lusztigBar hτ hτ₂ x) = x := barAux_barAux hτ hτ₂ x

/-- The bar involution of the modified form is its own inverse. -/
@[simp]
theorem lusztigBar_symm : (lusztigBar hτ hτ₂ : ModifiedForm D R ≃+* _).symm = lusztigBar hτ hτ₂ :=
  RingEquiv.ext fun x => (lusztigBar hτ hτ₂).symm_apply_eq.2 (lusztigBar_lusztigBar hτ hτ₂ x).symm

/-- The bar involution of the modified form preserves left weights. -/
@[simp]
theorem lusztigBar_mem_grading_iff {ν : X} {x : ModifiedForm D R} :
    lusztigBar hτ hτ₂ x ∈ (grading D R).piece ν ↔ x ∈ (grading D R).piece ν := by
  rw [mem_grading_piece_iff_idem_mul, mem_grading_piece_iff_idem_mul]
  conv_lhs => rw [← lusztigBar_idem hτ hτ₂ ν, ← map_mul]
  exact (lusztigBar hτ hτ₂).injective.eq_iff

end ModifiedForm

variable {hτ hτ₂} in
/-- **Semilinear maps and the modified form.** Let `M` and `N` have weight gradings, and let
`g : M → N` be semilinear along the bar involution `ψ` of `U_R`. Then `g (x m) = ψ(x) g m` for `x`
in the modified form. -/
theorem IsWeightGrading.map_act_lusztigBar {M N : Type*} [AddCommGroup M] [Module R M]
    [Module (IntegralFormBaseChange D R) M] [IsScalarTower R (IntegralFormBaseChange D R) M]
    [AddCommGroup N] [Module R N] [Module (IntegralFormBaseChange D R) N]
    [IsScalarTower R (IntegralFormBaseChange D R) N] {G : InternalGrading R M X}
    {G' : InternalGrading R N X} (hG : IsWeightGrading D G) (hG' : IsWeightGrading D G')
    (g : M →ₛₗ[(specializedLusztigBar D hτ hτ₂ :
      IntegralFormBaseChange D R →+* IntegralFormBaseChange D R)] N) (m : M)
    (x : ModifiedForm D R) :
    g (hG.act m x) = hG'.act (g m) (ModifiedForm.lusztigBar hτ hτ₂ x) :=
  map_act_barAux hG hG' g m x

/-! ### Base change -/

namespace ModifiedForm

variable {S : Type*} [CommRing S] [Algebra ℤ[T;T⁻¹] S] [Algebra R S] [IsScalarTower ℤ[T;T⁻¹] R S]
  {τ' : S →+* S}
  (hτ' : τ' (algebraMap ℤ[T;T⁻¹] S (T 1)) = algebraMap ℤ[T;T⁻¹] S (T (-1)))
  (hτ'₂ : Function.Involutive τ') (h : ∀ r, τ' (algebraMap R S r) = algebraMap R S (τ r))
include h

/-- **Base change.** Let `S` be an `R`-algebra with an involution `τ'` that extends `τ`. The map
from the modified form over `R` to the modified form over `S` commutes with the bar involutions. -/
theorem map_lusztigBar (x : ModifiedForm D R) :
    map D R S (lusztigBar hτ hτ₂ x) = lusztigBar hτ' hτ'₂ (map D R S x) := by
  induction x using induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_idem μ u =>
    rw [lusztigBar_smul, lusztigBar_idem, map_smul_specialized, map_smul_specialized, map_idem,
      lusztigBar_smul, lusztigBar_idem,
      specializedMap_specializedLusztigBar D hτ hτ₂ hτ' hτ'₂ h]

include hτ hτ₂ in
/-- The bar involution of the modified form over `S` preserves the image of the modified form over
`R`, if the involution of `S` extends one of `R`. -/
theorem lusztigBar_mem_range_map_iff {x : ModifiedForm D S} :
    lusztigBar hτ' hτ'₂ x ∈ NonUnitalAlgHom.range (map D R S) ↔
      x ∈ NonUnitalAlgHom.range (map D R S) := by
  have key {x : ModifiedForm D S} (hx : x ∈ NonUnitalAlgHom.range (map D R S)) :
      lusztigBar hτ' hτ'₂ x ∈ NonUnitalAlgHom.range (map D R S) := by
    obtain ⟨y, rfl⟩ := (NonUnitalAlgHom.mem_range _).1 hx
    exact (NonUnitalAlgHom.mem_range _).2 ⟨_, map_lusztigBar hτ hτ₂ hτ' hτ'₂ h y⟩
  exact ⟨fun hx => lusztigBar_lusztigBar hτ' hτ'₂ x ▸ key hx, key⟩

end ModifiedForm

end TauCeti.QuantizedEnvelopingAlgebra

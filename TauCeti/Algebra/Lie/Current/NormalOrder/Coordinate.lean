/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.NormalOrder.Basic
public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.RingTheory.LaurentSeries.Substitution.Schwarzian

import TauCeti.RingTheory.HahnSeries.Addition
import TauCeti.RingTheory.LaurentSeries.Substitution.MonomialSum

/-!
# Coordinate changes of normally ordered quadratic modes

Let `Û` be the completed enveloping algebra of the residue central extension of an invariant
symmetric form `Φ` on a Lie algebra `L` over a field `K`, at the central value `a`. A formal
coordinate `φ` acts on `Û` by substituting `φ` for `t` in the currents. This file computes the
action on the normally ordered quadratic modes `:T:_n = ∑ᵢ :xᵢ yᵢ:_n` of a tensor `T = ∑ᵢ xᵢ ⊗ yᵢ`
with `∑ᵢ ⁅xᵢ, yᵢ⁆ = 0`, for example a Casimir tensor.

If normal ordering commuted with coordinate changes, `:T:_n` would transform like the vector field
`tⁿ⁺¹ ∂`. It does not, and the result is

`φ · :T:_n = ∑ₚ vₚ₊₁ :T:_p + a Φ(T) ∑_{n < m < 0} Res ((φᵐ)₊ d(φⁿ⁻ᵐ))`,

where `v ∂ = φⁿ⁺¹ / φ' ∂` is the pullback of `tⁿ⁺¹ ∂` along `φ`, `Φ(T) = ∑ᵢ Φ(xᵢ, yᵢ)` and `f₊` is
the part of a Laurent series `f` with nonnegative exponents. The series converges in `Û`, since
`:T:_p` tends to zero as `p → ∞`. This holds in every characteristic. If `2` and `3` are invertible
in `K`, the constant is `(a Φ(T) / 6) Res (v {φ, t} dt)`, where `{φ, t}` is the Schwarzian.

The proof works with the normally ordered product of two smeared currents,

`:x(f) y(g): = x(f₋) y(g) + y(g) x(f₊)`,

where `f₋` and `f₊` are the parts of the Laurent series `f` with negative and with nonnegative
exponents (`TauCeti.CurrentAlgebra.normalOrderedProduct`). It is bilinear in `f` and `g`. Modulo the
left ideal `I_N` it vanishes as soon as `f` or `g` has order at least `N`, so that modulo `I_N` only
finitely many monomials matter. It differs from the product `x(f) y(g)` by a current in `⁅x, y⁆` and
by the constant `a Φ(x, y) Res (f₊ dg)`. Hence a coordinate change preserves `:T(f, g):` up to the
change of the residue `Res (f₊ dg)`. Summed over the monomials `f = tᵐ`, `g = tⁿ⁻ᵐ`, these residues
give the constant above, and six times their sum is `Res (v {φ, t} dt)` if `2` is invertible
(`TauCeti.LaurentSeries.six_mul_sum_residuePairing_substAlgEquiv_single`).

## Main definitions

* `TauCeti.CurrentAlgebra.normalOrderedProduct`: the normally ordered product of smeared currents,
  summed over a tensor in `L ⊗ L`.

## Main results

* `TauCeti.CurrentAlgebra.normalOrderedProduct_single_single`: on monomials it is a summand of a
  normally ordered mode.
* `TauCeti.CurrentAlgebra.normalOrderedProduct_mem_orderLeftIdeal_left`,
  `TauCeti.CurrentAlgebra.normalOrderedProduct_mem_orderLeftIdeal_right`: it lies in `I_N` if one of
  the two series has order at least `N`.
* `TauCeti.CurrentAlgebra.lift_normalOrderedMode_mem_completedOrderLeftIdeal`: the modes `:T:_p`
  tend to zero.
* `TauCeti.CurrentAlgebra.coordinateEnvelopingAut_normalOrderedProduct`: the action of a coordinate
  change on the normally ordered product.
* `TauCeti.CurrentAlgebra.hasSum_coordinateCompletedEnvelopingAut_lift_normalOrderedMode`: the
  action on the modes, in every characteristic, with the constant as a finite sum of residues.
* `CurrentAlgebra.hasSum_coordinateCompletedEnvelopingAut_lift_normalOrderedMode_schwarzian`:
  the same with the constant in terms of the Schwarzian, when `2` and `3` are invertible.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.5.7, for the transformation of the
  Segal--Sugawara field under a change of coordinate.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §8.2.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open HahnSeries (single truncLT)
open TauCeti.LaurentSeries (lattice substAlgEquiv substFormEquiv)
open TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)

-- Match the coefficientwise scalar action in the current-algebra tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

section Product

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

local notation "UK" => CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a

local notation "J" => envelopingι (twoCocycleOfBilinear R L Φ hΦ hΦs) a

/-- **The normally ordered product of smeared currents.** For `T = x ⊗ y` and Laurent series `f` and
`g` it is `:x(f) y(g): = x(f₋) y(g) + y(g) x(f₊)`, where `x(f)` is the current generator of `f ⊗ x`
and `f₋`, `f₊` are the parts of `f` with negative and with nonnegative exponents. It is linear in
`T`, `f` and `g`. -/
def normalOrderedProduct : L ⊗[R] L →ₗ[R] R⸨X⸩ →ₗ[R] R⸨X⸩ →ₗ[R] UK :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y ↦ LinearMap.mk₂ R
      (fun f g ↦ J (truncLT 0 f ⊗ₜ x) * J (g ⊗ₜ y) + J (g ⊗ₜ y) * J ((f - truncLT 0 f) ⊗ₜ x))
      (fun f f' g ↦ by
        simp only [HahnSeries.truncLT_add, add_sub_add_comm, TensorProduct.add_tmul, map_add,
          add_mul, mul_add]
        abel)
      (fun r f g ↦ by
        simp only [HahnSeries.truncLT_smul, ← smul_sub, ← TensorProduct.smul_tmul', map_smul,
          smul_mul_assoc, mul_smul_comm, smul_add])
      (fun f g g' ↦ by
        simp only [TensorProduct.add_tmul, map_add, add_mul, mul_add]
        abel)
      (fun r f g ↦ by
        simp only [← TensorProduct.smul_tmul', map_smul, smul_mul_assoc, mul_smul_comm, smul_add]))
    (fun x x' y ↦ LinearMap.ext₂ fun f g ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, TensorProduct.tmul_add, map_add,
        add_mul, mul_add]
      abel)
    (fun r x y ↦ LinearMap.ext₂ fun f g ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, TensorProduct.tmul_smul, map_smul,
        smul_mul_assoc, mul_smul_comm, smul_add])
    (fun x y y' ↦ LinearMap.ext₂ fun f g ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, TensorProduct.tmul_add, map_add,
        add_mul, mul_add]
      abel)
    (fun r x y ↦ LinearMap.ext₂ fun f g ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, TensorProduct.tmul_smul, map_smul,
        smul_mul_assoc, mul_smul_comm, smul_add])

variable {Φ hΦ hΦs a}

/-- The normally ordered product for a pure tensor. -/
@[simp]
theorem normalOrderedProduct_tmul (x y : L) (f g : R⸨X⸩) :
    normalOrderedProduct Φ hΦ hΦs a (x ⊗ₜ y) f g =
      J (truncLT 0 f ⊗ₜ x) * J (g ⊗ₜ y) + J (g ⊗ₜ y) * J ((f - truncLT 0 f) ⊗ₜ x) := by
  simp [normalOrderedProduct]

/-- On the monomials `tⁱ` and `tʲ` the normally ordered product is the summand of index `i` of the
mode of degree `i + j`. -/
theorem normalOrderedProduct_single_single (T : L ⊗[R] L) (i j : ℤ) :
    normalOrderedProduct Φ hΦ hΦs a T (single i 1) (single j 1) =
      TensorProduct.lift (normalOrderedSummand Φ hΦ hΦs a 0 (i + j) i) T := by
  induction T using TensorProduct.inductionOn with
  | add T T' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul x y =>
    rw [normalOrderedProduct_tmul, TensorProduct.lift.tmul, normalOrderedSummand_apply,
      add_sub_cancel_left]
    split_ifs with hi
    · have h : truncLT 0 (single i (1 : R)) = single i 1 := by
        ext m
        by_cases hm : m = i <;> simp [hm, hi]
      rw [h, sub_self, TensorProduct.zero_tmul, map_zero, mul_zero, add_zero]
    · have h : truncLT 0 (single i (1 : R)) = 0 := by
        ext m
        by_cases hm : m = i <;> simp [hm, hi]
      rw [h, sub_zero, TensorProduct.zero_tmul, map_zero, zero_mul, zero_add]

/-- **Comparison with the product.** The normally ordered product `:x(f) y(g):` is `x(f) y(g)` minus
the commutator `[x(f₊), y(g)]`, which is the current of `f₊ g ⊗ ⁅x, y⁆` plus the constant `a Res (f₊
dg) Φ(x, y)`. -/
theorem normalOrderedProduct_tmul_eq (x y : L) (f g : R⸨X⸩) :
    normalOrderedProduct Φ hΦ hΦs a (x ⊗ₜ y) f g =
      J (f ⊗ₜ x) * J (g ⊗ₜ y) - J (((f - truncLT 0 f) * g) ⊗ₜ ⁅x, y⁆) -
        algebraMap R UK
          (a * (_root_.LaurentSeries.residuePairing R (f - truncLT 0 f) g * Φ x y)) := by
  have h := envelopingι_mul_sub_mul_residuePairing (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a)
    ((f - truncLT 0 f) ⊗ₜ[R] x) (g ⊗ₜ[R] y)
  rw [LieAlgebra.ExtendScalars.bracket_tmul, residuePairing_tmul] at h
  have hf : J (f ⊗ₜ x) = J (truncLT 0 f ⊗ₜ x) + J ((f - truncLT 0 f) ⊗ₜ x) := by
    rw [← map_add, ← TensorProduct.add_tmul, add_sub_cancel]
  rw [normalOrderedProduct_tmul, hf, add_mul, sub_sub, ← h]
  abel

/-- The normally ordered product lies in `I_N` if its first series has order at least `N`. -/
theorem normalOrderedProduct_mem_orderLeftIdeal_left (T : L ⊗[R] L) {f : R⸨X⸩} (g : R⸨X⸩) {N : ℕ}
    (hf : f ∈ lattice R R N) :
    normalOrderedProduct Φ hΦ hΦs a T f g ∈ orderLeftIdeal Φ hΦ hΦs a N := by
  have h := LaurentSeries.truncLT_eq_zero_of_mem_lattice
    (LaurentSeries.lattice_antitone N.cast_nonneg hf)
  induction T using TensorProduct.inductionOn with
  | add T T' h h' =>
    simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ h h'
  | tmul x y =>
    rw [normalOrderedProduct_tmul, h, sub_zero, TensorProduct.zero_tmul, map_zero, zero_mul,
      zero_add]
    exact Submodule.smul_mem _ _ (envelopingι_mem_orderLeftIdeal
      (tmul_mem_orderSubmodule R L N (LaurentSeries.mem_lattice_iff_le_orderTop.1 hf) x))

/-- The normally ordered product lies in `I_N` if its second series has order at least `N`. -/
theorem normalOrderedProduct_mem_orderLeftIdeal_right (T : L ⊗[R] L) (f : R⸨X⸩) {g : R⸨X⸩} {N : ℕ}
    (hg : g ∈ lattice R R N) :
    normalOrderedProduct Φ hΦ hΦs a T f g ∈ orderLeftIdeal Φ hΦ hΦs a N := by
  have h0 := _root_.LaurentSeries.residuePairing_eq_zero_of_mem_lattice R
    (LaurentSeries.sub_truncLT_mem_lattice f 0) (LaurentSeries.lattice_antitone N.cast_nonneg hg)
  have hfg := LaurentSeries.mul_mem_lattice (LaurentSeries.sub_truncLT_mem_lattice f 0) hg
  rw [zero_add] at hfg
  induction T using TensorProduct.inductionOn with
  | add T T' h h' =>
    simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ h h'
  | tmul x y =>
    rw [normalOrderedProduct_tmul_eq, h0, zero_mul, mul_zero, map_zero, sub_zero]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (envelopingι_mem_orderLeftIdeal
        (tmul_mem_orderSubmodule R L N (LaurentSeries.mem_lattice_iff_le_orderTop.1 hg) y)))
      (envelopingι_mem_orderLeftIdeal
        (tmul_mem_orderSubmodule R L N (LaurentSeries.mem_lattice_iff_le_orderTop.1 hfg) _))

/-- Modulo `I_N`, the normally ordered product is a finite sum over the monomials of `g`. -/
private theorem normalOrderedProduct_sub_sum_right_mem (T : L ⊗[R] L) (f : R⸨X⸩) {g : R⸨X⸩}
    {M N' : ℤ} {N : ℕ} (hg : g ∈ lattice R R M) (hN : N ≤ N') :
    normalOrderedProduct Φ hΦ hΦs a T f g -
        ∑ j ∈ Finset.Ico M N', g.coeff j • normalOrderedProduct Φ hΦ hΦs a T f (single j 1) ∈
      orderLeftIdeal Φ hΦ hΦs a N := by
  have h := normalOrderedProduct_mem_orderLeftIdeal_right (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)
    (a := a) T f
    (LaurentSeries.lattice_antitone hN (LaurentSeries.sub_sum_single_mem_lattice hg N'))
  simpa only [map_sub, map_sum, ← map_smul, ← hahnSeries_single_smul, smul_eq_mul, mul_one] using h

/-- Modulo `I_N`, the normally ordered product is a finite sum over the monomials of `f`. -/
private theorem normalOrderedProduct_sub_sum_left_mem (T : L ⊗[R] L) {f : R⸨X⸩} (g : R⸨X⸩)
    {M : ℤ} {N : ℕ} (hf : f ∈ lattice R R M) :
    normalOrderedProduct Φ hΦ hΦs a T f g -
        ∑ i ∈ Finset.Ico M N, f.coeff i • normalOrderedProduct Φ hΦ hΦs a T (single i 1) g ∈
      orderLeftIdeal Φ hΦ hΦs a N := by
  have h := normalOrderedProduct_mem_orderLeftIdeal_left (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)
    (a := a) T g (LaurentSeries.sub_sum_single_mem_lattice hf N)
  have hs (i : ℤ) : f.coeff i • normalOrderedProduct Φ hΦ hΦs a T (single i 1) g =
      normalOrderedProduct Φ hΦ hΦs a T (single i (f.coeff i)) g := by
    rw [← LinearMap.smul_apply, ← map_smul, ← hahnSeries_single_smul, smul_eq_mul, mul_one]
  simpa only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, hs] using h

local notation "π" => ModuleTower.quotientsπ _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a)

/-- Modulo `I_N`, the mode `:T:_p` is the sum of the normally ordered products of the monomials `tᵐ`
and `tᵖ⁻ᵐ` over `M ≤ m < N`, for any lower bound `M ≤ p + 1 - N`. -/
private theorem limπ_lift_normalOrderedMode (T : L ⊗[R] L) (p : ℤ) (N : ℕ) {M : ℤ}
    (hM : M ≤ p + 1 - N) :
    (orderQuotientTower Φ hΦ hΦs a).limπ N
        (TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a p) T) =
      π N (∑ m ∈ Finset.Ico M N,
        normalOrderedProduct Φ hΦ hΦs a T (single m 1) (single (p - m) 1)) := by
  have h : (orderQuotientTower Φ hΦ hΦs a).limπ N
        (TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a p) T) =
      π N (∑ m ∈ Finset.Ico (min (p + 1 - N) 0) N,
        normalOrderedProduct Φ hΦ hΦs a T (single m 1) (single (p - m) 1)) := by
    simp only [normalOrderedProduct_single_single, add_sub_cancel]
    induction T using TensorProduct.inductionOn with
    | add T T' h h' => simp only [map_add, h, h', Finset.sum_add_distrib]
    | tmul x y => simp only [TensorProduct.lift.tmul, limπ_normalOrderedMode]
  -- Terms below the window `[p + 1 - N, N)` vanish modulo `I_N`.
  have hwin {M' : ℤ} (hM' : M' ≤ p + 1 - N) :
      ∑ m ∈ Finset.Ico M' N,
          π N (normalOrderedProduct Φ hΦ hΦs a T (single m 1) (single (p - m) 1)) =
        ∑ m ∈ Finset.Ico (p + 1 - N) N,
          π N (normalOrderedProduct Φ hΦ hΦs a T (single m 1) (single (p - m) 1)) := by
    refine (Finset.sum_subset (Finset.Ico_subset_Ico_left hM') fun m hm hm' ↦ ?_).symm
    rw [Finset.mem_Ico] at hm hm'
    exact (ModuleTower.quotientsπ_eq_zero_iff ..).2 (normalOrderedProduct_mem_orderLeftIdeal_right
      T _ (LaurentSeries.single_mem_lattice (by omega) 1))
  rw [h, map_sum, map_sum, hwin (min_le_left _ _), hwin hM]

/-- **The normally ordered modes tend to zero.** A combination of modes of degree at least `2 N -
1`, summed over a tensor `T`, lies in the closure of `I_N`. -/
theorem lift_normalOrderedMode_mem_completedOrderLeftIdeal (T : L ⊗[R] L) {p : ℤ} {N : ℕ}
    (hp : 2 * N ≤ p + 1) :
    TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a p) T ∈
      completedOrderLeftIdeal Φ hΦ hΦs a N := by
  rw [mem_completedOrderLeftIdeal, limπ_lift_normalOrderedMode T p N le_rfl,
    Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, map_zero]

end Product

section Aut

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

local notation "UK" => CentralQuotient K (centralElement (twoCocycleOfBilinear K L Φ hΦ hΦs)) a

local notation "J" => envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a

local notation "ρ" => _root_.LaurentSeries.residuePairing K

/-- The action of a coordinate change on the normally ordered product, for an arbitrary tensor `T`.
The middle term is the current with coefficient the bracket of `T`. -/
private theorem coordinateEnvelopingAut_normalOrderedProduct_aux (φ : FormalCoordinate K)
    (T : L ⊗[K] L) (f g : K⸨X⸩) :
    coordinateEnvelopingAut Φ hΦ hΦs a φ.substAlgEquiv (normalOrderedProduct Φ hΦ hΦs a T f g) =
      normalOrderedProduct Φ hΦ hΦs a T (substAlgEquiv φ f) (substAlgEquiv φ g) +
        J (((substAlgEquiv φ f - truncLT 0 (substAlgEquiv φ f)) * substAlgEquiv φ g -
          substAlgEquiv φ ((f - truncLT 0 f) * g)) ⊗ₜ LieModule.toModuleHom K L L T) +
        algebraMap K UK (a * ((ρ (substAlgEquiv φ f - truncLT 0 (substAlgEquiv φ f))
          (substAlgEquiv φ g) - ρ (f - truncLT 0 f) g) * TensorProduct.lift Φ T)) := by
  induction T using TensorProduct.inductionOn with
  | add T T' h h' =>
    simp only [map_add, LinearMap.add_apply, h, h', TensorProduct.tmul_add, mul_add]
    abel
  | tmul x y =>
    simp only [normalOrderedProduct_tmul_eq, map_sub, map_mul, AlgEquiv.commutes,
      coordinateEnvelopingAut_envelopingι, substLieEquiv_tmul, LieModule.toModuleHom_apply,
      TensorProduct.lift.tmul, TensorProduct.sub_tmul, sub_mul, mul_sub,
      FormalCoordinate.ofAlgEquiv_substAlgEquiv, LinearMap.sub_apply,
      LaurentSeries.residuePairing_substAlgEquiv, sub_sub_sub_cancel_left]
    abel

/-- **Coordinate changes of the normally ordered product.** Let the bracket of `T` be zero. The
coordinate change along `φ` substitutes `φ` in both series of `:T(f, g):`, and adds the constant
`a Φ(T) (Res (f(φ)₊ dg(φ)) - Res (f₊ dg))`. -/
theorem coordinateEnvelopingAut_normalOrderedProduct (φ : FormalCoordinate K) {T : L ⊗[K] L}
    (hT : LieModule.toModuleHom K L L T = 0) (f g : K⸨X⸩) :
    coordinateEnvelopingAut Φ hΦ hΦs a φ.substAlgEquiv (normalOrderedProduct Φ hΦ hΦs a T f g) =
      normalOrderedProduct Φ hΦ hΦs a T (substAlgEquiv φ f) (substAlgEquiv φ g) +
        algebraMap K UK (a * ((ρ (substAlgEquiv φ f - truncLT 0 (substAlgEquiv φ f))
          (substAlgEquiv φ g) - ρ (f - truncLT 0 f) g) * TensorProduct.lift Φ T)) := by
  rw [coordinateEnvelopingAut_normalOrderedProduct_aux, hT, TensorProduct.tmul_zero, map_zero,
    add_zero]

/-- The changes of the residues `Res ((tᵐ)₊ d(tⁿ⁻ᵐ))`, summed over `n + 1 - N ≤ m < N`. Only the
terms with `n < m < 0` contribute, so that the sum does not depend on `N`. -/
private theorem sum_residuePairing_sub (φ : FormalCoordinate K) (n : ℤ) (N : ℕ) :
    ∑ m ∈ Finset.Ico (n + 1 - N) N,
        (ρ (substAlgEquiv φ (single m 1) - truncLT 0 (substAlgEquiv φ (single m 1)))
          (substAlgEquiv φ (single (n - m) 1)) -
          ρ (single m 1 - truncLT 0 (single m 1)) (single (n - m) 1)) =
      ∑ m ∈ Finset.Ico (n + 1) 0,
        ρ (substAlgEquiv φ (single m 1) - truncLT 0 (substAlgEquiv φ (single m 1)))
          (substAlgEquiv φ (single (n - m) 1)) := by
  have hmem {k : ℤ} (hk : 0 ≤ k) : single k (1 : K) ∈ lattice K K 0 :=
    LaurentSeries.single_mem_lattice hk 1
  have hneg {m : ℤ} (hm : m < 0) : single m (1 : K) - truncLT 0 (single m 1) = 0 := by
    ext k
    by_cases hk : k = m <;> simp [hk, hm]
  symm
  refine (Finset.sum_congr rfl fun m hm ↦ ?_).trans
    (Finset.sum_subset (Finset.Ico_subset_Ico (by omega) N.cast_nonneg) fun m _ hm' ↦ ?_)
  · rw [hneg (Finset.mem_Ico.1 hm).2, map_zero, LinearMap.zero_apply, sub_zero]
  · rcases lt_or_ge m 0 with h0 | h0
    · -- Here `m ≤ n`, so the second factor has no pole.
      rw [Finset.mem_Ico] at hm'
      rw [hneg h0, map_zero, LinearMap.zero_apply, sub_zero]
      exact _root_.LaurentSeries.residuePairing_eq_zero_of_mem_lattice K
        (LaurentSeries.sub_truncLT_mem_lattice _ 0)
        ((LaurentSeries.substAlgEquiv_mem_lattice_iff φ).2 (hmem (by omega)))
    · -- Here the first factor has no pole, and the pairing is invariant under substitution.
      rw [LaurentSeries.truncLT_eq_zero_of_mem_lattice (hmem h0),
        LaurentSeries.truncLT_eq_zero_of_mem_lattice
          ((LaurentSeries.substAlgEquiv_mem_lattice_iff φ).2 (hmem h0)), sub_zero, sub_zero,
        LaurentSeries.residuePairing_substAlgEquiv, sub_self]

/-- Modulo `I_N`, the sum over `m` of the normally ordered products of `φᵐ` and `φⁿ⁻ᵐ`, expanded in
monomials, has coefficients those of the pullback of the vector field `tⁿ⁺¹ ∂`. -/
private theorem sum_normalOrderedProduct_substAlgEquiv_sub_mem (φ : FormalCoordinate K)
    (T : L ⊗[K] L) (n : ℤ) (N : ℕ) :
    ∑ m ∈ Finset.Ico (n + 1 - N : ℤ) N, normalOrderedProduct Φ hΦ hΦs a T
          (substAlgEquiv φ (single m 1)) (substAlgEquiv φ (single (n - m) 1)) -
        ∑ i ∈ Finset.Ico (n + 1 - N : ℤ) N, ∑ j ∈ Finset.Ico (n + 1 - N : ℤ) N,
          (substFormEquiv (-1) φ (single (n + 1) 1)).coeff (i + j + 1) •
            normalOrderedProduct Φ hΦ hΦs a T (single i 1) (single j 1) ∈
      orderLeftIdeal Φ hΦ hΦs a N := by
  set lo : ℤ := n + 1 - N
  have hmem {k : ℤ} (hk : lo ≤ k) : substAlgEquiv φ (single k 1) ∈ lattice K K lo :=
    (LaurentSeries.substAlgEquiv_mem_lattice_iff φ).2 (LaurentSeries.single_mem_lattice hk 1)
  have hexp (m : ℤ) (hm : m ∈ Finset.Ico lo N) : normalOrderedProduct Φ hΦ hΦs a T
        (substAlgEquiv φ (single m 1)) (substAlgEquiv φ (single (n - m) 1)) -
      ∑ i ∈ Finset.Ico lo N, ∑ j ∈ Finset.Ico lo N,
        ((substAlgEquiv φ (single m 1)).coeff i * (substAlgEquiv φ (single (n - m) 1)).coeff j) •
          normalOrderedProduct Φ hΦ hΦs a T (single i 1) (single j 1) ∈
      orderLeftIdeal Φ hΦ hΦs a N := by
    rw [Finset.mem_Ico] at hm
    have h := Submodule.add_mem _
      (normalOrderedProduct_sub_sum_left_mem (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) T
        (substAlgEquiv φ (single (n - m) 1)) (N := N) (hmem hm.1))
      (Submodule.sum_mem _ fun i (_ : i ∈ Finset.Ico lo N) ↦ Submodule.smul_of_tower_mem _
        ((substAlgEquiv φ (single m 1)).coeff i)
        (normalOrderedProduct_sub_sum_right_mem T (single i 1) (hmem (k := n - m) (by omega))
          le_rfl))
    simpa only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul,
      sub_add_sub_cancel] using h
  have h := Submodule.sum_mem _ hexp
  rw [Finset.sum_sub_distrib] at h
  convert h using 2
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hi hj
  rw [← Finset.sum_smul, ← LaurentSeries.sum_coeff_mul_coeff_substAlgEquiv_single]
  congr 1
  refine (Finset.sum_subset (fun m hm ↦ ?_) fun m _ hm ↦ ?_).symm
  · rw [Finset.mem_Icc] at hm
    rw [Finset.mem_Ico]
    omega
  · -- The coefficients vanish outside `n - j ≤ m ≤ i`, since `φᵐ` has order `m`.
    have h0 {k l : ℤ} (hkl : l < k) : (substAlgEquiv φ (single k 1)).coeff l = 0 :=
      LaurentSeries.mem_lattice_iff.1 ((LaurentSeries.substAlgEquiv_mem_lattice_iff φ).2
        (LaurentSeries.single_mem_lattice le_rfl 1)) l hkl
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with hm | hm
    · rw [h0 (show j < n - m by omega), mul_zero]
    · rw [h0 hm, zero_mul]

/-- Modulo `I_N`, the series `∑ₚ vₚ₊₁ :T:_p`, expanded in monomials `tⁱ` and `tʲ`, has the
coefficients `v_{i + j + 1}`. -/
private theorem sum_smul_normalOrderedProduct_sub_mem {v : K⸨X⸩}
    (T : L ⊗[K] L) (n : ℤ) (N : ℕ) (hv : v ∈ lattice K K (n + 1)) :
    ∑ p ∈ Finset.Ico n (2 * N), ∑ m ∈ Finset.Ico (n + 1 - N : ℤ) N,
          v.coeff (p + 1) • normalOrderedProduct Φ hΦ hΦs a T (single m 1) (single (p - m) 1) -
        ∑ i ∈ Finset.Ico (n + 1 - N : ℤ) N, ∑ j ∈ Finset.Ico (n + 1 - N : ℤ) N,
          v.coeff (i + j + 1) •
            normalOrderedProduct Φ hΦ hΦs a T (single i 1) (single j 1) ∈
      orderLeftIdeal Φ hΦ hΦs a N := by
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  -- Both inner sums are truncations of the expansion of the product of `tᵐ` with `t⁻ᵐ⁻¹ v`.
  let w : K⸨X⸩ := single (-m - 1) 1 * v
  have hcoeff (j : ℤ) : w.coeff j = v.coeff (m + j + 1) := by
    rw [HahnSeries.coeff_single_mul, one_mul]
    congr 1
    ring
  have hw : w ∈ lattice K K (n - m) := LaurentSeries.mem_lattice_iff.2 fun j hj ↦ by
    rw [hcoeff, LaurentSeries.mem_lattice_iff.1 hv _ (by omega)]
  have h₁ := normalOrderedProduct_sub_sum_right_mem (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) T
    (single m 1) hw (show (N : ℤ) ≤ 2 * N - m by omega)
  have h₂ := normalOrderedProduct_sub_sum_right_mem (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) T
    (single m 1) (LaurentSeries.lattice_antitone (show n + 1 - (N : ℤ) ≤ n - m by omega) hw)
    (le_refl (N : ℤ))
  convert Submodule.sub_mem _ h₂ h₁ using 1
  rw [sub_sub_sub_cancel_left]
  congr 1
  · refine Finset.sum_nbij' (· - m) (· + m) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Finset.mem_Ico, sub_add_cancel, add_sub_cancel_right, implies_true]
    · omega
    · omega
    · intro p _
      rw [hcoeff, add_sub_cancel]
  · simp only [hcoeff]

local notation "π" => ModuleTower.quotientsπ _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a)

/-- The coordinates of a scalar multiple of a combination of modes. -/
private theorem limπ_smul_lift_normalOrderedMode (T : L ⊗[K] L) (c : K) (p : ℤ) (N : ℕ) {M : ℤ}
    (hM : M ≤ p + 1 - N) :
    (orderQuotientTower Φ hΦ hΦs a).limπ N
        (c • TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a p) T) =
      π N (∑ m ∈ Finset.Ico M N,
        c • normalOrderedProduct Φ hΦ hΦs a T (single m 1) (single (p - m) 1)) := by
  rw [← map_smul, limπ_lift_normalOrderedMode _ p N hM]
  simp only [map_smul, LinearMap.smul_apply]

/-- If `v` has order at least `n + 1`, then the `p`-th term of the series `∑ₚ v_{p + 1} :T:_p` lies
in `I_N` unless `n ≤ p < 2 N`. -/
private theorem limπ_coeff_smul_eq_zero (T : L ⊗[K] L) {v : K⸨X⸩} {n : ℤ}
    (hv : v ∈ lattice K K (n + 1)) (N : ℕ) (p : ℤ) (hp : p ∉ Finset.Ico n (2 * N)) :
    (orderQuotientTower Φ hΦ hΦs a).limπ N
      (v.coeff (p + 1) • TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a p) T) = 0 := by
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hp
  rcases hp with hp | hp
  · rw [LaurentSeries.mem_lattice_iff.1 hv _ (by omega), zero_smul, map_zero]
  · rw [limπ_smul_lift_normalOrderedMode _ _ p N le_rfl,
      Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, map_zero]

/-- **Coordinate changes of normally ordered modes.** Let the bracket of `T` be zero, and let `v` be
the pullback `φⁿ⁺¹ / φ'` of the vector field `tⁿ⁺¹ ∂` along `φ`. The series `∑ₚ vₚ₊₁ :T:_p`
converges in `Û`, and the coordinate change along `φ` sends `:T:_n` to its sum plus the constant `a
Φ(T) ∑ₘ Res ((φᵐ)₊ d(φⁿ⁻ᵐ))`, where the sum is over `n < m < 0`. This holds in every characteristic.
-/
theorem hasSum_coordinateCompletedEnvelopingAut_lift_normalOrderedMode (φ : FormalCoordinate K)
    {T : L ⊗[K] L} (hT : LieModule.toModuleHom K L L T = 0) (n : ℤ) :
    HasSum (fun p : ℤ ↦ (substFormEquiv (-1) φ (single (n + 1) 1)).coeff (p + 1) •
        TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a p) T)
      (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ.substAlgEquiv
          (TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a n) T) -
        algebraMap K (CompletedEnveloping Φ hΦ hΦs a) (a * TensorProduct.lift Φ T *
          ∑ m ∈ Finset.Ico (n + 1) 0,
            ρ (substAlgEquiv φ (single m 1) - truncLT 0 (substAlgEquiv φ (single m 1)))
              (substAlgEquiv φ (single (n - m) 1)))) := by
  have hv : substFormEquiv (-1) φ (single (n + 1) 1) ∈ lattice K K (n + 1) :=
    (LaurentSeries.substFormEquiv_mem_lattice_iff _ φ).2
      (LaurentSeries.single_mem_lattice le_rfl 1)
  have hsum : Summable fun p : ℤ ↦ (substFormEquiv (-1) φ (single (n + 1) 1)).coeff (p + 1) •
      TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a p) T := by
    refine (ModuleTower.summable_iff_forall_eventually_limπ_eq_zero _ _).2 fun N ↦ ?_
    refine Filter.eventually_cofinite.2 <|
      (Finset.Ico n (2 * N : ℤ)).finite_toSet.subset fun p hp ↦ ?_
    by_contra h
    exact hp (limπ_coeff_smul_eq_zero T hv N p h)
  convert hsum.hasSum using 1
  -- Compare the coordinates in `U / I_N`.
  refine ModuleTower.lim_ext _ fun N ↦ ?_
  have halg (r : K) : (orderQuotientTower Φ hΦ hΦs a).limπ N
      (algebraMap K (CompletedEnveloping Φ hΦ hΦs a) r) = π N (algebraMap K UK r) := by
    rw [← limπ_toCompletedEnveloping, AlgHom.commutes]
  rw [ModuleTower.limπ_tsum_eq_sum _ hsum N _ (limπ_coeff_smul_eq_zero T hv N), map_sub,
    limπ_coordinateCompletedEnvelopingAut _ (limπ_lift_normalOrderedMode T n N le_rfl).symm,
    Finset.sum_congr rfl fun p hp ↦ limπ_smul_lift_normalOrderedMode T _ p N
      (show n + 1 - (N : ℤ) ≤ p + 1 - N by have := (Finset.mem_Ico.1 hp).1; omega), ← map_sum,
    halg, ← map_sub, map_sum]
  simp only [coordinateEnvelopingAut_normalOrderedProduct φ hT]
  rw [Finset.sum_add_distrib, ← map_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_residuePairing_sub, mul_comm (∑ _ ∈ _, _), ← mul_assoc, add_sub_cancel_right]
  refine (ModuleTower.quotientsπ_eq_quotientsπ_iff ..).2 ?_
  have h := Submodule.sub_mem _
    (sum_normalOrderedProduct_substAlgEquiv_sub_mem (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a)
      φ T n N)
    (sum_smul_normalOrderedProduct_sub_mem (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) T n N hv)
  rwa [sub_sub_sub_cancel_right] at h

/-- **The Schwarzian in the coordinate change of normally ordered modes.** If `2` and `3` are
invertible, the constant in
`TauCeti.CurrentAlgebra.hasSum_coordinateCompletedEnvelopingAut_lift_normalOrderedMode` is
`(a Φ(T) / 6) Res (v {φ, t} dt)`, where `v ∂` is the pullback of the vector field `tⁿ⁺¹ ∂` and
`{φ, t}` is the Schwarzian of `φ`. -/
theorem hasSum_coordinateCompletedEnvelopingAut_lift_normalOrderedMode_schwarzian
    [Invertible (2 : K)] (h3 : (3 : K) ≠ 0) (φ : FormalCoordinate K)
    {T : L ⊗[K] L} (hT : LieModule.toModuleHom K L L T = 0) (n : ℤ) :
    HasSum (fun p : ℤ ↦ (substFormEquiv (-1) φ (single (n + 1) 1)).coeff (p + 1) •
        TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a p) T)
      (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ.substAlgEquiv
          (TensorProduct.lift (normalOrderedMode Φ hΦ hΦs a n) T) -
        algebraMap K (CompletedEnveloping Φ hΦ hΦs a) (a * TensorProduct.lift Φ T / 6 *
          (substFormEquiv (-1) φ (single (n + 1) 1) * φ.schwarzian).coeff (-1))) := by
  have h6 : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by norm_num]
    exact mul_ne_zero (Invertible.ne_zero 2) h3
  convert hasSum_coordinateCompletedEnvelopingAut_lift_normalOrderedMode φ hT n using 3
  rw [← LaurentSeries.six_mul_sum_residuePairing_substAlgEquiv_single, ← mul_assoc,
    div_mul_cancel₀ _ h6]

end Aut

end TauCeti.CurrentAlgebra

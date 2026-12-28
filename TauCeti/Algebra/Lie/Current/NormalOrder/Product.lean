/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.NormalOrder.Basic
public import TauCeti.RingTheory.LaurentSeries.Lattice

import TauCeti.RingTheory.HahnSeries.Addition

/-!
# The normally ordered product of smeared currents

Let `U` be the enveloping algebra of the residue central extension of an invariant symmetric form
`Φ` on a Lie algebra `L` over a commutative ring `R`, at the central value `a`. For `x, y ∈ L` and
Laurent series `f, g` this file defines the normally ordered product of two smeared currents,

`:x(f) y(g): = x(f₋) y(g) + y(g) x(f₊)`,

where `f₋` and `f₊` are the parts of the Laurent series `f` with negative and with nonnegative
exponents. It is bilinear in `f` and `g`, and it is summed over a tensor `T` in `L ⊗ L`. On the
monomials `tᵐ` and `tᵖ⁻ᵐ` it is the summand of index `m` of the normally ordered mode `:T:_p`.

Modulo the left ideal `I_N` the product vanishes as soon as `f` or `g` has order at least `N`, so
that modulo `I_N` only finitely many monomials matter. It follows that the modes `:T:_p` tend to
zero in the completed enveloping algebra as `p → ∞`.

## Main definitions

* `TauCeti.CurrentAlgebra.normalOrderedProduct`: the normally ordered product of smeared currents,
  summed over a tensor in `L ⊗ L`.

## Main results

* `TauCeti.CurrentAlgebra.normalOrderedProduct_single_single`: on monomials it is a summand of a
  normally ordered mode.
* `TauCeti.CurrentAlgebra.normalOrderedProduct_tmul_eq`: comparison with the product `x(f) y(g)`.
* `TauCeti.CurrentAlgebra.normalOrderedProduct_mem_orderLeftIdeal_left`,
  `TauCeti.CurrentAlgebra.normalOrderedProduct_mem_orderLeftIdeal_right`: it lies in `I_N` if one of
  the two series has order at least `N`.
* `TauCeti.CurrentAlgebra.normalOrderedProduct_sub_sum_mem_orderLeftIdeal_left`,
  `TauCeti.CurrentAlgebra.normalOrderedProduct_sub_sum_mem_orderLeftIdeal_right`: modulo `I_N` it is
  a finite sum over the monomials of one of the two series.
* `TauCeti.CurrentAlgebra.limπ_lift_normalOrderedMode`: modulo `I_N` a mode is a finite sum of
  normally ordered products of monomials.
* `TauCeti.CurrentAlgebra.lift_normalOrderedMode_mem_completedOrderLeftIdeal`: the modes `:T:_p`
  tend to zero.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §2.2, for the normally
  ordered product.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open HahnSeries (single truncLT)
open TauCeti.LaurentSeries (lattice)
open TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)

-- Match the coefficientwise scalar action in the current-algebra tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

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
    · rw [HahnSeries.truncLT_single_of_lt hi, sub_self, TensorProduct.zero_tmul,
        map_zero, mul_zero, add_zero]
    · rw [LaurentSeries.truncLT_eq_zero_of_mem_lattice (R := R)
          (LaurentSeries.single_mem_lattice (not_lt.1 hi) 1), sub_zero, TensorProduct.zero_tmul,
        map_zero, zero_mul, zero_add]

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
    (LaurentSeries.sub_truncLT_mem_lattice 0 f) (LaurentSeries.lattice_antitone N.cast_nonneg hg)
  have hfg := LaurentSeries.mul_mem_lattice (LaurentSeries.sub_truncLT_mem_lattice 0 f) hg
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

/-- Modulo `I_N`, the normally ordered product is a finite sum over the monomials of `g`: those of
exponent `M ≤ j < N'`, if `g` has order at least `M` and `N ≤ N'`. -/
theorem normalOrderedProduct_sub_sum_mem_orderLeftIdeal_right (T : L ⊗[R] L) (f : R⸨X⸩) {g : R⸨X⸩}
    {M N' : ℤ} {N : ℕ} (hg : g ∈ lattice R R M) (hN : N ≤ N') :
    normalOrderedProduct Φ hΦ hΦs a T f g -
        ∑ j ∈ Finset.Ico M N', g.coeff j • normalOrderedProduct Φ hΦ hΦs a T f (single j 1) ∈
      orderLeftIdeal Φ hΦ hΦs a N := by
  have h := normalOrderedProduct_mem_orderLeftIdeal_right (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)
    (a := a) T f
    (LaurentSeries.lattice_antitone hN (LaurentSeries.sub_sum_single_mem_lattice hg N'))
  simpa only [map_sub, map_sum, ← map_smul, ← hahnSeries_single_smul, smul_eq_mul, mul_one] using h

/-- Modulo `I_N`, the normally ordered product is a finite sum over the monomials of `f`: those of
exponent `M ≤ i < N`, if `f` has order at least `M`. -/
theorem normalOrderedProduct_sub_sum_mem_orderLeftIdeal_left (T : L ⊗[R] L) {f : R⸨X⸩} (g : R⸨X⸩)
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
theorem limπ_lift_normalOrderedMode (T : L ⊗[R] L) (p : ℤ) (N : ℕ) {M : ℤ}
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

end TauCeti.CurrentAlgebra

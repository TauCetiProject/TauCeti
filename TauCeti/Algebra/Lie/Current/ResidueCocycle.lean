/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.Algebra.Lie.Cochain
public import TauCeti.Algebra.Lie.Current.Basic
public import TauCeti.RingTheory.LaurentSeries.ResiduePairing
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.RingTheory.LaurentSeries.CoefficientDuality

/-!
# The residue 2-cocycle on formal currents

For a bilinear form `Φ` on a Lie algebra `L` over a commutative ring `R`, the residue pairing on
formal currents `R⸨X⸩ ⊗[R] L` is

`(f ⊗ x, g ⊗ y) ↦ Res(f dg) Φ(x, y)`,

the tensor product of the Laurent residue pairing `LaurentSeries.residuePairing` with `Φ`. It has
the finite coefficient formula `(u, v) ↦ ∑ n Φ(u₋ₙ, vₙ)`, where `uₖ` is the `L`-valued coefficient
of `Xᵏ` and only finitely many `n` contribute, because both currents have finite lower order. When
`Φ` is symmetric the pairing is alternating, hence a 2-cochain with trivial coefficients, and when
`Φ` is moreover invariant it is a 2-cocycle. Its restriction to polynomial currents is Mathlib's
residue pairing `LieAlgebra.LoopAlgebra.residuePairing` on `loopAlgebra R ℤ L`, and so its cochain
restricts to Mathlib's `LieAlgebra.LoopAlgebra.twoCochainOfBilinear`.

The pairing vanishes on currents of orders at least `M` and `N` with `M + N > 0`, and on two
currents of nonnegative order. In particular every current pairs to zero with all currents of
sufficiently high order, and the pairing vanishes on the positive currents, those of order at
least zero. Dually, it vanishes on polynomial currents of orders below `M` and `N` with
`M + N ≤ 1`, in particular on the negative currents `t⁻¹ L[t⁻¹]`.

The sign convention is Mathlib's: on modes `x_m = Xᵐ ⊗ x`, the pairing is
`(x_m, y_n) ↦ n Φ(x, y) δ_{m + n, 0}`. The central extension cocycle `c_κ = -κ(x, y) Res(f dg)`
of an invariant symmetric form `κ` is the cocycle attached here to `Φ = -κ`.

## Main results

* `TauCeti.CurrentAlgebra.residuePairing`: the residue pairing on formal currents.
* `TauCeti.CurrentAlgebra.residueProductPairing`: the residue product pairing
  `(f ⊗ x, g ⊗ y) ↦ Res(f g dt) Φ(x, y)`, invariant when `Φ` is.
* `TauCeti.CurrentAlgebra.relativeResidueProductPairing`: the residue product pairing
  `(f ⊗ x, g ⊗ y) ↦ Res(f g dt) Φ(x, y)` of a current over a commutative `R`-algebra `S` with a
  current over `R`, natural in `S`.
* `TauCeti.CurrentAlgebra.residuePairing_eq_sum`: its finite coefficient formula.
* `TauCeti.CurrentAlgebra.residuePairing_ofLoop`: its restriction to polynomial currents.
* `TauCeti.CurrentAlgebra.residuePairing_ofLoop_trunc`: truncating both currents far enough out
  preserves their pairing.
* `TauCeti.CurrentAlgebra.residuePairing_eq_zero_of_mem_orderSubmodule`: vanishing on currents of
  orders summing to a positive integer.
* `TauCeti.CurrentAlgebra.residueProductPairing_eq_zero_of_mem_orderSubmodule`: vanishing of the
  residue product pairing on currents of orders summing to a nonnegative integer.
* `TauCeti.CurrentAlgebra.residuePairing_eq_zero_of_mem_truncSubmodule`: vanishing on polynomial
  currents of orders below `M` and `N` with `M + N ≤ 1`.
* `TauCeti.CurrentAlgebra.residueProductPairing_tmul_right`: the residue product pairing with
  `f ⊗ x` is the residue product pairing of two Laurent series.
* `TauCeti.CurrentAlgebra.residueProductPairing_single_tmul_right`: the residue product pairing
  with a mode `r tⁿ ⊗ x`, in terms of the coefficient of order `-1 - n`.
* `TauCeti.CurrentAlgebra.residuePairing_lie`: the 2-cocycle identity for an invariant form.
* `TauCeti.CurrentAlgebra.twoCochainOfBilinear`: the alternating 2-cochain of a symmetric form.
* `TauCeti.CurrentAlgebra.twoCocycleOfBilinear`: the 2-cocycle of an invariant symmetric form.
* `TauCeti.CurrentAlgebra.twoCochainOfBilinearSMulRight`: the residue 2-cochain
  `(u, v) ↦ Res(f dg) Φ(x, y) • z` with coefficients in a module `Z` with trivial action, linear
  in `z` and natural in `Z`.

## References

* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Chapter 7, for the residue cocycle
  defining the affine central extension.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, §1.3, for the residue cocycle on the
  formal loop algebra `g((t))`.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open _root_.LieModule.Cohomology

variable (R L : Type*) [CommRing R]

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

section Module

variable [AddCommGroup L] [Module R L] (Φ : LinearMap.BilinForm R L)

/-- The residue pairing `(f ⊗ x, g ⊗ y) ↦ Res(f dg) Φ(x, y)` on formal currents. -/
def residuePairing : LinearMap.BilinForm R (currentAlgebra R L) :=
  (LaurentSeries.residuePairing R).tmul Φ

/-- The residue pairing on pure tensors. -/
@[simp]
theorem residuePairing_tmul (f g : R⸨X⸩) (x y : L) :
    residuePairing R L Φ (f ⊗ₜ x) (g ⊗ₜ y) = LaurentSeries.residuePairing R f g * Φ x y := by
  rw [residuePairing, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

/-- The residue product pairing `(f ⊗ x, g ⊗ y) ↦ Res(f g dt) Φ(x, y)` on formal currents. -/
def residueProductPairing : LinearMap.BilinForm R (currentAlgebra R L) :=
  (LaurentSeries.residueProductPairing R).tmul Φ

/-- The residue product pairing on pure tensors. -/
@[simp]
theorem residueProductPairing_tmul (f g : R⸨X⸩) (x y : L) :
    residueProductPairing R L Φ (f ⊗ₜ x) (g ⊗ₜ y) =
      LaurentSeries.residueProductPairing R f g * Φ x y := by
  rw [residueProductPairing, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

/-- The coefficients of the pairing of a formal current with a constant, for the
`R⸨t⸩`-bilinear extension of `Φ`. -/
@[simp]
theorem coeff_baseChange_one_tmul (u : currentAlgebra R L) (x : L) (n : ℤ) :
    (LinearMap.BilinForm.baseChange R⸨X⸩ Φ u (1 ⊗ₜ x)).coeff n = Φ (coeff R L n u) x := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, HahnSeries.coeff_add, hu, hv]
  | tmul f y => simp [LinearMap.BilinForm.baseChange_tmul, mul_comm]

/-- The residue product pairing `Res(f g dt) Φ(x, y)` is the residue of the `R⸨t⸩`-bilinear
extension of `Φ`. -/
theorem residueProductPairing_apply_eq_coeff_baseChange (u v : currentAlgebra R L) :
    residueProductPairing R L Φ u v = (LinearMap.BilinForm.baseChange R⸨X⸩ Φ u v).coeff (-1) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, HahnSeries.coeff_add]
  | tmul f x =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂, HahnSeries.coeff_add]
    | tmul f' y =>
      rw [residueProductPairing_tmul, LinearMap.BilinForm.baseChange_tmul,
        LaurentSeries.residueProductPairing_apply, HahnSeries.coeff_smul, smul_eq_mul, mul_comm]

/-- The residue product pairing of a current `u` with `f ⊗ x` is the residue product pairing of the
Laurent series `Φ(u, x)` with `f`. -/
theorem residueProductPairing_tmul_right (u : currentAlgebra R L) (f : R⸨X⸩) (x : L) :
    residueProductPairing R L Φ u (f ⊗ₜ x) = LaurentSeries.residueProductPairing R
      (LinearMap.BilinForm.baseChange R⸨X⸩ Φ u (1 ⊗ₜ x)) f := by
  rw [residueProductPairing_apply_eq_coeff_baseChange, LaurentSeries.residueProductPairing_apply,
    TensorProduct.tmul_eq_smul_one_tmul, map_smul, smul_eq_mul, mul_comm]

/-- Multiplication by a Laurent series is self-adjoint for the residue product pairing:
`Res(f u, v) = Res(u, f v)`. -/
theorem residueProductPairing_smul_left_eq_smul_right (f : R⸨X⸩) (u v : currentAlgebra R L) :
    residueProductPairing R L Φ (f • u) v = residueProductPairing R L Φ u (f • v) := by
  simp only [residueProductPairing_apply_eq_coeff_baseChange, map_smul, LinearMap.smul_apply]

variable {R L} in
/-- The residue pairing of the images of two currents under a linear map of coefficient modules is
their pairing for the pulled back form. -/
theorem residuePairing_linearMap_baseChange {V : Type*} [AddCommGroup V] [Module R V]
    (Ψ : LinearMap.BilinForm R V) (f : L →ₗ[R] V) (u v : currentAlgebra R L) :
    residuePairing R V Ψ (f.baseChange R⸨X⸩ u) (f.baseChange R⸨X⸩ v) =
      residuePairing R L (Ψ.compl₁₂ f f) u v := by
  rw [residuePairing, residuePairing, LinearMap.BilinForm.tmul_compl₁₂_right]
  simp [LinearMap.baseChange_eq_lTensor]

variable {R L} in
/-- The residue product pairing of the images of two currents under a linear map of coefficient
modules is their pairing for the pulled back form. -/
theorem residueProductPairing_linearMap_baseChange {V : Type*} [AddCommGroup V] [Module R V]
    (Ψ : LinearMap.BilinForm R V) (f : L →ₗ[R] V) (u v : currentAlgebra R L) :
    residueProductPairing R V Ψ (f.baseChange R⸨X⸩ u) (f.baseChange R⸨X⸩ v) =
      residueProductPairing R L (Ψ.compl₁₂ f f) u v := by
  rw [residueProductPairing, residueProductPairing, LinearMap.BilinForm.tmul_compl₁₂_right]
  simp [LinearMap.baseChange_eq_lTensor]

variable {R L} in
/-- The residue pairing of `X⁻¹ ⊗ x` with `X ⊗ y` exceeds that of `1 ⊗ x` with `1 ⊗ y` by
`Φ(x, y)`. -/
lemma residuePairing_single_neg_one_sub (x y : L) :
    residuePairing R L Φ (HahnSeries.single (-1) 1 ⊗ₜ x) (HahnSeries.single 1 1 ⊗ₜ y) -
      residuePairing R L Φ (HahnSeries.single 0 1 ⊗ₜ x) (HahnSeries.single 0 1 ⊗ₜ y) = Φ x y := by
  simp [residuePairing_tmul, LaurentSeries.residuePairing_single]

/-- The residue pairing of the zero form is zero. -/
@[simp]
theorem residuePairing_zero : residuePairing R L 0 = 0 := by
  simp [residuePairing, LinearMap.BilinForm.tmul]

/-- The residue pairing is linear in the form: rescaling the form rescales the pairing. -/
@[simp]
theorem residuePairing_smul (r : R) : residuePairing R L (r • Φ) = r • residuePairing R L Φ := by
  simp [residuePairing, LinearMap.BilinForm.tmul]

/-- Rescaling the form rescales the residue product pairing. -/
@[simp]
theorem residueProductPairing_smul (r : R) :
    residueProductPairing R L (r • Φ) = r • residueProductPairing R L Φ := by
  simp [residueProductPairing, LinearMap.BilinForm.tmul]

/-- The residue pairing of the negative of a form. -/
@[simp]
theorem residuePairing_neg : residuePairing R L (-Φ) = -residuePairing R L Φ := by
  rw [← neg_one_smul R Φ, residuePairing_smul]
  module

/-- The residue product pairing of the negative of a form. -/
@[simp]
theorem residueProductPairing_neg :
    residueProductPairing R L (-Φ) = -residueProductPairing R L Φ := by
  rw [← neg_one_smul R Φ, residueProductPairing_smul]
  module

/-- The residue pairing is additive in the form. -/
@[simp]
theorem residuePairing_add (Ψ : LinearMap.BilinForm R L) :
    residuePairing R L (Φ + Ψ) = residuePairing R L Φ + residuePairing R L Ψ := by
  simp [residuePairing, LinearMap.BilinForm.tmul, TensorProduct.tmul_add]

/-- The finite coefficient formula for the residue pairing: if `u` has order at least `M` and `v`
has order at least `N`, then the pairing is `∑_{N ≤ n ≤ -M} n Φ(u₋ₙ, vₙ)`. -/
theorem residuePairing_eq_sum {M N : ℤ} {u v : currentAlgebra R L}
    (hu : u ∈ orderSubmodule R L M) (hv : v ∈ orderSubmodule R L N) :
    residuePairing R L Φ u v =
      ∑ n ∈ Finset.Icc N (-M), n • Φ (coeff R L (-n) u) (coeff R L n v) := by
  -- Both sides are bilinear in `(u, v)`, so it suffices to compare them on spanning tensors.
  let B : LinearMap.BilinForm R (currentAlgebra R L) :=
    ∑ n ∈ Finset.Icc N (-M), n • Φ.compl₁₂ (coeff R L (-n)) (coeff R L n)
  have hB (u v : currentAlgebra R L) :
      B u v = ∑ n ∈ Finset.Icc N (-M), n • Φ (coeff R L (-n) u) (coeff R L n v) := by
    simp [B, LinearMap.sum_apply]
  rw [← hB]
  rw [orderSubmodule_def] at hu hv
  refine LinearMap.eqOn_span (f := (residuePairing R L Φ).flip v) (g := B.flip v)
    (fun u hu ↦ ?_) hu
  obtain ⟨f, x, hf, rfl⟩ := hu
  refine LinearMap.eqOn_span (f := residuePairing R L Φ (f ⊗ₜ x)) (g := B (f ⊗ₜ x))
    (fun w hw ↦ ?_) hv
  obtain ⟨g, y, hg, rfl⟩ := hw
  rw [hB, residuePairing_tmul, LaurentSeries.residuePairing_eq_sum R hf hg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [coeff_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_mul_assoc]
  ring

/-- The residue pairing vanishes on currents of orders at least `M` and `N` when `M + N > 0`. -/
theorem residuePairing_eq_zero_of_mem_orderSubmodule {M N : ℤ} {u v : currentAlgebra R L}
    (hu : u ∈ orderSubmodule R L M) (hv : v ∈ orderSubmodule R L N) (hMN : 0 < M + N) :
    residuePairing R L Φ u v = 0 := by
  rw [residuePairing_eq_sum R L Φ hu hv, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- The residue product pairing `Res(f g dt) Φ(x, y)` vanishes when the orders of its arguments sum
to a nonnegative integer. -/
theorem residueProductPairing_eq_zero_of_mem_orderSubmodule {M N : ℤ} {u v : currentAlgebra R L}
    (hu : u ∈ orderSubmodule R L M) (hv : v ∈ orderSubmodule R L N) (hMN : 0 ≤ M + N) :
    residueProductPairing R L Φ u v = 0 := by
  rw [orderSubmodule_def] at hu hv
  rw [← Submodule.mem_bot R]
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span ⊥ _ _ (residueProductPairing R L Φ) ?_
    u v hu hv
  rintro _ ⟨f, x, hf, rfl⟩ _ ⟨g, y, hg, rfl⟩
  rw [Submodule.mem_bot, residueProductPairing_tmul, LaurentSeries.residueProductPairing_apply,
    ← TauCeti.LaurentSeries.residueForm_apply,
    TauCeti.LaurentSeries.residueForm_eq_zero_of_mem_lattice
      (TauCeti.LaurentSeries.mem_lattice_iff_le_orderTop.2 hf)
      (TauCeti.LaurentSeries.mem_lattice_iff_le_orderTop.2 hg) hMN, zero_mul]

/-- The residue pairing vanishes on two currents of nonnegative order. -/
theorem residuePairing_eq_zero_of_mem_orderSubmodule_zero {u v : currentAlgebra R L}
    (hu : u ∈ orderSubmodule R L 0) (hv : v ∈ orderSubmodule R L 0) :
    residuePairing R L Φ u v = 0 := by
  rw [residuePairing_eq_sum R L Φ hu hv, neg_zero, Finset.Icc_self, Finset.sum_singleton,
    zero_smul]

/-- The residue pairing vanishes on polynomial currents of orders below `M` and `N` when
`M + N ≤ 1`. In particular it vanishes on two negative currents. -/
theorem residuePairing_eq_zero_of_mem_truncSubmodule {M N : ℤ} {u v : currentAlgebra R L}
    (hu : u ∈ truncSubmodule R L M) (hv : v ∈ truncSubmodule R L N) (hMN : M + N ≤ 1) :
    residuePairing R L Φ u v = 0 := by
  rw [truncSubmodule_def] at hu hv
  rw [← Submodule.mem_bot R]
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span ⊥ _ _ (residuePairing R L Φ) ?_ u v hu hv
  rintro _ ⟨m, hm, x, rfl⟩ _ ⟨n, hn, y, rfl⟩
  rw [residuePairing_tmul, LaurentSeries.residuePairing_single, ite_eq_right (by omega), zero_mul]
  exact zero_mem _

/-- Every current pairs to zero with all currents of sufficiently high order. -/
theorem exists_orderSubmodule_le_ker_residuePairing (u : currentAlgebra R L) :
    ∃ N : ℤ, orderSubmodule R L N ≤ LinearMap.ker (residuePairing R L Φ u) := by
  obtain ⟨M, hu⟩ := exists_mem_orderSubmodule R L u
  exact ⟨1 - M, fun v hv ↦ residuePairing_eq_zero_of_mem_orderSubmodule R L Φ hu hv (by omega)⟩

section Relative

variable {R L} (S : Type*) [CommRing S] [Algebra R S]

/-- The residue product pairing over an extension of the coefficients: for a commutative `R`-algebra
`S`, it takes `A ∈ S⸨X⸩ ⊗[R] L` and a current `u` over `R` to `Res Φ(A, u) dt ∈ S`, for the
`S⸨X⸩`-bilinear extension of `Φ`. On pure tensors it is `(f ⊗ x, g ⊗ y) ↦ Res(f g dt) Φ(x, y)`. -/
def relativeResidueProductPairing : S⸨X⸩ ⊗[R] L →ₗ[S] currentAlgebra R L →ₗ[R] S :=
  (((LinearMap.BilinForm.baseChange S⸨X⸩ Φ).restrictScalars₁₂ S R).compl₂
    ((HahnSeries.mapAlgHom (Algebra.ofId R S)).toLinearMap.rTensor L)).compr₂
      (HahnSeries.coeff.linearMap (-1))

variable {S} (A : S⸨X⸩ ⊗[R] L)

/-- The relative residue product pairing is the residue of the `S⸨X⸩`-bilinear extension of `Φ`. -/
theorem relativeResidueProductPairing_apply (u : currentAlgebra R L) :
    relativeResidueProductPairing Φ S A u = (LinearMap.BilinForm.baseChange S⸨X⸩ Φ A
      ((HahnSeries.mapAlgHom (Algebra.ofId R S)).toLinearMap.rTensor L u)).coeff (-1) := by
  simp [relativeResidueProductPairing]

/-- The relative residue product pairing on pure tensors. -/
@[simp]
theorem relativeResidueProductPairing_tmul (f : S⸨X⸩) (g : R⸨X⸩) (x y : L) :
    relativeResidueProductPairing Φ S (f ⊗ₜ x) (g ⊗ₜ y) =
      LaurentSeries.residueProductPairing S f (HahnSeries.mapRingHom (algebraMap R S) g) *
        algebraMap R S (Φ x y) := by
  simp [relativeResidueProductPairing_apply, LaurentSeries.residueProductPairing_apply,
    HahnSeries.mapAlgHom_ofId_apply, Algebra.smul_def (A := S), mul_comm]

/-- The relative residue product pairing with a mode `r tⁿ ⊗ x` is `r` times the coefficient of
order `-1 - n` of the series `Φ(A, x)`. -/
theorem relativeResidueProductPairing_single_tmul_right (n : ℤ) (r : R) (x : L) :
    relativeResidueProductPairing Φ S A (HahnSeries.single n r ⊗ₜ x) =
      algebraMap R S r * (LinearMap.BilinForm.baseChange S⸨X⸩ Φ A (1 ⊗ₜ x)).coeff (-1 - n) := by
  simp [relativeResidueProductPairing_apply,
    TensorProduct.tmul_eq_smul_one_tmul (HahnSeries.single n (algebraMap R S r)) x,
    HahnSeries.coeff_single_mul]

/-- Without an extension of the coefficients, it is the residue product pairing. -/
@[simp]
theorem relativeResidueProductPairing_self (u v : currentAlgebra R L) :
    relativeResidueProductPairing Φ R u v = residueProductPairing R L Φ u v := by
  simp [relativeResidueProductPairing_apply, HahnSeries.mapAlgHom_id,
    residueProductPairing_apply_eq_coeff_baseChange]

/-- The relative residue product pairing is natural in the coefficient algebra. -/
@[simp]
theorem relativeResidueProductPairing_rTensor_mapAlgHom {T : Type*} [CommRing T] [Algebra R T]
    (g : S →ₐ[R] T) (u : currentAlgebra R L) :
    relativeResidueProductPairing Φ T ((HahnSeries.mapAlgHom g).toLinearMap.rTensor L A) u =
      g (relativeResidueProductPairing Φ S A u) := by
  have h : (HahnSeries.mapAlgHom (Γ := ℤ) (Algebra.ofId R T)).toLinearMap =
      (HahnSeries.mapAlgHom g).toLinearMap ∘ₗ
        (HahnSeries.mapAlgHom (Algebra.ofId R S)).toLinearMap := by
    rw [← AlgHom.comp_toLinearMap, ← HahnSeries.mapAlgHom_comp, Algebra.comp_ofId]
  simp [relativeResidueProductPairing_apply, h, LinearMap.rTensor_comp_apply,
    LinearMap.BilinForm.baseChange_rTensor_rTensor]

end Relative

/-- The residue product pairing of `u` with a mode `r tⁿ ⊗ x` is `r` times the value of `Φ` at the
coefficient of order `-1 - n` of `u` and `x`. -/
theorem residueProductPairing_single_tmul_right (u : currentAlgebra R L) (n : ℤ) (r : R) (x : L) :
    residueProductPairing R L Φ u (HahnSeries.single n r ⊗ₜ x) =
      r * Φ (coeff R L (-1 - n) u) x := by
  simpa using relativeResidueProductPairing_single_tmul_right Φ u n r x

variable {Φ}

/-- The residue pairing of a symmetric form is skew-symmetric. -/
theorem residuePairing_eq_neg_swap (hΦ : Φ.IsSymm) (u v : currentAlgebra R L) :
    residuePairing R L Φ u v = -residuePairing R L Φ v u := by
  induction u using TensorProduct.inductionOn with
  | tmul f x =>
    induction v using TensorProduct.inductionOn with
    | tmul g y =>
      rw [residuePairing_tmul, residuePairing_tmul, LaurentSeries.residuePairing_eq_neg_swap R f g,
        hΦ.eq x y, neg_mul]
    | add v w hv hw => simp [hv, hw, add_comm]
  | add u w hu hw => simp [hu, hw, add_comm]

/-- The residue pairing of a symmetric form is alternating, over every commutative ring. -/
@[simp]
theorem residuePairing_self (hΦ : Φ.IsSymm) (u : currentAlgebra R L) :
    residuePairing R L Φ u u = 0 := by
  induction u using TensorProduct.inductionOn with
  | tmul f x => simp
  | add u v hu hv =>
    simp [hu, hv, residuePairing_eq_neg_swap R L hΦ v u]

/-- The residue product pairing of a symmetric form is symmetric. -/
theorem isSymm_residueProductPairing (hΦ : Φ.IsSymm) : (residueProductPairing R L Φ).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.2 <| LinearMap.IsSymm.tmul
    ⟨fun f g ↦ by simp only [LaurentSeries.residueProductPairing_apply, mul_comm f,
      RingHom.id_apply]⟩ (LinearMap.BilinForm.isSymm_iff.1 hΦ)

/-- **Polarization of the quadratic form `B(u, f u)`** of the residue product pairing `B` of a
symmetric form: `B(u + v, f (u + v)) = B(u, f u) + B(v, f v) + 2 B(u, f v)`. -/
theorem residueProductPairing_add_smul_add (hΦ : Φ.IsSymm) (f : R⸨X⸩) (u v : currentAlgebra R L) :
    residueProductPairing R L Φ (u + v) (f • (u + v)) =
      residueProductPairing R L Φ u (f • u) + residueProductPairing R L Φ v (f • v) +
        2 * residueProductPairing R L Φ u (f • v) := by
  have h : residueProductPairing R L Φ v (f • u) = residueProductPairing R L Φ u (f • v) := by
    rw [← residueProductPairing_smul_left_eq_smul_right]
    exact (isSymm_residueProductPairing R L hΦ).eq _ _
  simp only [smul_add, map_add, LinearMap.add_apply, h]
  ring

end Module

section Lie

variable [LieRing L] [LieAlgebra R L] {Φ : LinearMap.BilinForm R L}

variable {R L} in
/-- The relative residue product pairing on a Lie algebra is natural in the coefficient algebra, for
the change of coefficients `LieAlgebra.ExtendScalars.map` of currents. -/
@[simp]
theorem relativeResidueProductPairing_map {S T : Type*} [CommRing S] [Algebra R S] [CommRing T]
    [Algebra R T] (g : S →ₐ[R] T) (A : S⸨X⸩ ⊗[R] L) (u : currentAlgebra R L) :
    relativeResidueProductPairing Φ T
        (LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom g) LieHom.id A) u =
      g (relativeResidueProductPairing Φ S A u) := by
  rw [LieAlgebra.ExtendScalars.map_lieHomId_eq_rTensor,
    relativeResidueProductPairing_rTensor_mapAlgHom]

/-- The residue pairing of an invariant form satisfies the 2-cocycle identity with trivial
coefficients. -/
theorem residuePairing_lie (hΦ : Φ.lieInvariant L) (u v w : currentAlgebra R L) :
    residuePairing R L Φ u ⁅v, w⁆ =
      residuePairing R L Φ ⁅u, v⁆ w + residuePairing R L Φ v ⁅u, w⁆ := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, add_lie, hu, hu']; abel
  | tmul f x =>
  induction v using TensorProduct.inductionOn with
  | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, lie_add, add_lie, hv, hv']; abel
  | tmul g y =>
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [map_add, lie_add, hw, hw']; abel
  | tmul h z =>
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, residuePairing_tmul]
  -- By invariance, all three values of `Φ` are `±Φ(⁅x, y⁆, z)`.
  have h₁ : Φ x ⁅y, z⁆ = Φ ⁅x, y⁆ z := by
    rw [← neg_neg (Φ x _), ← hΦ, ← lie_skew, LinearMap.map_neg, LinearMap.neg_apply, neg_neg]
  have h₂ : Φ y ⁅x, z⁆ = -Φ ⁅x, y⁆ z := by rw [hΦ, neg_neg]
  have e₁ := LaurentSeries.residuePairing_mul_right R f g h
  have e₂ := LaurentSeries.residuePairing_mul_right R g f h
  have e₃ := LaurentSeries.residuePairing_mul_add_cyclic R f g h
  rw [mul_comm h f] at e₃
  rw [mul_comm g f] at e₂
  rw [h₁, h₂]
  linear_combination Φ ⁅x, y⁆ z * (e₁ + e₂ + e₃)

/-- The residue product pairing of an invariant form is invariant. -/
theorem lieInvariant_residueProductPairing (hΦ : Φ.lieInvariant L) :
    (residueProductPairing R L Φ).lieInvariant (currentAlgebra R L) := fun u v w ↦ by
  rw [residueProductPairing_apply_eq_coeff_baseChange,
    residueProductPairing_apply_eq_coeff_baseChange, hΦ.baseChange R⸨X⸩ u v w,
    HahnSeries.coeff_neg]

/-- For an invariant form, a current `u` is orthogonal to every multiple `f ⁅u, v⁆` of a bracket
with `u` under the residue product pairing. -/
theorem residueProductPairing_self_smul_lie (hΦ : Φ.lieInvariant L) (f : R⸨X⸩)
    (u v : currentAlgebra R L) : residueProductPairing R L Φ u (f • ⁅u, v⁆) = 0 := by
  rw [← residueProductPairing_smul_left_eq_smul_right, ← neg_eq_zero,
    ← lieInvariant_residueProductPairing _ _ hΦ, lie_smul, lie_self, smul_zero, map_zero,
    LinearMap.zero_apply]

/-- The residue pairing restricts to Mathlib's residue pairing on polynomial currents. -/
@[simp]
theorem residuePairing_ofLoop (Φ : LinearMap.BilinForm R L)
    (u v : _root_.LieAlgebra.loopAlgebra R ℤ L) :
    residuePairing R L Φ (ofLoop R L u) (ofLoop R L v) =
      _root_.LieAlgebra.LoopAlgebra.residuePairing R ℤ L Φ u v := by
  obtain ⟨u, rfl⟩ := (_root_.LieAlgebra.LoopAlgebra.toFinsupp R ℤ L).symm.surjective u
  obtain ⟨v, rfl⟩ := (_root_.LieAlgebra.LoopAlgebra.toFinsupp R ℤ L).symm.surjective v
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | single m x =>
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => simp only [map_add, hv, hv']
  | single n y =>
  simp only [_root_.LieAlgebra.LoopAlgebra.toFinsupp_symm_single, ofLoop_tmul,
    residuePairing_tmul, _root_.LieAlgebra.LoopAlgebra.residuePairing_apply_apply,
    _root_.LieAlgebra.LoopAlgebra.toFinsupp_single_tmul]
  rw [LaurentPolynomial.toLaurentSeries_single, LaurentPolynomial.toLaurentSeries_single,
    LaurentSeries.residuePairing_single, Finsupp.sum_single_index (by simp), Finsupp.single_apply]
  -- Both sides test the same condition, `m + n = 0` on the left and `m = -n` on the right.
  by_cases h : m + n = 0
  · have hm : m = -n := by omega
    simp [hm]
  · have hm : m ≠ -n := by omega
    simp [h, Ne.symm hm]

/-- Truncating both currents preserves their residue pairing, provided each cutoff exceeds minus
the lower order of the other current. -/
theorem residuePairing_ofLoop_trunc (Φ : LinearMap.BilinForm R L) {M N P Q : ℤ}
    {u v : currentAlgebra R L} (hu : u ∈ orderSubmodule R L M) (hv : v ∈ orderSubmodule R L N)
    (hPN : 0 < P + N) (hMQ : 0 < M + Q) :
    residuePairing R L Φ (ofLoop R L (trunc R L P u)) (ofLoop R L (trunc R L Q v)) =
      residuePairing R L Φ u v := by
  have h₁ := residuePairing_eq_zero_of_mem_orderSubmodule R L Φ
    (ofLoop_trunc_sub_mem_orderSubmodule R L P u) (ofLoop_trunc_mem_orderSubmodule R L Q hv) hPN
  have h₂ := residuePairing_eq_zero_of_mem_orderSubmodule R L Φ hu
    (ofLoop_trunc_sub_mem_orderSubmodule R L Q v) hMQ
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h₁
  rw [map_sub, sub_eq_zero] at h₂
  rw [h₁, h₂]

/-- The alternating residue 2-cochain with trivial coefficients attached to a symmetric bilinear
form on `L`: `(f ⊗ x, g ⊗ y) ↦ Res(f dg) Φ(x, y)`. -/
def twoCochainOfBilinear (Φ : LinearMap.BilinForm R L) (hΦ : Φ.IsSymm) :
    twoCochain R (currentAlgebra R L) (TrivialLieModule R (currentAlgebra R L) R) where
  val := (residuePairing R L Φ).compr₂ (TrivialLieModule.equiv R (currentAlgebra R L) R).symm
  property := mem_twoCochain_iff.mpr fun u ↦ by simp [residuePairing_self R L hΦ u]

/-- The values of the residue cochain are those of the residue pairing. -/
@[simp]
theorem twoCochainOfBilinear_apply_apply (Φ : LinearMap.BilinForm R L) (hΦ : Φ.IsSymm)
    (u v : currentAlgebra R L) :
    twoCochainOfBilinear R L Φ hΦ u v =
      (TrivialLieModule.equiv R (currentAlgebra R L) R).symm (residuePairing R L Φ u v) :=
  (rfl)

variable {R L} in
/-- The residue cochain of the images of two currents under a linear map of coefficient modules is
their residue cochain for the pulled back form. -/
theorem twoCochainOfBilinear_linearMap_baseChange {V : Type*} [LieRing V] [LieAlgebra R V]
    (Ψ : LinearMap.BilinForm R V) (hΨ : Ψ.IsSymm) (f : L →ₗ[R] V)
    (hf : LinearMap.BilinForm.IsSymm (Ψ.compl₁₂ f f)) (u v : currentAlgebra R L) :
    twoCochainOfBilinear R V Ψ hΨ (f.baseChange R⸨X⸩ u) (f.baseChange R⸨X⸩ v) =
      (TrivialLieModule.equiv R (currentAlgebra R V) R).symm
        (TrivialLieModule.equiv R (currentAlgebra R L) R
          (twoCochainOfBilinear R L (Ψ.compl₁₂ f f) hf u v)) := by
  rw [twoCochainOfBilinear_apply_apply, twoCochainOfBilinear_apply_apply,
    residuePairing_linearMap_baseChange, LinearEquiv.apply_symm_apply]

/-- The residue cochain restricts to Mathlib's residue cochain on polynomial currents. -/
theorem twoCochainOfBilinear_ofLoop [HasUniqueDiv R] (Φ : LinearMap.BilinForm R L)
    (hΦ : Φ.IsSymm) (u v : _root_.LieAlgebra.loopAlgebra R ℤ L) :
    TrivialLieModule.equiv R (currentAlgebra R L) R
        (twoCochainOfBilinear R L Φ hΦ (ofLoop R L u) (ofLoop R L v)) =
      TrivialLieModule.equiv R (_root_.LieAlgebra.loopAlgebra R ℤ L) R
        (_root_.LieAlgebra.LoopAlgebra.twoCochainOfBilinear R ℤ L Φ hΦ u v) := by
  simp

/-- Rescaling the form rescales the residue cochain. -/
theorem twoCochainOfBilinear_smul (r : R) (Φ : LinearMap.BilinForm R L) (hΦ : Φ.IsSymm)
    (hrΦ : (r • Φ).IsSymm) :
    twoCochainOfBilinear R L (r • Φ) hrΦ = r • twoCochainOfBilinear R L Φ hΦ := by
  refine Subtype.ext <| LinearMap.ext₂ fun u v ↦ ?_
  simpa using map_smul (TrivialLieModule.equiv R (currentAlgebra R L) R).symm r
    (residuePairing R L Φ u v)

/-- The residue 2-cocycle with trivial coefficients attached to an invariant symmetric bilinear
form on `L`. For `Φ = -κ` it is the cocycle `-κ(x, y) Res(f dg)` defining the affine central
extension of level `κ`. -/
def twoCocycleOfBilinear (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L)
    (hΦs : Φ.IsSymm) :
    twoCocycle R (currentAlgebra R L) (TrivialLieModule R (currentAlgebra R L) R) where
  val := twoCochainOfBilinear R L Φ hΦs
  property := (mem_twoCocycle_iff_of_trivial _ _ _ _).mpr fun u v w ↦ by
    simp only [twoCochainOfBilinear_apply_apply, residuePairing_lie R L hΦ u v w, map_add]

/-- The underlying cochain of the residue cocycle is the residue cochain. -/
@[simp]
theorem twoCocycleOfBilinear_coe (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L)
    (hΦs : Φ.IsSymm) :
    (twoCocycleOfBilinear R L Φ hΦ hΦs : twoCochain R (currentAlgebra R L)
      (TrivialLieModule R (currentAlgebra R L) R)) = twoCochainOfBilinear R L Φ hΦs :=
  (rfl)

/-- Rescaling the form rescales the residue cocycle. -/
theorem twoCocycleOfBilinear_smul (r : R) (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L)
    (hΦs : Φ.IsSymm) (hrΦ : (r • Φ).lieInvariant L) (hrΦs : (r • Φ).IsSymm) :
    twoCocycleOfBilinear R L (r • Φ) hrΦ hrΦs = r • twoCocycleOfBilinear R L Φ hΦ hΦs :=
  Subtype.ext (twoCochainOfBilinear_smul R L r Φ hΦs hrΦs)

section Coefficients

variable {Z Z' : Type*} [AddCommGroup Z] [Module R Z] [AddCommGroup Z'] [Module R Z']

/-- The residue 2-cochain with coefficients in a module `Z` with trivial action, attached to a
symmetric bilinear form `Φ` on `L` and a vector `z : Z`:
`(f ⊗ x, g ⊗ y) ↦ Res(f dg) Φ(x, y) • z`. It is linear in `z`; for `Z = R` and `z = 1` it is
`twoCochainOfBilinear`. -/
def twoCochainOfBilinearSMulRight (Φ : LinearMap.BilinForm R L) (hΦ : Φ.IsSymm) :
    Z →ₗ[R] twoCochain R (currentAlgebra R L) (TrivialLieModule R (currentAlgebra R L) Z) where
  toFun z :=
    ⟨(residuePairing R L Φ).compr₂ ((TrivialLieModule.equiv R (currentAlgebra R L) Z).symm ∘ₗ
      LinearMap.toSpanSingleton R Z z), mem_twoCochain_iff.mpr fun u ↦ by
        simp [residuePairing_self R L hΦ u]⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext₂ fun _ _ ↦ by simp)
  map_smul' _ _ := Subtype.ext (LinearMap.ext₂ fun _ _ ↦ by simp [smul_smul, mul_comm])

/-- The values of the residue cochain with coefficients in `Z` are the values of the residue
pairing times `z`. -/
@[simp]
theorem twoCochainOfBilinearSMulRight_apply_apply (Φ : LinearMap.BilinForm R L) (hΦ : Φ.IsSymm)
    (z : Z) (u v : currentAlgebra R L) :
    twoCochainOfBilinearSMulRight R L Φ hΦ z u v =
      (TrivialLieModule.equiv R (currentAlgebra R L) Z).symm (residuePairing R L Φ u v • z) :=
  (rfl)

/-- For `Z = R`, the residue cochain with coefficient `1` is the scalar residue cochain. -/
@[simp]
theorem twoCochainOfBilinearSMulRight_one (Φ : LinearMap.BilinForm R L) (hΦ : Φ.IsSymm) :
    twoCochainOfBilinearSMulRight R L Φ hΦ (1 : R) = twoCochainOfBilinear R L Φ hΦ :=
  Subtype.ext (LinearMap.ext₂ fun _ _ ↦ by simp)

/-- **Naturality of the residue cochain in its coefficients.** Pushing the residue cochain with
coefficient `z` forward along a linear map `g : Z → Z'` gives the residue cochain with coefficient
`g z`. -/
theorem twoCochainMap_twoCochainOfBilinearSMulRight (Φ : LinearMap.BilinForm R L)
    (hΦ : Φ.IsSymm) (g : Z →ₗ[R] Z') (z : Z) :
    twoCochainMap ((TrivialLieModule.equiv R (currentAlgebra R L) Z').symm.toLinearMap ∘ₗ g ∘ₗ
        (TrivialLieModule.equiv R (currentAlgebra R L) Z).toLinearMap)
        (LieHom.id : currentAlgebra R L →ₗ⁅R⁆ currentAlgebra R L)
        (twoCochainOfBilinearSMulRight R L Φ hΦ z) =
      twoCochainOfBilinearSMulRight R L Φ hΦ (g z) :=
  Subtype.ext (LinearMap.ext₂ fun _ _ ↦ by simp)

/-- The residue cochain with coefficients in `Z` of an invariant symmetric form is a 2-cocycle. -/
theorem twoCochainOfBilinearSMulRight_mem_twoCocycle (Φ : LinearMap.BilinForm R L)
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (z : Z) :
    twoCochainOfBilinearSMulRight R L Φ hΦs z ∈
      twoCocycle R (currentAlgebra R L) (TrivialLieModule R (currentAlgebra R L) Z) :=
  (mem_twoCocycle_iff_of_trivial _ _ _ _).mpr fun u v w ↦ by
    simp only [twoCochainOfBilinearSMulRight_apply_apply, residuePairing_lie R L hΦ u v w,
      add_smul, map_add]

end Coefficients

variable {R L} in
/-- **A trivial-coefficient coboundary cannot equal a residue cocycle.** If `-F [u, v]` is
`Res(u, v) • z` for all currents `u, v`, then `Φ(x, y) • z = 0`: the coboundary takes equal values
on `(X⁻¹ ⊗ x, X ⊗ y)` and `(1 ⊗ x, 1 ⊗ y)`, whose brackets agree, while the residue cocycle takes
the values `Φ(x, y) • z` and `0` there. -/
lemma smul_eq_zero_of_neg_apply_lie_eq {Z : Type*} [AddCommGroup Z] [Module R Z]
    (Φ : LinearMap.BilinForm R L) (F : currentAlgebra R L → Z) (z : Z)
    (hF : ∀ u v, -F ⁅u, v⁆ = residuePairing R L Φ u v • z) (x y : L) : Φ x y • z = 0 := by
  have h₁ := hF (HahnSeries.single (-1) 1 ⊗ₜ x) (HahnSeries.single 1 1 ⊗ₜ y)
  rw [lie_single_neg_one_eq_lie_single_zero, hF] at h₁
  rw [← residuePairing_single_neg_one_sub, sub_smul, ← h₁, sub_self]

end Lie

end TauCeti.CurrentAlgebra

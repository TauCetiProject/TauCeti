/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import TauCeti.LinearAlgebra.BilinearMap.BaseChange
public import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.LinearAlgebra.End.InvertibleTwo

/-!
# Extending quadratic maps with values in a larger module of scalars

Let `A` be a commutative `R`-algebra and `N` an `A`-module. An `R`-linear map `M → N` extends
uniquely to an `A`-linear map `A ⊗[R] M → N` (Mathlib's `LinearMap.liftBaseChange`), and an
`R`-bilinear map to an `A`-bilinear map (`LinearMap.BilinMap.liftBaseChange`). This file proves
the analogue for quadratic maps: when `2` is invertible in `A`, an `R`-quadratic map `Q : M → N`
extends to the unique `A`-quadratic map on `A ⊗[R] M` taking the value `Q m` at `1 ⊗ₜ m`, and
hence the value `(a * a) • Q m` at `a ⊗ₜ m`. It is half the diagonal of the extension of the polar
form of `Q`.

This needs no hypothesis on `R`. Mathlib's `QuadraticForm.baseChange` applies only to forms
with values in `R`, and asks for `2` to be invertible in `R`; so does the more general
`QuadraticMap.tensorDistrib`, whose values lie in a tensor product. Here the values stay in
an arbitrary `A`-module `N`, and `2` need only be invertible in `A`. The basic example is
`R = ℤ`, `A = ℚ` and `N = ℝ`, which extends a `ℤ`-quadratic map on an abelian group `M`, such as
the canonical height on the Mordell–Weil group of an elliptic curve, to the `ℚ`-vector space
`ℚ ⊗[ℤ] M`.

When `A` is a localization of `R` at a submonoid `S`, every element of `A ⊗[R] M` becomes a
pure tensor `1 ⊗ₜ m` after multiplication by an element `s` of `S`, so every value of the
extension is, up to the factor `s * s`, a value of `Q`
(`QuadraticMap.exists_smul_liftBaseChange_eq`). This is how positivity statements pass from `Q`
to its extension.

## Main definition

* `QuadraticMap.liftBaseChange A Q`: the extension of an `R`-quadratic map `Q` with values in an
  `A`-module to an `A`-quadratic map on `A ⊗[R] M`.

## Main results

* `QuadraticMap.liftBaseChange_tmul`: `Q.liftBaseChange A (a ⊗ₜ m) = (a * a) • Q m`.
* `QuadraticMap.eq_liftBaseChange_iff`: `Q.liftBaseChange A` is the unique `A`-quadratic map on
  `A ⊗[R] M` agreeing with `Q` on the pure tensors `1 ⊗ₜ m`.
* `QuadraticMap.liftBaseChange_comp_baseChange`: extension commutes with pulling back along a
  linear map.
* `QuadraticMap.polarBilin_liftBaseChange`, `QuadraticMap.associated_liftBaseChange`: its polar
  form and its associated bilinear map are the extensions of those of `Q`.
* `QuadraticMap.two_smul_liftBaseChange_sum_tmul`: twice its value at `∑ k, d k ⊗ₜ γ k` is
  `∑ k, ∑ l, (d k * d l) • polar Q (γ k) (γ l)`.
* `QuadraticMap.two_mul_liftBaseChange_sum_tmul`: for `Q` with values in `A`, the same value is
  `d ⬝ᵥ P *ᵥ d` for the matrix `P` of polar values `polar Q (γ k) (γ l)`.
* `QuadraticMap.exists_smul_liftBaseChange_eq`: over a localization, every element of `A ⊗[R] M`
  is a fraction `(1 ⊗ₜ m) / s`, and the value of the extension there is `Q m / (s * s)`.
-/

public section

open scoped TensorProduct Matrix
open TensorProduct

namespace QuadraticMap

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A] [Invertible (2 : A)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

variable (A) in
/-- The extension of an `R`-quadratic map `Q : M → N` with values in an `A`-module to an
`A`-quadratic map on `A ⊗[R] M`, taking the value `(a * a) • Q m` at `a ⊗ₜ m`. It is half the
diagonal of the extension of the polar form of `Q`. Unlike Mathlib's `QuadraticForm.baseChange`,
which applies only to forms with values in `R`, it allows values in any `A`-module, and it needs
`2` to be invertible only in `A`, so it applies for `R = ℤ`. -/
noncomputable def liftBaseChange (Q : QuadraticMap R M N) : QuadraticMap A (A ⊗[R] M) N :=
  (⅟(2 : A) • (polarBilin Q).liftBaseChange A).toQuadraticMap

@[simp]
theorem liftBaseChange_tmul (Q : QuadraticMap R M N) (a : A) (m : M) :
    Q.liftBaseChange A (a ⊗ₜ m) = (a * a) • Q m := by
  simp [liftBaseChange, polar_self, smul_comm (a * a), ← ofNat_smul_eq_nsmul (R := A), smul_smul]

theorem liftBaseChange_one_tmul (Q : QuadraticMap R M N) (m : M) :
    Q.liftBaseChange A (1 ⊗ₜ m) = Q m := by
  simp

/-- `Q.liftBaseChange A` is the unique `A`-quadratic map on `A ⊗[R] M` agreeing with `Q` on the
pure tensors `1 ⊗ₜ m`. -/
theorem eq_liftBaseChange_iff {Q : QuadraticMap R M N} {Q' : QuadraticMap A (A ⊗[R] M) N} :
    Q' = Q.liftBaseChange A ↔ ∀ m, Q' (1 ⊗ₜ m) = Q m :=
  ⟨fun h m ↦ by simp [h], fun h ↦ baseChange_ext fun m ↦ by simp [h]⟩

/-- The extension of `Q` is the unique `A`-quadratic map on `A ⊗[R] M` agreeing with `Q` on the
pure tensors `1 ⊗ₜ m`. -/
theorem existsUnique_liftBaseChange (Q : QuadraticMap R M N) :
    ∃! Q' : QuadraticMap A (A ⊗[R] M) N, ∀ m, Q' (1 ⊗ₜ m) = Q m :=
  ⟨Q.liftBaseChange A, liftBaseChange_one_tmul Q, fun _ h ↦ eq_liftBaseChange_iff.mpr h⟩

/-- Extending scalars commutes with pulling back along a linear map: the extension of `Q ∘ f`
is the extension of `Q` composed with the base change of `f`. -/
theorem liftBaseChange_comp_baseChange {M' : Type*} [AddCommGroup M'] [Module R M']
    (Q : QuadraticMap R M N) (f : M' →ₗ[R] M) :
    (Q.liftBaseChange A).comp (f.baseChange A) = (Q.comp f).liftBaseChange A :=
  eq_liftBaseChange_iff.mpr fun m ↦ by simp

/-- The polar form of the extension of `Q` is the extension of the polar form of `Q`. -/
theorem polarBilin_liftBaseChange (Q : QuadraticMap R M N) :
    polarBilin (Q.liftBaseChange A) = (polarBilin Q).liftBaseChange A :=
  LinearMap.BilinMap.eq_liftBaseChange_iff.mpr fun m n ↦ by
    simp [polar, ← tmul_add]

/-- Twice the value of the extension of `Q` at a finite combination `∑ k, d k ⊗ₜ γ k` is the
double sum of the polar values `polar Q (γ k) (γ l)` weighted by `d k * d l`. -/
theorem two_smul_liftBaseChange_sum_tmul {ι : Type*} [Fintype ι] (Q : QuadraticMap R M N)
    (d : ι → A) (γ : ι → M) :
    (2 : A) • Q.liftBaseChange A (∑ k, d k ⊗ₜ γ k) =
      ∑ k, ∑ l, (d k * d l) • polar Q (γ k) (γ l) := by
  rw [ofNat_smul_eq_nsmul, ← polar_self, ← polarBilin_apply_apply, polarBilin_liftBaseChange]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinMap.liftBaseChange_tmul,
    polarBilin_apply_apply]
  exact Finset.sum_comm

/-- For a quadratic map `Q` with values in `A`, twice the value of its extension at a finite
combination `∑ k, d k ⊗ₜ γ k` is the quadratic form at `d` of the matrix of polar values
`polar Q (γ k) (γ l)`. -/
theorem two_mul_liftBaseChange_sum_tmul {ι : Type*} [Fintype ι] (Q : QuadraticMap R M A)
    (d : ι → A) (γ : ι → M) :
    2 * Q.liftBaseChange A (∑ k, d k ⊗ₜ γ k) =
      d ⬝ᵥ (Matrix.of fun k l ↦ polar Q (γ k) (γ l)) *ᵥ d := by
  rw [← smul_eq_mul, two_smul_liftBaseChange_sum_tmul]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, smul_eq_mul]
  exact Fintype.sum_congr _ _ fun k ↦ Fintype.sum_congr _ _ fun l ↦ by ring

/-- The bilinear map associated with the extension of `Q` is the extension of the bilinear map
associated with `Q`, whenever doubling is invertible on `N` as an `R`-module (for instance for
`R = ℤ` and a real vector space `N`). -/
theorem associated_liftBaseChange [Invertible (2 : Module.End R N)] (Q : QuadraticMap R M N) :
    associated (Q.liftBaseChange A) = (associated Q).liftBaseChange A :=
  LinearMap.BilinMap.eq_liftBaseChange_iff.mpr fun m n ↦ by
    simp [associated_apply, ← tmul_add, TauCeti.invOf_two_moduleEnd_apply A]

/-- Over a localization `A` of `R` at `S`, every `x : A ⊗[R] M` is a fraction: some `s ∈ S`
carries it to a pure tensor `1 ⊗ₜ m`, and then the value of the extension of `Q` at `x`, multiplied
by `s * s`, is `Q m`. -/
theorem exists_smul_liftBaseChange_eq (S : Submonoid R) [IsLocalization S A]
    (Q : QuadraticMap R M N) (x : A ⊗[R] M) :
    ∃ (s : S) (m : M), (s : R) • x = 1 ⊗ₜ m ∧ ((s : R) * s) • Q.liftBaseChange A x = Q m := by
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj S (TensorProduct.mk R A M 1) x
  have hx : (s : R) • x = 1 ⊗ₜ m := by simpa [Submonoid.smul_def] using hs
  exact ⟨s, m, hx, by rw [← map_smul_of_tower, hx, liftBaseChange_one_tmul]⟩

end QuadraticMap

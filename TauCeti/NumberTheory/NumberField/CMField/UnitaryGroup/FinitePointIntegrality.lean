/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar.Torsion

/-!
# Integrality at finite points under Heisenberg translations

Evaluating a theta function of a translated vector at a finite point gives the value at
another finite point times a finite adelic phase. The phase and the semicharacter used to
sign a translation are roots of unity, so both drop out under a valuation of `ℂ`, as do the
values of the self-dual character, of the finite datum and of the scalar relating `ϱ_f(x) ϱ_f(y)`
to `ϱ_f(x + y)`. Finite sums
of signed translates therefore preserve integrality of all finite-point theta values. The
argument only needs the Heisenberg product law and linearity of the theta functional.

The same roots of unity have norm one after any ring homomorphism `σ` from `ℂ` to a normed ring
with multiplicative norm, such as a ring endomorphism of `ℂ` or an isomorphism
`ℂ ≃+* PadicAlgCl p`. So a sum of `#S` signed translates of a vector whose finite-point theta
values have images under `σ` of norm at most `B` has finite-point theta values with images of norm
at most `#S * B`
(`TauCeti.WeilData.norm_map_le_of_eq_sum_semichar_smul`).

This is the integrality argument of `New.Space.norm_mul_vacElem_le_one_of_eq_sum` in
`Lib/Weil/Construction/FourierInversion.lean` of [lsernau/grh-lean][short-proof]; the bound for
conjugates is the conjugate bound of `New.Parameters.exists_mul_vacElem_integral_bounded` in
`src/New/Derivatives/Vacuum/IntegralVacuum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from lsernau/grh-lean).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/FourierInversion.lean
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  (W : WeilData Φ) {n : Type*} [Fintype n]
  {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation ℂ Γ₀)

/-- The values of the self-dual character `ψ₀` are units for every valuation. -/
@[simp↓] theorem valuation_selfDualAddChar (z : 𝔸ᶠ[E]) : v (W.selfDualAddChar z : ℂ) = 1 := by
  rw [selfDualAddChar_apply, v.map_finiteAdeleAddChar]

/-- The factor used to sign a finite translation is a unit for every valuation. -/
@[simp↓] theorem valuation_semichar (a : n → 𝔸ᶠ[E]) : v (W.semichar a : ℂ) = 1 := by
  rw [W.semichar_eq_finiteAdeleAddChar, v.map_finiteAdeleAddChar]

/-- The inverse of the factor used to sign a finite translation is a unit for every valuation. -/
@[simp↓] theorem valuation_semichar_inv (a : n → 𝔸ᶠ[E]) :
    v (((W.semichar a)⁻¹ : Circle) : ℂ) = 1 := by
  rw [W.semichar_eq_finiteAdeleAddChar, ← AddChar.map_neg_eq_inv, v.map_finiteAdeleAddChar]

/-- The factor used to sign a finite translation has absolute value `1` after any multiplicative
map `σ` from `ℂ` to a normed ring with multiplicative norm. -/
@[simp↓] theorem norm_map_semichar {A F : Type*} [NormedRing A] [NormMulClass A] [NormOneClass A]
    [FunLike F ℂ A] [MonoidHomClass F ℂ A] (σ : F) (a : n → 𝔸ᶠ[E]) :
    ‖σ (W.semichar a : ℂ)‖ = 1 := by
  rw [W.semichar_eq_finiteAdeleAddChar, norm_map_finiteAdeleAddChar]

variable [DecidableEq n] {s : n → ℤˣ}

/-- The values of the finite datum `β_f` are units for every valuation. -/
@[simp↓] theorem valuation_finiteDatum (x y : n → 𝔸ᶠ[E]) : v (W.finiteDatum n x y) = 1 := by
  rw [finiteDatum_apply, valuation_selfDualAddChar]

/-- The scalar `(semi(x) semi(y) / semi(x + y)) β_f(x, y)` relating `ϱ_f(x) ϱ_f(y)` and
`ϱ_f(x + y)` on the space of data is a unit for every valuation. -/
theorem valuation_finHeisenbergOp_scalar (x y : n → 𝔸ᶠ[E]) :
    v ((W.semichar x * W.semichar y / W.semichar (x + y) : Circle) * W.finiteDatum n x y : ℂ) =
      1 := by
  simp only [div_eq_mul_inv, Circle.coe_mul, map_mul, W.valuation_semichar,
    W.valuation_semichar_inv, W.valuation_finiteDatum, mul_one]

/-- Between finite vectors the adelic Heisenberg phase is a unit for every valuation,
independently of the signature at infinity. -/
@[simp↓] theorem valuation_adelicHeisenbergDatum_finVec_finVec (s : n → ℤˣ) (x a : n → 𝔸ᶠ[E]) :
    v (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s
      (W.finVec x) (W.finVec a) : ℂ) = 1 := by
  simp [W.finVec_apply, dotProduct]

/-- Between finite vectors the adelic Heisenberg phase has absolute value `1` after any
multiplicative map `σ` from `ℂ` to a normed ring with multiplicative norm, independently of the
signature at infinity. -/
@[simp↓] theorem norm_map_adelicHeisenbergDatum_finVec_finVec {A F : Type*} [NormedRing A]
    [NormMulClass A] [NormOneClass A] [FunLike F ℂ A] [MonoidHomClass F ℂ A] (σ : F)
    (s : n → ℤˣ) (x a : n → 𝔸ᶠ[E]) :
    ‖σ (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s
      (W.finVec x) (W.finVec a) : ℂ)‖ = 1 := by
  simp [W.finVec_apply, dotProduct]

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  (ρ : (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s).Representation M)
  (θ : M →ₗ[ℂ] ℂ)

/-- The valuation of the theta value of a finite translate at `x` is the valuation of the
original theta value at `x + a`. This uses theta values `θ (ρ (finVec x) f)`, rather than the
underlying function values of a reproducing-model vector. -/
@[simp↓] theorem valuation_apply_finVec_apply_finVec (f : M) (x a : n → 𝔸ᶠ[E]) :
    v (θ (ρ (W.finVec x) (ρ (W.finVec a) f))) = v (θ (ρ (W.finVec (x + a)) f)) := by
  rw [ρ.apply_apply, ← W.finVec_add, map_smul]
  simp only [smul_eq_mul, map_mul, W.valuation_adelicHeisenbergDatum_finVec_finVec, one_mul]

/-- The translate by `x`, signed by `semichar x`, of a translate `ρ (finVec z) f` is a multiple of
the translate by `x + z`, by a scalar of valuation one. -/
theorem exists_semichar_smul_apply_finVec_apply_finVec_eq_smul (f : M) (x z : n → 𝔸ᶠ[E]) :
    ∃ a : ℂ, v a = 1 ∧ (W.semichar x : ℂ) • ρ (W.finVec x) (ρ (W.finVec z) f) =
      a • ρ (W.finVec (x + z)) f :=
  ⟨(W.semichar x : ℂ) *
      adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (W.finVec x) (W.finVec z),
    by rw [map_mul, W.valuation_semichar, W.valuation_adelicHeisenbergDatum_finVec_finVec, one_mul],
    by rw [ρ.apply_apply, ← W.finVec_add, smul_smul]⟩

/-- An unnormalized finite sum of signed Heisenberg translates of a vector with integral
finite-point theta values again has integral finite-point theta values. In particular, if the
sum is a scalar multiple of the vacuum, its finite-point theta values are integral. The
second shift may vary by summand, and there is no restriction on the size of the finite sum. -/
theorem valuation_le_one_of_eq_sum_semichar_smul {ι : Type*} (S : Finset ι)
    (a b : ι → n → 𝔸ᶠ[E]) {f g : M} (hf : ∀ x, v (θ (ρ (W.finVec x) f)) ≤ 1)
    (hg : g = ∑ i ∈ S, (W.semichar (a i) : ℂ) • ρ (W.finVec (a i)) (ρ (W.finVec (b i)) f))
    (x : n → 𝔸ᶠ[E]) : v (θ (ρ (W.finVec x) g)) ≤ 1 := by
  rw [hg, map_sum, map_sum]
  refine v.map_sum_le fun i _ ↦ ?_
  simpa only [map_smul, smul_eq_mul, map_mul, W.valuation_semichar, one_mul,
    W.valuation_apply_finVec_apply_finVec] using hf ((x + a i) + b i)

/-- After a multiplicative map `σ` from `ℂ` to a normed ring with multiplicative norm, the norm
of the theta value of a finite translate at `x` is that of the original theta value at `x + a`. -/
@[simp↓] theorem norm_map_apply_finVec_apply_finVec {A F : Type*} [NormedRing A] [NormMulClass A]
    [NormOneClass A] [FunLike F ℂ A] [MonoidHomClass F ℂ A] (σ : F) (f : M) (x a : n → 𝔸ᶠ[E]) :
    ‖σ (θ (ρ (W.finVec x) (ρ (W.finVec a) f)))‖ = ‖σ (θ (ρ (W.finVec (x + a)) f))‖ := by
  rw [ρ.apply_apply, ← W.finVec_add, map_smul]
  simp only [smul_eq_mul, map_mul, norm_mul, W.norm_map_adelicHeisenbergDatum_finVec_finVec,
    one_mul]

/-- For a ring homomorphism `σ` from `ℂ` to a normed ring with multiplicative norm, a finite sum
of `#S` signed Heisenberg translates of a vector whose finite-point theta values have images
under `σ` of norm at most `B` has finite-point theta values whose images have norm at most
`#S * B`. -/
theorem norm_map_le_of_eq_sum_semichar_smul {A F : Type*} [NormedRing A] [NormMulClass A]
    [NormOneClass A] [FunLike F ℂ A] [RingHomClass F ℂ A] (σ : F) {ι : Type*} (S : Finset ι)
    (a b : ι → n → 𝔸ᶠ[E]) {f g : M} {B : ℝ} (hf : ∀ x, ‖σ (θ (ρ (W.finVec x) f))‖ ≤ B)
    (hg : g = ∑ i ∈ S, (W.semichar (a i) : ℂ) • ρ (W.finVec (a i)) (ρ (W.finVec (b i)) f))
    (x : n → 𝔸ᶠ[E]) : ‖σ (θ (ρ (W.finVec x) g))‖ ≤ S.card * B := by
  rw [hg, map_sum, map_sum, map_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  simpa only [map_smul, smul_eq_mul, map_mul, norm_mul, W.norm_map_semichar, one_mul,
    W.norm_map_apply_finVec_apply_finVec] using hf ((x + a i) + b i)

end TauCeti.WeilData

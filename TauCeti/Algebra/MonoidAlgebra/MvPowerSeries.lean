/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Multivariable power series over a monoid algebra

For a commutative semiring `R`, an `R`-algebra `A`, a monoid `M` and a type of variables `σ`, the
monoid algebra of `M` over the power-series ring `A⟦σ⟧` maps to the power-series ring over the
monoid algebra `A[M]` by collecting, for each monomial exponent `n : σ →₀ ℕ`, the coefficients of
`Xⁿ` of the monomial coefficients:

```text
∑ₘ φₘ · m  ↦  ∑ₙ (∑ₘ (coeff n φₘ) · m) Xⁿ.
```

This is an `R`-algebra homomorphism `MonoidAlgebra.toMvPowerSeries`, characterised by
`coeff_coeff_toMvPowerSeries`: the coefficient at `m` of the coefficient of `Xⁿ` of the image is
the coefficient of `Xⁿ` of the coefficient at `m` of the argument. It is always injective, and
for a finite monoid `M` it is an isomorphism `MonoidAlgebra.mvPowerSeriesAlgEquiv`. The
one-variable maps `MonoidAlgebra.toPowerSeries` and `MonoidAlgebra.powerSeriesAlgEquiv` are the
case `σ = Unit`.

The finite case writes the ring `ℤ_p⟦X₀, X₁⟧[C]` attached to a finite group `C` as the
power-series ring `ℤ_p[C]⟦X₀, X₁⟧` over the group ring `ℤ_p[C]`; this is how the completed group
algebra of a product `C × ℤ_p²` becomes a two-variable power-series ring over `ℤ_p[C]`.

## Main declarations

* `MonoidAlgebra.toMvPowerSeries R A M σ`: the `R`-algebra homomorphism
  `A⟦σ⟧[M] →ₐ[R] A[M]⟦σ⟧`, with `coeff_coeff_toMvPowerSeries` and `toMvPowerSeries_injective`.
* `MonoidAlgebra.mvPowerSeriesAlgEquiv R A M σ`: the isomorphism `A⟦σ⟧[M] ≃ₐ[R] A[M]⟦σ⟧` for
  finite `M`.
-/

public section

namespace MonoidAlgebra

variable (R : Type*) [CommSemiring R] (A : Type*) [Semiring A] [Algebra R A]
  (M : Type*) [Monoid M] (σ : Type*)

/-- The power series `φ ∈ A⟦σ⟧` with its coefficients placed at `1 ∈ M` commutes with every
monomial `single m 1` read as a constant power series. -/
private theorem commute_mapAlgHom_singleOneAlgHom_C_single (φ : MvPowerSeries σ A) (m : M) :
    Commute (MvPowerSeries.mapAlgHom (σ := σ) (singleOneAlgHom : A →ₐ[R] MonoidAlgebra A M) φ)
      (MvPowerSeries.C (single m (1 : A))) := by
  ext n : 1
  simp [MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_C_mul]

/-- The `R`-algebra homomorphism `A⟦σ⟧[M] →ₐ[R] A[M]⟦σ⟧` collecting the coefficients of `Xⁿ`:
the coefficient at `m` of the coefficient of `Xⁿ` of the image of `x` is the coefficient of `Xⁿ`
of the coefficient at `m` of `x` (`coeff_coeff_toMvPowerSeries`). It is injective, and bijective
for finite `M` (`mvPowerSeriesAlgEquiv`). -/
noncomputable def toMvPowerSeries :
    MonoidAlgebra (MvPowerSeries σ A) M →ₐ[R] MvPowerSeries σ (MonoidAlgebra A M) :=
  liftNCAlgHom (MvPowerSeries.mapAlgHom (σ := σ) (singleOneAlgHom : A →ₐ[R] MonoidAlgebra A M))
    ((MvPowerSeries.C : MonoidAlgebra A M →+* MvPowerSeries σ (MonoidAlgebra A M)).toMonoidHom.comp
      (of A M))
    (commute_mapAlgHom_singleOneAlgHom_C_single R A M σ)

/-- On the monomial `φ · m`, the map to power series over `A[M]` is the power series `φ` with
coefficients placed at `1` (along `singleOneRingHom`), times the constant `m`. -/
theorem toMvPowerSeries_single (m : M) (φ : MvPowerSeries σ A) :
    toMvPowerSeries R A M σ (single m φ) =
      MvPowerSeries.map (singleOneRingHom : A →+* MonoidAlgebra A M) φ *
        MvPowerSeries.C (single m (1 : A)) := by
  ext n m'
  simp [toMvPowerSeries, MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_mul_C]

/-- The characteristic property of `toMvPowerSeries`: the coefficient at `m` of the coefficient
of `Xⁿ` of the image is the coefficient of `Xⁿ` of the coefficient at `m`. -/
@[simp]
theorem coeff_coeff_toMvPowerSeries (x : MonoidAlgebra (MvPowerSeries σ A) M) (n : σ →₀ ℕ)
    (m : M) :
    (MvPowerSeries.coeff n (toMvPowerSeries R A M σ x)).coeff m =
      MvPowerSeries.coeff n (x.coeff m) := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single m' φ =>
    by_cases h : m' = m <;>
      simp [h, toMvPowerSeries_single, MvPowerSeries.coeff_mul_C, single_mul_single, coeff_single]

/-- The map to power series over `A[M]` sends the constant monomial `a · m` to the constant power
series `a · m`. -/
@[simp]
theorem toMvPowerSeries_single_C (m : M) (a : A) :
    toMvPowerSeries R A M σ (single m (MvPowerSeries.C a)) = MvPowerSeries.C (single m a) := by
  simp [toMvPowerSeries_single, ← map_mul, single_mul_single]

/-- The map to power series over `A[M]` sends the variable `X s`, placed at `1 ∈ M`, to `X s`. -/
@[simp]
theorem toMvPowerSeries_single_one_X (s : σ) :
    toMvPowerSeries R A M σ (single 1 (MvPowerSeries.X s)) = MvPowerSeries.X s := by
  simp [toMvPowerSeries_single, ← one_def]

/-- The map to power series over `A[M]` sends the power series `φ`, placed at `1 ∈ M`, to `φ`
with its coefficients read in `A[M]` along `singleOneRingHom`. -/
theorem toMvPowerSeries_single_one (φ : MvPowerSeries σ A) :
    toMvPowerSeries R A M σ (single 1 φ) =
      MvPowerSeries.map (singleOneRingHom : A →+* MonoidAlgebra A M) φ := by
  rw [toMvPowerSeries_single, ← one_def, map_one, mul_one]

/-- The map `A⟦σ⟧[M] → A[M]⟦σ⟧` is injective, for every monoid `M`: it determines all the
coefficients of its argument (`coeff_coeff_toMvPowerSeries`). -/
theorem toMvPowerSeries_injective : Function.Injective (toMvPowerSeries R A M σ) :=
  fun x y h ↦ by
    ext m n
    rw [← coeff_coeff_toMvPowerSeries R A M σ x, ← coeff_coeff_toMvPowerSeries R A M σ y, h]

/-- The power series over `A` of the coefficients at `m` of a power series over `A[M]`. -/
private noncomputable def coeffSeries (ψ : MvPowerSeries σ (MonoidAlgebra A M)) (m : M) :
    MvPowerSeries σ A :=
  fun n ↦ (MvPowerSeries.coeff n ψ).coeff m

private theorem coeff_coeffSeries (ψ : MvPowerSeries σ (MonoidAlgebra A M)) (m : M)
    (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (coeffSeries A M σ ψ m) = (MvPowerSeries.coeff n ψ).coeff m :=
  (rfl)

/-- The map `A⟦σ⟧[M] → A[M]⟦σ⟧` is surjective when `M` is finite: a power series over `A[M]` is
the image of the monoid algebra element whose coefficient at `m` is the power series of the
coefficients at `m`, which is finitely supported in `m` because `M` is finite. -/
theorem toMvPowerSeries_surjective [Finite M] :
    Function.Surjective (toMvPowerSeries R A M σ) :=
  fun ψ ↦ ⟨ofCoeff (Finsupp.equivFunOnFinite.symm (coeffSeries A M σ ψ)),
    MvPowerSeries.ext fun n ↦ MonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ by
      simp [coeff_coeffSeries])⟩

/-- **Multivariable power series over the monoid algebra of a finite monoid.** For a finite monoid
`M`, the monoid algebra of `M` over `A⟦σ⟧` is the power-series ring in the variables `σ` over the
monoid algebra `A[M]`, by collecting the coefficients of `Xⁿ` (`toMvPowerSeries`). -/
noncomputable def mvPowerSeriesAlgEquiv [Finite M] :
    MonoidAlgebra (MvPowerSeries σ A) M ≃ₐ[R] MvPowerSeries σ (MonoidAlgebra A M) :=
  AlgEquiv.ofBijective (toMvPowerSeries R A M σ)
    ⟨toMvPowerSeries_injective R A M σ, toMvPowerSeries_surjective R A M σ⟩

variable [Finite M]

@[simp]
theorem coe_mvPowerSeriesAlgEquiv :
    ⇑(mvPowerSeriesAlgEquiv R A M σ) = toMvPowerSeries R A M σ :=
  (rfl)

/-- The inverse of `mvPowerSeriesAlgEquiv` reads the coefficients back: the coefficient of `Xⁿ`
of the coefficient at `m` of the inverse image of `ψ` is the coefficient at `m` of the coefficient
of `Xⁿ` of `ψ`. -/
@[simp]
theorem coeff_coeff_mvPowerSeriesAlgEquiv_symm (ψ : MvPowerSeries σ (MonoidAlgebra A M)) (m : M)
    (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (((mvPowerSeriesAlgEquiv R A M σ).symm ψ).coeff m) =
      (MvPowerSeries.coeff n ψ).coeff m := by
  rw [← coeff_coeff_toMvPowerSeries R A M σ, ← coe_mvPowerSeriesAlgEquiv,
    AlgEquiv.apply_symm_apply]

/-- The inverse of `mvPowerSeriesAlgEquiv` sends the constant power series `a · m` to the
constant monomial `a · m`. -/
@[simp]
theorem mvPowerSeriesAlgEquiv_symm_C_single (m : M) (a : A) :
    (mvPowerSeriesAlgEquiv R A M σ).symm (MvPowerSeries.C (single m a)) =
      single m (MvPowerSeries.C a) :=
  (mvPowerSeriesAlgEquiv R A M σ).symm_apply_eq.mpr (toMvPowerSeries_single_C R A M σ m a).symm

/-- The inverse of `mvPowerSeriesAlgEquiv` sends the variable `X s` to `X s`, placed at
`1 ∈ M`. -/
@[simp]
theorem mvPowerSeriesAlgEquiv_symm_X (s : σ) :
    (mvPowerSeriesAlgEquiv R A M σ).symm (MvPowerSeries.X s) = single 1 (MvPowerSeries.X s) :=
  (mvPowerSeriesAlgEquiv R A M σ).symm_apply_eq.mpr (toMvPowerSeries_single_one_X R A M σ s).symm

/-- The inverse of `mvPowerSeriesAlgEquiv` sends a power series `φ` with coefficients in `A`, read
in `A[M]⟦σ⟧` along `singleOneRingHom`, to `φ` placed at `1 ∈ M`. -/
@[simp]
theorem mvPowerSeriesAlgEquiv_symm_map_singleOneRingHom (φ : MvPowerSeries σ A) :
    (mvPowerSeriesAlgEquiv R A M σ).symm
        (MvPowerSeries.map (singleOneRingHom : A →+* MonoidAlgebra A M) φ) =
      single 1 φ :=
  (mvPowerSeriesAlgEquiv R A M σ).symm_apply_eq.mpr (toMvPowerSeries_single_one R A M σ φ).symm

end MonoidAlgebra

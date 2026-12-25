/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFreeQuotient.Spec
public import TauCeti.Examples.AlgebraicGeometry.Modules.LocallyFreeQuotient.Cusp.Basic
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.Algebra.CharP.Two

/-!
# Locally free quotients of the differentials of the cusp

Let `k` be a field and `A = k[x, y]/(y² − x³)` the coordinate ring of the cusp. For `u v : A` with
`2yv = 3x²u` there is a `k`-derivation of `A` with `x ↦ u` and `y ↦ v`. It is constructed as the
`ε`-component of the `k`-algebra map `A → A[ε]`, `x ↦ x + uε`, `y ↦ y + vε`, which exists because
`(y + vε)² − (x + uε)³ = (2yv − 3x²u)ε`, and which lies over the identity of `A`. If `u` and `v`
generate the unit ideal, the induced map `Ω[A⁄k] → A` is surjective, and `Spec A` satisfies
`HasLocallyFreeQuotientOfDifferentials k _ 1`.

* In characteristic `2` this applies to `u = 0`, `v = 1`, the partial derivative `∂/∂y`.
* In characteristic `3` this applies to `u = 1`, `v = 0`, the partial derivative `∂/∂x`.

In characteristic `2` the quotient exists even though `Ω[A⁄k]` has the torsion relation `x² dx = 0`
(`cuspX_sq_smul_D_cuspX_eq_zero`, in `LocallyFreeQuotient.Cusp.Basic`), so a locally free quotient
of the differentials need not come from the differentials themselves being locally free.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305,
  Examples 1 and 2.
-/

public section

open AlgebraicGeometry Polynomial KaehlerDifferential TauCeti.AlgebraicGeometry

namespace TauCeti.CuspDifferentialsExample

universe u

noncomputable section

variable {k : Type u} [Field k] (u v : CuspRing k) (h : 2 * cuspY k * v = 3 * cuspX k ^ 2 * u)

/-- For `u v : A` with `2yv = 3x²u`, the `k`-algebra map `A → A[ε]` from the cusp ring to its dual
numbers with `x ↦ x + uε` and `y ↦ y + vε`. -/
def cuspDualMap : CuspRing k →ₐ[k] TrivSqZeroExt (CuspRing k) (CuspRing k) :=
  AdjoinRoot.liftAlgHom _ (aeval (TrivSqZeroExt.inl (cuspX k) + TrivSqZeroExt.inr u))
    (TrivSqZeroExt.inl (cuspY k) + TrivSqZeroExt.inr v) (by
      simp only [cuspPolynomial, eval₂_sub, eval₂_X_pow, eval₂_C]
      ext
      · simp [cuspY_sq]
      · simp [pow_succ, MulOpposite.smul_eq_mul_unop]
        linear_combination h)

/-- The ring map `A → A[ε]` sends `x` to `x + uε`. -/
@[simp]
theorem cuspDualMap_cuspX :
    cuspDualMap u v h (cuspX k) = TrivSqZeroExt.inl (cuspX k) + TrivSqZeroExt.inr u := by
  rw [cuspX_def, cuspDualMap, AdjoinRoot.liftAlgHom_of, aeval_X, cuspX_def]

/-- The ring map `A → A[ε]` sends `y` to `y + vε`. -/
@[simp]
theorem cuspDualMap_cuspY :
    cuspDualMap u v h (cuspY k) = TrivSqZeroExt.inl (cuspY k) + TrivSqZeroExt.inr v := by
  simp [cuspDualMap, cuspY_def]

/-- For `u v : A` with `2yv = 3x²u`, the `k`-derivation of the cusp ring `A` with `x ↦ u` and
`y ↦ v`: the `ε`-component of the `k`-algebra map `A → A[ε]`, `x ↦ x + uε`, `y ↦ y + vε`, which lies
over the identity of `A`. -/
def cuspDerivation : Derivation k (CuspRing k) (CuspRing k) :=
  (derivationToTrivSqZeroExtEquivLift k (CuspRing k) (CuspRing k)).symm ⟨cuspDualMap u v h, by
    ext
    · simp [← cuspX_def]
    · simp [← cuspY_def]⟩

/-- The derivation sends `a` to the `ε`-component of its image in `A[ε]`. -/
theorem cuspDerivation_apply (a : CuspRing k) :
    cuspDerivation u v h a = (cuspDualMap u v h a).snd :=
  derivationToTrivSqZeroExtEquivLift_symm_apply _ a

/-- The derivation sends `x` to `u`. -/
@[simp]
theorem cuspDerivation_cuspX : cuspDerivation u v h (cuspX k) = u := by
  simp [cuspDerivation_apply]

/-- The derivation sends `y` to `v`. -/
@[simp]
theorem cuspDerivation_cuspY : cuspDerivation u v h (cuspY k) = v := by
  simp [cuspDerivation_apply]

/-- The linear map `Ω[A⁄k] → A^1` on the differentials of the cusp ring with `dx ↦ u` and
`dy ↦ v`. -/
def cuspDifferentialsMap : Ω[CuspRing k⁄k] →ₗ[CuspRing k] (Fin 1 → CuspRing k) :=
  LinearMap.pi fun _ ↦ (cuspDerivation u v h).liftKaehlerDifferential

/-- The map `Ω[A⁄k] → A^1` sends `dx` to `u`. -/
@[simp]
theorem cuspDifferentialsMap_D_cuspX :
    cuspDifferentialsMap u v h (D k (CuspRing k) (cuspX k)) = fun _ ↦ u := by
  funext j
  simp [cuspDifferentialsMap]

/-- The map `Ω[A⁄k] → A^1` sends `dy` to `v`. -/
@[simp]
theorem cuspDifferentialsMap_D_cuspY :
    cuspDifferentialsMap u v h (D k (CuspRing k) (cuspY k)) = fun _ ↦ v := by
  funext j
  simp [cuspDifferentialsMap]

variable {u v}

/-- If `u` and `v` generate the unit ideal, the map `Ω[A⁄k] → A^1` with `dx ↦ u` and `dy ↦ v` is
surjective. -/
theorem cuspDifferentialsMap_surjective (huv : IsCoprime u v) :
    Function.Surjective (cuspDifferentialsMap u v h) := fun w ↦ by
  obtain ⟨a, b, hab⟩ := huv
  refine ⟨w 0 • (a • D k (CuspRing k) (cuspX k) + b • D k (CuspRing k) (cuspY k)),
    funext fun j ↦ ?_⟩
  simp [Subsingleton.elim j 0, ← mul_add, hab]

include h in
/-- If `u v : A` generate the unit ideal and `2yv = 3x²u`, then `dx ↦ u`, `dy ↦ v` is a locally free
quotient of rank `1` of the differentials of the cusp. -/
theorem hasLocallyFreeQuotientOfDifferentials_cusp (huv : IsCoprime u v) :
    HasLocallyFreeQuotientOfDifferentials k (Spec (.of (CuspRing k))) 1 :=
  hasLocallyFreeQuotientOfDifferentials_Spec_of_surjective k (.of (CuspRing k)) _
    (cuspDifferentialsMap_surjective h huv)

/-- **The cusp over a field of characteristic `2` has a locally free quotient of rank `1` of its
differentials**: `dx ↦ 0`, `dy ↦ 1`. -/
theorem hasLocallyFreeQuotientOfDifferentials_cusp_of_two_eq_zero (h2 : (2 : k) = 0) :
    HasLocallyFreeQuotientOfDifferentials k (Spec (.of (CuspRing k))) 1 :=
  hasLocallyFreeQuotientOfDifferentials_cusp (u := 0) (v := 1)
    (by simp [(two_eq_zero_of_algebra h2 : (2 : CuspRing k) = 0)])
    (isCoprime_zero_left.mpr isUnit_one)

/-- **The cusp over a field of characteristic `3` has a locally free quotient of rank `1` of its
differentials**: `dx ↦ 1`, `dy ↦ 0`. -/
theorem hasLocallyFreeQuotientOfDifferentials_cusp_of_three_eq_zero (h3 : (3 : k) = 0) :
    HasLocallyFreeQuotientOfDifferentials k (Spec (.of (CuspRing k))) 1 :=
  have h3' : (3 : CuspRing k) = 0 := by
    rw [← map_ofNat (algebraMap k (CuspRing k)) 3, h3, map_zero]
  hasLocallyFreeQuotientOfDifferentials_cusp (u := 1) (v := 0) (by simp [h3'])
    (isCoprime_zero_right.mpr isUnit_one)

-- In characteristic `2` the differentials still have the torsion relation `x² dx = 0`.
example (h2 : (2 : k) = 0) : cuspX k ^ 2 • D k (CuspRing k) (cuspX k) = 0 :=
  cuspX_sq_smul_D_cuspX_eq_zero h2

end

end TauCeti.CuspDifferentialsExample

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.Scale
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Evaluation

/-!
# Scaling the coordinates of a completed Laurent ring

Let `S = A[x_i^{±1} : i ∈ K]` be a Laurent ring and `S⟦h⟧` the ring of power series over it. It is
the `h`-adic completion of the Laurent ring `A⟦h⟧[x_i^{±1}]`, which maps to it by
`TauCeti.LaurentRing.toCompleted`. A family `u` of units of `A⟦h⟧` scales the coordinates of the
completed ring as well: `TauCeti.LaurentRing.completedScale u` is the unique `A⟦h⟧`-algebra
automorphism of `S⟦h⟧` with `x_i ↦ u_i x_i`. It extends the scaling
`TauCeti.LaurentRing.scale u` of the Laurent ring over `A⟦h⟧`, and scalings compose like the
families of units.

A power series over `S` can involve infinitely many monomials `x^m`, each scaled by its own unit
`∏ᵢ u_i ^ (m_i)` of `A⟦h⟧`, so the automorphism is not computed coefficient by coefficient; it is
constructed by evaluating power series over `S` in the `h`-adically complete ring `S⟦h⟧`. The units
`u_i` may depend on `h`. For `u_i = 1 + h`, scaling one coordinate is the `q`-shift
`x_i ↦ q x_i` at `q = 1 + h`, on which `q`-connections over the completed torus are based.

## Main definitions

* `TauCeti.LaurentRing.toCompleted`: the canonical map from the Laurent ring over `A⟦h⟧` to the
  power series over the Laurent ring.
* `TauCeti.LaurentRing.completedUnitX`: the coordinates as units of `S⟦h⟧`.
* `TauCeti.LaurentRing.completedScale`: the homomorphism from families of units of `A⟦h⟧` to
  `A⟦h⟧`-algebra automorphisms of `S⟦h⟧`.

## Main results

* `TauCeti.LaurentRing.completed_algHom_ext`: an `A⟦h⟧`-algebra endomorphism of `S⟦h⟧` is
  determined by its values on the coordinates.
* `TauCeti.LaurentRing.completedScale_toCompleted`: the scaling extends the scaling of the Laurent
  ring over `A⟦h⟧`.
* `TauCeti.LaurentRing.completedScale_C_single`: its value on monomials.
* `TauCeti.LaurentRing.constantCoeff_completedScale`: modulo `h` it is the scaling by the constant
  coefficients of the units.

## References

* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, §3 and §7.
-/

public section

noncomputable section

open AddMonoidAlgebra
open scoped PowerSeries

namespace TauCeti

namespace LaurentRing

variable {A K : Type*} [CommRing A]

/-! ### The Laurent ring over the power series ring -/

/-- The coordinate `x_i` as a unit of the power series over a Laurent ring. -/
def completedUnitX (i : K) : (LaurentRing A K)⟦X⟧ˣ :=
  Units.map ((PowerSeries.C : LaurentRing A K →+* _) : LaurentRing A K →* (LaurentRing A K)⟦X⟧)
    (unitX i)

@[simp]
theorem val_completedUnitX (i : K) :
    ((completedUnitX i : (LaurentRing A K)⟦X⟧ˣ) : (LaurentRing A K)⟦X⟧) =
      PowerSeries.C (X i) := by
  simp [completedUnitX]

variable (A K) in
/-- The canonical map from the Laurent ring over `A⟦h⟧` to the power series over the Laurent ring
over `A`, sending `x_i` to the constant series `x_i`. -/
def toCompleted : LaurentRing A⟦X⟧ K →ₐ[A⟦X⟧] (LaurentRing A K)⟦X⟧ :=
  aeval completedUnitX

@[simp]
theorem toCompleted_X (i : K) :
    toCompleted A K (X i) = PowerSeries.C (X i : LaurentRing A K) := by
  simp [toCompleted]

/-- The canonical map sends the monomial `r x^m` to the constant series `x^m` multiplied by `r`. -/
@[simp]
theorem toCompleted_single (m : K →₀ ℤ) (r : A⟦X⟧) :
    toCompleted A K (single m r) = r • PowerSeries.C (single m 1 : LaurentRing A K) := by
  -- Over `A`, the constant series are the evaluation at the units `x_i`.
  have h : IsScalarTower.toAlgHom A (LaurentRing A K) (LaurentRing A K)⟦X⟧ =
      aeval completedUnitX :=
    aeval_unique _ _ fun i ↦ by simp
  have hm := DFunLike.congr_fun h (single m 1)
  rw [aeval_single, one_smul, IsScalarTower.coe_toAlgHom', PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] at hm
  rw [toCompleted, aeval_single, hm]

private theorem C_smul_C_single (m : K →₀ ℤ) (r : A) :
    (PowerSeries.C r : A⟦X⟧) • PowerSeries.C (single m 1 : LaurentRing A K) =
      PowerSeries.C (single m r) := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply'', PowerSeries.map_C, ← map_mul,
    ← Algebra.smul_def, smul_single, smul_eq_mul, mul_one]

/-- The canonical map sends a Laurent polynomial whose coefficients are constant series to the
constant series on it. -/
@[simp]
theorem toCompleted_mapRingHom_C (f : LaurentRing A K) :
    toCompleted A K (mapRingHom (K →₀ ℤ) (PowerSeries.C (R := A)) f) = PowerSeries.C f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single m r => rw [mapRingHom_single, toCompleted_single, C_smul_C_single]

/-- An `A⟦h⟧`-algebra endomorphism of the power series over a Laurent ring fixes `h`. -/
private theorem algHom_X (f : (LaurentRing A K)⟦X⟧ →ₐ[A⟦X⟧] (LaurentRing A K)⟦X⟧) :
    f PowerSeries.X = PowerSeries.X := by
  simpa [PowerSeries.algebraMap_apply''] using f.commutes PowerSeries.X

/-- An `A⟦h⟧`-algebra endomorphism of the power series over a Laurent ring is determined by its
values on the coordinates. No continuity is assumed. -/
theorem completed_algHom_ext ⦃f g : (LaurentRing A K)⟦X⟧ →ₐ[A⟦X⟧] (LaurentRing A K)⟦X⟧⦄
    (h : ∀ i, f (PowerSeries.C (X i)) = g (PowerSeries.C (X i))) : f = g := by
  have hL : f.comp (toCompleted A K) = g.comp (toCompleted A K) :=
    algHom_ext fun i ↦ by simpa using h i
  refine AlgHom.toRingHom_injective <| PowerSeries.ringHom_ext_of_mem
    (I := .span {PowerSeries.X}) (RingHom.ext fun s ↦ ?_) ?_ ?_
  · simpa using DFunLike.congr_fun hL (mapRingHom (K →₀ ℤ) (PowerSeries.C (R := A)) s)
  · simp [algHom_X]
  · simp [algHom_X]

/-! ### Scaling the coordinates -/

/-- The `A⟦h⟧`-algebra endomorphism underlying `TauCeti.LaurentRing.completedScale`: on the constant
series it is the scaling of the Laurent ring over `A⟦h⟧`, and it fixes `h`. -/
private def completedScaleHom (u : K → A⟦X⟧ˣ) :
    (LaurentRing A K)⟦X⟧ →ₐ[A⟦X⟧] (LaurentRing A K)⟦X⟧ :=
  let φ := PowerSeries.adicEval₂Hom
    ((toCompleted A K : LaurentRing A⟦X⟧ K →+* _).comp <|
      (scale u : LaurentRing A⟦X⟧ K →+* _).comp <|
        mapRingHom (K →₀ ℤ) (PowerSeries.C (R := A)))
    (.span {PowerSeries.X}) (Ideal.mem_span_singleton_self _)
  { φ with
    commutes' := RingHom.congr_fun <| show φ.comp (algebraMap A⟦X⟧ _) = algebraMap A⟦X⟧ _ from
      PowerSeries.ringHom_ext_of_mem (I := .span {PowerSeries.X})
        (RingHom.ext fun a ↦ by simp [φ, PowerSeries.algebraMap_apply'', C_smul_C_single])
        (by simp [φ, PowerSeries.algebraMap_apply''])
        (by simp [φ, PowerSeries.algebraMap_apply'']) }

private theorem completedScaleHom_C_X (u : K → A⟦X⟧ˣ) (i : K) :
    completedScaleHom u (PowerSeries.C (X i)) =
      (u i : A⟦X⟧) • PowerSeries.C (X i : LaurentRing A K) := by
  simp [completedScaleHom]

/-- The **scaling** `x_i ↦ u_i x_i` of the coordinates of the power series over a Laurent ring by a
family of units of `A⟦h⟧`, as a homomorphism from families of units to `A⟦h⟧`-algebra
automorphisms. It extends the scaling `TauCeti.LaurentRing.scale u` of the Laurent ring over `A⟦h⟧`
(`TauCeti.LaurentRing.completedScale_toCompleted`). -/
def completedScale : (K → A⟦X⟧ˣ) →* ((LaurentRing A K)⟦X⟧ ≃ₐ[A⟦X⟧] (LaurentRing A K)⟦X⟧) :=
  (AlgEquiv.algHomUnitsEquiv _ _).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun := completedScaleHom
      map_one' := completed_algHom_ext fun i ↦ by simp [completedScaleHom_C_X]
      map_mul' u v := completed_algHom_ext fun i ↦ by
        simp [completedScaleHom_C_X, smul_smul, mul_comm] }

/-- The scaling by `u` sends the coordinate `x_i` to `u_i x_i`. -/
@[simp]
theorem completedScale_C_X (u : K → A⟦X⟧ˣ) (i : K) :
    completedScale u (PowerSeries.C (X i)) =
      (u i : A⟦X⟧) • PowerSeries.C (X i : LaurentRing A K) :=
  completedScaleHom_C_X u i

/-- The scaling by `u` fixes `h`. -/
@[simp]
theorem completedScale_X (u : K → A⟦X⟧ˣ) :
    completedScale u (PowerSeries.X : (LaurentRing A K)⟦X⟧) = PowerSeries.X :=
  algHom_X (completedScale u : (LaurentRing A K)⟦X⟧ →ₐ[A⟦X⟧] (LaurentRing A K)⟦X⟧)

/-- **Uniqueness of the scaling**: an `A⟦h⟧`-algebra endomorphism sending each coordinate `x_i` to
`u_i x_i` is the scaling by `u`. -/
theorem eq_completedScale (f : (LaurentRing A K)⟦X⟧ →ₐ[A⟦X⟧] (LaurentRing A K)⟦X⟧)
    (u : K → A⟦X⟧ˣ) (h : ∀ i, f (PowerSeries.C (X i)) =
      (u i : A⟦X⟧) • PowerSeries.C (X i : LaurentRing A K)) :
    f = (completedScale u : (LaurentRing A K)⟦X⟧ →ₐ[A⟦X⟧] (LaurentRing A K)⟦X⟧) :=
  completed_algHom_ext fun i ↦ by rw [h, AlgEquiv.coe_toAlgHom, completedScale_C_X]

/-- The scaling of the power series over a Laurent ring extends the scaling of the Laurent ring over
`A⟦h⟧`. -/
@[simp]
theorem completedScale_toCompleted (u : K → A⟦X⟧ˣ) (f : LaurentRing A⟦X⟧ K) :
    completedScale u (toCompleted A K f) = toCompleted A K (scale u f) := by
  have h : (completedScale u : (LaurentRing A K)⟦X⟧ →ₐ[A⟦X⟧] _).comp (toCompleted A K) =
      (toCompleted A K).comp (scale u : LaurentRing A⟦X⟧ K →ₐ[A⟦X⟧] _) :=
    algHom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h f

/-- The scaling by `u` multiplies the monomial `x^m` by `∏ᵢ u_i ^ (m_i)`. -/
theorem completedScale_C_single (u : K → A⟦X⟧ˣ) (m : K →₀ ℤ) (r : A) :
    completedScale u (PowerSeries.C (single m r)) =
      ((m.prod fun i n ↦ u i ^ n : A⟦X⟧ˣ) : A⟦X⟧) •
        PowerSeries.C (single m r : LaurentRing A K) := by
  rw [← toCompleted_mapRingHom_C, completedScale_toCompleted, mapRingHom_single, scale_single,
    toCompleted_single, toCompleted_single, mul_smul]

/-- Modulo `h`, the scaling by `u` is the scaling by the constant coefficients of the units. -/
@[simp]
theorem constantCoeff_completedScale (u : K → A⟦X⟧ˣ) (f : (LaurentRing A K)⟦X⟧) :
    PowerSeries.constantCoeff (completedScale u f) =
      scale (fun i ↦ Units.map ((PowerSeries.constantCoeff : A⟦X⟧ →+* A) : A⟦X⟧ →* A) (u i))
        (PowerSeries.constantCoeff f) := by
  have : IsScalarTower A A⟦X⟧ (LaurentRing A K)⟦X⟧ := .of_algebraMap_eq fun a ↦ by
    simp [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply'']
  -- Both sides are ring homomorphisms killing `h`, and they agree on the constant series because
  -- they do so on the coordinates.
  have hC : ((PowerSeries.constantCoeffAlgHom A).comp
      ((completedScale u).toAlgHom.restrictScalars A)).comp
        (IsScalarTower.toAlgHom A (LaurentRing A K) (LaurentRing A K)⟦X⟧) =
      (scale fun i ↦ Units.map ((PowerSeries.constantCoeff : A⟦X⟧ →+* A) : A⟦X⟧ →* A) (u i) :
        LaurentRing A K →ₐ[A] LaurentRing A K) :=
    algHom_ext fun i ↦ by
      simp [Algebra.smul_def, PowerSeries.algebraMap_apply'']
  have h : (PowerSeries.constantCoeff (R := LaurentRing A K)).comp
      (completedScale u : (LaurentRing A K)⟦X⟧ →+* _) =
        (scale (fun i ↦ Units.map ((PowerSeries.constantCoeff : A⟦X⟧ →+* A) : A⟦X⟧ →* A) (u i)) :
          LaurentRing A K →+* _).comp PowerSeries.constantCoeff :=
    PowerSeries.ringHom_ext_of_mem (I := ⊥)
      (RingHom.ext fun s ↦ by simpa [PowerSeries.algebraMap_apply] using DFunLike.congr_fun hC s)
      (by simp) (by simp)
  exact RingHom.congr_fun h f

end LaurentRing

end TauCeti

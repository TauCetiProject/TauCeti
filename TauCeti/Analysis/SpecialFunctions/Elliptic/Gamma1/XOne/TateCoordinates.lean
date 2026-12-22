/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Holomorphic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm
public import TauCeti.NumberTheory.ModularForms.WeakForm.FunctionField
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm.WeakForm

/-!
# The Tate coordinates on the compactified modular curve `X₁(N)`

For `N ≥ 4`, the point of the fine moduli scheme `Y₁(N)` attached to `z ∈ ℍ` has coordinates the
Tate normal form coefficients `(a(z), b(z))` of `E_z = ℂ / (ℤ z + ℤ)` with the point `1 / N`. The
functions `a` and `b` are holomorphic and `Γ₁(N)`-invariant on `ℍ`, and they grow at most
exponentially at every cusp: they are weak forms of weight `0` for `Γ₁(N)`
(`UpperHalfPlane.isWeakForm_fst_tateNormalFormCoeffs_pointedWeierstrassCurve`,
`UpperHalfPlane.isWeakForm_snd_tateNormalFormCoeffs_pointedWeierstrassCurve`). This makes them
meromorphic at the cusps (`TauCeti.IsWeakForm.meromorphicFunction`), so that they are meromorphic
functions on the compact Riemann surface `X₁(N) = Γ₁(N) \ ℍ*` (`TauCeti.tateAMeromorphicFunction`,
`TauCeti.tateBMeromorphicFunction`). No expansion at the cusps is computed.

On the image of `ℍ` the functions `a` and `b` have no poles and the discriminant `Δ(a, b)` has no
zeros, so an element `r` of `ℤ[A, B][Δ⁻¹]` gives a meromorphic function `r(a, b)` without poles
there (`TauCeti.tateCoordinateHom`).

## Main definitions

* `TauCeti.tateAMeromorphicFunction` and `TauCeti.tateBMeromorphicFunction`: `a` and `b` as
  meromorphic functions on `X₁(N)`.
* `TauCeti.tateCoordinateHom`: the homomorphism `r ↦ r(a, b)` from `ℤ[A, B][Δ⁻¹]` to the
  meromorphic functions on `X₁(N)` without poles on the image of `ℍ`.

## Main results

* `TauCeti.evalFiniteOn_tateCoordinateHom`: the value of `r(a, b)` at the image of `z ∈ ℍ` is `r`
  at the coefficients of the Tate normal form of `(E_z, 1 / N)`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5 and 2.4.
-/

public noncomputable section

open CongruenceSubgroup Subgroup.CompactifiedQuotient UpperHalfPlane
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction WeierstrassCurve
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

variable (N : ℕ) [NeZero N]

/-- The first Tate normal form coefficient `a` of `(E_z, 1 / N)`, as a meromorphic function on the
compactified modular curve `X₁(N)`. Its value at the orbit of `z` is `a(z)`
(`TauCeti.tateAMeromorphicFunction_ofQuotient_mk`). -/
def tateAMeromorphicFunction :
    RiemannSurface.MeromorphicFunction ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient :=
  IsWeakForm.meromorphicFunction
    (UpperHalfPlane.isWeakForm_fst_tateNormalFormCoeffs_pointedWeierstrassCurve (N := N))

/-- The value of `TauCeti.tateAMeromorphicFunction N` at the orbit of `z` is `a(z)`. -/
@[simp]
theorem tateAMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    tateAMeromorphicFunction N (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 :=
  IsWeakForm.meromorphicFunction_ofQuotient_mk _ z

/-- The finite part of `TauCeti.tateAMeromorphicFunction N` at the orbit of `z` is `a(z)`. -/
@[simp]
theorem finitePart_tateAMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    (tateAMeromorphicFunction N).finitePart (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 :=
  RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
    (tateAMeromorphicFunction_ofQuotient_mk N z)

/-- The second Tate normal form coefficient `b` of `(E_z, 1 / N)`, as a meromorphic function on
the compactified modular curve `X₁(N)`. Its value at the orbit of `z` is `b(z)`
(`TauCeti.tateBMeromorphicFunction_ofQuotient_mk`). -/
def tateBMeromorphicFunction :
    RiemannSurface.MeromorphicFunction ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient :=
  IsWeakForm.meromorphicFunction
    (UpperHalfPlane.isWeakForm_snd_tateNormalFormCoeffs_pointedWeierstrassCurve (N := N))

/-- The value of `TauCeti.tateBMeromorphicFunction N` at the orbit of `z` is `b(z)`. -/
@[simp]
theorem tateBMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    tateBMeromorphicFunction N (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 :=
  IsWeakForm.meromorphicFunction_ofQuotient_mk _ z

/-- The finite part of `TauCeti.tateBMeromorphicFunction N` at the orbit of `z` is `b(z)`. -/
@[simp]
theorem finitePart_tateBMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    (tateBMeromorphicFunction N).finitePart (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 :=
  RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
    (tateBMeromorphicFunction_ofQuotient_mk N z)

/-- The Tate coordinate `a` has no pole on the image of `ℍ` in `X₁(N)`. -/
theorem tateAMeromorphicFunction_mem_holomorphicSubalgebra :
    tateAMeromorphicFunction N ∈ holomorphicSubalgebra (Set.range ofQuotient) := by
  rw [mem_holomorphicSubalgebra, Set.forall_mem_range, Quotient.forall]
  exact fun z ↦ by simp

/-- The Tate coordinate `b` has no pole on the image of `ℍ` in `X₁(N)`. -/
theorem tateBMeromorphicFunction_mem_holomorphicSubalgebra :
    tateBMeromorphicFunction N ∈ holomorphicSubalgebra (Set.range ofQuotient) := by
  rw [mem_holomorphicSubalgebra, Set.forall_mem_range, Quotient.forall]
  exact fun z ↦ by simp

variable {N}

/-- Evaluation at the image of `z ∈ ℍ` of the functions without poles on the image of `ℍ` carries
the Tate normal form of the Tate coordinates to that of `(E_z, 1 / N)`. -/
private theorem map_evalFiniteOn_tateNormalForm (z : ℍ) :
    (tateNormalForm (⟨_, tateAMeromorphicFunction_mem_holomorphicSubalgebra N⟩ :
        holomorphicSubalgebra (Set.range ofQuotient))
      ⟨_, tateBMeromorphicFunction_mem_holomorphicSubalgebra N⟩).map
        (evalFiniteOn (Set.mem_range_self (Quotient.mk _ z))).toRingHom =
      tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 := by
  rw [map_tateNormalForm]
  simp

/-- For `N ≥ 4`, the discriminant of the Tate normal form of the Tate coordinates vanishes nowhere
on the image of `ℍ` in `X₁(N)`, so it is a unit among the functions without poles there. -/
theorem isUnit_tateNormalForm_tateMeromorphicFunction_Δ (hN : 4 ≤ N) :
    IsUnit (tateNormalForm (⟨_, tateAMeromorphicFunction_mem_holomorphicSubalgebra N⟩ :
        holomorphicSubalgebra (Set.range ofQuotient))
      ⟨_, tateBMeromorphicFunction_mem_holomorphicSubalgebra N⟩).Δ := by
  have h (z : ℍ) := (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN z)).ne_zero
  simp_rw [← map_evalFiniteOn_tateNormalForm, map_Δ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    evalFiniteOn_apply] at h
  refine isUnit_holomorphicSubalgebra_iff.2 ⟨fun h0 ↦ h UpperHalfPlane.I (by simp [h0]), ?_⟩
  rintro _ ⟨q, rfl⟩ h0
  induction q using Quotient.inductionOn with
  | h z => exact h z (finitePart_of_eq_coe h0)

/-- For `N ≥ 4`, the homomorphism from `ℤ[A, B][Δ⁻¹]` to the functions on `X₁(N)` without poles on
the image of `ℍ` that sends `A` and `B` to the Tate coordinates `a` and `b`. -/
noncomputable def tateCoordinateHom (hN : 4 ≤ N) :
    UniversalTate.Ring →+*
      holomorphicSubalgebra (Set.range (ofQuotient (Γ := (Gamma1 N).map sl2zToPSL2R))) :=
  UniversalTate.lift (isUnit_tateNormalForm_tateMeromorphicFunction_Δ hN)

/-- `tateCoordinateHom` sends `A` to the Tate coordinate `a`. -/
@[simp]
theorem coe_tateCoordinateHom_X_zero (hN : 4 ≤ N) :
    (tateCoordinateHom hN (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0)) : MeromorphicFunction _) =
      tateAMeromorphicFunction N := by
  simp [tateCoordinateHom]

/-- `tateCoordinateHom` sends `B` to the Tate coordinate `b`. -/
@[simp]
theorem coe_tateCoordinateHom_X_one (hN : 4 ≤ N) :
    (tateCoordinateHom hN (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1)) : MeromorphicFunction _) =
      tateBMeromorphicFunction N := by
  simp [tateCoordinateHom]

/-- The value of `r(a, b)` at the image of `z ∈ ℍ`, for `r ∈ ℤ[A, B][Δ⁻¹]`, is `r` at the
coefficients of the Tate normal form of `(E_z, 1 / N)`. -/
theorem evalFiniteOn_tateCoordinateHom (hN : 4 ≤ N) (z : ℍ) (r : UniversalTate.Ring) :
    evalFiniteOn (Set.mem_range_self (Quotient.mk _ z)) (tateCoordinateHom hN r) =
      UniversalTate.lift (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
        (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN z)) r := by
  refine congrArg (· r) (UniversalTate.eq_lift _ (f := (evalFiniteOn
    (Set.mem_range_self (Quotient.mk _ z))).toRingHom.comp (tateCoordinateHom hN)) ?_)
  rw [← map_map, tateCoordinateHom, UniversalTate.map_lift, map_evalFiniteOn_tateNormalForm]

/-- The value of the meromorphic function `r(a, b)` at the image of `z ∈ ℍ`, as a point of the
Riemann sphere, is `r` at the coefficients of the Tate normal form of `(E_z, 1 / N)`. -/
@[simp]
theorem tateCoordinateHom_apply_ofQuotient_mk (hN : 4 ≤ N) (r : UniversalTate.Ring) (z : ℍ) :
    (tateCoordinateHom hN r).val (ofQuotient (Quotient.mk _ z)) =
      (UniversalTate.lift (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
        (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN z)) r :
          ℂ) := by
  rw [← evalFiniteOn_tateCoordinateHom, coe_evalFiniteOn]

/-- The finite part of `r(a, b)` at the image of `z ∈ ℍ`, for `r ∈ ℤ[A, B][Δ⁻¹]`, is `r` at the
coefficients of the Tate normal form of `(E_z, 1 / N)`. -/
@[simp]
theorem finitePart_tateCoordinateHom_ofQuotient_mk (hN : 4 ≤ N) (z : ℍ) (r : UniversalTate.Ring) :
    (tateCoordinateHom hN r).val.finitePart (ofQuotient (Quotient.mk _ z)) =
      UniversalTate.lift (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
        (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN z)) r := by
  rw [← evalFiniteOn_tateCoordinateHom, evalFiniteOn_apply]

end TauCeti

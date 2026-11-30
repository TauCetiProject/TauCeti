/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc.HalfTwist
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Complex.UnitDisc.AdjointBoundary
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Scalar `(0,1)`-forms on the bordered disc in the ambient complex coordinate

The actual covector `d(conj z)` identifies native scalar `(0,1)`-forms with their coefficients
in the ambient complex coordinate, smoothly up to the circle. Evaluating `a d(conj z)` on
the angular tangent vector at `w` gives `-I * conj w * a`. For `a = conj c`, the real-line
boundary condition with twist `k` becomes the rotating-line condition of twist `-k - 2` on
`I * c`. This is the pointwise form of the boundary duality between the Cauchy–Riemann problem
of twist `k` and its formal adjoint of twist `-k - 2`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section C.1.3 (the boundary adjoint duality).
-/

public noncomputable section

open Bundle Complex Function TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped Complex.UnitDisc ComplexConjugate ContDiff Manifold

namespace Complex.UnitClosedDisc

local notation "ID" => closedUpperHalfPlaneModel
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IHom" => ModelWithCorners.prod ID 𝓘(ℝ, ℂ →L[ℝ] ℂ)
local notation "Fac" => fun z : 𝕔𝔻 ↦ TangentSpace ID z →L[ℝ] ℂ

/-- The actual differential of the conjugate of the inclusion into the complex plane. -/
def dzbar (w : 𝕔𝔻) : TangentSpace ID w →L[ℝ] ℂ :=
  mvfderiv ID (fun z : 𝕔𝔻 ↦ conj (z : ℂ)) w

@[simp]
theorem dzbar_apply (w : 𝕔𝔻) (v : TangentSpace ID w) :
    dzbar w v = conj (ambientTangentEquiv w v) := by
  have h := (contMDiff_coe (n := 1)).mdifferentiableAt (x := w) one_ne_zero
  calc
    dzbar w v = Complex.conjCLE (mvfderiv ID ((↑) : 𝕔𝔻 → ℂ) w v) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).mvfderiv_comp_apply h v
    _ = conj (ambientTangentEquiv w v) := congrArg conj (mvfderiv_coe_apply w v)

/-- The differential of the conjugate coordinate is a native `(0,1)`-form. -/
theorem isZeroOneForm_dzbar (w : 𝕔𝔻) :
    (ofBorderedHolomorphic 𝕔𝔻).IsZeroOneForm (V := Trivial 𝕔𝔻 ℂ) (dzbar w) := by
  refine isZeroOneForm_iff.2 fun v ↦ ?_
  rw [dzbar_apply, ambientTangentEquiv_ofBorderedHolomorphic, dzbar_apply,
    map_mul, conj_I, neg_mul, smul_eq_mul]

/-- The native `(0,1)`-form `d(conj z)` varies smoothly on the closed disc. -/
theorem contMDiff_dzbar {n : ℕ∞ω} :
    ContMDiff ID IHom n (fun w ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := Fac) w (dzbar w)) :=
  (((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff (n := n + 1)).comp
    (contMDiff_coe (n := n + 1))).contMDiff_totalSpaceMk_mvfderiv

/-- The coefficient of a scalar `(0,1)`-form in the ambient coordinate is its value on the
intrinsic vector that reads as one in the complex plane. -/
def zeroOneCoefficient {w : 𝕔𝔻} (η : TangentSpace ID w →L[ℝ] ℂ) : ℂ :=
  η ((ambientTangentEquiv w).symm 1)

theorem zeroOneCoefficient_def {w : 𝕔𝔻} (η : TangentSpace ID w →L[ℝ] ℂ) :
    zeroOneCoefficient η = η ((ambientTangentEquiv w).symm 1) :=
  (rfl)

@[simp]
theorem zeroOneCoefficient_smul_dzbar (w : 𝕔𝔻) (a : ℂ) :
    zeroOneCoefficient (a • dzbar w) = a := by
  let v : TangentSpace ID w := (ambientTangentEquiv w).symm 1
  have hv : ambientTangentEquiv w v = 1 := ContinuousLinearEquiv.apply_symm_apply _ _
  calc
    zeroOneCoefficient (a • dzbar w) = a • dzbar w v := zeroOneCoefficient_def _
    _ = a • conj (ambientTangentEquiv w v) := congrArg (a • ·) (dzbar_apply w v)
    _ = a • conj 1 := congrArg (fun z : ℂ ↦ a • conj z) hv
    _ = a := by simp

/-- A scalar `(0,1)`-form is its ambient coefficient times the actual `d(conj z)` covector. -/
theorem eq_zeroOneCoefficient_smul_dzbar {w : 𝕔𝔻} {η : TangentSpace ID w →L[ℝ] ℂ}
    (hη : (ofBorderedHolomorphic 𝕔𝔻).IsZeroOneForm (V := Trivial 𝕔𝔻 ℂ) η) :
    η = zeroOneCoefficient η • dzbar w := by
  let e := ambientTangentEquiv w
  let η' : ℂ →L[ℝ] ℂ := η.comp (e.symm.restrictScalars ℝ : ℂ →L[ℝ] ℂ)
  have hη'_apply (u : ℂ) : η' u = η (e.symm u) :=
    congrArg η (ContinuousLinearEquiv.restrictScalars_apply ℝ e.symm u)
  have hη' (v : ℂ) : η' (I • v) = -(I • η' v) := by
    have hj : e.symm (I • v) = ofBorderedHolomorphic 𝕔𝔻 w (e.symm v) :=
      (map_smul e.symm I v).trans (ofBorderedHolomorphic_apply w (e.symm v)).symm
    rw [hη'_apply, hη'_apply, hj]
    exact isZeroOneForm_iff.1 hη (e.symm v)
  ext v
  have h := DFunLike.congr_fun
    (ContinuousLinearMap.antilinearOfOneL_apply_eq_of_antilinear η' hη') (e v)
  rw [ContinuousLinearMap.antilinearOfOneL_apply_apply, hη'_apply, hη'_apply, smul_eq_mul] at h
  calc
    η v = η (e.symm (e v)) := (congrArg η (e.symm_apply_apply v)).symm
    _ = _ := by rw [← h, smul_apply, dzbar_apply, smul_eq_mul, zeroOneCoefficient_def, mul_comm]

/-- Smooth scalar `(0,1)`-forms have smooth coefficient functions in the ambient coordinate. -/
theorem contMDiff_zeroOneCoefficient {n : ℕ∞ω} {η : ∀ z : 𝕔𝔻, TangentSpace ID z →L[ℝ] ℂ}
    (hη : ContMDiff ID IHom n (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := Fac) z (η z))) :
    ContMDiff ID IC n (fun z ↦ zeroOneCoefficient (η z)) := by
  have h₁ : ContMDiff ID closedUpperHalfPlaneModel.tangent n
      (fun z : 𝕔𝔻 ↦ TotalSpace.mk' ℂ (E := TangentSpace ID) z
        ((ambientTangentEquiv z).symm 1)) :=
    (contMDiff_ambientTangentBundleDiffeomorph_symm.comp
      (Bundle.Trivial.contMDiff_mk_const (I := ID) (1 : ℂ))).congr fun z ↦
      (ambientTangentBundleDiffeomorph_symm_apply ⟨z, (1 : ℂ)⟩).symm
  exact (Bundle.Trivial.contMDiff_mk_iff.1
    (hη.clm_bundle_apply (E₂ := Trivial 𝕔𝔻 ℂ) h₁)).2

/-- Multiplication of the conjugate coordinate covector by a smooth coefficient gives a smooth
native form on the closed disc. -/
theorem contMDiff_smul_dzbar {n : ℕ∞ω} {a : 𝕔𝔻 → ℂ} (ha : ContMDiff ID IC n a) :
    ContMDiff ID IHom n
      (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := Fac) z (a z • dzbar z)) := by
  have h := (TauCeti.contMDiff_hom_bundle_iff (IB := ID) (E₁ := TangentSpace ID)
    (E₂ := Trivial 𝕔𝔻 ℂ) (n := n) dzbar).1 (contMDiff_dzbar (n := n))
  exact (TauCeti.contMDiff_hom_bundle_iff (IB := ID) (E₁ := TangentSpace ID)
    (E₂ := Trivial 𝕔𝔻 ℂ) (n := n) (fun z ↦ a z • dzbar z)).2
    ((ha.comp (contMDiff_proj (TangentSpace ID))).smul_totalSpace h)

/-- Smoothness of a native scalar `(0,1)`-form is equivalent to smoothness of its ambient
coefficient on the closed disc. -/
theorem contMDiff_iff_contMDiff_zeroOneCoefficient {n : ℕ∞ω}
    {η : ∀ z : 𝕔𝔻, TangentSpace ID z →L[ℝ] ℂ}
    (hη : ∀ z, (ofBorderedHolomorphic 𝕔𝔻).IsZeroOneForm (V := Trivial 𝕔𝔻 ℂ) (η z)) :
    ContMDiff ID IHom n (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := Fac) z (η z)) ↔
      ContMDiff ID IC n (fun z ↦ zeroOneCoefficient (η z)) := by
  refine ⟨contMDiff_zeroOneCoefficient, fun ha ↦ (contMDiff_smul_dzbar ha).congr fun z ↦ ?_⟩
  exact congrArg (TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := Fac) z)
    (eq_zeroOneCoefficient_smul_dzbar (hη z))

/-- Evaluation of the conjugate coordinate covector on the angular tangent vector. -/
theorem dzbar_angularTangent (w : 𝕔𝔻) :
    dzbar w (angularTangent w) = -I * conj (w : ℂ) := by
  rw [dzbar_apply, ambientTangentEquiv_angularTangent, map_mul, conj_I]

/-- The angular evaluation of a scalar `(0,1)`-form with ambient coefficient `a` is
`-I * conj w * a`. -/
theorem zeroOneForm_apply_angularTangent {w : 𝕔𝔻} {η : TangentSpace ID w →L[ℝ] ℂ}
    (hη : (ofBorderedHolomorphic 𝕔𝔻).IsZeroOneForm (V := Trivial 𝕔𝔻 ℂ) η) :
    η (angularTangent w) = -I * conj (w : ℂ) * zeroOneCoefficient η := by
  calc
    _ = (zeroOneCoefficient η • dzbar w) (angularTangent w) :=
      DFunLike.congr_fun (eq_zeroOneCoefficient_smul_dzbar hη) _
    _ = _ := by rw [smul_apply, dzbar_angularTangent, smul_eq_mul, mul_comm]

/-- The boundary fixed-line equation for the native angular evaluation is the shifted rotating
line equation for `I` times the conjugate coefficient. -/
theorem zeroOneForm_angularTangent_adjoint_boundary_iff {k : ℤ} {w : 𝕔𝔻}
    (hw : ‖(w : ℂ)‖ = 1) {η : TangentSpace ID w →L[ℝ] ℂ}
    (hη : (ofBorderedHolomorphic 𝕔𝔻).IsZeroOneForm (V := Trivial 𝕔𝔻 ℂ) η) :
    η (angularTangent w) = (w : ℂ) ^ k * conj (η (angularTangent w)) ↔
      I * conj (zeroOneCoefficient η) =
        (w : ℂ) ^ (-k - 2) * conj (I * conj (zeroOneCoefficient η)) := by
  rw [zeroOneForm_apply_angularTangent hη]
  simpa only [conj_conj] using adjoint_boundary_iff (k := k) hw (conj (zeroOneCoefficient η))

/-- A native scalar form's angular evaluation belongs to the actual half-twist real fibre of
index `k` exactly when `I` times the conjugate coefficient belongs to the actual real fibre of
index `-k-2`. Both real fibres are read using their native half-twist isomorphisms. -/
theorem zeroOneForm_angularTangent_halfTwist_iff (k : ℤ) {w : 𝕔𝔻}
    (hw : ‖(w : ℂ)‖ = 1) {η : TangentSpace ID w →L[ℝ] ℂ}
    (hη : (ofBorderedHolomorphic 𝕔𝔻).IsZeroOneForm (V := Trivial 𝕔𝔻 ℂ) η) :
    (∃ r : ℝ, η (angularTangent w) =
      ((halfTwistIso k).hom.fiberMap w (fun _ : Fin 1 ↦ (r : ℂ))) (0 : Fin 1)) ↔
      (∃ r : ℝ, I * conj (zeroOneCoefficient η) =
        ((halfTwistIso (-k - 2)).hom.fiberMap w (fun _ : Fin 1 ↦ (r : ℂ))) (0 : Fin 1)) := by
  have hfib (j : ℤ) (r : ℝ) :
      ((halfTwistIso j).hom.fiberMap w (fun _ : Fin 1 ↦ (r : ℂ))) (0 : Fin 1) =
        (w : ℂ) ^ ((j : ℂ) / 2) * (r : ℂ) := by
    rw [fiberMap_halfTwistIso_hom_of_norm_eq_one j hw]
    -- The fibre map is typed by `Fin (halfTwistCore j).rank`, which is `Fin 1` only by unfolding
    -- the bundle core, so `simp` cannot see the scalar multiple of the identity. Retype it first.
    change (((w : ℂ) ^ ((j : ℂ) / 2) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
      (fun _ : Fin 1 ↦ (r : ℂ))) (0 : Fin 1) = _
    simp only [smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
  refine exists_congr fun r ↦ ?_
  rw [hfib, hfib, zeroOneForm_apply_angularTangent hη]
  simpa only [conj_conj] using adjoint_halfTwist_boundary_iff hw k (conj (zeroOneCoefficient η)) r

end Complex.UnitClosedDisc

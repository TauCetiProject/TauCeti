/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc.HalfTwist
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
import TauCeti.Analysis.Complex.UnitDisc.AdjointBoundary
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ConjCovector

/-!
# Scalar `(0,1)`-forms on the bordered disc in the ambient complex coordinate

The actual covector `d(conj z)` identifies native scalar `(0,1)`-forms with their coefficients
in the ambient complex coordinate, smoothly up to the circle. Evaluating `a d(conj z)` on
the angular tangent vector at `w` gives `-I * conj w * a`. For `a = conj c`, the real-line
boundary condition with twist `k` becomes the rotating-line condition of twist `-k - 2` on
`I * c`.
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
theorem contMDiff_dzbar :
    ContMDiff ID IHom ∞ (fun w ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := Fac) w (dzbar w)) :=
  (((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff (n := ∞ + 1)).comp
    (contMDiff_coe (n := ∞ + 1))).contMDiff_totalSpaceMk_mvfderiv

/-- The coefficient of a scalar `(0,1)`-form in the ambient coordinate is its value on the
intrinsic vector that reads as one in the complex plane. -/
def zeroOneCoefficient {w : 𝕔𝔻} (η : TangentSpace ID w →L[ℝ] ℂ) : ℂ :=
  η ((ambientTangentEquiv w).symm 1)

@[simp]
theorem zeroOneCoefficient_smul_dzbar (w : 𝕔𝔻) (a : ℂ) :
    zeroOneCoefficient (a • dzbar w) = a := by
  let v : TangentSpace ID w := (ambientTangentEquiv w).symm 1
  have hv : ambientTangentEquiv w v = 1 := ContinuousLinearEquiv.apply_symm_apply _ _
  calc
    zeroOneCoefficient (a • dzbar w) = a • dzbar w v := (rfl)
    _ = a • conj (ambientTangentEquiv w v) := congrArg (a • ·) (dzbar_apply w v)
    _ = a • conj 1 := congrArg (fun z : ℂ ↦ a • conj z) hv
    _ = a := by simp

private theorem antilinearCovector_eq_apply_one_mul_conj {η : ℂ →L[ℝ] ℂ}
    (hη : η ∈ antilinearCovectors ℂ) (v : ℂ) : η v = η 1 * conj v := by
  let e : antilinearCovectors ℂ := ⟨η, hη⟩
  let φ := (conjCovectorEquiv ℂ).symm e
  have hφ (u : ℂ) : φ u = u * φ 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul φ u (1 : ℂ)
  have h (u : ℂ) : conj (φ u) = η u := by
    rw [show φ u = conj (η u) from conjCovectorEquiv_symm_apply_apply e u, conj_conj]
  calc
    η v = conj (φ v) := (h v).symm
    _ = η 1 * conj v := by rw [hφ, map_mul, h, mul_comm]

/-- A scalar `(0,1)`-form is its ambient coefficient times the actual `d(conj z)` covector. -/
theorem eq_zeroOneCoefficient_smul_dzbar {w : 𝕔𝔻} {η : TangentSpace ID w →L[ℝ] ℂ}
    (hη : (ofBorderedHolomorphic 𝕔𝔻).IsZeroOneForm (V := Trivial 𝕔𝔻 ℂ) η) :
    η = zeroOneCoefficient η • dzbar w := by
  let e := ambientTangentEquiv w
  let η' : ℂ →L[ℝ] ℂ := η.comp (e.symm.restrictScalars ℝ).toContinuousLinearMap
  have hη' : η' ∈ antilinearCovectors ℂ := by
    refine mem_antilinearCovectors_iff.2 fun v ↦ ?_
    have hj : e.symm (I • v) = ofBorderedHolomorphic 𝕔𝔻 w (e.symm v) :=
      (map_smul e.symm I v).trans (ofBorderedHolomorphic_apply w (e.symm v)).symm
    exact (congrArg η hj).trans (isZeroOneForm_iff.1 hη (e.symm v))
  ext v
  calc
    η v = η' (e v) := (congrArg η (e.symm_apply_apply v)).symm
    _ = η' 1 * conj (e v) := antilinearCovector_eq_apply_one_mul_conj hη' (e v)
    _ = (zeroOneCoefficient η • dzbar w) v := by
      rw [smul_apply, dzbar_apply]
      rfl

/-- Smooth scalar `(0,1)`-forms have smooth coefficient functions in the ambient coordinate. -/
theorem contMDiff_zeroOneCoefficient {η : ∀ z : 𝕔𝔻, TangentSpace ID z →L[ℝ] ℂ}
    (hη : ContMDiff ID IHom ∞ (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := Fac) z (η z))) :
    ContMDiff ID IC ∞ (fun z ↦ zeroOneCoefficient (η z)) := by
  have h₁ : ContMDiff ID closedUpperHalfPlaneModel.tangent ∞
      (fun z : 𝕔𝔻 ↦ TotalSpace.mk' ℂ (E := TangentSpace ID) z
        ((ambientTangentEquiv z).symm 1)) :=
    (ambientTangentBundleDiffeomorph.symm.contMDiff.comp
      (Bundle.Trivial.contMDiff_mk_const (I := ID) (1 : ℂ))).congr fun z ↦
      (ambientTangentBundleDiffeomorph_symm_apply ⟨z, (1 : ℂ)⟩).symm
  exact (Bundle.Trivial.contMDiff_mk_iff.1
    (hη.clm_bundle_apply (E₂ := Trivial 𝕔𝔻 ℂ) h₁)).2

/-- Multiplication of the conjugate coordinate covector by a smooth coefficient gives a smooth
native form on the closed disc. -/
theorem contMDiff_smul_dzbar {a : 𝕔𝔻 → ℂ} (ha : ContMDiff ID IC ∞ a) :
    ContMDiff ID IHom ∞
      (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := Fac) z (a z • dzbar z)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (W := Trivial 𝕔𝔻 ℂ)
    (fun z ↦ a z • dzbar z)).2 fun v hv ↦ ?_
  exact ha.smul_totalSpace (contMDiff_dzbar.clm_bundle_apply (E₂ := Trivial 𝕔𝔻 ℂ) hv)

/-- Smoothness of a native scalar `(0,1)`-form is equivalent to smoothness of its ambient
coefficient on the closed disc. -/
theorem contMDiff_iff_contMDiff_zeroOneCoefficient {η : ∀ z : 𝕔𝔻, TangentSpace ID z →L[ℝ] ℂ}
    (hη : ∀ z, (ofBorderedHolomorphic 𝕔𝔻).IsZeroOneForm (V := Trivial 𝕔𝔻 ℂ) (η z)) :
    ContMDiff ID IHom ∞ (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := Fac) z (η z)) ↔
      ContMDiff ID IC ∞ (fun z ↦ zeroOneCoefficient (η z)) := by
  refine ⟨contMDiff_zeroOneCoefficient, fun ha ↦ (contMDiff_smul_dzbar ha).congr fun z ↦ ?_⟩
  exact congrArg (TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := Fac) z)
    (eq_zeroOneCoefficient_smul_dzbar (hη z))

/-- Evaluation of the conjugate coordinate covector on the angular tangent vector. -/
theorem dzbar_angularTangent (w : 𝕔𝔻) :
    dzbar w (angularTangent w) = -I * conj (w : ℂ) := by
  rw [dzbar_apply, ambientTangentEquiv_angularTangent, map_mul, conj_I]

/-- At a circle point, the angular evaluation of a form with ambient coefficient `a` is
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

private theorem halfTwistPower_shift {w : ℂ} (hw : ‖w‖ = 1) (k : ℤ) :
    w ^ (((-k - 2 : ℤ) : ℂ) / 2) = w⁻¹ * conj (w ^ ((k : ℂ) / 2)) := by
  have hw₀ := norm_ne_zero_iff.1 (hw.trans_ne one_ne_zero)
  have hn : ‖w ^ ((k : ℂ) / 2)‖ = 1 := by
    rw [norm_cpow_of_ne_zero hw₀, hw]
    simp
  have hexp : ((-k - 2 : ℤ) : ℂ) / 2 = -1 + -((k : ℂ) / 2) := by
    push_cast
    ring
  rw [hexp, cpow_add _ _ hw₀, cpow_neg_one, cpow_neg, inv_eq_conj hn]

private theorem angularHalfTwistLine_iff {w : ℂ} (hw : ‖w‖ = 1) (k : ℤ) (c : ℂ) (r : ℝ) :
    -I * conj w * conj c = w ^ ((k : ℂ) / 2) * (r : ℂ) ↔
      I * c = w ^ (((-k - 2 : ℤ) : ℂ) / 2) * (r : ℂ) := by
  have hw₀ := norm_ne_zero_iff.1 (hw.trans_ne one_ne_zero)
  have hcancel : w⁻¹ * (I * w * c) = I * c := by
    field_simp
  let f : ℂ → ℂ := fun u ↦ w⁻¹ * conj u
  have hf : Injective f := (mul_right_injective₀ (inv_ne_zero hw₀)).comp Complex.conjCLE.injective
  refine hf.eq_iff.symm.trans ?_
  change w⁻¹ * conj (-I * conj w * conj c) = w⁻¹ * conj (w ^ ((k : ℂ) / 2) * (r : ℂ)) ↔ _
  simp only [map_mul, map_neg, conj_I, _root_.neg_neg, conj_conj, conj_ofReal, hcancel]
  rw [halfTwistPower_shift hw, mul_assoc]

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
    rfl
  refine exists_congr fun r ↦ ?_
  rw [hfib, hfib, zeroOneForm_apply_angularTangent hη]
  simpa only [conj_conj] using angularHalfTwistLine_iff hw k (conj (zeroOneCoefficient η)) r

end Complex.UnitClosedDisc

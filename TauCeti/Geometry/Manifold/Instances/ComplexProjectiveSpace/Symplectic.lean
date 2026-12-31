/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.FubiniStudy
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Basic
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Descent
public import TauCeti.Geometry.Symplectic.Manifold.Rescale
import TauCeti.Geometry.Contact.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# The Fubini–Study symplectic form of complex projective space

Complex projective space `CPⁿ` is the quotient of the unit sphere `S²ⁿ⁺¹` of `ℂⁿ⁺¹` by the circle
acting by unit scalars, and the Hopf projection `TauCeti.ComplexProjectiveSpace.mk` is a smooth
submersion onto it (`TauCeti.ComplexProjectiveSpace.isSubmersion_mk`). This file constructs the
**Fubini–Study form** `ω_FS` of `CPⁿ` as the symplectic reduction of `ℂⁿ⁺¹` by the diagonal circle:
it is the unique two-form on `CPⁿ` whose pullback to `S²ⁿ⁺¹` is `1 / π` times the restriction of
the symplectic form `Im ⟪·, ·⟫_ℂ` of `ℂⁿ⁺¹` (`TauCeti.imInnerSymplecticForm`),

`mk^* ω_FS = π⁻¹ i^* Im ⟪·, ·⟫_ℂ`,

for the inclusion `i : S²ⁿ⁺¹ → ℂⁿ⁺¹`. So `ω_FS(dmk u, dmk w) = Im ⟪u, w⟫_ℂ / π` for tangent
vectors `u, w` of the sphere read in `ℂⁿ⁺¹`
(`TauCeti.ComplexProjectiveSpace.eval₂_fubiniStudyForm_mfderiv_mk`), and `ω_FS` is symplectic
(`TauCeti.ComplexProjectiveSpace.isSymplectic_fubiniStudyForm`).

* **Basicness.** Unit scalars are unitary, so they preserve `Im ⟪·, ·⟫_ℂ` and its restriction to
  the sphere; their orbits are the fibres of `mk`.
* **Null directions.** At a point `x` of the sphere the tangent space is the real orthogonal
  complement of `x`, and `Im ⟪v, w⟫_ℂ = ⟪i v, w⟫_ℝ`. So a tangent vector `v` is null for the
  restricted form exactly when `i v` is a real multiple of `x`, that is, when `v` is a real multiple
  of `i x` (`TauCeti.ComplexProjectiveSpace.ker_bilinFormAt_mpullback_coe_sphere`). These are
  exactly the vertical vectors of `mk` (`TauCeti.ComplexProjectiveSpace.ker_mfderiv_mk`), so the
  descended form is nondegenerate; it is closed because the restricted form is.

**The Fubini–Study Hermitian form.** On a unit vector `x` and representatives real-orthogonal to
`x`, the imaginary part of the homogeneous Fubini–Study Hermitian form
`TauCeti.fubiniStudyHermitian` is `Im ⟪v, w⟫_ℂ / π`
(`TauCeti.im_fubiniStudyHermitian_of_re_inner_eq_zero`). So `ω_FS` is the imaginary part of the
Fubini–Study Hermitian metric
(`TauCeti.ComplexProjectiveSpace.eval₂_fubiniStudyForm_mfderiv_mk_eq_im_fubiniStudyHermitian`),
with the normalization `ω_FS = (i / 2π) ∂ ∂bar log ‖z‖²` of that form. In the affine chart
`X_k ≠ 0`, pulled back along its parametrization `affineParam k`, it is the imaginary part of the
Hermitian form at the homogeneous coordinate vector `affineVector k z` on the lifts
`insertZeroL k v` of tangent vectors
(`TauCeti.ComplexProjectiveSpace.eval₂_mpullback_affineParam_fubiniStudyForm`), whose coordinate
expression is `TauCeti.ComplexProjectiveSpace.fubiniStudyHermitian_affineVector_insertZeroL`. The
derivative of the unit representative `a(z) / ‖a(z)‖` differs from `‖a(z)‖⁻¹` times the lift by a
real multiple of `a(z)`, which the Hermitian form does not see.

**Compatibility with the complex structure.** The tangent space of `CPⁿ` at `x` is `ℂⁿ`, read in the
preferred chart `X_k ≠ 0` at `x`, whose parametrization `affineParam k` has the identity as
derivative at the chart point of `x`. So the chart expression computes `ω_FS` at `x` directly:
`ω_FS(v, w) = Im H(v', w')`, for the Fubini–Study Hermitian form `H` at the homogeneous coordinate
vector of `x` and the lifts `v'`, `w'` of `v`, `w`. Since `H` is sesquilinear, `ω_FS` is invariant
under multiplication by `i`, and `ω_FS(v, i v) = Re H(v', v')` is positive for `v ≠ 0`
(`TauCeti.ComplexProjectiveSpace.re_fubiniStudyHermitian_affineVector_insertZeroL_self_pos`). Hence
`ω_FS` is compatible with the standard complex structure of `CPⁿ`
(`TauCeti.ComplexProjectiveSpace.compatible_fubiniStudyForm`): `(CPⁿ, ω_FS, i)` is Kähler.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.fubiniStudyForm n`: the Fubini–Study form of `CPⁿ`.
* `TauCeti.ComplexProjectiveSpace.fubiniStudyClosedForm n`: the Fubini–Study form as a closed
  two-form.

## Main results

* `TauCeti.ComplexProjectiveSpace.ker_bilinFormAt_mpullback_coe_sphere`: the null directions of
  the restriction of `Im ⟪·, ·⟫_ℂ` to `S²ⁿ⁺¹` at `x` are the real multiples of `i x`.
* `TauCeti.ComplexProjectiveSpace.mpullback_mpullback_coe_sphere_of_im_inner_map_map`: this
  restriction is invariant under every map of the sphere induced by a real linear map preserving
  `Im ⟪·, ·⟫_ℂ`, such as a unitary map; a real linear map multiplying `Im ⟪·, ·⟫_ℂ` by `c`
  multiplies it by `c`
  (`TauCeti.ComplexProjectiveSpace.mpullback_mpullback_coe_sphere_of_im_inner_map_map_eq_mul`).
* `TauCeti.ComplexProjectiveSpace.mpullback_smul_mpullback_coe_sphere`: in particular it is
  invariant under the circle acting by unit scalars.
* `TauCeti.ComplexProjectiveSpace.mpullback_mk_fubiniStudyForm`: its pullback to the sphere is
  `π⁻¹` times the restriction of `Im ⟪·, ·⟫_ℂ`.
* `TauCeti.ComplexProjectiveSpace.eq_fubiniStudyForm_iff`: it is the only two-form with this
  pullback.
* `TauCeti.ComplexProjectiveSpace.eval₂_fubiniStudyForm_mfderiv_mk`: its values on images of
  tangent vectors of the sphere.
* `TauCeti.ComplexProjectiveSpace.isSymplectic_fubiniStudyForm`: it is symplectic.
* `TauCeti.ComplexProjectiveSpace.isSmoothForm_fubiniStudyForm`,
  `TauCeti.ComplexProjectiveSpace.mextDeriv_fubiniStudyForm`: it is `C¹` and closed, as the
  integral over spheres requires.
* `TauCeti.ComplexProjectiveSpace.eval₂_fubiniStudyForm_mfderiv_mk_eq_im_fubiniStudyHermitian`:
  it is the imaginary part of the homogeneous Fubini–Study Hermitian form.
* `TauCeti.ComplexProjectiveSpace.eval₂_mpullback_affineParam_fubiniStudyForm` and
  `TauCeti.ComplexProjectiveSpace.eval₂_fubiniStudyForm_mfderiv_affineParam`: its expression in
  the affine chart `X_k ≠ 0`.
* `TauCeti.ComplexProjectiveSpace.compatible_fubiniStudyForm`: it is compatible with the standard
  complex structure of `CPⁿ`.
* `TauCeti.ComplexProjectiveSpace.tames_fubiniStudyClosedForm`: so the closed form tames the
  standard complex structure of `CPⁿ`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (symplectic reduction, with `CPⁿ` as the reduction of `ℂⁿ⁺¹` by the
  diagonal circle).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 5.4 (symplectic reduction).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, (4.4) (the
  normalization `ω_FS = (i / 2π) ∂ ∂bar log ‖z‖²`).
-/

public section

noncomputable section

open Complex (I)
open Function Metric Set
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The restriction of `Im ⟪·, ·⟫_ℂ` to the sphere -/

/-- The restriction to `S²ⁿ⁺¹` of the symplectic form `Im ⟪·, ·⟫_ℂ` of `ℂⁿ⁺¹`. -/
private abbrev sphereForm (n : ℕ) :
    SmoothTwoForm (𝓡 (2 * n + 1)) (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
  SmoothForm.mpullback
    ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
    contMDiff_coe_sphere (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth

/-- The restricted form evaluates as `Im ⟪·, ·⟫_ℂ` on the tangent vectors read in `ℂⁿ⁺¹`. -/
private theorem eval₂_sphereForm (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (u w : TangentSpace (𝓡 (2 * n + 1)) x) :
    SmoothBundleForm.eval₂ (sphereForm n) x u w =
      (⟪mvfderiv (𝓡 (2 * n + 1))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          x u,
        mvfderiv (𝓡 (2 * n + 1))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          x w⟫_ℂ).im := by
  rw [SmoothForm.eval₂_mpullback, SymplecticForm.eval₂_constSmooth_mfderiv_eq,
    imInnerSymplecticForm_apply]

/-- **The null directions of the restriction of `Im ⟪·, ·⟫_ℂ` to the sphere** at `x` are the
tangent vectors carried by the inclusion to real multiples of `i x`: the characteristic foliation
of `S²ⁿ⁺¹ ⊂ ℂⁿ⁺¹` is the foliation by the orbits of the circle acting by unit scalars. -/
theorem ker_bilinFormAt_mpullback_coe_sphere
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    LinearMap.ker ((SmoothForm.mpullback
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
        contMDiff_coe_sphere
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth).bilinFormAt x) =
      (ℝ ∙ (I • (x : EuclideanSpace ℂ (Fin (n + 1))))).comap
        (mvfderiv (𝓡 (2 * n + 1))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          x).toLinearMap := by
  -- `Im ⟪u, i v⟫_ℂ = ⟪u, v⟫_ℝ`, so this is the Hopf line of the round sphere, pulled back along
  -- the injective differential of the inclusion.
  have hK (u v : EuclideanSpace ℂ (Fin (n + 1))) :
      imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1))) u (I • v) = ⟪u, v⟫_ℝ := by
    simp [inner_smul_right, EuclideanSpace.real_inner_eq_re_inner]
  refine (Submodule.comap_map_eq_of_injective
    (injective_mvfderiv_subtypeVal_sphere x) _).symm.trans ?_
  rw [SymplecticForm.map_ker_bilinFormAt_mpullback_coe_sphere _ (K := (I • ·)) hK x]

/-- **Linear maps rescaling `Im ⟪·, ·⟫_ℂ` rescale its restriction to the sphere.** If a smooth map
`f` of `S²ⁿ⁺¹` is the restriction of a real linear map `L` of `ℂⁿ⁺¹` with
`Im ⟪L u, L w⟫_ℂ = c Im ⟪u, w⟫_ℂ`, then `f` pulls the restriction of `Im ⟪·, ·⟫_ℂ` to the sphere
back to `c` times itself. For instance coordinatewise conjugation has `c = -1`. -/
theorem mpullback_mpullback_coe_sphere_of_im_inner_map_map_eq_mul
    {f : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hf : ContMDiff (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) ∞ f)
    (L : EuclideanSpace ℂ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℂ (Fin (n + 1))) (c : ℝ)
    (hL : ∀ u w, (⟪L u, L w⟫_ℂ).im = c * (⟪u, w⟫_ℂ).im) (hfL : ∀ z, (f z : _) = L z) :
    SmoothForm.mpullback f hf
        (SmoothForm.mpullback
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          (contMDiff_coe_sphere (n := 2 * n + 1))
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth) =
      c • SmoothForm.mpullback
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
        contMDiff_coe_sphere
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth := by
  have hL' : SmoothForm.mpullback L L.contMDiff
      (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth =
      c • (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth := by
    refine SmoothBundleForm.ext_eval₂ fun p v w ↦ ?_
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_smul,
      SymplecticForm.eval₂_constSmooth_mfderiv_eq,
      SymplecticForm.fromTangentSpace_constSmooth_apply, mvfderiv_eq_fderiv, L.fderiv]
    simp only [imInnerSymplecticForm_apply, smul_eq_mul]
    exact hL _ _
  rw [SmoothForm.mpullback_mpullback_of_comp_eq _ _ contMDiff_coe_sphere L.contMDiff
    (funext hfL), hL', map_smul]

/-- **Linear symmetries of `Im ⟪·, ·⟫_ℂ` preserve its restriction to the sphere.** If a smooth map
`f` of `S²ⁿ⁺¹` is the restriction of a real linear map `L` of `ℂⁿ⁺¹` preserving `Im ⟪·, ·⟫_ℂ`, then
`f` preserves the restriction of `Im ⟪·, ·⟫_ℂ` to the sphere. -/
theorem mpullback_mpullback_coe_sphere_of_im_inner_map_map
    {f : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hf : ContMDiff (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) ∞ f)
    (L : EuclideanSpace ℂ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℂ (Fin (n + 1)))
    (hL : ∀ u w, (⟪L u, L w⟫_ℂ).im = (⟪u, w⟫_ℂ).im) (hfL : ∀ z, (f z : _) = L z) :
    SmoothForm.mpullback f hf
        (SmoothForm.mpullback
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          (contMDiff_coe_sphere (n := 2 * n + 1))
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth) =
      SmoothForm.mpullback
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
        contMDiff_coe_sphere
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth := by
  rw [mpullback_mpullback_coe_sphere_of_im_inner_map_map_eq_mul hf L 1
    (fun u w ↦ by rw [hL, one_mul]) hfL, one_smul]

/-- **The restriction of `Im ⟪·, ·⟫_ℂ` to the sphere is invariant under the circle** acting by
unit scalars, which acts on `ℂⁿ⁺¹` by unitary maps. -/
theorem mpullback_smul_mpullback_coe_sphere (c : Circle) :
    SmoothForm.mpullback (fun z : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ c • z)
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) c)
        (SmoothForm.mpullback
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          (contMDiff_coe_sphere (n := 2 * n + 1))
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth) =
      SmoothForm.mpullback
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
        contMDiff_coe_sphere
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth :=
  -- Multiplication by `c` on `ℂⁿ⁺¹`, as a real linear map.
  mpullback_mpullback_coe_sphere_of_im_inner_map_map _
    (((c : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (n + 1)))).restrictScalars ℝ)
    (fun u w ↦ by
      simpa using congrArg Complex.im (inner_smul_smul_of_norm_eq_one (Circle.norm_coe c) u w))
    (Circle.coe_smul_sphere c)

/-- The restricted form is basic for the Hopf projection: it is invariant under the circle, whose
orbits are the fibres of `mk`, and the vertical vectors of `mk` are its null directions. -/
private theorem isBasic_sphereForm :
    RoughForm.IsBasic (V := ℝ) 𝓘(ℝ, Fin n → ℂ) (mk n) (sphereForm n).val :=
  SmoothTwoForm.isBasic_of_mpullback_eq_of_ker_mfderiv_le (τ := fun (c : Circle) z ↦ c • z)
    ((contMDiff_mk ∞).mdifferentiable (by simp))
    (fun c ↦ (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) c (n := ∞)).mdifferentiable
      (by simp))
    (fun c ↦ funext fun z ↦ mk_circle_smul n c z)
    (fun x y h ↦ .inr ((mk_eq_mk_iff_exists_circle_smul n y x).1 h.symm))
    (fun x ↦ (ker_mfderiv_mk x).trans_le (ker_bilinFormAt_mpullback_coe_sphere x).ge)
    fun c ↦ by
      simpa only [SmoothForm.coe_mpullback] using
        congrArg Subtype.val (mpullback_smul_mpullback_coe_sphere c)

/-! ### The Fubini–Study form -/

variable (n) in
/-- **The Fubini–Study form** of complex projective space `CPⁿ`: the descent along the Hopf
projection `mk : S²ⁿ⁺¹ → CPⁿ` of `1 / π` times the restriction to `S²ⁿ⁺¹` of the symplectic form
`Im ⟪·, ·⟫_ℂ` of `ℂⁿ⁺¹`. It is the unique two-form with this pullback
(`TauCeti.ComplexProjectiveSpace.eq_fubiniStudyForm_iff`), and it is symplectic
(`TauCeti.ComplexProjectiveSpace.isSymplectic_fubiniStudyForm`). -/
def fubiniStudyForm : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n) :=
  Real.pi⁻¹ • SmoothForm.descendedForm (isSubmersion_mk ∞) (mk_surjective n) (sphereForm n)
    isBasic_sphereForm

/-- **The pullback of the Fubini–Study form to the sphere** is `1 / π` times the restriction to
`S²ⁿ⁺¹` of the symplectic form `Im ⟪·, ·⟫_ℂ` of `ℂⁿ⁺¹`. -/
theorem mpullback_mk_fubiniStudyForm :
    SmoothForm.mpullback (mk n) (contMDiff_mk ∞) (fubiniStudyForm n) =
      Real.pi⁻¹ • SmoothForm.mpullback
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
        contMDiff_coe_sphere
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth := by
  rw [fubiniStudyForm, SmoothForm.mpullback_smul]
  exact congrArg (Real.pi⁻¹ • ·) SmoothForm.mpullback_descendedForm

/-- **The Fubini–Study form is characterized by its pullback to the sphere**: a two-form on `CPⁿ`
is the Fubini–Study form exactly when its pullback along the Hopf projection is `1 / π` times the
restriction to `S²ⁿ⁺¹` of the symplectic form `Im ⟪·, ·⟫_ℂ` of `ℂⁿ⁺¹`. -/
theorem eq_fubiniStudyForm_iff {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n)} :
    η = fubiniStudyForm n ↔
      SmoothForm.mpullback (mk n) (contMDiff_mk ∞) η =
        Real.pi⁻¹ • SmoothForm.mpullback
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          contMDiff_coe_sphere
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth := by
  rw [← mpullback_mk_fubiniStudyForm]
  exact (SmoothForm.mpullback_injective_of_surjective (contMDiff_mk ∞) (mk_surjective n)
    surjective_mfderiv_mk).eq_iff.symm

/-- **The Fubini–Study form on the image of the sphere.** For tangent vectors `u, w` of `S²ⁿ⁺¹` at
`x`, read in `ℂⁿ⁺¹`, the Fubini–Study form takes the value `Im ⟪u, w⟫_ℂ / π` on their images under
the derivative of the Hopf projection. As this derivative is onto, this determines the form. -/
theorem eval₂_fubiniStudyForm_mfderiv_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (u w : TangentSpace (𝓡 (2 * n + 1)) x) :
    SmoothBundleForm.eval₂ (fubiniStudyForm n) (mk n x)
        (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x u)
        (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x w) =
      (⟪mvfderiv (𝓡 (2 * n + 1))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          x u,
        mvfderiv (𝓡 (2 * n + 1))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          x w⟫_ℂ).im / Real.pi := by
  rw [← SmoothForm.eval₂_mpullback (mk n) (contMDiff_mk ∞), mpullback_mk_fubiniStudyForm,
    SmoothForm.eval₂_smul, eval₂_sphereForm, smul_eq_mul, inv_mul_eq_div]

/-- **The Fubini–Study form is symplectic.** It is closed since the restriction of the closed form
`Im ⟪·, ·⟫_ℂ` to the sphere is, and nondegenerate since the null directions of that restriction,
the real multiples of `i x` at `x`, are exactly the vertical directions of the Hopf projection. -/
theorem isSymplectic_fubiniStudyForm : (fubiniStudyForm n).IsSymplectic :=
  (SmoothTwoForm.isSymplectic_descendedForm_iff.2
    ⟨(SymplecticForm.isClosed_constSmooth _).mpullback _ contMDiff_coe_sphere,
      fun x ↦ (ker_bilinFormAt_mpullback_coe_sphere x).trans (ker_mfderiv_mk x).symm⟩).smul _
    (inv_ne_zero Real.pi_ne_zero)

variable (n) in
/-- The Fubini–Study form is `C¹`, the regularity at which forms are integrated over spheres. -/
theorem isSmoothForm_fubiniStudyForm :
    IsSmoothForm 𝓘(ℝ, Fin n → ℂ) 1 (fubiniStudyForm n).val :=
  (fubiniStudyForm n).isSmoothForm.of_le (by simp)

variable (n) in
/-- The Fubini–Study form is closed: its manifold exterior derivative vanishes. -/
theorem mextDeriv_fubiniStudyForm : mextDeriv (fubiniStudyForm n).val = 0 :=
  (SmoothForm.isClosed_def _).1 isSymplectic_fubiniStudyForm.isClosed

variable (n) in
/-- The Fubini–Study form of `CPⁿ`, as a closed two-form: the form that the areas of homology
classes and of curves in `CPⁿ` are computed with. -/
def fubiniStudyClosedForm : closedForms 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n) 2 :=
  ⟨fubiniStudyForm n, (mem_closedForms _ _).2 (mextDeriv_fubiniStudyForm n)⟩

variable (n) in
/-- The closed form `TauCeti.ComplexProjectiveSpace.fubiniStudyClosedForm n` is the Fubini–Study
form. -/
@[simp]
theorem coe_fubiniStudyClosedForm :
    (fubiniStudyClosedForm n : SmoothForm 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n) ℝ 2) =
      fubiniStudyForm n :=
  (rfl)

/-! ### The Fubini–Study form and the Fubini–Study Hermitian form -/

/-- **The Fubini–Study form is the imaginary part of the Fubini–Study Hermitian form.** At the
image `[x]` of a point `x` of `S²ⁿ⁺¹`, the Fubini–Study form takes on the images of tangent vectors
`u, w` of the sphere the value `Im H_x(u, w)` of the homogeneous Fubini–Study Hermitian form
`TauCeti.fubiniStudyHermitian`, with `u` and `w` read in `ℂⁿ⁺¹` as representatives of tangent
vectors of `CPⁿ` at `[x]`. -/
theorem eval₂_fubiniStudyForm_mfderiv_mk_eq_im_fubiniStudyHermitian
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (u w : TangentSpace (𝓡 (2 * n + 1)) x) :
    SmoothBundleForm.eval₂ (fubiniStudyForm n) (mk n x)
        (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x u)
        (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x w) =
      (fubiniStudyHermitian ℂ (x : EuclideanSpace ℂ (Fin (n + 1)))
        (mvfderiv (𝓡 (2 * n + 1))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          x u)
        (mvfderiv (𝓡 (2 * n + 1))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          x w)).im := by
  have horth (v : TangentSpace (𝓡 (2 * n + 1)) x) :
      RCLike.re ⟪(x : EuclideanSpace ℂ (Fin (n + 1))),
        mvfderiv (𝓡 (2 * n + 1))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          x v⟫_ℂ = 0 := by
    rw [RCLike.re_to_complex, ← EuclideanSpace.real_inner_eq_re_inner]
    exact inner_coe_mvfderiv_subtypeVal_sphere x v
  rw [eval₂_fubiniStudyForm_mfderiv_mk]
  simpa using (im_fubiniStudyHermitian_of_re_inner_eq_zero (norm_eq_of_mem_sphere x) (horth u)
    (horth w)).symm

/-- The derivative of the unit representative `z ↦ a(z) / ‖a(z)‖` of the affine point `z` of the
chart `X_k ≠ 0`, `a = affineVector k`, is `‖a(z)‖⁻¹` times the lift `insertZeroL k v` plus a real
multiple of `a(z)`. -/
private theorem exists_fderiv_coe_affineUnitVector (k : Fin (n + 1)) (z : Fin n → ℂ) :
    ∃ φ : (Fin n → ℂ) →L[ℝ] ℝ, ∀ v : Fin n → ℂ,
      fderiv ℝ (fun y ↦ (affineUnitVector k y : EuclideanSpace ℂ (Fin (n + 1)))) z v =
        ‖affineVector k z‖⁻¹ • insertZeroL k v + φ v • affineVector k z := by
  have ha : HasFDerivAt (affineVector k) ((insertZeroL k).restrictScalars ℝ) z :=
    (hasFDerivAt_affineVector k z).restrictScalars ℝ
  have hg : DifferentiableAt ℝ (fun y ↦ ‖affineVector k y‖⁻¹) z :=
    (ha.differentiableAt.norm ℝ (affineVector_ne_zero k z)).inv
      (norm_ne_zero_iff.2 (affineVector_ne_zero k z))
  have hN : (fun y ↦ (affineUnitVector k y : EuclideanSpace ℂ (Fin (n + 1)))) =
      fun y ↦ ‖affineVector k y‖⁻¹ • affineVector k y :=
    funext (coe_affineUnitVector_apply k)
  refine ⟨fderiv ℝ (fun y ↦ ‖affineVector k y‖⁻¹) z, fun v ↦ ?_⟩
  rw [hN]
  refine (congrArg (fun L ↦ L v) (hg.hasFDerivAt.smul ha).fderiv).trans ?_
  simp

/-- **The Fubini–Study form in an affine chart.** Pulled back along the parametrization
`affineParam k` of the chart `X_k ≠ 0`, the Fubini–Study form at the affine coordinates `z` is the
imaginary part of the homogeneous Fubini–Study Hermitian form at the homogeneous coordinate vector
`affineVector k z`, evaluated on the lifts `insertZeroL k v`, `insertZeroL k w` of the coordinate
tangent vectors. With `fubiniStudyHermitian_affineVector_insertZeroL` this is the coordinate
expression `ω_FS = (i / 2π) ∑ (δ_ij / r - conj (z_i) z_j / r²) dz_i ∧ dconj (z_j)`,
`r = 1 + ∑ |z_l|²`. -/
theorem eval₂_mpullback_affineParam_fubiniStudyForm (k : Fin (n + 1)) (z : Fin n → ℂ)
    (v w : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :
    SmoothBundleForm.eval₂
        (SmoothForm.mpullback (affineParam k) (contMDiff_affineParam_real k ∞) (fubiniStudyForm n))
        z v w =
      (fubiniStudyHermitian ℂ (affineVector k z) (insertZeroL k v) (insertZeroL k w)).im := by
  set x := affineUnitVector k z
  have hx : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) (𝓡 (2 * n + 1)) (affineUnitVector k) z :=
    (contMDiff_affineUnitVector (r := 1) k z).mdifferentiableAt one_ne_zero
  have hcoe : MDifferentiableAt (𝓡 (2 * n + 1)) 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1))) x :=
    (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
  -- `affineParam k` is the Hopf projection of the unit representative.
  have hpull : SmoothForm.mpullback (affineParam k) (contMDiff_affineParam_real k ∞)
      (fubiniStudyForm n) = SmoothForm.mpullback (affineUnitVector k) (contMDiff_affineUnitVector k)
        (SmoothForm.mpullback (mk n) (contMDiff_mk ∞) (fubiniStudyForm n)) := by
    rw [SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr _ _ (funext (affineParam_def k)) _
  -- Read in `ℂⁿ⁺¹`, the tangent vectors of the sphere are derivatives of the unit representative.
  have hD (u : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) : mvfderiv (𝓡 (2 * n + 1))
      ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1))) x
        (mfderiv 𝓘(ℝ, Fin n → ℂ) (𝓡 (2 * n + 1)) (affineUnitVector k) z u) =
      fderiv ℝ (fun y ↦ (affineUnitVector k y : EuclideanSpace ℂ (Fin (n + 1)))) z u :=
    ((mvfderiv_comp_apply z hcoe hx u).symm.trans (mvfderiv_eq_fderiv_apply _ z u))
  rw [hpull, SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback]
  refine (eval₂_fubiniStudyForm_mfderiv_mk_eq_im_fubiniStudyHermitian x _ _).trans ?_
  obtain ⟨φ, hφ⟩ := exists_fderiv_coe_affineUnitVector k z
  rw [hD v, hD w, hφ v, hφ w, coe_affineUnitVector_apply]
  -- Remove the real normalization `c = ‖a‖⁻¹` and the multiples of `a = affineVector k z`.
  set a := affineVector k z
  set c : ℂ := ((‖a‖⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    have ha : a ≠ 0 := affineVector_ne_zero k z
    simp [c, ha]
  have hsplit (u : Fin n → ℂ) :
      ‖a‖⁻¹ • insertZeroL k u + φ u • a = c • (insertZeroL k u + (c⁻¹ * φ u) • a) := by
    rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ) (φ u)]
    -- `c` abbreviates the coefficient `((‖a‖⁻¹ : ℝ) : ℂ)` produced by the last rewrite.
    rfl
  rw [hsplit v, hsplit w, RCLike.real_smul_eq_coe_smul (K := ℂ) ‖a‖⁻¹ a]
  -- The base point is now `c • a`; the lemmas are applied up to the abbreviation `c` and the
  -- reading of tangent vectors of the chart as vectors of `Fin n → ℂ`, so they are closed by
  -- `exact` rather than rewritten.
  exact congrArg Complex.im ((fubiniStudyHermitian_smul_apply_smul_smul hc _ _ _).trans
    (fubiniStudyHermitian_apply_add_smul_add_smul _ _ _ _ _))

/-- The value of the Fubini–Study form on tangent vectors of the affine chart `X_k ≠ 0`, given as
the images of `v` and `w` under the derivative of its parametrization `affineParam k`. -/
theorem eval₂_fubiniStudyForm_mfderiv_affineParam (k : Fin (n + 1)) (z v w : Fin n → ℂ) :
    (fubiniStudyForm n).eval₂ (affineParam k z)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (affineParam k) z v)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (affineParam k) z w) =
      (fubiniStudyHermitian ℂ (affineVector k z) (insertZeroL k v) (insertZeroL k w)).im :=
  (SmoothForm.eval₂_mpullback _ (contMDiff_affineParam_real k ∞) _ z v w).symm.trans
    (eval₂_mpullback_affineParam_fubiniStudyForm k z v w)

/-! ### Compatibility with the complex structure -/

/-- The Fubini–Study form at `x`, on tangent vectors with coordinates `v`, `w` in the preferred
chart `X_k ≠ 0` at `x`: the imaginary part of the homogeneous Fubini–Study Hermitian form at the
homogeneous coordinate vector of `x` on the lifts `insertZeroL k v`, `insertZeroL k w`. -/
private theorem eval₂_fubiniStudyForm_eq_im_fubiniStudyHermitian (x : ComplexProjectiveSpace n)
    (v w : Fin n → ℂ) :
    SmoothBundleForm.eval₂ (fubiniStudyForm n) x v w =
      (fubiniStudyHermitian ℂ
        (affineVector (chartIndex x) (chartAt (Fin n → ℂ) x x))
        (insertZeroL (chartIndex x) v)
        (insertZeroL (chartIndex x) w)).im := by
  have h := eval₂_fubiniStudyForm_mfderiv_affineParam (chartIndex x) (chartAt (Fin n → ℂ) x x) v w
  rwa [mfderiv_affineParam_chartAt_apply x v, mfderiv_affineParam_chartAt_apply x w,
    affineParam_chartAt] at h

/-- **The Fubini–Study form is compatible with the complex structure** of `CPⁿ`: it is invariant
under multiplication by `i` on the tangent spaces, and `ω_FS(v, i v) > 0` for `v ≠ 0`. So `ω_FS`
is a Kähler form for the standard complex structure. -/
theorem compatible_fubiniStudyForm :
    (fubiniStudyForm n).Compatible
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ComplexProjectiveSpace n)) := by
  -- Each tangent space is `Fin n → ℂ`, on which the complex structure is multiplication by `I`.
  refine ⟨SmoothTwoForm.invariant_iff.2 fun x (v w : Fin n → ℂ) ↦ ?_,
    SmoothTwoForm.tames_iff.2 fun x (v : Fin n → ℂ) hv ↦ ?_⟩
  · -- `H(I v', I w') = conj I * I * H(v', w') = H(v', w')`.
    refine (congrArg₂ (SmoothBundleForm.eval₂ (fubiniStudyForm n) x)
      (SmoothAlmostComplexStructure.ofComplexManifold_apply x v)
      (SmoothAlmostComplexStructure.ofComplexManifold_apply x w)).trans ?_
    simp only [eval₂_fubiniStudyForm_eq_im_fubiniStudyHermitian, map_smul, LinearMap.map_smulₛₗ₂,
      smul_eq_mul, Complex.conj_I, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  · -- `ω_FS(v, I v) = Im (I * H(v', v')) = Re H(v', v')` for the lift `v'` of `v`.
    refine (congrArg (SmoothBundleForm.eval₂ (fubiniStudyForm n) x v)
      (SmoothAlmostComplexStructure.ofComplexManifold_apply x v)).trans_gt ?_
    rw [eval₂_fubiniStudyForm_eq_im_fubiniStudyHermitian, map_smul, map_smul, smul_eq_mul,
      Complex.I_mul_im]
    exact re_fubiniStudyHermitian_affineVector_insertZeroL_self_pos _ _ hv

/-- **The Fubini–Study closed form tames the complex structure** of `CPⁿ`:
`ω_FS(v, i v) > 0` for every nonzero tangent vector `v`. -/
theorem tames_fubiniStudyClosedForm :
    SmoothTwoForm.Tames (fubiniStudyClosedForm n).val
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ComplexProjectiveSpace n)) := by
  rw [coe_fubiniStudyClosedForm]
  exact compatible_fubiniStudyForm.tames

end TauCeti.ComplexProjectiveSpace

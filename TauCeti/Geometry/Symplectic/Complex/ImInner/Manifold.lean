/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.LinearAlgebra.BilinearForm.Isometry

/-!
# Isotropic and Lagrangian maps into a complex inner product space

Let `E` be a finite-dimensional complex inner product space, such as `ℂⁿ`, with its constant
symplectic form `Im ⟪·, ·⟫_ℂ` (`TauCeti.imInnerSymplecticForm`). A map `f : M → E` from a manifold
is isotropic exactly when `Im ⟪df v, df w⟫_ℂ = 0` for all tangent vectors `v`, `w` at every point
(`TauCeti.isIsotropicMap_imInnerSymplecticForm_iff`), the differential being read in `E` through
Mathlib's `mvfderiv`. So an immersion is a Lagrangian immersion exactly when these imaginary parts
vanish and its source has half the real dimension of `E`
(`TauCeti.isLagrangianImmersion_imInnerSymplecticForm_iff`); for an immersion of an `n`-manifold
into `ℂⁿ` the dimension condition is automatic
(`TauCeti.isLagrangianImmersion_imInnerSymplecticForm_euclideanSpace_iff`). These are the forms in
which a compact Lagrangian submanifold of `ℂⁿ` is the boundary condition for holomorphic discs.

In real coordinates `z = x + i y` on `ℂⁿ` the same maps are the Lagrangian maps into `ℝⁿ × ℝⁿ` for
the standard symplectic form, since the real and imaginary parts are a linear symplectomorphism
(`TauCeti.isLagrangianMap_imInnerSymplecticForm_iff_comp`).

The radial primitive `λ_z(v) = Im ⟪z, v⟫_ℂ / 2` of `Im ⟪·, ·⟫_ℂ`
(`TauCeti.SymplecticForm.radialPrimitive`), which is `(1/2) Σ_j (x_j dy_j - y_j dx_j)` in real
coordinates, satisfies `dλ = Im ⟪·, ·⟫_ℂ`, and it pulls back to a closed one-form along every
isotropic map (`TauCeti.isClosed_mpullback_radialPrimitive_imInnerSymplecticForm`). Its periods
along the boundary loops of holomorphic discs with Lagrangian boundary are their symplectic areas.

At the other end of the dimension range, a map `f` of an open subset of `E` into `E` whose
derivative preserves `Im ⟪·, ·⟫_ℂ` has injective derivative, since the form is nondegenerate
(`LinearMap.BilinForm.Isometry.injective`), and is therefore a local diffeomorphism by the
inverse function theorem (`TauCeti.isLocalDiffeomorphOn_of_forall_im_inner_fderiv`). This is how a
symplectic embedding of a ball into `ℂⁿ` is read as a partial diffeomorphism onto its image: such a
map has open image (`ContDiffOn.isOpen_image_of_forall_im_inner_fderiv`), and if it is injective its
inverse is as smooth as the map on that image
(`ContDiffOn.contDiffOn_invFunOn_of_forall_im_inner_fderiv`).

## Main results

* `TauCeti.isIsotropicMap_imInnerSymplecticForm_iff`: isotropy of a map into `E` is the vanishing
  of `Im ⟪df ·, df ·⟫_ℂ`.
* `TauCeti.isLagrangianImmersion_imInnerSymplecticForm_iff` and
  `TauCeti.isLagrangianImmersion_imInnerSymplecticForm_euclideanSpace_iff`: Lagrangian immersions
  into `E` and into `ℂⁿ`.
* `TauCeti.isLagrangianMap_imInnerSymplecticForm_iff_comp`: Lagrangian maps into `ℂⁿ` are those
  whose real and imaginary parts form a Lagrangian map into `ℝⁿ × ℝⁿ`.
* `TauCeti.isClosed_mpullback_radialPrimitive_imInnerSymplecticForm`: the radial primitive pulls
  back to a closed form along an isotropic map.
* `TauCeti.isLocalDiffeomorphOn_of_forall_im_inner_fderiv`: a `C¹` map of an open subset of `E`
  into `E` whose derivative preserves `Im ⟪·, ·⟫_ℂ` is a local diffeomorphism.
* `ContDiffOn.isOpen_image_of_forall_im_inner_fderiv` and
  `ContDiffOn.contDiffOn_invFunOn_of_forall_im_inner_fderiv`: if such a map is `Cⁿ`, `n ≥ 1`, then
  its image is open, and if it is also injective, its inverse is `Cⁿ` on the image.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 2.1 (the standard structure of `ℂⁿ`).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985),
  307–347 (holomorphic discs with boundary on a compact Lagrangian submanifold of `ℂⁿ`).
-/

public section

open Manifold Module
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **Isotropic maps into a complex inner product space.** A map `f` is isotropic for
`Im ⟪·, ·⟫_ℂ` exactly when `Im ⟪df v, df w⟫_ℂ = 0` for all tangent vectors at every point. -/
theorem isIsotropicMap_imInnerSymplecticForm_iff {f : N → E} :
    (SymplecticForm.isNondegenerate_constSmooth (imInnerSymplecticForm E)).IsIsotropicMap J f ↔
      ∀ x (v w : TangentSpace J x), (⟪mvfderiv J f x v, mvfderiv J f x w⟫_ℂ).im = 0 := by
  simp only [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff,
    SymplecticForm.eval₂_constSmooth_mfderiv_eq, imInnerSymplecticForm_apply]

/-- **Lagrangian immersions into a complex inner product space.** An immersion `f` is a Lagrangian
immersion for `Im ⟪·, ·⟫_ℂ` exactly when `Im ⟪df v, df w⟫_ℂ = 0` for all tangent vectors at every
point and the real dimension of the source is half that of `E`. -/
theorem isLagrangianImmersion_imInnerSymplecticForm_iff {f : N → E}
    (hf : IsImmersion J 𝓘(ℝ, E) ∞ f) :
    (SymplecticForm.isNondegenerate_constSmooth (imInnerSymplecticForm E)).IsLagrangianImmersion
        J f ↔
      (∀ x (v w : TangentSpace J x), (⟪mvfderiv J f x v, mvfderiv J f x w⟫_ℂ).im = 0) ∧
        2 * finrank ℝ E' = finrank ℝ E := by
  rw [← isIsotropicMap_imInnerSymplecticForm_iff]
  exact ⟨fun h ↦ ⟨h.isIsotropicMap, h.two_mul_finrank⟩, fun h ↦ ⟨hf, h.1, h.2⟩⟩

/-- **Lagrangian immersions into `ℂⁿ`.** An immersion of a manifold modelled on `ℝⁿ` into `ℂⁿ` is a
Lagrangian immersion for `Im ⟪·, ·⟫_ℂ` exactly when `Im ⟪df v, df w⟫_ℂ = 0` for all tangent vectors
at every point. -/
theorem isLagrangianImmersion_imInnerSymplecticForm_euclideanSpace_iff {ι : Type*} [Fintype ι]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ ι) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → EuclideanSpace ℂ ι} (hf : IsImmersion I 𝓘(ℝ, EuclideanSpace ℂ ι) ∞ f) :
    (SymplecticForm.isNondegenerate_constSmooth
        (imInnerSymplecticForm (EuclideanSpace ℂ ι))).IsLagrangianImmersion I f ↔
      ∀ x (v w : TangentSpace I x), (⟪mvfderiv I f x v, mvfderiv I f x w⟫_ℂ).im = 0 := by
  rw [isLagrangianImmersion_imInnerSymplecticForm_iff hf, and_iff_left]
  rw [finrank_real_of_complex, finrank_euclideanSpace, finrank_euclideanSpace]

/-- **Lagrangian maps into `ℂⁿ` in real coordinates.** A map `f` into `ℂⁿ` is Lagrangian for
`Im ⟪·, ·⟫_ℂ` exactly when the map `(Re f, Im f)` into `ℝⁿ × ℝⁿ` is Lagrangian for the standard
symplectic form. -/
theorem isLagrangianMap_imInnerSymplecticForm_iff_comp {ι : Type*} [Fintype ι]
    {f : N → EuclideanSpace ℂ ι} :
    (SymplecticForm.isNondegenerate_constSmooth
        (imInnerSymplecticForm (EuclideanSpace ℂ ι))).IsLagrangianMap J f ↔
      (SymplecticForm.isNondegenerate_constSmooth stdSymplecticForm).IsLagrangianMap J
        (complexEuclideanEquivRealProd ι ∘ f) :=
  (isSymplectomorphism_complexEuclideanEquivRealProd_symm.symm.isLagrangianMap_comp_iff).symm

/-- **The radial primitive pulls back to a closed form.** Along an isotropic smooth map `f` into
`E`, the pullback of `λ_z(v) = Im ⟪z, v⟫_ℂ / 2` is closed: `d(f^* λ) = f^* Im ⟪·, ·⟫_ℂ = 0`. -/
theorem isClosed_mpullback_radialPrimitive_imInnerSymplecticForm [IsManifold J ∞ N] {f : N → E}
    (hf : ContMDiff J 𝓘(ℝ, E) ∞ f)
    (h : ∀ x (v w : TangentSpace J x), (⟪mvfderiv J f x v, mvfderiv J f x w⟫_ℂ).im = 0) :
    (SmoothForm.mpullback f hf (imInnerSymplecticForm E).radialPrimitive).IsClosed :=
  (imInnerSymplecticForm E).isClosed_mpullback_radialPrimitive hf
    (isIsotropicMap_imInnerSymplecticForm_iff.2 h)

/-- **A map preserving the standard symplectic form is a local diffeomorphism.** If `f` is `Cⁿ`,
`n ≥ 1`, on an open subset `s` of `E`, and its derivative preserves `Im ⟪·, ·⟫_ℂ` at every point of
`s`, then `f` is a `Cⁿ` local diffeomorphism on `s`. -/
theorem isLocalDiffeomorphOn_of_forall_im_inner_fderiv {f : E → E} {s : Set E} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hn : 1 ≤ n)
    (hω : ∀ x ∈ s, ∀ v w, (⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℂ).im = (⟪v, w⟫_ℂ).im) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) n f s := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  rintro ⟨x, hx⟩
  refine isLocalDiffeomorphAt_of_injective_mfderiv (contMDiffOn_iff_contDiffOn.2 hf) hs hx
    BoundarylessManifold.isInteriorPoint hn ?_ rfl
  rw [mfderiv_eq_fderiv]
  exact LinearMap.BilinForm.Isometry.injective (B := (imInnerSymplecticForm E).toBilinForm)
    (B' := (imInnerSymplecticForm E).toBilinForm)
    ⟨(fderiv ℝ f x).toLinearMap, by simpa using hω x hx⟩ (imInnerSymplecticForm E).nondegenerate.1

/-- **A map preserving the standard symplectic form has open image.** If `f` is `Cⁿ`, `n ≥ 1`, on an
open subset `s` of `E`, and its derivative preserves `Im ⟪·, ·⟫_ℂ` at every point of `s`, then
`f '' s` is open. -/
theorem _root_.ContDiffOn.isOpen_image_of_forall_im_inner_fderiv {f : E → E} {s : Set E}
    {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hn : 1 ≤ n)
    (hω : ∀ x ∈ s, ∀ v w, (⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℂ).im = (⟪v, w⟫_ℂ).im) :
    IsOpen (f '' s) :=
  (isLocalDiffeomorphOn_of_forall_im_inner_fderiv hf hs hn hω).isLocalHomeomorphOn.isOpen_image hs

/-- **The inverse of a map preserving the standard symplectic form is smooth.** If `f` is `Cⁿ`,
`n ≥ 1`, and injective on an open subset `s` of `E`, and its derivative preserves `Im ⟪·, ·⟫_ℂ` at
every point of `s`, then the inverse `Function.invFunOn f s` is `Cⁿ` on `f '' s`. -/
theorem _root_.ContDiffOn.contDiffOn_invFunOn_of_forall_im_inner_fderiv {f : E → E} {s : Set E}
    {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hn : 1 ≤ n) (hinj : Set.InjOn f s)
    (hω : ∀ x ∈ s, ∀ v w, (⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℂ).im = (⟪v, w⟫_ℂ).im) :
    ContDiffOn ℝ n (Function.invFunOn f s) (f '' s) :=
  contMDiffOn_iff_contDiffOn.1
    ((isLocalDiffeomorphOn_of_forall_im_inner_fderiv hf hs hn hω).contMDiffOn_invFunOn hs hinj)

end TauCeti

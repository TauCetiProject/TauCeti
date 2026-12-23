/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Symplectic.Generation

/-!
# Isometries as rational points of the symplectic group scheme

Let `ω` be a bilinear form on a vector space `V` over a field `k`, with standard symplectic
coordinates `e : V ≃ₗ[k] (Fin (m + m) → k)`, that is `ω x y = e x ⬝ᵥ (J *ᵥ e y)`. Conjugation by
`e` identifies the isometries of `ω` with the standard symplectic group
(`LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin`), and hence with the rational points of
the standard symplectic group scheme. Under this identification the transvection `T_x^t` of `ω`
is the standard symplectic transvection along the coordinate vector `e x`.

## Main declarations

* `TauCeti.Symplectic.isometryGroupPointsMulEquiv`: the isometries of a form with standard
  symplectic coordinates as rational points of the standard symplectic group scheme.
* `TauCeti.Symplectic.isometryGroupPointsMulEquiv_symplecticTransvection`: this identification
  matches the symplectic transvections.
-/

public section

open Matrix WithConv

namespace TauCeti.Symplectic

variable {k : Type*} [Field k] {m : ℕ}
  {V : Type*} [AddCommGroup V] [Module k V] {ω : LinearMap.BilinForm k V}
  {e : V ≃ₗ[k] (Fin (m + m) → k)} (he : ∀ x y, ω x y = e x ⬝ᵥ (JFin m k *ᵥ e y))

/-- The isometries of a form with standard symplectic coordinates `e` are the rational points of
the standard symplectic group scheme: an isometry `g` corresponds to the point whose matrix is
`e ∘ g ∘ e⁻¹`. -/
noncomputable def isometryGroupPointsMulEquiv :
    ω.isometryGroup ≃* WithConv (coordinateHopfAlgebra k m →ₐ[k] k) :=
  (LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin he).trans
    (pointsMulEquiv k m (A := k)).symm

/-- The symplectic matrix of the rational point of an isometry `g` is the matrix of `g` in the
coordinates `e`. -/
@[simp]
theorem pointsMulEquiv_isometryGroupPointsMulEquiv (g : ω.isometryGroup) :
    pointsMulEquiv k m (A := k) (isometryGroupPointsMulEquiv he g) =
      LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin he g :=
  MulEquiv.apply_symm_apply _ _

/-- The isometry corresponding to a rational point `P` acts by `x ↦ e⁻¹ (M *ᵥ e x)`, where `M` is
the symplectic matrix of `P`. -/
@[simp]
theorem isometryGroupPointsMulEquiv_symm_apply
    (P : WithConv (coordinateHopfAlgebra k m →ₐ[k] k)) (x : V) :
    ((isometryGroupPointsMulEquiv he).symm P : V ≃ₗ[k] V) x =
      e.symm ((((pointsMulEquiv k m (A := k) P : GLSymplecticFin m k) : GL (Fin (m + m)) k) :
        Matrix (Fin (m + m)) (Fin (m + m)) k) *ᵥ e x) :=
  LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin_symm_apply he _ x

/-- The transvection `T_x^t` of `ω` is the rational point given by the standard symplectic
transvection along the coordinate vector `e x`. -/
@[simp]
theorem isometryGroupPointsMulEquiv_symplecticTransvection (hω : ω.IsAlt) (x : V) (t : k) :
    isometryGroupPointsMulEquiv he (hω.symplecticTransvection x t) =
      (pointsMulEquiv k m (A := k)).symm (GLSymplecticFin.symplecticTransvection (e x) t) := by
  have h := LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin_symm_symplecticTransvection
    he hω (e x) t
  rw [LinearEquiv.symm_apply_apply, MulEquiv.symm_apply_eq] at h
  rw [isometryGroupPointsMulEquiv, MulEquiv.trans_apply, ← h]

end TauCeti.Symplectic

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

Let `ω` be a bilinear form on a module `V` over a commutative ring `R`, with standard symplectic
coordinates `e : V ≃ₗ[R] (Fin (m + m) → R)`, that is `ω x y = e x ⬝ᵥ (J *ᵥ e y)`. Conjugation by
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

variable {R : Type*} [CommRing R] {m : ℕ}
  {V : Type*} [AddCommGroup V] [Module R V] {ω : LinearMap.BilinForm R V}
  {e : V ≃ₗ[R] (Fin (m + m) → R)} (he : ∀ x y, ω x y = e x ⬝ᵥ (JFin m R *ᵥ e y))

/-- The isometries of a form with standard symplectic coordinates `e` are the rational points of
the standard symplectic group scheme: an isometry `g` corresponds to the point whose matrix is
`e ∘ g ∘ e⁻¹`. -/
noncomputable def isometryGroupPointsMulEquiv :
    ω.isometryGroup ≃* WithConv (coordinateHopfAlgebra R m →ₐ[R] R) :=
  (LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin he).trans
    (pointsMulEquiv R m (A := R)).symm

/-- The symplectic matrix of the rational point of an isometry `g` is the matrix of `g` in the
coordinates `e`. -/
@[simp]
theorem pointsMulEquiv_isometryGroupPointsMulEquiv (g : ω.isometryGroup) :
    pointsMulEquiv R m (A := R) (isometryGroupPointsMulEquiv he g) =
      LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin he g :=
  MulEquiv.apply_symm_apply _ _

/-- The isometry corresponding to a rational point `P` acts by `x ↦ e⁻¹ (M *ᵥ e x)`, where `M` is
the symplectic matrix of `P`. -/
@[simp]
theorem isometryGroupPointsMulEquiv_symm_apply
    (P : WithConv (coordinateHopfAlgebra R m →ₐ[R] R)) (x : V) :
    ((isometryGroupPointsMulEquiv he).symm P : V ≃ₗ[R] V) x =
      e.symm ((((pointsMulEquiv R m (A := R) P : GLSymplecticFin m R) : GL (Fin (m + m)) R) :
        Matrix (Fin (m + m)) (Fin (m + m)) R) *ᵥ e x) :=
  LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin_symm_apply he _ x

/-- The transvection `T_x^t` of `ω` is the rational point given by the standard symplectic
transvection along the coordinate vector `e x`. -/
@[simp]
theorem isometryGroupPointsMulEquiv_symplecticTransvection (hω : ω.IsAlt) (x : V) (t : R) :
    isometryGroupPointsMulEquiv he (hω.symplecticTransvection x t) =
      (pointsMulEquiv R m (A := R)).symm (GLSymplecticFin.symplecticTransvection (e x) t) := by
  have h := LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin_symm_symplecticTransvection
    he hω (e x) t
  rw [LinearEquiv.symm_apply_apply, MulEquiv.symm_apply_eq] at h
  rw [isometryGroupPointsMulEquiv, MulEquiv.trans_apply, ← h]

end TauCeti.Symplectic

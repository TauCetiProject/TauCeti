/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic

/-!
# The two models of complex projective space are biholomorphic

Tau Ceti has two complex manifold structures on complex projective space: the sphere-quotient
model `TauCeti.ComplexProjectiveSpace n`, whose homogeneous-ratio charts are those of
`TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic` and which carries the
Fubini–Study form, and the projectivization `ℙ ℂ (Fin (n + 1) → ℂ)` with the standard affine
charts of `TauCeti.Geometry.Manifold.Instances.Projectivization`, on which maps given by
homogeneous polynomials live. The homeomorphism
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` between them, sending the class of a
unit vector to the line it spans, is a biholomorphism
(`TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization`); by `Diffeomorph.restrictScalars`
it is also a diffeomorphism of the underlying real manifolds, and in particular a local
diffeomorphism of them
(`TauCeti.ComplexProjectiveSpace.isLocalDiffeomorph_homeomorphProjectivization`).

Both atlases are indexed by the homogeneous coordinate `k` that does not vanish, and the
homeomorphism matches them chart by chart: the point `[z₀ : ⋯ : 1 : ⋯ : z_{n-1}]` of the
sphere-quotient model, with `1` in position `k`, goes to the line through `Fin.insertNth k 1 z`
(`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_affineParam`). So in the charts of
index `k` both the homeomorphism and its inverse are the identity of `Fin n → ℂ`.

## Main declarations

* `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_affineParam`: the homeomorphism
  carries the inverse chart of index `k` of one model to that of the other.
* `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_mem_affineOpen_iff`: it carries the
  affine open of index `k` of one model to that of the other.
* `TauCeti.ComplexProjectiveSpace.contMDiff_homeomorphProjectivization`,
  `TauCeti.ComplexProjectiveSpace.contMDiff_homeomorphProjectivization_symm`: the homeomorphism
  and its inverse are holomorphic, of every order of smoothness `r`.
* `TauCeti.ComplexProjectiveSpace.contMDiff_homeomorphProjectivization_real`,
  `TauCeti.ComplexProjectiveSpace.contMDiff_homeomorphProjectivization_symm_real`: the homeomorphism
  and its inverse are smooth for the underlying real manifolds.
* `TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization`: the homeomorphism as a `C^r`
  diffeomorphism of complex manifolds, for every `r`.
* `TauCeti.ComplexProjectiveSpace.isLocalDiffeomorph_homeomorphProjectivization`: the homeomorphism
  is a smooth local diffeomorphism of the underlying real manifolds.
-/

public section

open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- **The homeomorphism matches the affine charts of the two models.** The point
`affineParam k z` of the sphere-quotient model, with homogeneous coordinates
`Fin.insertNth k 1 z`, is sent to the line through `Fin.insertNth k 1 z`, the value at `z` of the
inverse of the standard affine chart of index `k` of the projectivization. -/
@[simp]
theorem homeomorphProjectivization_affineParam (k : Fin (n + 1)) (z : Fin n → ℂ) :
    homeomorphProjectivization n (affineParam k z) = (Projectivization.affineChart k).symm z := by
  rw [affineParam_def, homeomorphProjectivization_mk, Projectivization.affineChart_symm_apply,
    Projectivization.mk_eq_mk_iff']
  refine ⟨(‖affineVector k z‖⁻¹ : ℝ), ?_⟩
  rw [coe_affineUnitVector_apply, WithLp.ofLp_smul, Complex.coe_smul]
  congr 1
  ext j
  induction j using Fin.succAboveCases k <;> simp

/-- The inverse of the homeomorphism sends the inverse chart of index `k` of the projectivization,
the line through `Fin.insertNth k 1 z`, to that of the sphere-quotient model. -/
@[simp]
theorem homeomorphProjectivization_symm_mk_insertNth (k : Fin (n + 1)) (z : Fin n → ℂ) :
    (homeomorphProjectivization n).symm
        (Projectivization.mk ℂ (Fin.insertNth k 1 z)
          (Fin.insertNth_ne_zero_of_ne_zero one_ne_zero)) =
      affineParam k z := by
  rw [Homeomorph.symm_apply_eq, homeomorphProjectivization_affineParam,
    Projectivization.affineChart_symm_apply]

/-- **The homeomorphism matches the affine opens of the two models.** A point of the
sphere-quotient model lies in the affine open of index `k` exactly when the line it spans does. -/
@[simp]
theorem homeomorphProjectivization_mem_affineOpen_iff (k : Fin (n + 1))
    (x : ComplexProjectiveSpace n) :
    homeomorphProjectivization n x ∈ Projectivization.affineOpen k ↔ x ∈ affineOpen k := by
  obtain ⟨u, rfl⟩ := mk_surjective n x
  rw [homeomorphProjectivization_mk, Projectivization.mk_mem_affineOpen_iff,
    mk_mem_affineOpen_iff]

/-- On the affine open of index `k` of the sphere-quotient model, the homeomorphism is read in the
charts of index `k` of the two models. -/
private theorem homeomorphProjectivization_eq_affineChart_symm_comp {k : Fin (n + 1)}
    {x : ComplexProjectiveSpace n} (hx : x ∈ affineOpen k) :
    homeomorphProjectivization n x =
      (Projectivization.affineChart k).symm (affineChart k x) := by
  rw [← homeomorphProjectivization_affineParam, ← affineChart_symm_apply,
    (affineChart k).left_inv (by rwa [affineChart_source])]

/-- On the affine open of index `k` of the projectivization, the inverse homeomorphism is read in
the charts of index `k` of the two models. -/
private theorem homeomorphProjectivization_symm_eq_affineParam_comp {k : Fin (n + 1)}
    {y : ℙ ℂ (Fin (n + 1) → ℂ)} (hy : y ∈ Projectivization.affineOpen k) :
    (homeomorphProjectivization n).symm y =
      affineParam k (Projectivization.affineChart k y) := by
  rw [← homeomorphProjectivization_symm_mk_insertNth, ← Projectivization.affineChart_symm_apply,
    (Projectivization.affineChart k).left_inv (by rwa [Projectivization.affineChart_source])]

/-- **The homeomorphism `CPⁿ ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ)` is holomorphic**, of every order of
smoothness `r`, including the analytic order `ω`. -/
theorem contMDiff_homeomorphProjectivization (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) r (homeomorphProjectivization n) := by
  intro x
  -- Near `x`, in the affine open of its chart index `k`, the homeomorphism is the chart of
  -- index `k` of the sphere-quotient model followed by the inverse chart of the projectivization.
  have hx := mem_affineOpen_chartIndex x
  have hon : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) r
      ((Projectivization.affineChart (chartIndex x)).symm ∘ affineChart (chartIndex x))
      (affineOpen (chartIndex x)) :=
    (Projectivization.contMDiff_affineChart_symm (chartIndex x) r).comp_contMDiffOn
      (contMDiffOn_affineChart (chartIndex x) r)
  exact ((hon.contMDiffAt ((isOpen_affineOpen _).mem_nhds hx)).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_affineOpen _).mem_nhds hx)
      fun _ hy ↦ homeomorphProjectivization_eq_affineChart_symm_comp hy))

/-- **The inverse homeomorphism `ℙ ℂ (Fin (n + 1) → ℂ) ≃ₜ CPⁿ` is holomorphic**, of every order of
smoothness `r`, including the analytic order `ω`. -/
theorem contMDiff_homeomorphProjectivization_symm (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) r (homeomorphProjectivization n).symm := by
  intro y
  -- Near `y`, in a standard affine open of index `k` containing it, the inverse is the chart of
  -- index `k` of the projectivization followed by the inverse chart of the sphere-quotient model.
  obtain ⟨k, hy⟩ := Projectivization.exists_mem_affineOpen y
  have hopen : IsOpen (Projectivization.affineOpen (K := ℂ) k) :=
    Projectivization.isOpen_affineOpen k
  have hon : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) r
      ((affineChart k).symm ∘ Projectivization.affineChart k)
      (Projectivization.affineOpen k) :=
    (contMDiff_affineChart_symm k r).comp_contMDiffOn
      (Projectivization.contMDiffOn_affineChart k r)
  exact (hon.contMDiffAt (hopen.mem_nhds hy)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hopen.mem_nhds hy)
      fun _ hz ↦ (homeomorphProjectivization_symm_eq_affineParam_comp hz).trans
        (affineChart_symm_apply k _).symm)

variable (n) in
/-- The identification `CPⁿ → ℙ ℂ (Fin (n + 1) → ℂ)` of the two models is smooth for the underlying
real manifolds, both modelled on `𝓘(ℝ, Fin n → ℂ)`. -/
theorem contMDiff_homeomorphProjectivization_real (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) r (homeomorphProjectivization n) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_homeomorphProjectivization (n := n) r).restrictScalars ℝ

variable (n) in
/-- The inverse `ℙ ℂ (Fin (n + 1) → ℂ) → CPⁿ` of the biholomorphism between the two models is
smooth for the underlying real manifolds, both modelled on `𝓘(ℝ, Fin n → ℂ)`. -/
theorem contMDiff_homeomorphProjectivization_symm_real (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) r (homeomorphProjectivization n).symm := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_homeomorphProjectivization_symm (n := n) r).restrictScalars ℝ

variable (n) in
/-- **The two models of complex projective space are biholomorphic.** The homeomorphism
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`, sending the class of a unit vector to
the line it spans, as a `C^r` diffeomorphism from the sphere-quotient model `CPⁿ` to the
projectivization `ℙ ℂ (Fin (n + 1) → ℂ)`, both with their complex manifold structures. -/
noncomputable def diffeomorphProjectivization (r : ℕ∞ω) :
    ComplexProjectiveSpace n ≃ₘ^r⟮𝓘(ℂ, Fin n → ℂ), 𝓘(ℂ, Fin n → ℂ)⟯ ℙ ℂ (Fin (n + 1) → ℂ) where
  toEquiv := (homeomorphProjectivization n).toEquiv
  contMDiff_toFun := contMDiff_homeomorphProjectivization r
  contMDiff_invFun := contMDiff_homeomorphProjectivization_symm r

/-- The diffeomorphism `diffeomorphProjectivization` is the homeomorphism
`homeomorphProjectivization`. -/
@[simp]
theorem coe_diffeomorphProjectivization (r : ℕ∞ω) :
    ⇑(diffeomorphProjectivization n r) = homeomorphProjectivization n :=
  (rfl)

/-- The inverse of `diffeomorphProjectivization` is the inverse of `homeomorphProjectivization`. -/
@[simp]
theorem coe_diffeomorphProjectivization_symm (r : ℕ∞ω) :
    ⇑(diffeomorphProjectivization n r).symm = (homeomorphProjectivization n).symm :=
  (rfl)

/-- The homeomorphism underlying `diffeomorphProjectivization` is `homeomorphProjectivization`. -/
@[simp]
theorem toHomeomorph_diffeomorphProjectivization (r : ℕ∞ω) :
    (diffeomorphProjectivization n r).toHomeomorph = homeomorphProjectivization n :=
  (rfl)

variable (n) in
/-- **The two real models of complex projective space are locally diffeomorphic.** The
homeomorphism `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` is a `C^r` local
diffeomorphism of the underlying real manifolds, both modelled on `𝓘(ℝ, Fin n → ℂ)`, for every
`r`. -/
theorem isLocalDiffeomorph_homeomorphProjectivization (r : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) r (homeomorphProjectivization n) :=
  (diffeomorphProjectivization n r).isLocalDiffeomorph.restrictScalars ℝ

end TauCeti.ComplexProjectiveSpace

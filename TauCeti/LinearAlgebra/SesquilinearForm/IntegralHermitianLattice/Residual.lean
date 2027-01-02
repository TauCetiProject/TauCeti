/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.BaseChange
public import TauCeti.LinearAlgebra.SesquilinearForm.IntegralHermitianLattice.Dual
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Basic

/-!
# The residual hermitian space of a self-dual lattice

Let `L` be an integral Hermitian lattice over a local ring `R` with residue field `κ`. The
involution of `R` induces an involution of `κ`, and the form of `L` takes values in `R`, so it
reduces to a hermitian form on the residue space `κ ⊗[R] L ≅ L ⧸ 𝔪 L`, with
`⟨1 ⊗ x, 1 ⊗ y⟩` the residue class of `H x y`. If `R` is a discrete valuation ring and `L` is
self-dual, this form is nondegenerate: a vector `x ∈ L` whose products with `L` all lie in `𝔪` is
divisible by a uniformizer.

The residue space is that of `Submodule.iccOrderIsoResidueSubmodule`, so its subspaces are the
submodules between `𝔪 L` and `L`.

## Main definitions

* `TauCeti.IntegralHermitianLattice.coeffStar` and
  `TauCeti.IntegralHermitianLattice.residueStar`: the involutions of `R` and of `κ`.
* `TauCeti.IntegralHermitianLattice.integralForm`: the form of `L` with values in `R`.
* `TauCeti.IntegralHermitianLattice.residualForm`: its reduction, a form on `κ ⊗[R] L`.
* `TauCeti.IntegralHermitianLattice.residualSpace`: the hermitian space `κ ⊗[R] L` of a self-dual
  lattice `L`.

## Main statements

* `TauCeti.IntegralHermitianLattice.IsSelfDual.separatingLeft_residualForm`: the residual form of a
  self-dual lattice over a discrete valuation ring is nondegenerate.
-/

public section

open IsLocalRing Module
open scoped TensorProduct

namespace TauCeti.IntegralHermitianLattice

section Form

variable {K V : Type*} [CommRing K] [StarRing K] [AddCommGroup V] [Module K V] {R : Subring K}
  {H : V →ₛₗ[starRingEnd K] V →ₗ[K] K} (L : IntegralHermitianLattice R H)

/-- The involution of the coefficient ring `R`, restricted from that of `K`. -/
def coeffStar : R →+* R :=
  (starRingEnd K).restrict R R fun _ h ↦ L.star_mem h

/-- The involution of `R` is the restriction of that of `K`. -/
@[simp]
theorem coe_coeffStar (a : R) : (L.coeffStar a : K) = star (a : K) := (rfl)

/-- The involution of `R` is an involution. -/
@[simp]
theorem coeffStar_coeffStar (a : R) : L.coeffStar (L.coeffStar a) = a :=
  Subtype.ext (by simp)

/-- The form of an integral Hermitian lattice, as a sesquilinear form on `L` with values in `R`. -/
def integralForm : L.carrier →ₛₗ[L.coeffStar] L.carrier →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ L.coeffStar (RingHom.id R)
    (fun x y ↦ ⟨H x y, L.integral x x.property y y.property⟩)
    (fun x x' y ↦ Subtype.ext (by simp)) (fun a x y ↦ Subtype.ext (by
      simp [Subring.smul_def, starRingEnd_apply]))
    (fun x y y' ↦ Subtype.ext (by simp)) (fun a x y ↦ Subtype.ext (by simp [Subring.smul_def]))

/-- The `R`-valued form of `L` is the restriction of the ambient form. -/
@[simp]
theorem coe_integralForm (x y : L.carrier) : (L.integralForm x y : K) = H x y := (rfl)

variable [IsLocalRing R]

/-- The involution of `R` reflects units. -/
instance isLocalHom_coeffStar : IsLocalHom L.coeffStar where
  map_nonunit a h := by simpa using h.map L.coeffStar

/-- The involution of the residue field of `R` induced by that of `R`. -/
noncomputable def residueStar : ResidueField R →+* ResidueField R :=
  ResidueField.map L.coeffStar

/-- The involution of the residue field on residue classes. -/
@[simp]
theorem residueStar_residue (a : R) :
    L.residueStar (residue R a) = residue R (L.coeffStar a) :=
  ResidueField.map_residue _ a

/-- The involution of the residue field is its own inverse. -/
instance ringHomInvPair_residueStar : RingHomInvPair L.residueStar L.residueStar :=
  have h : L.residueStar.comp L.residueStar = RingHom.id _ :=
    RingHom.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := residue_surjective x
      simp
  ⟨h, h⟩

/-- The **residual form** of an integral Hermitian lattice `L`: the form on `κ ⊗[R] L`, for `κ` the
residue field of `R`, obtained from the `R`-valued form of `L` by reduction. -/
noncomputable def residualForm :
    (ResidueField R ⊗[R] L.carrier) →ₛₗ[L.residueStar]
      (ResidueField R ⊗[R] L.carrier) →ₗ[ResidueField R] ResidueField R :=
  L.integralForm.baseChangeSesq (ResidueField R) L.residueStar L.residueStar_residue

/-- The residual form of the classes of `x` and `y` is the residue class of `H x y`. -/
@[simp]
theorem residualForm_one_tmul (x y : L.carrier) :
    L.residualForm (1 ⊗ₜ x) (1 ⊗ₜ y) = residue R (L.integralForm x y) :=
  LinearMap.baseChangeSesq_one_tmul _ _ x y

/-- The residual form is hermitian. -/
theorem residualForm_swap (u v : ResidueField R ⊗[R] L.carrier) :
    L.residualForm v u = L.residueStar (L.residualForm u v) := by
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective R L.carrier (ResidueField R) residue_surjective u
  obtain ⟨y, rfl⟩ := TensorProduct.mk_surjective R L.carrier (ResidueField R) residue_surjective v
  simp only [TensorProduct.mk_apply, residualForm_one_tmul, residueStar_residue]
  exact congrArg _ (Subtype.ext (L.isSymm.eq x y).symm)

end Form

section DiscreteValuationRing

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {R : Subring K}
  [IsDiscreteValuationRing R] {H : V →ₛₗ[starRingEnd K] V →ₗ[K] K}
  {L : IntegralHermitianLattice R H}

/-- **The residual form of a self-dual lattice is nondegenerate.** -/
theorem IsSelfDual.separatingLeft_residualForm (hL : L.IsSelfDual) :
    L.residualForm.SeparatingLeft := by
  intro u hu
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective R L.carrier (ResidueField R) residue_surjective u
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ0 : (ϖ : K) ≠ 0 := by simpa using hϖ.ne_zero
  -- All products with `x` are divisible by `ϖ`, so `ϖ⁻¹ x` lies in the dual of `L`, which is `L`.
  have hx : (ϖ : K)⁻¹ • (x : V) ∈ L.dual := by
    refine L.mem_dual_iff_right.2 fun y hy ↦ ?_
    have h : residue R (L.integralForm ⟨y, hy⟩ x) = 0 := by
      rw [← residualForm_one_tmul, residualForm_swap]
      exact (congrArg _ (hu _)).trans (map_zero _)
    rw [residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at h
    obtain ⟨r, hr⟩ := h
    have hr : H y x = ϖ * r := by simpa using congrArg Subtype.val hr
    rw [map_smul, hr, smul_eq_mul, inv_mul_cancel_left₀ hϖ0]
    exact r.property
  have hx' : x = ϖ • (⟨_, L.isSelfDual_iff.1 hL ▸ hx⟩ : L.carrier) :=
    Subtype.ext (by simp [Subring.smul_def, hϖ0])
  have hϖ' : (ϖ • 1 : ResidueField R) = 0 := by
    rw [Algebra.smul_def, mul_one, ResidueField.algebraMap_eq, residue_eq_zero_iff]
    exact hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
  rw [TensorProduct.mk_apply, hx', TensorProduct.tmul_smul, TensorProduct.smul_tmul', hϖ',
    TensorProduct.zero_tmul]

/-- The **residual hermitian space** of a self-dual lattice `L` over a discrete valuation ring: the
residue space `κ ⊗[R] L` with the residual form. -/
noncomputable def residualSpace (L : IntegralHermitianLattice R H) (hL : L.IsSelfDual) :
    SignedHermitianSpace (ResidueField R) (ResidueField R ⊗[R] L.carrier) L.residueStar 1 where
  form := L.residualForm
  form_swap u v := by rw [one_smul, L.residualForm_swap]
  separatingLeft := hL.separatingLeft_residualForm

/-- The form of the residual hermitian space is the residual form. -/
@[simp]
theorem residualSpace_form (hL : L.IsSelfDual) : (L.residualSpace hL).form = L.residualForm :=
  (rfl)

end DiscreteValuationRing

end TauCeti.IntegralHermitianLattice

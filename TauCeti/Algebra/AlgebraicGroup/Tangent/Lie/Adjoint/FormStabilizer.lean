/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# Points preserving a bilinear form on the Lie algebra

Let `G` be an affine group over a commutative ring `R` with coordinate Hopf algebra `H` and finite
projective cotangent space, let `𝔤` be its Lie algebra and let `Φ` be a bilinear form on `𝔤`. For
a commutative `R`-algebra `B`, the points `g ∈ G(B)` whose adjoint action on `B ⊗[R] 𝔤` preserves
the `B`-bilinear extension of `Φ` form a subgroup of `G(B)`
(`Derivation.adjointFormStabilizer`), which is functorial in `B`
(`Derivation.mapValue_mem_adjointFormStabilizer`).

The condition is not implied by invariance of `Φ` under the Lie algebra: that says nothing about
a disconnected group.
-/

public section

open scoped TensorProduct

namespace Derivation

open TauCeti

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {B : Type*} [CommRing B] [Algebra R B]
  {Φ Ψ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}

variable (B Φ) in
/-- The points `g ∈ G(B)` whose adjoint action preserves the `B`-bilinear extension of a bilinear
form `Φ` on the Lie algebra of `G`. -/
def adjointFormStabilizer : Subgroup (WithConv (H →ₐ[R] B)) where
  carrier := {g | (Φ.baseChange B).IsOrthogonal (adjointLieAut R H B g)}
  one_mem' u v := by simp only [map_one, one_apply_eq_self]
  mul_mem' {g h} hg hh u v := by
    simp only [map_mul, mul_apply_eq_comp]
    exact (hg _ _).trans (hh u v)
  inv_mem' {g} hg u v := by
    simpa using (hg ((adjointLieAut R H B g)⁻¹ u) ((adjointLieAut R H B g)⁻¹ v)).symm

/-- Membership in `Derivation.adjointFormStabilizer`. -/
@[simp]
theorem mem_adjointFormStabilizer_iff {g : WithConv (H →ₐ[R] B)} :
    g ∈ adjointFormStabilizer B Φ ↔ (Φ.baseChange B).IsOrthogonal (adjointLieAut R H B g) :=
  Iff.rfl

/-- A point preserving `Φ` preserves every multiple of `Φ`. -/
theorem adjointFormStabilizer_le_of_eq_smul {k : R} (h : Ψ = k • Φ) :
    adjointFormStabilizer B Φ ≤ adjointFormStabilizer B Ψ := by
  intro g hg
  rw [mem_adjointFormStabilizer_iff] at hg ⊢
  intro u v
  simp only [h, LinearMap.BilinForm.baseChange_smul, LinearMap.smul_apply, hg u v]

/-- For a commutative group every point preserves every form. -/
@[simp]
theorem adjointFormStabilizer_eq_top_of_isCocomm [Coalgebra.IsCocomm R H] :
    adjointFormStabilizer B Φ = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun g u v ↦ by
    rw [adjointLieAut_eq_one_of_isCocomm, one_apply_eq_self, one_apply_eq_self]

/-- **Change of coefficients** carries points preserving `Φ` to points preserving `Φ`. -/
theorem mapValue_mem_adjointFormStabilizer {C : Type*} [CommRing C] [Algebra R C]
    (φ : B →ₐ[R] C) {g : WithConv (H →ₐ[R] B)} (hg : g ∈ adjointFormStabilizer B Φ) :
    AlgHom.mapValue φ g ∈ adjointFormStabilizer C Φ := by
  rw [mem_adjointFormStabilizer_iff] at hg ⊢
  -- The action on `C ⊗[R] 𝔤` is the `C`-linear extension of its restriction to `1 ⊗ 𝔤`, which is
  -- the image of the action of `g` on `B ⊗[R] 𝔤`.
  let f := (adjointLieAut R H C (AlgHom.mapValue φ g)).toLinearMap.restrictScalars R ∘ₗ
    TensorProduct.mk R C (Module.Dual R (Bialgebra.CotangentSpace R H)) 1
  have hf z : f.liftBaseChange C z = adjointLieAut R H C (AlgHom.mapValue φ g) z :=
    LinearMap.congr_fun (g := (adjointLieAut R H C (AlgHom.mapValue φ g)).toLinearMap)
      (by ext; simp [f]) z
  have key x y : Φ.baseChange C (f x) (f y) = algebraMap R C (Φ x y) := by
    have h z : f z = φ.toLinearMap.rTensor _ (adjointLieAut R H B g (1 ⊗ₜ z)) := by
      rw [rTensor_adjointLieAut]
      simp [f]
    rw [h, h, LinearMap.BilinForm.baseChange_rTensor_rTensor, hg,
      LinearMap.BilinForm.baseChange_one_tmul_one_tmul, AlgHom.commutes]
  intro u v
  simpa only [hf] using Φ.liftBaseChange (Φ.baseChange C) key u v

variable (Φ) in
/-- **Change of coefficients** on the points preserving `Φ`, as a group homomorphism. -/
noncomputable def adjointFormStabilizerMap {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C) :
    adjointFormStabilizer B Φ →* adjointFormStabilizer C Φ :=
  ((AlgHom.mapValue φ).comp (adjointFormStabilizer B Φ).subtype).codRestrict _
    fun g ↦ mapValue_mem_adjointFormStabilizer φ g.property

/-- Change of coefficients on the points preserving `Φ` is composition with the algebra map. -/
@[simp]
theorem coe_adjointFormStabilizerMap {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (g : adjointFormStabilizer B Φ) :
    (adjointFormStabilizerMap Φ φ g : WithConv (H →ₐ[R] C)) = AlgHom.mapValue φ g :=
  (rfl)

end Derivation

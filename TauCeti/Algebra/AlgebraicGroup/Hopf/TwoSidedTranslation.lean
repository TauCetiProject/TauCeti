/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map

/-!
# Two-sided translation coaction

An `A`-valued point of a Hopf algebra is an algebra map into `A`. Its group law is
convolution, which uses comultiplication to multiply points and the antipode to invert them.
A bialgebra map `φ : P →ₐc[R] B` sends a point `g` of `B` to the point obtained by
precomposing `g` with `φ`.

Two such maps define the right action `(t, g) ↦ φ₁(g)⁻¹ * t * φ₂(g)` on points.
The coaction is the algebra map `P →ₐ[R] P ⊗[R] B` that represents this action.
Its two laws express compatibility with multiplication and the identity of the acting group.

## Main results

* `TauCeti.HopfAlgebra.twoSidedTranslationCoactAlgHom`: the two-sided translation coaction.
* `TauCeti.HopfAlgebra.productMap_comp_twoSidedTranslationCoactAlgHom`: the formula on points.
* `TauCeti.HopfAlgebra.assoc_comp_map_twoSidedTranslationCoactAlgHom`: coassociativity.
* `TauCeti.HopfAlgebra.map_counitAlgHom_comp_twoSidedTranslationCoactAlgHom`: counitality.
* `TauCeti.HopfAlgebra.twoSidedTranslationCoactAlgHom_id`: specialization to conjugation.

## References

* Fargues–Scholze, proof of Theorem VIII.4.1, pp. 291–292.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct WithConv

namespace TauCeti.HopfAlgebra

variable {R P B : Type*} [CommSemiring R] [CommSemiring P] [CommSemiring B]
  [_root_.HopfAlgebra R P] [_root_.HopfAlgebra R B]

variable (φ₁ φ₂ : P →ₐc[R] B)

/-- Two-sided translation as the convolution product of the universal tensor-factor points. -/
noncomputable def twoSidedTranslationCoactAlgHom : P →ₐ[R] P ⊗[R] B :=
  let g : WithConv (B →ₐ[R] P ⊗[R] B) := toConv includeRight
  ((φ₁.mapDomain g)⁻¹ * toConv includeLeft * φ₂.mapDomain g).ofConv

/-- Postcomposition evaluates the translation at the two restrictions of an algebra map. -/
private theorem toConv_comp_twoSidedTranslationCoactAlgHom
    {A : Type*} [CommSemiring A] [Algebra R A] (ψ : P ⊗[R] B →ₐ[R] A) :
    toConv (ψ.comp (twoSidedTranslationCoactAlgHom φ₁ φ₂)) =
      (φ₁.mapDomain (toConv (ψ.comp includeRight)))⁻¹ *
        toConv (ψ.comp includeLeft) * φ₂.mapDomain (toConv (ψ.comp includeRight)) := by
  calc
    toConv (ψ.comp (twoSidedTranslationCoactAlgHom φ₁ φ₂)) =
        AlgHom.mapValue ψ (toConv (twoSidedTranslationCoactAlgHom φ₁ φ₂)) := by
      rw [AlgHom.mapValue_apply, ofConv_toConv]
    _ = _ := by
      (simp only [twoSidedTranslationCoactAlgHom, toConv_ofConv, map_mul, map_inv,
        ← BialgHom.mapDomain_mapValue_apply]; simp only [AlgHom.mapValue_apply])

/-- Evaluation at `t` and `g` gives `φ₁(g)⁻¹ * t * φ₂(g)`. -/
theorem productMap_comp_twoSidedTranslationCoactAlgHom
    {A : Type*} [CommSemiring A] [Algebra R A]
    (t : WithConv (P →ₐ[R] A)) (g : WithConv (B →ₐ[R] A)) :
    (productMap t.ofConv g.ofConv).comp (twoSidedTranslationCoactAlgHom φ₁ φ₂) =
      ((φ₁.mapDomain g)⁻¹ * t * φ₂.mapDomain g).ofConv := by
  apply toConv_injective
  simp only [toConv_comp_twoSidedTranslationCoactAlgHom, productMap_left, productMap_right,
    toConv_ofConv]

/-- Applying the counit to the acting factor gives the inclusion of the acted-on factor. -/
theorem map_counitAlgHom_comp_twoSidedTranslationCoactAlgHom :
    (map (AlgHom.id R P) (Bialgebra.counitAlgHom R B)).comp
      (twoSidedTranslationCoactAlgHom φ₁ φ₂) = includeLeft := by
  have hunit : toConv (includeRight.comp (Bialgebra.counitAlgHom R B)) =
      (1 : WithConv (B →ₐ[R] P ⊗[R] R)) := by
    simpa only [AlgHom.mapValue_apply, TauCeti.Bialgebra.ofConv_one_eq_counitAlgHom] using
      map_one (AlgHom.mapValue (H := B) (includeRight : R →ₐ[R] P ⊗[R] R))
  apply toConv_injective
  rw [toConv_comp_twoSidedTranslationCoactAlgHom, map_comp_includeRight, hunit,
    map_comp_includeLeft, AlgHom.comp_id, map_one, map_one, inv_one, one_mul, mul_one]

/-- Two successive translations combine by multiplying the left and right factors in order. -/
private theorem twoSidedTranslation_mul {G : Type*} [DivisionMonoid G]
    (a₁ a₂ t b₁ b₂ : G) :
    a₂⁻¹ * (a₁⁻¹ * t * b₁) * b₂ = (a₁ * a₂)⁻¹ * t * (b₁ * b₂) := by
  simp only [mul_inv_rev, mul_assoc]

/-- Translating first by one point and then by a second translates by their product. -/
theorem assoc_comp_map_twoSidedTranslationCoactAlgHom :
    (Algebra.TensorProduct.assoc R R R P B B).toAlgHom.comp
      ((map (twoSidedTranslationCoactAlgHom φ₁ φ₂) (AlgHom.id R B)).comp
        (twoSidedTranslationCoactAlgHom φ₁ φ₂)) =
    (map (AlgHom.id R P) (Bialgebra.comulAlgHom R B)).comp
      (twoSidedTranslationCoactAlgHom φ₁ φ₂) := by
  let α := (Algebra.TensorProduct.assoc R R R P B B).toAlgHom
  let ρ := twoSidedTranslationCoactAlgHom φ₁ φ₂
  let g₁ : WithConv (B →ₐ[R] P ⊗[R] (B ⊗[R] B)) :=
    toConv (includeRight.comp includeLeft)
  let g₂ : WithConv (B →ₐ[R] P ⊗[R] (B ⊗[R] B)) :=
    toConv (includeRight.comp includeRight)
  have ht : (α.comp includeLeft).comp includeLeft =
      (includeLeft : P →ₐ[R] P ⊗[R] (B ⊗[R] B)) := by
    apply AlgHom.ext
    intro x
    simp only [α, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, includeLeft_apply,
      Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.one_def]
  have hg₁ : toConv ((α.comp includeLeft).comp includeRight) = g₁ := by
    apply congrArg toConv
    apply AlgHom.ext
    intro x
    simp only [α, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, includeLeft_apply,
      includeRight_apply, Algebra.TensorProduct.assoc_tmul]
  have hg₂ : toConv ((α.comp (map ρ (AlgHom.id R B))).comp includeRight) = g₂ := by
    rw [AlgHom.comp_assoc, map_comp_includeRight, AlgHom.comp_id]
    apply congrArg toConv
    apply AlgHom.ext
    intro x
    simp only [α, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, includeRight_apply,
      Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul]
  have hleft : (α.comp (map ρ (AlgHom.id R B))).comp includeLeft =
      (α.comp includeLeft).comp ρ := by
    rw [AlgHom.comp_assoc, map_comp_includeLeft, AlgHom.comp_assoc]
  have hcomul : toConv ((map (AlgHom.id R P) (Bialgebra.comulAlgHom R B)).comp
      includeRight) = g₁ * g₂ := by
    rw [map_comp_includeRight, AlgHom.toConv_comp_comulAlgHom]
  change α.comp ((map ρ (AlgHom.id R B)).comp ρ) =
    (map (AlgHom.id R P) (Bialgebra.comulAlgHom R B)).comp ρ
  apply toConv_injective
  rw [← AlgHom.comp_assoc α (map ρ (AlgHom.id R B)) ρ]
  rw [toConv_comp_twoSidedTranslationCoactAlgHom φ₁ φ₂ (α.comp (map ρ (AlgHom.id R B))),
    toConv_comp_twoSidedTranslationCoactAlgHom φ₁ φ₂
      (map (AlgHom.id R P) (Bialgebra.comulAlgHom R B)), hleft,
    toConv_comp_twoSidedTranslationCoactAlgHom φ₁ φ₂ (α.comp includeLeft), ht, hg₁, hg₂,
    hcomul, map_comp_includeLeft, AlgHom.comp_id]
  rw [map_mul, map_mul]
  exact twoSidedTranslation_mul (φ₁.mapDomain g₁) (φ₁.mapDomain g₂)
    (toConv (includeLeft : P →ₐ[R] P ⊗[R] (B ⊗[R] B)))
    (φ₂.mapDomain g₁) (φ₂.mapDomain g₂)

/-- Two-sided translation along two identity maps is right conjugation. -/
theorem twoSidedTranslationCoactAlgHom_id :
    twoSidedTranslationCoactAlgHom (BialgHom.id R P) (BialgHom.id R P) =
      conjugationCoactAlgHom R P := by
  apply toConv_injective
  (rw [toConv_conjugationCoactAlgHom, twoSidedTranslationCoactAlgHom, toConv_ofConv,
    BialgHom.mapDomain_id]; rfl)

end TauCeti.HopfAlgebra

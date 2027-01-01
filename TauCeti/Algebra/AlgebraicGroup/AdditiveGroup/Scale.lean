/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Lift

/-!
# Scaling the additive group

For an element `c` of the base ring `R`, multiplication by `c` is an endomorphism of `𝔾ₐ`. On the
coordinate bialgebra `R[x]` it is the bialgebra endomorphism `x ↦ c x`, and on points it is
`a ↦ c a`. For a unit `c` it is an automorphism. Composing a homomorphism `𝔾ₐ → G` with it changes
the parametrization; a torus acting on the homomorphism through a character acts on the scaled one
through the same character.

## Main declarations

* `TauCeti.AdditiveGroup.scaleBialgHom`: the bialgebra endomorphism `x ↦ c x`.
* `TauCeti.AdditiveGroup.mapDomain_scaleBialgHom_gaPointsMulEquiv_symm`: on points it is `a ↦ c a`.
* `TauCeti.AdditiveGroup.derivationComp_scaleBialgHom`: its differential is multiplication by `c`.
* `TauCeti.AdditiveGroup.scaleBialgHom_surjective`: it is surjective for a unit `c`.
* `BialgHom.HasConjugationWeight.scale`: scaling preserves the weight of a torus action.
-/

public section

open HopfAlgebra SymmetricAlgebra WithConv
open scoped TensorProduct

namespace TauCeti.AdditiveGroup

universe u v

section Hom

variable {R : Type u} [CommSemiring R]

/-- **Multiplication by `c` on `𝔾ₐ`**, as the endomorphism `x ↦ c x` of its coordinate bialgebra
`R[x]`: the bialgebra map induced by multiplication by `c` on `R`. -/
noncomputable def scaleBialgHom (c : R) : SymmetricAlgebra R R →ₐc[R] SymmetricAlgebra R R :=
  mapBialgHom (LinearMap.lsmul R R c)

/-- Multiplication by `c` sends the coordinate function `ι r` to `ι (c r)`. -/
@[simp]
theorem scaleBialgHom_ι (c r : R) : scaleBialgHom c (ι R R r) = ι R R (c * r) := by
  rw [scaleBialgHom, mapBialgHom_ι, LinearMap.lsmul_apply, smul_eq_mul]

/-- Multiplication by `1` is the identity. -/
@[simp]
theorem scaleBialgHom_one : scaleBialgHom (1 : R) = BialgHom.id R (SymmetricAlgebra R R) := by
  have h : LinearMap.lsmul R R (1 : R) = LinearMap.id := LinearMap.ext fun r ↦ by simp
  rw [scaleBialgHom, h, mapBialgHom_id]

/-- Multiplication by `c` and then by `d` is multiplication by `c * d`. -/
@[simp]
theorem scaleBialgHom_comp_scaleBialgHom (c d : R) :
    (scaleBialgHom c).comp (scaleBialgHom d) = scaleBialgHom (c * d) := by
  have h : LinearMap.lsmul R R c ∘ₗ LinearMap.lsmul R R d = LinearMap.lsmul R R (c * d) :=
    LinearMap.ext fun r ↦ by simp [mul_assoc]
  rw [scaleBialgHom, scaleBialgHom, mapBialgHom_comp_mapBialgHom, h, scaleBialgHom]

/-- Multiplication by a unit is an automorphism, so it is surjective on functions. -/
theorem scaleBialgHom_surjective {c : R} (hc : IsUnit c) :
    Function.Surjective (scaleBialgHom c) := by
  obtain ⟨c, rfl⟩ := hc
  intro x
  refine ⟨scaleBialgHom (↑c⁻¹ : R) x, ?_⟩
  rw [← BialgHom.comp_apply, scaleBialgHom_comp_scaleBialgHom, Units.mul_inv, scaleBialgHom_one,
    BialgHom.id_apply]

/-- **On points, `scaleBialgHom c` is `a ↦ c a`.** -/
theorem mapDomain_scaleBialgHom_gaPointsMulEquiv_symm {A : Type v} [CommSemiring A] [Algebra R A]
    (c : R) (a : A) :
    (scaleBialgHom c).mapDomain ((gaPointsMulEquiv (R := R)).symm (.ofAdd a)) =
      gaPointsMulEquiv.symm (.ofAdd (algebraMap R A c * a)) := by
  rw [MulEquiv.eq_symm_apply, ← ofAdd_toAdd (gaPointsMulEquiv _), toAdd_gaPointsMulEquiv,
    BialgHom.mapDomain_apply]
  have hι : ι R R c = c • ι R R 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  simp [hι, Algebra.smul_def]

/-- The point `x(c a)` is the point with parameter `a` of `x` composed with multiplication by
`c`. -/
theorem mapDomain_scaleBialgHom_comp {H : Type*} [Semiring H] [Bialgebra R H]
    (x : H →ₐc[R] SymmetricAlgebra R R) {A : Type v} [CommSemiring A] [Algebra R A] (c : R)
    (a : A) :
    ((scaleBialgHom c).comp x).mapDomain ((gaPointsMulEquiv (R := R)).symm (.ofAdd a)) =
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (algebraMap R A c * a))) := by
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, mapDomain_scaleBialgHom_gaPointsMulEquiv_symm]

end Hom

section Tangent

variable {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]

/-- **The differential of multiplication by `c` on `𝔾ₐ`** is multiplication by `c`. -/
@[simp]
theorem derivationComp_scaleBialgHom (c : R) (b : B) :
    derivationComp (B := B) (scaleBialgHom c) (gaTangentLinearEquiv.symm b) =
      gaTangentLinearEquiv.symm (c • b) := by
  rw [LinearEquiv.eq_symm_apply, gaTangentLinearEquiv_apply, algEquivSelf_derivationComp_apply,
    BialgHom.coe_toAlgHom, scaleBialgHom_ι, ← smul_eq_mul, map_smul, Derivation.map_smul, map_smul,
    ← gaTangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Scaling the parameter of `x : 𝔾ₐ → G` by `c` multiplies its tangent vectors by `c`. -/
theorem derivationComp_scaleBialgHom_comp {H : Type*} [CommRing H] [Bialgebra R H]
    (x : H →ₐc[R] SymmetricAlgebra R R) (c : R) (b : B) :
    derivationComp (B := B) ((scaleBialgHom c).comp x) (gaTangentLinearEquiv.symm b) =
      c • derivationComp (B := B) x (gaTangentLinearEquiv.symm b) := by
  rw [derivationComp_comp, LinearMap.comp_apply, derivationComp_scaleBialgHom, map_smul, map_smul]

end Tangent

end TauCeti.AdditiveGroup

namespace BialgHom

open TauCeti TauCeti.AdditiveGroup

variable {R H X : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommMonoid X]
  {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X}

/-- Scaling the parameter of `x : 𝔾ₐ → G` does not change the character through which a torus acts
on it. -/
theorem HasConjugationWeight.scale (h : x.HasConjugationWeight π α) (c : R) :
    ((scaleBialgHom c).comp x).HasConjugationWeight π α := by
  refine hasConjugationWeight_iff_forall.mpr fun A _ _ t a ↦ ?_
  rw [mapDomain_scaleBialgHom_comp, mapDomain_scaleBialgHom_comp, h.mapDomain_mul_mapDomain,
    mul_left_comm]

end BialgHom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter

/-!
# The first cocharacter of the Deligne torus

The inclusion `z ↦ (z, 1)` into the complex Deligne torus
(`TauCeti.DeligneTorus.firstCocharacter`) pulls the character `(p, q)` back to the Laurent
monomial `z ^ p`. Its evaluation recovers the existing points map `mu` over
every complex algebra. Composing it with the complexification of a real homomorphism `h`
gives the cocharacter `μ_h` used in the Hodge filtration.

See J. S. Milne, *Introduction to Shimura Varieties*, §2, equation (23).
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.DeligneTorus

open TauCeti.CommHopfAlgCat

/-- The cocharacter `z ↦ (z, 1)` of the complex Deligne torus `S_ℂ ≅ 𝔾ₘ × 𝔾ₘ`: it pulls the
character `(p, q)` back to the Laurent monomial `z ^ p`. -/
noncomputable def firstCocharacter : ℂ ⊗[ℝ] S →ₐc[ℂ] LaurentPolynomial ℂ :=
  BialgHom.cocharacter (R := ℂ) (H := ℂ ⊗[ℝ] S) splittingBialgEquiv.toBialgHom
    (AddMonoidHom.fst ℤ ℤ).toMultiplicative

/-- The cocharacter `z ↦ (z, 1)` of `S_ℂ` is the cocharacter of `𝔾ₘ × 𝔾ₘ` given by the first
coordinate. -/
theorem firstCocharacter_def :
    firstCocharacter = BialgHom.cocharacter (R := ℂ) (H := ℂ ⊗[ℝ] S)
      splittingBialgEquiv.toBialgHom (AddMonoidHom.fst ℤ ℤ).toMultiplicative :=
  (rfl)

/-- The cocharacter `z ↦ (z, 1)` of `S_ℂ` pulls the character `(p, q)` back to the Laurent
monomial `z ^ p`. -/
@[simp]
theorem firstCocharacter_splittingBialgEquiv_symm_single (p q : ℤ) (c : ℂ) :
    firstCocharacter (splittingBialgEquiv.symm (MonoidAlgebra.single (.ofAdd (p, q)) c)) =
      AddMonoidAlgebra.single p c := by
  rw [firstCocharacter_def, ← BialgHom.cocharacter_id_comp, BialgHom.comp_apply,
    BialgEquiv.coe_toBialgHom, BialgEquiv.apply_symm_apply, BialgHom.cocharacter_id_single]
  simp only [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, AddMonoidHom.coe_fst]

variable {H K : CommHopfAlgCat ℝ}

/-- The cocharacter `μ_h(z) = h_ℂ(z, 1)` of an algebraic Deligne torus homomorphism. -/
noncomputable def cocharacter (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    baseChange (K := ℂ) H ⟶ CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ) :=
  baseChangeMap (K := ℂ) h ≫ CommHopfAlgCat.ofHom firstCocharacter

/-- The cocharacter `μ_h` is the complexification of `h` followed by the cocharacter `z ↦ (z, 1)`
of `S_ℂ ≅ 𝔾ₘ × 𝔾ₘ`. -/
theorem cocharacter_def (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    cocharacter h = baseChangeMap (K := ℂ) h ≫ CommHopfAlgCat.ofHom firstCocharacter :=
  (rfl)

/-- On coordinate algebras, `μ_h` is the cocharacter `z ↦ (z, 1)` of `S_ℂ` composed with the
complexification `ℂ ⊗ h` of `h`. -/
theorem hom_cocharacter (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    (cocharacter h).hom =
      firstCocharacter.comp (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) h.hom) := by
  rw [cocharacter_def, CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom,
    CommHopfAlgCat.hom_baseChangeMap]

/-- Evaluation of `μ_h` on the image of a real coordinate function recovers the points map
`z ↦ h(z, 1)` over every complex algebra. -/
@[simp]
theorem laurentEval_cocharacter_one_tmul (h : H ⟶ CommHopfAlgCat.of ℝ S)
    {A : Type*} [CommRing A] [Algebra ℝ A] [Algebra ℂ A] [IsScalarTower ℝ ℂ A]
    (z : Aˣ) (x : H) :
    laurentEval (R := ℂ) z ((cocharacter h).hom (1 ⊗ₜ x)) = (mu A z).ofConv (h.hom x) := by
  have heval : (laurentEval (R := ℂ) z).comp firstCocharacter.toAlgHom =
      AlgHom.liftEquiv ℝ ℂ S A (mu A z).ofConv := by
    apply (AlgHom.cancel_right (f := splittingBialgEquiv.symm.toBialgHom.toAlgHom)
      splittingBialgEquiv.symm.surjective).mp
    refine MonoidAlgebra.algHom_ext (fun pq ↦ ?_) (Subsingleton.elim _ _)
    obtain ⟨⟨p, q⟩, rfl⟩ : ∃ a : ℤ × ℤ, Multiplicative.ofAdd a = pq := ⟨pq.toAdd, rfl⟩
    simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, BialgEquiv.coe_toBialgHom,
      firstCocharacter_splittingBialgEquiv_symm_single, liftEquiv_splittingBialgEquiv_symm_single,
      characterGroup_mu]
    exact laurentEval_T z p
  rw [cocharacter, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, baseChangeMap_apply_tmul,
    CommHopfAlgCat.hom_ofHom]
  simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, AlgHom.liftEquiv_tmul,
    one_smul] using AlgHom.congr_fun heval (1 ⊗ₜ h.hom x)

/-- The value of the cocharacter `μ_h` at `z`, as a point of the real group with coefficients in a
complex algebra, is `h(z, 1)`. -/
@[simp]
theorem baseChangePointsMulEquiv_symm_pointsHom_cocharacter (h : H ⟶ CommHopfAlgCat.of ℝ S)
    {A : Type*} [CommRing A] [Algebra ℝ A] [Algebra ℂ A] [IsScalarTower ℝ ℂ A] (z : Aˣ) :
    (AlgHom.baseChangePointsMulEquiv (k := ℝ)).symm
        (Cocharacter.pointsHom A (cocharacter h).hom z) =
      BialgHom.mapDomain h.hom (mu A z) := by
  ext x
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, Cocharacter.pointsHom_apply,
    BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply]
  exact laurentEval_cocharacter_one_tmul h z x

/-- The cocharacter of a postcomposite is the postcomposition of the cocharacter
with the scalar extension of the target map. -/
@[simp]
theorem cocharacter_comp (f : K ⟶ H) (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    cocharacter (f ≫ h) = baseChangeMap (K := ℂ) f ≫ cocharacter h := by
  rw [cocharacter, cocharacter, ← baseChangeFunctor_map, Functor.map_comp, Category.assoc]

/-- Conjugating a Deligne torus homomorphism conjugates its cocharacter by the scalar extension
of the conjugating point. -/
theorem cocharacter_smul
    (g : HopfAlgebra.points (R := ℝ) (H := H) (CommAlgCat.of ℝ ℝ))
    (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    cocharacter (g • h) =
      ((baseChange (K := ℂ) H).innerConjugationIso (AlgHom.pointsBaseChange ℂ g)).hom ≫
        cocharacter h := by
  rw [cocharacter, cocharacter, baseChangeMap_smul (S := ℂ) g h, Category.assoc]

end TauCeti.DeligneTorus

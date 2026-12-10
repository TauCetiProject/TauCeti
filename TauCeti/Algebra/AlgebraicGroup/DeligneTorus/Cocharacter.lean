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

The inclusion `z ↦ (z, 1)` into the complex Deligne torus pulls the character `(p, q)` back
to the Laurent monomial `z ^ p`. Its evaluation recovers the existing points map `mu` over
every complex algebra. Composing it with the complexification of a real homomorphism `h`
gives the cocharacter `μ_h` used in the Hodge filtration.

See J. S. Milne, *Introduction to Shimura Varieties*, §2, equation (23).
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.DeligneTorus

/-- The coordinate map of the first cocharacter `𝔾ₘ → S_ℂ`. -/
noncomputable def muBialgHom : ℂ ⊗[ℝ] S →ₐc[ℂ] LaurentPolynomial ℂ :=
  BialgHom.cocharacter (R := ℂ) (H := ℂ ⊗[ℝ] S) splittingBialgEquiv.toBialgHom
    (AddMonoidHom.fst ℤ ℤ).toMultiplicative

/-- The first cocharacter pulls back the split character `(p, q)` to `z ^ p`. -/
@[simp]
theorem muBialgHom_splittingBialgEquiv_symm_single (p q : ℤ) (c : ℂ) :
    muBialgHom (splittingBialgEquiv.symm (MonoidAlgebra.single (.ofAdd (p, q)) c)) =
      AddMonoidAlgebra.single p c := by
  rw [muBialgHom, ← BialgHom.cocharacter_id_comp, BialgHom.comp_apply,
    BialgEquiv.toBialgHom_eq_ofClass, BialgHom.coe_ofClass, BialgEquiv.apply_symm_apply,
    BialgHom.cocharacter_id_single]
  rfl

/-- On points, the first cocharacter is the split inclusion `z ↦ (z, 1)`.
Here `1 ⊗ s` is the image of a real coordinate function in the complex coordinate ring. -/
@[simp]
theorem laurentEval_muBialgHom_one_tmul {A : Type*} [CommRing A] [Algebra ℝ A] [Algebra ℂ A]
    [IsScalarTower ℝ ℂ A] (z : Aˣ) (s : S) :
    laurentEval (R := ℂ) z (muBialgHom (1 ⊗ₜ s)) = (mu A z).ofConv s := by
  let e := splittingBialgEquiv.toAlgEquiv
  have hs (a : MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ))) :
      e.symm a = splittingBialgEquiv.symm a := rfl
  have heval : (laurentEval (R := ℂ) z).comp muBialgHom.toAlgHom =
      AlgHom.liftEquiv ℝ ℂ S A (mu A z).ofConv := by
    apply (AlgHom.cancel_right (f := e.symm.toAlgHom) e.symm.surjective).mp
    refine MonoidAlgebra.algHom_ext (fun pq ↦ ?_) (Subsingleton.elim _ _)
    obtain ⟨⟨p, q⟩, rfl⟩ : ∃ a : ℤ × ℤ, Multiplicative.ofAdd a = pq := ⟨pq.toAdd, rfl⟩
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hs, BialgHom.coe_toAlgHom,
      muBialgHom_splittingBialgEquiv_symm_single, liftEquiv_splittingBialgEquiv_symm_single,
      characterGroup_mu]
    exact laurentEval_T z p
  simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, AlgHom.liftEquiv_tmul,
    one_smul] using AlgHom.congr_fun heval (1 ⊗ₜ s)

open TauCeti.CommHopfAlgCat

variable {H K : CommHopfAlgCat ℝ}

/-- The cocharacter `μ_h(z) = h_ℂ(z, 1)` of an algebraic Deligne torus homomorphism. -/
noncomputable def cocharacter (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    baseChange (K := ℂ) H ⟶ CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ) :=
  baseChangeMap (K := ℂ) h ≫ CommHopfAlgCat.ofHom muBialgHom

/-- On pure tensors the coordinate map of `μ_h` extends `h` and then restricts to the
first split factor. -/
@[simp]
theorem cocharacter_hom_tmul (h : H ⟶ CommHopfAlgCat.of ℝ S) (c : ℂ) (x : H) :
    (cocharacter h).hom (c ⊗ₜ x) = muBialgHom (c ⊗ₜ h.hom x) := by
  rw [cocharacter, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, baseChangeMap_apply_tmul,
    CommHopfAlgCat.hom_ofHom]

/-- The cocharacter of a postcomposite is the postcomposition of the cocharacter
with the scalar extension of the target map. -/
@[simp]
theorem cocharacter_comp (f : K ⟶ H) (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    cocharacter (f ≫ h) = baseChangeMap (K := ℂ) f ≫ cocharacter h := by
  rw [cocharacter, cocharacter, ← baseChangeFunctor_map, Functor.map_comp, Category.assoc]

/-- Evaluation of `μ_h` on the image of a real coordinate function. -/
@[simp]
theorem laurentEval_cocharacter_one_tmul (h : H ⟶ CommHopfAlgCat.of ℝ S)
    {A : Type*} [CommRing A] [Algebra ℝ A] [Algebra ℂ A] [IsScalarTower ℝ ℂ A]
    (z : Aˣ) (x : H) :
    laurentEval (R := ℂ) z ((cocharacter h).hom (1 ⊗ₜ x)) = (mu A z).ofConv (h.hom x) := by
  rw [cocharacter_hom_tmul, laurentEval_muBialgHom_one_tmul]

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

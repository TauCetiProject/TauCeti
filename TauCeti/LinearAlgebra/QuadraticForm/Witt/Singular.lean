/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Radical.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Nonsingular
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.Prod

/-!
# Witt decomposition of singular quadratic forms

Over any field a finite-dimensional quadratic form is the orthogonal sum of the zero form on
its quadratic radical, hyperbolic planes, and an anisotropic restriction. Two such decompositions
are isometric precisely when the zero summands have isomorphic underlying spaces, the numbers of
planes agree, and the anisotropic summands are isometric.

The quotient by the quadratic radical retains the anisotropic directions in the polar kernel.
In characteristic two these directions can be nonzero, even for an anisotropic line.

## References

* R. Elman, N. Karpenko and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic
  Forms*, Chapter II, Theorem 8.5.
-/

public section

open QuadraticMap TauCeti

namespace QuadraticForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Witt decomposition** in every characteristic. The zero summand is carried by the
quadratic radical and the anisotropic summand is the restriction to an ambient subspace. -/
theorem exists_equivalent_zero_prod_pi_binaryQuadraticForm_zero_prod [FiniteDimensional K V]
    (Q : QuadraticForm K V) :
    ∃ (m : ℕ) (W : Submodule K V), (Q.restrict W).Anisotropic ∧
      Q.Equivalent ((0 : QuadraticForm K Q.radical).prod
        ((QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm K 0 0).prod (Q.restrict W))) := by
  obtain ⟨C, hC⟩ := Q.radical.exists_isCompl
  have hreg : (Q.restrict C).radical = ⊥ := by
    rw [← (IsometryEquiv.restrictComplementLiftRadical Q C hC).symm.map_radical,
      Q.radical_lift_radical, Submodule.map_bot]
  obtain ⟨m, W, hW, hdec⟩ :=
    exists_equivalent_pi_binaryQuadraticForm_zero_prod (Q.restrict C) hreg
  have hmap := (⟨C.subtype, fun _ ↦ rfl⟩ : (Q.restrict C) →qᵢ Q).equivalent_restrict_map
    C.injective_subtype W
  refine ⟨m, W.map C.subtype, hmap.anisotropic_iff.mp hW, ?_⟩
  exact Equivalent.trans ⟨(IsometryEquiv.restrictProdRadicalOfIsCompl Q C hC).symm⟩
    (Equivalent.trans ⟨IsometryEquiv.prodComm _ _⟩
      ((Equivalent.refl _).prod (hdec.trans ((Equivalent.refl _).prod hmap))))

end QuadraticForm

namespace TauCeti

variable {K : Type*} [Field K]
  {T U V W : Type*} [AddCommGroup T] [Module K T] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private theorem radical_pi_binaryQuadraticForm_zero_prod {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (A : QuadraticForm R M) (m : ℕ) :
    ((QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm R 0 0).prod A).radical =
      (⊥ : Submodule R _).prod A.radical := by
  have hH := nondegenerate_polarBilin_pi_iff.mpr
    (fun _ : Fin m ↦ nondegenerate_polarBilin_binaryQuadraticForm_zero (R := R))
  have hker := LinearMap.separatingLeft_iff_ker_eq_bot.mp hH.1
  rw [radical_prod_of_ker_polarBilin_le_radical _ _ (hker.le.trans bot_le),
    (nondegenerate_of_nondegenerate_polarBilin hH).radical_eq_bot]

/-- **Uniqueness of Witt decomposition** for possibly singular forms. The space of the zero
summand, the Witt index and the anisotropic form together classify the orthogonal sum. -/
theorem equivalent_zero_prod_pi_binaryQuadraticForm_zero_prod_iff
    {A : QuadraticForm K V} {B : QuadraticForm K W} (hA : A.Anisotropic) (hB : B.Anisotropic)
    {m n : ℕ} :
    ((0 : QuadraticForm K T).prod
      ((QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm K 0 0).prod A)).Equivalent
      ((0 : QuadraticForm K U).prod
        ((QuadraticMap.pi fun _ : Fin n ↦ binaryQuadraticForm K 0 0).prod B)) ↔
      Nonempty (T ≃ₗ[K] U) ∧ m = n ∧ A.Equivalent B := by
  rw [equivalent_zero_prod_iff
    (by simp [radical_pi_binaryQuadraticForm_zero_prod, hA.radical_eq_bot])
    (by simp [radical_pi_binaryQuadraticForm_zero_prod, hB.radical_eq_bot])]
  apply and_congr_right'
  refine ⟨eq_and_equivalent_of_equivalent_pi_binaryQuadraticForm_zero_prod hA hB, ?_⟩
  rintro ⟨rfl, h⟩
  exact (Equivalent.refl _).prod h

end TauCeti

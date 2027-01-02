/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Ideal
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# The torsion quotient of an invertible ideal twist

For an arbitrary module `X`, the map `X ⊗ I → X` factors through a monomorphism
`(X / X[I]) ⊗ I → X`. The quotient itself need not be free of ideal torsion.
-/

public section

open CategoryTheory TensorProduct Submodule

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R] (I : Ideal R) [Module.Invertible R I]
  (X : ModuleCat.{u} R)

/-- The canonical projection off the submodule annihilated by the ideal. -/
noncomputable abbrev idealTorsionπ :
    X ⟶ ModuleCat.of R (X ⧸ torsionBySet R X I) :=
  ModuleCat.ofHom (torsionBySet R X I).mkQ

instance epi_idealTorsionπ : Epi (idealTorsionπ I X) :=
  (ModuleCat.epi_iff_surjective _).mpr (mkQ_surjective _)

lemma ker_idealTwistMul :
    LinearMap.ker ((idealTwistMul I).app X).hom =
      LinearMap.ker ((idealTwist I).functor.map (idealTorsionπ I X)).hom := by
  let N := torsionBySet R X I
  let μ : X ⊗[R] I →ₗ[R] X := ((idealTwistMul I).app X).hom
  change LinearMap.ker μ = LinearMap.ker (N.mkQ.rTensor I)
  apply le_antisymm
  · intro x hx
    change (idealTwistMul I).app X x = 0 at hx
    change N.mkQ.rTensor I x = 0
    refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_
    rw [map_zero]
    have he : LinearMap.tensorComponent φ (N.mkQ.rTensor I x) =
        N.mkQ (LinearMap.tensorComponent φ x) := by
      clear hx
      induction x using TensorProduct.inductionOn with
      | tmul y a => simp
      | add y z hy hz => simp only [map_add, hy, hz]
    rw [he, mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_torsionBySet_iff]
    intro a
    erw [← map_smul, smul_eq_idealTwistMul_tmul, hx, zero_tmul, map_zero]
  · rw [rTensor_mkQ]
    rintro _ ⟨x, rfl⟩
    change (idealTwistMul I).app X (N.subtype.rTensor I x) = 0
    induction x using TensorProduct.inductionOn with
    | tmul y a =>
      erw [LinearMap.rTensor_tmul, idealTwistMul_tmul]
      exact (mem_torsionBySet_iff _ _).mp y.property a
    | add y z hy hz => erw [map_add, map_add, hy, hz, add_zero]

/-- The monomorphism from the twist of the torsion quotient into the original module. -/
noncomputable def idealTwistQuotientι :
    (idealTwist I).functor.obj (ModuleCat.of R (X ⧸ torsionBySet R X I)) ⟶ X :=
  ModuleCat.ofHom (LinearMap.liftOfSurjective
    (f := ((idealTwist I).functor.map (idealTorsionπ I X)).hom)
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    ⟨((idealTwistMul I).app X).hom, (ker_idealTwistMul I X).ge⟩)

lemma idealTwistQuotient_fac :
    (idealTwist I).functor.map (idealTorsionπ I X) ≫ idealTwistQuotientι I X =
      (idealTwistMul I).app X := by
  refine ConcreteCategory.ext_apply fun x ↦ ?_
  exact LinearMap.equivOfSurjective_apply
    (f := ((idealTwist I).functor.map (idealTorsionπ I X)).hom)
    ((ModuleCat.epi_iff_surjective _).mp inferInstance) (ker_idealTwistMul I X).ge (m := x)

instance mono_idealTwistQuotientι : Mono (idealTwistQuotientι I X) := by
  rw [ModuleCat.mono_iff_injective]
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((idealTwist I).functor.map (idealTorsionπ I X))).mp inferInstance y
  rw [← ModuleCat.comp_apply, idealTwistQuotient_fac] at hy
  exact show x ∈ LinearMap.ker ((idealTwist I).functor.map (idealTorsionπ I X)).hom from
    (ker_idealTwistMul I X) ▸ (show x ∈ LinearMap.ker ((idealTwistMul I).app X).hom from hy)

end CochainComplex

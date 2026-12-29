/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RationalHomotopy.Polynomial.Homotopy
public import TauCeti.Algebra.Homology.DG.Algebra.Pullback

import TauCeti.AlgebraicTopology.RationalHomotopy.PathObject
import TauCeti.RingTheory.GradedAlgebra.Supercommutativity.TensorProduct

/-!
# The mapping path factorization of a morphism of differential graded algebras

Let `ψ : A → B` be a morphism of differential graded algebras over a field `K`. Its mapping path
algebra is the fibre product `P = A ×_B (B ⊗ Λ(t, dt))` of `ψ` and the evaluation
`id_B ⊗ ε₀ : B ⊗ Λ(t, dt) → B`, the pairs `(a, γ)` with `γ (0) = ψ a`. The morphism `ψ` factors
as

`A → P → B`, `a ↦ (a, ψ a ⊗ 1)`, `(a, γ) ↦ γ (1)`,

a morphism with a retraction, the first projection `P → A`, followed by a surjection. In
characteristic zero the first map is a quasi-isomorphism, and the second is a quasi-isomorphism
when `ψ` is. When `A` and `B` are graded-commutative, so is `P`.

## Main definitions

* `TauCeti.DGAlgHom.pathInclusion`: the inclusion `A → P`, `a ↦ (a, ψ a ⊗ 1)`.
* `TauCeti.DGAlgHom.pathEnd`: the end point `P → B`, `(a, γ) ↦ γ (1)`.

## Main results

* `TauCeti.DGAlgHom.pathEnd_comp_pathInclusion`: the factorization `ψ = pathEnd ∘ pathInclusion`.
* `TauCeti.DGAlgHom.pathEnd_surjective`: the end point is surjective.
* `TauCeti.DGAlgHom.pathInclusion_cohomologyMap_bijective`: in characteristic zero the inclusion
  is a quasi-isomorphism.
* `TauCeti.DGAlgHom.pathEnd_cohomologyMap_bijective`: in characteristic zero the end point is a
  quasi-isomorphism when `ψ` is.
* `TauCeti.DGAlgHom.mul_eq_negOnePow_smul_mul_of_mem_mappingPath`: the mapping path algebra of a
  morphism between graded-commutative algebras is graded-commutative.
-/

public section

open Polynomial TrivSqZeroExt
open scoped TensorProduct

namespace TauCeti

namespace DGAlgHom

open PolynomialInterval

variable {K : Type*} [Field K]
  {A : Type*} [Ring A] [Algebra K A] {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜]
  {dA : A →ₗ[K] A} {hA : IsDGAlgebra 𝒜 dA}
  {B : Type*} [Ring B] [Algebra K B] {ℬ : ℤ → Submodule K B} [GradedAlgebra ℬ]
  {dB : B →ₗ[K] B} {hB : IsDGAlgebra ℬ dB}

/-- The inclusion `A → A ×_B (B ⊗ Λ(t, dt))`, `a ↦ (a, ψ a ⊗ 1)`, into the mapping path algebra of
`ψ`. -/
noncomputable def pathInclusion (ψ : DGAlgHom hA hB) :
    DGAlgHom hA (ψ.isDGAlgebra_pullback (tensorEval hB 0)) :=
  pullbackLift (DGAlgHom.id hA) ((dgTensorIncludeLeft hB (isDGAlgebra K)).comp ψ) (by
    rw [comp_id, ← comp_assoc, tensorEval_comp_dgTensorIncludeLeft, id_comp])

/-- The end point `A ×_B (B ⊗ Λ(t, dt)) → B`, `(a, γ) ↦ γ (1)`, out of the mapping path algebra
of `ψ`. -/
noncomputable def pathEnd (ψ : DGAlgHom hA hB) :
    DGAlgHom (ψ.isDGAlgebra_pullback (tensorEval hB 0)) hB :=
  (tensorEval hB 1).comp (ψ.pullbackSnd (tensorEval hB 0))

/-- The end point is the second projection followed by evaluation at `1`. -/
theorem pathEnd_def (ψ : DGAlgHom hA hB) :
    ψ.pathEnd = (tensorEval hB 1).comp (ψ.pullbackSnd (tensorEval hB 0)) :=
  (rfl)

/-- The inclusion sends `a` to `(a, ψ a ⊗ 1)`. -/
@[simp]
theorem coe_pathInclusion_apply (ψ : DGAlgHom hA hB) (a : A) :
    (ψ.pathInclusion a).val = (a, ψ a ᵍ⊗ₜ[K] (1 : PolynomialInterval K)) := by
  simp [pathInclusion, dgTensorIncludeLeft_apply]

/-- The end point sends `(a, γ)` to `γ (1)`. -/
@[simp]
theorem pathEnd_apply (ψ : DGAlgHom hA hB) (x : ψ.pullback (tensorEval hB 0)) :
    ψ.pathEnd x = tensorEval hB 1 x.val.2 := by
  simp [pathEnd]

/-- The first projection of the mapping path algebra is a retraction of the inclusion. -/
@[simp]
theorem pullbackFst_comp_pathInclusion (ψ : DGAlgHom hA hB) :
    (ψ.pullbackFst (tensorEval hB 0)).comp ψ.pathInclusion = DGAlgHom.id hA :=
  pullbackFst_comp_pullbackLift _ _ _

/-- The second projection of the inclusion is `ψ` followed by the constant paths `b ↦ b ⊗ 1`. -/
@[simp]
theorem pullbackSnd_comp_pathInclusion (ψ : DGAlgHom hA hB) :
    (ψ.pullbackSnd (tensorEval hB 0)).comp ψ.pathInclusion =
      (dgTensorIncludeLeft hB (isDGAlgebra K)).comp ψ :=
  pullbackSnd_comp_pullbackLift _ _ _

/-- The mapping path factorization: `ψ` is the inclusion into its mapping path algebra followed by
the end point. -/
@[simp]
theorem pathEnd_comp_pathInclusion (ψ : DGAlgHom hA hB) : ψ.pathEnd.comp ψ.pathInclusion = ψ := by
  rw [pathEnd, pathInclusion, comp_assoc, pullbackSnd_comp_pullbackLift, ← comp_assoc,
    tensorEval_comp_dgTensorIncludeLeft, id_comp]

/-- The end point of the mapping path algebra is surjective, in arbitrary characteristic. -/
theorem pathEnd_surjective (ψ : DGAlgHom hA hB) : Function.Surjective ψ.pathEnd :=
  fun b ↦ ⟨⟨(0, b ᵍ⊗ₜ[K] t), by simp⟩, by simp⟩

/-- In characteristic zero the inclusion into the mapping path algebra is a quasi-isomorphism. -/
theorem pathInclusion_cohomologyMap_bijective [CharZero K] (ψ : DGAlgHom hA hB) :
    Function.Bijective ψ.pathInclusion.cohomologyMap :=
  pullbackLift_cohomologyMap_bijective (tensorEval_surjective hB 0)
    (tensorEval_cohomologyMap_bijective hB 0)
    (by rw [cohomologyMap_id]; exact Function.bijective_id) _ _

/-- In characteristic zero the end point of the mapping path algebra of a quasi-isomorphism is a
quasi-isomorphism. -/
theorem pathEnd_cohomologyMap_bijective [CharZero K] {ψ : DGAlgHom hA hB}
    (hψ : Function.Bijective ψ.cohomologyMap) : Function.Bijective ψ.pathEnd.cohomologyMap := by
  rwa [← bijective_cohomologyMap_comp_iff _ (pathInclusion_cohomologyMap_bijective ψ),
    pathEnd_comp_pathInclusion]

/-- The mapping path algebra of a morphism between graded-commutative algebras is
graded-commutative. -/
theorem mul_eq_negOnePow_smul_mul_of_mem_mappingPath (ψ : DGAlgHom hA hB)
    (hAc : ∀ {p q : ℤ} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q → a * b = (p * q).negOnePow • (b * a))
    (hBc : ∀ {p q : ℤ} {a b : B}, a ∈ ℬ p → b ∈ ℬ q → a * b = (p * q).negOnePow • (b * a))
    {p q : ℤ} {a b : ψ.pullback (tensorEval hB 0)}
    (ha : a ∈ (ψ.pullback (tensorEval hB 0)).grading
      (fun p ↦ (𝒜 p).prod (gradedTensorGrading ℬ (trivSqZeroExtGrading K K[X] K[X]) p)) p)
    (hb : b ∈ (ψ.pullback (tensorEval hB 0)).grading
      (fun p ↦ (𝒜 p).prod (gradedTensorGrading ℬ (trivSqZeroExtGrading K K[X] K[X]) p)) q) :
    a * b = (p * q).negOnePow • (b * a) :=
  mul_eq_negOnePow_smul_mul_of_mem_pullback ψ (tensorEval hB 0) hAc
    (mul_eq_negOnePow_smul_mul_of_mem_gradedTensorGrading hBc
      mul_eq_negOnePow_smul_mul_of_mem_trivSqZeroExtGrading) ha hb

end DGAlgHom

end TauCeti

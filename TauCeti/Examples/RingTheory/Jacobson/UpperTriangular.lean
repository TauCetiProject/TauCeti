/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Semiperfect
public import TauCeti.Algebra.Module.ProjectiveCover.Simple
public import TauCeti.CategoryTheory.Preadditive.CategoryAlgebra.Corner
public import TauCeti.Examples.CategoryTheory.Preadditive.CategoryAlgebra.Free
public import TauCeti.LinearAlgebra.Matrix.UpperTriangular.Quotient
public import TauCeti.RingTheory.Idempotents.Module

/-!
# Tests: the simple-module covers of the upper triangular matrices

Over a field `k`, the algebra `T = T₂(k)` of upper triangular `2 × 2` matrices is the direct sum
of the left ideals `T E₀₀` and `T E₁₁` of its diagonal matrix units, and each of them is a
projective cover of a simple module: `T E₀₀` of `T ⧸ T E₁₁` and `T E₁₁` of `T ⧸ (T E₀₀ + T E₀₁)`,
the two simple summands of `T ⧸ J` for the radical `J = T E₀₁`
(`TauCeti.UpperTriangularTwo.quotientSpanSingletonEquivProd`). Every simple left `T`-module is
covered by one of them.

These facts are deduced from the category `Free k (Fin 2)`, the `k`-linear quiver `0 → 1`, whose
category algebra is `T₂(k)` (`TauCeti.CategoryAlgebraFreeChecks.upperTriangular`), the identity of
`i` going to `Eᵢᵢ`. The endomorphism ring of each object of `Free k (Fin 2)` is `k`, so the corners
`Eᵢᵢ T Eᵢᵢ`, which are the opposite endomorphism rings
(`TauCeti.CategoryAlgebra.cornerSingleIdRingEquiv`), are local, and `T₂(k)` is semiperfect
(`TauCeti.CategoryAlgebra.isSemiperfectRing_of_forall_isLocalRing_end`).

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001, Theorem (23.6), p. 347, Examples and Remarks (24.11) (2), p. 361, and the proof of
  Proposition (24.12), p. 362.
-/

public section

open CategoryTheory Matrix TauCeti.CategoryAlgebraFreeChecks

namespace TauCeti.UpperTriangularCoverChecks

universe u

variable (k : Type u) [Field k]

/-- The algebra `T₂(k)` of upper triangular `2 × 2` matrices. -/
local notation "T₂" => blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)

/-- The diagonal matrix unit `Eᵢᵢ` of `T₂(k)`. -/
def diagUnit (i : Fin 2) : T₂ :=
  ⟨single i i 1, blockTriangular_single le_rfl 1⟩

/-- The identification of the category algebra of `Free k (Fin 2)` with `T₂(k)` sends the identity
of `i` to the diagonal matrix unit `Eᵢᵢ`. -/
private theorem upperTriangular_single_id (i : Fin 2) :
    upperTriangular k (CategoryAlgebra.single _ _ (𝟙 ((Free.embedding k (Fin 2)).obj i))) =
      diagUnit k i :=
  Subtype.ext <| by
    rw [← (Free.embedding k (Fin 2)).map_id, ← homOfLE_refl le_rfl, upperTriangular_single]
    rfl

/-- The diagonal matrix units of `T₂(k)` are idempotent. -/
theorem isIdempotentElem_diagUnit (i : Fin 2) : IsIdempotentElem (diagUnit k i) :=
  upperTriangular_single_id k i ▸
    (CategoryAlgebra.isIdempotentElem_single_id _).map (upperTriangular k)

/-- The objects of `Free k (Fin 2)` have local endomorphism rings, isomorphic to `k`. -/
private theorem isLocalRing_end (x : Free k (Fin 2)) : IsLocalRing (End x) :=
  (Free.endAlgEquiv k (C := Fin 2) x).toRingEquiv.isLocalRing

/-- The corner `Eᵢᵢ T Eᵢᵢ` is local, being the corner of the identity of `i` in the category
algebra of `Free k (Fin 2)`. -/
theorem isLocalRing_corner_diagUnit (i : Fin 2) :
    IsLocalRing (isIdempotentElem_diagUnit k i).Corner :=
  have := isLocalRing_end k ((Free.embedding k (Fin 2)).obj i)
  ((CategoryAlgebra.isIdempotentElem_single_id _).cornerEquiv (isIdempotentElem_diagUnit k i)
    (upperTriangular k).toRingEquiv (upperTriangular_single_id k i)).isLocalRing

/-- *completeOrthogonalIdempotents_diagUnit*: the diagonal matrix units `E₀₀` and `E₁₁` are
orthogonal idempotents with sum `1`, the images of the identities of the objects of
`Free k (Fin 2)`. -/
theorem completeOrthogonalIdempotents_diagUnit :
    CompleteOrthogonalIdempotents (diagUnit k) := by
  let : Fintype (Free k (Fin 2)) := inferInstanceAs (Fintype (Fin 2))
  have h := (CategoryAlgebra.completeOrthogonalIdempotents_single_id
    (C := Free k (Fin 2))).map (upperTriangular k).toRingHom
  -- The objects of `Free k (Fin 2)` are the elements of `Fin 2`.
  have h' := (CompleteOrthogonalIdempotents.equiv (J := Fin 2) (Equiv.refl _)).2 h
  convert h' using 1
  exact funext fun i ↦ (upperTriangular_single_id k i).symm

/-- The matrix unit `E₀₁` of `T₂(k)`. -/
private def offDiagUnit : T₂ :=
  ⟨single 0 1 1, blockTriangular_single zero_le_one 1⟩

/-- The two diagonal matrix units sum to `1`. -/
private theorem diagUnit_add_diagUnit : diagUnit k 0 + diagUnit k 1 = 1 := by
  simpa using (completeOrthogonalIdempotents_diagUnit k).complete

/-- *upperTriangular_linearEquiv_pi*: `T₂(k) = T E₀₀ × T E₁₁` as left modules. -/
example : Nonempty (T₂ ≃ₗ[T₂] ∀ i, (Ideal.span {diagUnit k i} : Ideal T₂)) := by
  have he := completeOrthogonalIdempotents_diagUnit k
  have htop : (⊤ : Ideal T₂) = Ideal.span {∑ i, diagUnit k i} := by
    rw [he.complete, Ideal.span_singleton_one]
  exact ⟨Submodule.topEquiv.symm ≪≫ₗ LinearEquiv.ofEq _ _ htop ≪≫ₗ
    he.toOrthogonalIdempotents.spanSingletonSumEquivPi⟩

/-- *upperTriangular_isProjectiveCover_zero*: the left ideal `T E₀₀` is a projective cover of the
simple module `T ⧸ T E₁₁`. -/
example : IsSimpleModule T₂ (T₂ ⧸ Ideal.span {diagUnit k 1}) ∧
    IsProjectiveCover ((Ideal.span {diagUnit k 1}).mkQ ∘ₗ
      (Ideal.span {diagUnit k 0} : Ideal T₂).subtype) := by
  have hS := UpperTriangularTwo.isSimpleModule_quotient_span_singleton_single_one_one
    (f := diagUnit k 1) rfl
  have := IsSimpleModule.nontrivial T₂ (T₂ ⧸ Ideal.span {diagUnit k 1})
  have := isLocalRing_corner_diagUnit k 0
  refine ⟨hS, (isIdempotentElem_diagUnit k 0).isProjectiveCover_of_isLocalRing_corner ?_⟩
  -- The left ideals `T E₁₁` and `T E₀₀` sum to `T`, since `E₁₁ + E₀₀ = 1`.
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype,
    Submodule.map_mkQ_eq_top, Ideal.eq_top_iff_one, ← diagUnit_add_diagUnit, add_comm]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _)

/-- *upperTriangular_isProjectiveCover_one*: the left ideal `T E₁₁` is a projective cover of the
simple module `T ⧸ (T E₀₀ + T E₀₁)`. -/
example : IsSimpleModule T₂ (T₂ ⧸ Ideal.span {diagUnit k 0, offDiagUnit k}) ∧
    IsProjectiveCover ((Ideal.span {diagUnit k 0, offDiagUnit k}).mkQ ∘ₗ
      (Ideal.span {diagUnit k 1} : Ideal T₂).subtype) := by
  have hS := UpperTriangularTwo.isSimpleModule_quotient_span_pair
    (d := diagUnit k 0) (e := offDiagUnit k) rfl rfl
  have := IsSimpleModule.nontrivial T₂ (T₂ ⧸ Ideal.span {diagUnit k 0, offDiagUnit k})
  have := isLocalRing_corner_diagUnit k 1
  refine ⟨hS, (isIdempotentElem_diagUnit k 1).isProjectiveCover_of_isLocalRing_corner ?_⟩
  -- The left ideals `T E₀₀ + T E₀₁` and `T E₁₁` sum to `T`, since `E₀₀ + E₁₁ = 1`.
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype,
    Submodule.map_mkQ_eq_top, Ideal.eq_top_iff_one, ← diagUnit_add_diagUnit]
  exact Submodule.add_mem_sup (Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.mem_span_singleton_self _)

/-- *upperTriangular_exists_isProjectiveCover*: every simple left `T₂(k)`-module has a projective
cover by one of the left ideals `T E₀₀` and `T E₁₁`. -/
example (S : Type*) [AddCommGroup S] [Module T₂ S] [IsSimpleModule T₂ S] :
    ∃ (i : Fin 2) (f : (Ideal.span {diagUnit k i} : Ideal T₂) →ₗ[T₂] S), IsProjectiveCover f :=
  (completeOrthogonalIdempotents_diagUnit k).exists_isProjectiveCover_of_isLocalRing_corner
    (isLocalRing_corner_diagUnit k) S

/-- *isSemiperfectRing_upperTriangular*: `T₂(k)` is semiperfect, as the category algebra of a
category with finitely many objects, all with local endomorphism rings. -/
example : IsSemiperfectRing T₂ :=
  have := CategoryAlgebra.isSemiperfectRing_of_forall_isLocalRing_end (isLocalRing_end k)
  (upperTriangular k).toRingEquiv.isSemiperfectRing

end TauCeti.UpperTriangularCoverChecks

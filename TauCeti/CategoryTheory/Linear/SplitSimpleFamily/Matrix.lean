/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily

/-!
# Matrices of an endomorphism on a split simple family

Let `S` be a split simple family (`TauCeti.IsSplitSimpleFamily`) of an `R`-linear category, for a
commutative semiring `R`. An endomorphism `f` of an object `X` acts on the free modules `X ⟶ S i` by
precomposition, and so has a matrix on a basis of each of them. These matrices describe `f`: it is a
finite sum of composites `X ⟶ S i ⟶ X`, and the composites in the other order are the entries of the
matrices.

## Main results

* `TauCeti.IsSplitSimpleFamily.exists_sum_comp_eq_and_comp_eq_smul`: the decomposition of an
  endomorphism of `X` for given bases of the modules `X ⟶ S i`.
* `TauCeti.IsSplitSimpleFamily.exists_basis_comp_eq_sum_and_trace_eq`: bases of the modules
  `X ⟶ S i` with the matrices of precomposition with `f`, and the traces of these matrices.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace TauCeti.IsSplitSimpleFamily

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)

include hS

/-- **Decomposition of an endomorphism.** Let `f` be an endomorphism of `X` with the matrix `M i` on
a basis `b i` of `X ⟶ S i`, for every `i` in a finite set `s` of indices outside of which `X` has no
nonzero morphism to the family. Then there are morphisms `c i k : S i ⟶ X` such that `f` is the sum
of the composites `(f ≫ b i k) ≫ c i k`, and such that the composite `c i l ≫ f ≫ b i k` is the
entry `M i k l`. -/
theorem exists_sum_comp_eq_and_comp_eq_smul {X : C} (f : X ⟶ X) (s : Finset ι)
    (hs : ∀ i ∉ s, ∀ g : X ⟶ S i, g = 0) {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (b : ∀ i, Module.Basis (κ i) R (X ⟶ S i)) {M : ∀ i, Matrix (κ i) (κ i) R}
    (hM : ∀ i ∈ s, ∀ k, f ≫ b i k = ∑ l, M i k l • b i l) :
    ∃ c : ∀ i, κ i → (S i ⟶ X), ∑ i ∈ s, ∑ k, (f ≫ b i k) ≫ c i k = f ∧
      ∀ i ∈ s, ∀ k l, c i l ≫ f ≫ b i k = M i k l • 𝟙 (S i) := by
  classical
  choose c hc using fun i ↦ hS.exists_homToDual i X (b i)
  refine ⟨fun i ↦ c i, ?_, fun i hi k l ↦ ?_⟩
  · have hs' (i) (hi : i ∉ s) (g : S i ⟶ X) : g = 0 :=
      hS.hom_ext_of_basis (b i) fun k ↦ by rw [hs i hi (b i k), comp_zero, comp_zero]
    simp only [Category.assoc, ← Preadditive.comp_sum]
    rw [hS.sum_sum_comp_eq_id X s hs' c (fun i ↦ b i) hc, Category.comp_id]
  · simp [hM i hi, Preadditive.comp_sum, hc]

/-- **Matrices of precomposition.** For an endomorphism `f` of `X`, every module `X ⟶ S i` has a
finite basis `b i`, on which precomposition with `f` has a matrix `M i`, with
`f ≫ b i k = ∑ l, M i k l • b i l`. The trace of `M i` is the trace of precomposition with `f` as a
linear map. -/
theorem exists_basis_comp_eq_sum_and_trace_eq {X : C} (f : X ⟶ X) :
    ∃ (κ : ι → Type) (_ : ∀ i, Fintype (κ i)) (b : ∀ i, Module.Basis (κ i) R (X ⟶ S i))
      (M : ∀ i, Matrix (κ i) (κ i) R), (∀ i k, f ≫ b i k = ∑ l, M i k l • b i l) ∧
        ∀ i, (M i).trace = LinearMap.trace R (X ⟶ S i) (Linear.leftComp R (S i) f) := by
  choose κ _ _ _ b _ using fun i ↦ hS.exists_dual_bases i X
  refine ⟨κ, inferInstance, b,
    fun i ↦ (LinearMap.toMatrix (b i) (b i) (Linear.leftComp R (S i) f)).transpose,
    fun i k ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, Linear.leftComp_apply,
      Module.Basis.sum_repr]
  · rw [Matrix.trace_transpose, LinearMap.trace_eq_matrix_trace R (b i)]

end TauCeti.IsSplitSimpleFamily

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily

/-!
# Matrices and traces of an endomorphism on a split simple family

Let `S` be a split simple family (`TauCeti.IsSplitSimpleFamily`) of an `R`-linear category, for a
commutative semiring `R`. An endomorphism `f` of an object `X` acts on the free modules `X ⟶ S i` by
precomposition, and so has a matrix on a basis of each of them. These matrices describe `f`: it is a
finite sum of composites `X ⟶ S i ⟶ X`, and the composites in the other order are the entries of the
matrices.

Now let `t` be a family of `R`-linear maps from the endomorphism modules of the objects to an
`R`-module `A`, such that `t (p ≫ q) = t (q ≫ p)`. Then `t f` is the sum over `i` of the trace of
`f` on `X ⟶ S i` times the value `t (𝟙 (S i))`. So `t` is determined by its values on the
identities of the members of the family. Examples are the traces `TauCeti.CyclicTrace`, for `A = R`,
and the left and the right trace of a pivotal category, for `A` the endomorphisms of the tensor unit
(`TauCeti.IsSplitSimpleFamily.leftTrace_eq_sum_matrixTrace_smul`).

## Main results

* `TauCeti.IsSplitSimpleFamily.exists_sum_comp_eq_and_comp_eq_smul`: the decomposition of an
  endomorphism of `X` for given bases of the modules `X ⟶ S i`.
* `TauCeti.IsSplitSimpleFamily.cyclicTrace_eq_sum_matrixTrace_smul`: a linear cyclic trace in terms
  of the matrices of `f` on bases of the modules `X ⟶ S i`.
* `TauCeti.IsSplitSimpleFamily.cyclicTrace_eq_sum_trace_smul`: the same without a choice of bases.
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

section CyclicTrace

variable {A : Type*} [AddCommMonoid A] [Module R A] (t : ∀ Y : C, (Y ⟶ Y) →ₗ[R] A)
  {X : C} (ht : ∀ i (p : X ⟶ S i) (q : S i ⟶ X), t X (p ≫ q) = t (S i) (q ≫ p))
  (f : X ⟶ X) (s : Finset ι) (hs : ∀ i ∉ s, ∀ g : X ⟶ S i, g = 0)

include ht hs

/-- **A linear cyclic trace in bases.** Let `t` be linear on endomorphisms, with values in an
`R`-module, and cyclic for morphisms between `X` and the members of the family. If an endomorphism
`f` of `X` has the matrix `M i` on a basis of `X ⟶ S i`, then `t f` is the sum of the traces of the
`M i` times the values of `t` on the identities of the `S i`. The sum is over a finite set of
indices outside of which `X` has no nonzero morphism to the family. -/
theorem cyclicTrace_eq_sum_matrixTrace_smul {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (b : ∀ i, Module.Basis (κ i) R (X ⟶ S i)) {M : ∀ i, Matrix (κ i) (κ i) R}
    (hM : ∀ i ∈ s, ∀ k, f ≫ b i k = ∑ l, M i k l • b i l) :
    t X f = ∑ i ∈ s, (M i).trace • t (S i) (𝟙 (S i)) := by
  obtain ⟨c, hc, hcM⟩ := hS.exists_sum_comp_eq_and_comp_eq_smul f s hs b hM
  conv_lhs => rw [← hc]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Matrix.trace, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ht, hcM i hi, map_smul, Matrix.diag_apply]

/-- **A linear cyclic trace through a split simple family.** Let `t` be linear on endomorphisms,
with values in an `R`-module, and cyclic for morphisms between `X` and the members of the family.
Then `t f` is the sum of the traces of precomposition with `f` on the modules `X ⟶ S i`, times the
values of `t` on the identities of the `S i`. The sum is over a finite set of indices outside of
which `X` has no nonzero morphism to the family. -/
theorem cyclicTrace_eq_sum_trace_smul :
    t X f = ∑ i ∈ s,
      LinearMap.trace R (X ⟶ S i) (Linear.leftComp R (S i) f) • t (S i) (𝟙 (S i)) := by
  choose κ _ _ _ b _ using fun i ↦ hS.exists_dual_bases i X
  -- The matrix of precomposition with `f`, with the basis elements of the source as rows.
  let M i := (LinearMap.toMatrix (b i) (b i) (Linear.leftComp R (S i) f)).transpose
  have hM (i) (k) : f ≫ b i k = ∑ l, M i k l • b i l := by
    simp only [M, Matrix.transpose_apply, LinearMap.toMatrix_apply, Linear.leftComp_apply,
      Module.Basis.sum_repr]
  rw [hS.cyclicTrace_eq_sum_matrixTrace_smul t ht f s hs b fun i _ ↦ hM i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [M, Matrix.trace_transpose, LinearMap.trace_eq_matrix_trace R (b i)]

end CyclicTrace

end TauCeti.IsSplitSimpleFamily

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.CategoryTheory.Monoidal.Pivotal.ScalarTrace

/-!
# Pivotal structures and split simple families

Let `C` be a pivotal `R`-linear category, for a commutative semiring `R`, with a split simple family
`S` (`TauCeti.IsSplitSimpleFamily`): the endomorphisms of every member are the scalars, and every
object is a finite biproduct of members. Then the traces are determined by the dimensions of the
members of `S`: an endomorphism `f` of `X` acts on the free modules `X ⟶ S i` by precomposition, and
its left and right traces are the sums of the traces of these linear maps, times the left and right
dimensions of `S i`. For `X = S a ⊗ S b` this computes traces in bases of the modules
`S a ⊗ S b ⟶ S c`.

## Main results

* `TauCeti.IsSplitSimpleFamily.leftTrace_eq_sum_matrixTrace_smul` and
  `TauCeti.IsSplitSimpleFamily.rightTrace_eq_sum_matrixTrace_smul`: the traces of an endomorphism
  of `X` in terms of its matrices on bases of the modules `X ⟶ S i`.
* `TauCeti.IsSplitSimpleFamily.leftTrace_eq_sum_trace_smul` and
  `TauCeti.IsSplitSimpleFamily.rightTrace_eq_sum_trace_smul`: the same without a choice of bases.
* `TauCeti.IsSplitSimpleFamily.sphericalCategory_iff_leftDim_eq_rightDim`: `C` is spherical if and
  only if the left and the right dimension of every member of `S` agree. For all simple objects of a
  finite semisimple category over an algebraically closed field, this is
  `TauCeti.sphericalCategory_iff_leftDim_eq_rightDim`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.7, for traces
  and dimensions, and Definition 4.7.14, p. 75, for spherical structures.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u

namespace TauCeti

namespace IsSplitSimpleFamily

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [HasFiniteBiproducts C] [MonoidalPreadditive C] [MonoidalLinear R C]
  [RigidCategory C] [PivotalCategory C] {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)

include hS

/-- A pivotal structure on a category with a split simple family is spherical if and only if the
left and the right dimension of every member of the family agree. -/
theorem sphericalCategory_iff_leftDim_eq_rightDim :
    SphericalCategory C ↔ ∀ a, leftDim (S a) = rightDim (S a) := by
  refine ⟨fun _ a ↦ leftDim_eq_rightDim (S a), fun h ↦ ⟨fun {X} f ↦ ?_⟩⟩
  obtain ⟨κ, _, k, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  rw [← leftTrace_conj e, ← rightTrace_conj e, leftTrace_biproduct, rightTrace_biproduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨r, hr⟩ := (hS.bijective_algebraMap (k i)).2 (End.of
    (biproduct.ι (fun i ↦ S (k i)) i ≫ (e.inv ≫ f ≫ e.hom) ≫ biproduct.π (fun i ↦ S (k i)) i))
  rw [leftTrace_eq_smul_leftDim_of_algebraMap_eq hr,
    rightTrace_eq_smul_rightDim_of_algebraMap_eq hr, h]

section Trace

variable {X : C} (f : X ⟶ X) (s : Finset ι) (hs : ∀ i ∉ s, ∀ g : X ⟶ S i, g = 0)

section Matrix

variable {κ : ι → Type*} [∀ i, Fintype (κ i)] (b : ∀ i, Module.Basis (κ i) R (X ⟶ S i))
  {M : ∀ i, Matrix (κ i) (κ i) R} (hM : ∀ i ∈ s, ∀ k, f ≫ b i k = ∑ l, M i k l • b i l)

include hs hM

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [RigidCategory C]
  [PivotalCategory C] in
/-- An endomorphism `f` of `X` is a sum of composites through members of the family, which compose
in the other order to the diagonal entries of the matrices of `f`. -/
private theorem exists_sum_sum_comp_eq :
    ∃ c : ∀ i, κ i → (S i ⟶ X), ∑ i ∈ s, ∑ k, (f ≫ b i k) ≫ c i k = f ∧
      ∀ i ∈ s, ∀ k, c i k ≫ f ≫ b i k = M i k k • 𝟙 (S i) := by
  classical
  choose c hc using fun i ↦ hS.exists_homToDual i X (b i)
  refine ⟨fun i ↦ c i, ?_, fun i hi k ↦ ?_⟩
  · have hs' (i) (hi : i ∉ s) (g : S i ⟶ X) : g = 0 :=
      hS.hom_ext_of_basis (b i) fun k ↦ by rw [hs i hi (b i k), comp_zero, comp_zero]
    simp only [Category.assoc, ← Preadditive.comp_sum]
    rw [hS.sum_sum_comp_eq_id X s hs' c (fun i ↦ b i) hc, Category.comp_id]
  · simp [hM i hi, Preadditive.comp_sum, hc]

/-- **The left trace in bases.** If an endomorphism `f` of `X` has the matrix `M i` on a basis of
`X ⟶ S i`, then its left trace is the sum of the traces of the `M i` times the left dimensions of
the `S i`. The sum is over a finite set of indices outside of which `X` has no nonzero morphism to
the family. -/
theorem leftTrace_eq_sum_matrixTrace_smul :
    leftTrace f = ∑ i ∈ s, (M i).trace • leftDim (S i) := by
  obtain ⟨c, hc, hcM⟩ := hS.exists_sum_sum_comp_eq f s hs b hM
  conv_lhs => rw [← hc]
  simp only [leftTrace_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Matrix.trace, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [leftTrace_comm, hcM i hi, leftTrace_smul, leftTrace_id, Matrix.diag_apply]

/-- **The right trace in bases.** If an endomorphism `f` of `X` has the matrix `M i` on a basis of
`X ⟶ S i`, then its right trace is the sum of the traces of the `M i` times the right dimensions of
the `S i`. The sum is over a finite set of indices outside of which `X` has no nonzero morphism to
the family. -/
theorem rightTrace_eq_sum_matrixTrace_smul :
    rightTrace f = ∑ i ∈ s, (M i).trace • rightDim (S i) := by
  obtain ⟨c, hc, hcM⟩ := hS.exists_sum_sum_comp_eq f s hs b hM
  conv_lhs => rw [← hc]
  simp only [rightTrace_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Matrix.trace, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rightTrace_comm, hcM i hi, rightTrace_smul, rightTrace_id, Matrix.diag_apply]

end Matrix

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [RigidCategory C]
  [PivotalCategory C] in
/-- Precomposition with `f` has a matrix on some basis of each module `X ⟶ S i`. -/
private theorem exists_basis_matrix :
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

include hs

/-- **The left trace through a split simple family.** The left trace of an endomorphism `f` of `X`
is the sum of the traces of precomposition with `f` on the modules `X ⟶ S i`, times the left
dimensions of the `S i`. The sum is over a finite set of indices outside of which `X` has no
nonzero morphism to the family. -/
theorem leftTrace_eq_sum_trace_smul :
    leftTrace f = ∑ i ∈ s,
      LinearMap.trace R (X ⟶ S i) (Linear.leftComp R (S i) f) • leftDim (S i) := by
  obtain ⟨κ, _, b, M, hM, htr⟩ := hS.exists_basis_matrix f
  simp only [hS.leftTrace_eq_sum_matrixTrace_smul f s hs b fun i _ ↦ hM i, htr]

/-- **The right trace through a split simple family.** The right trace of an endomorphism `f` of
`X` is the sum of the traces of precomposition with `f` on the modules `X ⟶ S i`, times the right
dimensions of the `S i`. The sum is over a finite set of indices outside of which `X` has no
nonzero morphism to the family. -/
theorem rightTrace_eq_sum_trace_smul :
    rightTrace f = ∑ i ∈ s,
      LinearMap.trace R (X ⟶ S i) (Linear.leftComp R (S i) f) • rightDim (S i) := by
  obtain ⟨κ, _, b, M, hM, htr⟩ := hS.exists_basis_matrix f
  simp only [hS.rightTrace_eq_sum_matrixTrace_smul f s hs b fun i _ ↦ hM i, htr]

end Trace

end IsSplitSimpleFamily

end TauCeti

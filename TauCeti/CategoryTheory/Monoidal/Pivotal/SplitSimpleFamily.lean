/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.Matrix
public import TauCeti.CategoryTheory.Monoidal.Pivotal.ScalarTrace

/-!
# Pivotal structures and split simple families

Let `C` be a pivotal `R`-linear category, for a commutative semiring `R`, with a split simple family
`S` (`TauCeti.IsSplitSimpleFamily`): the endomorphisms of every member are the scalars, and every
object is a finite biproduct of members. Then the traces are determined by the dimensions of the
members of `S`: an endomorphism `f` of `X` acts on the free modules `X ⟶ S i` by precomposition, and
its left and right traces are the sums of the traces of these linear maps, times the left and right
dimensions of `S i`. For `X = S a ⊗ S b` this computes traces in bases of the modules
`S a ⊗ S b ⟶ S c`. The formulas hold for every linear cyclic trace, without a monoidal structure
(`TauCeti.IsSplitSimpleFamily.cyclicTrace_eq_sum_matrixTrace_smul`).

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

/-- **The left trace in bases.** If an endomorphism `f` of `X` has the matrix `M i` on a basis of
`X ⟶ S i`, then its left trace is the sum of the traces of the `M i` times the left dimensions of
the `S i`. The sum is over a finite set of indices outside of which `X` has no nonzero morphism to
the family. -/
theorem leftTrace_eq_sum_matrixTrace_smul :
    leftTrace f = ∑ i ∈ s, (M i).trace • leftDim (S i) := by
  simpa only [leftTraceLinearMap_apply, leftTrace_id] using
    hS.cyclicTrace_eq_sum_matrixTrace_smul (leftTraceLinearMap R)
      (fun _ p q ↦ by simp only [leftTraceLinearMap_apply, leftTrace_comm p q]) f s hs b hM

/-- **The right trace in bases.** If an endomorphism `f` of `X` has the matrix `M i` on a basis of
`X ⟶ S i`, then its right trace is the sum of the traces of the `M i` times the right dimensions of
the `S i`. The sum is over a finite set of indices outside of which `X` has no nonzero morphism to
the family. -/
theorem rightTrace_eq_sum_matrixTrace_smul :
    rightTrace f = ∑ i ∈ s, (M i).trace • rightDim (S i) := by
  simpa only [rightTraceLinearMap_apply, rightTrace_id] using
    hS.cyclicTrace_eq_sum_matrixTrace_smul (rightTraceLinearMap R)
      (fun _ p q ↦ by simp only [rightTraceLinearMap_apply, rightTrace_comm p q]) f s hs b hM

end Matrix

include hs

/-- **The left trace through a split simple family.** The left trace of an endomorphism `f` of `X`
is the sum of the traces of precomposition with `f` on the modules `X ⟶ S i`, times the left
dimensions of the `S i`. The sum is over a finite set of indices outside of which `X` has no
nonzero morphism to the family. -/
theorem leftTrace_eq_sum_trace_smul :
    leftTrace f = ∑ i ∈ s,
      LinearMap.trace R (X ⟶ S i) (Linear.leftComp R (S i) f) • leftDim (S i) := by
  simpa only [leftTraceLinearMap_apply, leftTrace_id] using
    hS.cyclicTrace_eq_sum_trace_smul (leftTraceLinearMap R)
      (fun _ p q ↦ by simp only [leftTraceLinearMap_apply, leftTrace_comm p q]) f s hs

/-- **The right trace through a split simple family.** The right trace of an endomorphism `f` of
`X` is the sum of the traces of precomposition with `f` on the modules `X ⟶ S i`, times the right
dimensions of the `S i`. The sum is over a finite set of indices outside of which `X` has no
nonzero morphism to the family. -/
theorem rightTrace_eq_sum_trace_smul :
    rightTrace f = ∑ i ∈ s,
      LinearMap.trace R (X ⟶ S i) (Linear.leftComp R (S i) f) • rightDim (S i) := by
  simpa only [rightTraceLinearMap_apply, rightTrace_id] using
    hS.cyclicTrace_eq_sum_trace_smul (rightTraceLinearMap R)
      (fun _ p q ↦ by simp only [rightTraceLinearMap_apply, rightTrace_comm p q]) f s hs

end Trace

end IsSplitSimpleFamily

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MostlySubmanifold.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic

/-!
# Mostly Lagrangian subsets

Let `σ` be a nondegenerate two-form on a manifold `M` of dimension `2n`. A closed subset `A` of `M`
is **mostly Lagrangian** (`TauCeti.SmoothTwoForm.IsNondegenerate.IsMostlyLagrangian`) when it is
the union of a closed set `C`, contained in the image of a smooth map from a second-countable
manifold without boundary of dimension `< n`, and a Lagrangian submanifold `A \ C` of `M \ C`. The
skeleton of a Weinstein manifold with properly embedded critical cocores is of this kind.

The **Lagrangian locus** of `A` (`TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianLocus`) is the
set of points of `A` near which `A` is an embedded Lagrangian submanifold. It is the largest
Lagrangian part among all the decompositions of `A` as above.

Both notions are the Lagrangian case of `TauCeti.IsMostlySubmanifold` and
`TauCeti.submanifoldLocus`, and are reducible to them, so the lemmas on those notions apply: for
instance `TauCeti.isMostlySubmanifold_iff_isLowerDimensional`,
`TauCeti.IsEmbeddedSubmanifoldWith.sdiff_subset_submanifoldLocus`,
`TauCeti.IsMostlySubmanifold.union` and `TauCeti.IsMostlySubmanifold.interior_eq_empty`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.mem_lagrangianLocus_iff`: the Lagrangian locus in terms of
  Lagrangian embeddings.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianEmbedding.isMostlyLagrangian_range`: the closed
  image of a Lagrangian embedding of a manifold without boundary is mostly Lagrangian.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isMostlyLagrangian_iff_isIsotropic`: it is enough that the
  tangent spaces of the submanifold part are isotropic.
* `TauCeti.IsSubmanifoldStratification.isMostlyLagrangian`: a closed subset of a
  second-countable manifold with a finite stratification by isotropic submanifolds is mostly
  Lagrangian.
* `Diffeomorph.isMostlyLagrangian_image_iff`: invariance under symplectomorphisms.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), Definition 1.7, the sentence after it, and Example 1.9.
-/

public section

open Manifold Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {A S : Set M} {x : M}

/-- The **Lagrangian locus** of a subset `S` of a manifold with a nondegenerate two-form `σ`: the
points of `S` near which `S` is an embedded Lagrangian submanifold. -/
noncomputable abbrev lagrangianLocus (S : Set M) : Set M :=
  submanifoldLocus I (finrank ℝ E / 2) (fun x L ↦ (hσ.symplecticFormAt x).IsLagrangian L) S

/-- A closed subset `A` of a `2n`-manifold with a nondegenerate two-form is **mostly Lagrangian**
when it is the union of a closed set `C` contained in the image of a smooth map from a
second-countable manifold without boundary of dimension `< n`, and of a Lagrangian submanifold of
`M \ C`. -/
abbrev IsMostlyLagrangian (A : Set M) : Prop :=
  IsMostlySubmanifold I (finrank ℝ E / 2) (fun x L ↦ (hσ.symplecticFormAt x).IsLagrangian L) A

variable {hσ}

/-- A point `x` of `S` lies in the Lagrangian locus of `S` exactly when `S ∩ U` is the image of a
Lagrangian embedding of a Euclidean space for some open neighbourhood `U` of `x`. -/
theorem mem_lagrangianLocus_iff : x ∈ hσ.lagrangianLocus S ↔
    x ∈ S ∧ ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ f : EuclideanSpace ℝ (Fin (finrank ℝ E / 2)) → M,
        hσ.IsLagrangianEmbedding (𝓡 (finrank ℝ E / 2)) f ∧ range f = S ∩ U := by
  rw [mem_submanifoldLocus]
  refine and_congr_right fun _ ↦ exists_congr fun U ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists_congr fun f ↦ ⟨fun ⟨hf, hfU, hL⟩ ↦ ?_, fun ⟨hf, hfU⟩ ↦ ?_⟩
  · exact ⟨(isLagrangianEmbedding_iff_of_isSmoothEmbedding hf).2
      (isLagrangianMap_iff_forall.2 hL), hfU⟩
  · exact ⟨hf.isSmoothEmbedding, hfU, isLagrangianMap_iff_forall.1 hf.isLagrangianMap⟩

variable [FiniteDimensional ℝ E]

/-- The image of a Lagrangian embedding of a manifold without boundary is an embedded submanifold
with Lagrangian tangent spaces. -/
theorem IsLagrangianEmbedding.isEmbeddedSubmanifoldWith_range {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] {f : N → M} (hf : hσ.IsLagrangianEmbedding J f) :
    IsEmbeddedSubmanifoldWith I (finrank ℝ E / 2)
      (fun x L ↦ (hσ.symplecticFormAt x).IsLagrangian L) (range f) :=
  hf.isSmoothEmbedding.isEmbeddedSubmanifoldWith_range_of_finiteDimensional
    (fun _ ↦ by
      have := (isLagrangianEmbedding_iff_isIsotropicMap_and_finrank hf.isSmoothEmbedding).1 hf
      omega)
    (isLagrangianMap_iff_forall.1 hf.isLagrangianMap)

/-- **Closed Lagrangian submanifolds are mostly Lagrangian.** If the image of a Lagrangian embedding
of a manifold without boundary is closed, then it is mostly Lagrangian. -/
theorem IsLagrangianEmbedding.isMostlyLagrangian_range {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] {f : N → M} (hf : hσ.IsLagrangianEmbedding J f)
    (hclosed : IsClosed (range f)) : hσ.IsMostlyLagrangian (range f) :=
  hf.isEmbeddedSubmanifoldWith_range.isMostlySubmanifold hclosed

/-- A nonempty embedded submanifold with isotropic tangent spaces has at most half the ambient
dimension. -/
theorem _root_.TauCeti.IsEmbeddedSubmanifoldWith.le_finrank_div_two_of_isIsotropic {k : ℕ}
    (h : IsEmbeddedSubmanifoldWith I k (fun x L ↦ (hσ.symplecticFormAt x).IsIsotropic L) S)
    (hS : S.Nonempty) : k ≤ finrank ℝ E / 2 := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨-, -, -, -, f, hf, -, hL⟩ := TauCeti.mem_submanifoldLocus.1 (h.mem_submanifoldLocus hx)
  have := (isIsotropicMap_iff_forall.2 hL).two_mul_finrank_le
    (hf.isImmersion.mfderiv_injective (by simp) 0)
  rw [finrank_euclideanSpace_fin] at this
  omega

/-- A set is mostly Lagrangian exactly when it is mostly a submanifold of half the ambient dimension
with isotropic tangent spaces: a half-dimensional subspace of a symplectic vector space is isotropic
exactly when it is Lagrangian. -/
theorem isMostlyLagrangian_iff_isIsotropic : hσ.IsMostlyLagrangian A ↔
    IsMostlySubmanifold I (finrank ℝ E / 2)
      (fun x L ↦ (hσ.symplecticFormAt x).IsIsotropic L) A := by
  refine isMostlySubmanifold_congr fun x L hL ↦ ?_
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hE := (hσ.symplecticFormAt x).even_finrank
  refine ⟨fun h ↦ h.isIsotropic, fun h ↦ h.isLagrangian_of_finrank ?_⟩
  rw [finrank_tangentSpace] at hE ⊢
  rw [hL, Nat.two_mul_div_two_of_even hE]

/-- **Isotropically stratified sets are mostly Lagrangian.** A closed subset of a second-countable
manifold with a nondegenerate two-form, with a finite stratification by isotropic submanifolds in
which the closure of a stratum meets the other strata only in strictly smaller dimension, is mostly
Lagrangian. -/
theorem _root_.TauCeti.IsSubmanifoldStratification.isMostlyLagrangian [SecondCountableTopology M]
    {ι : Type*} [Finite ι] {S : ι → Set M} {dim : ι → ℕ}
    (h : IsSubmanifoldStratification I (fun x L ↦ (hσ.symplecticFormAt x).IsIsotropic L) S dim A)
    (hA : IsClosed A) : hσ.IsMostlyLagrangian A :=
  isMostlyLagrangian_iff_isIsotropic.2 (h.isMostlySubmanifold hA fun i ↦
    (h.isEmbeddedSubmanifoldWith i).le_finrank_div_two_of_isIsotropic)

omit [FiniteDimensional ℝ E] in
/-- **Invariance under symplectomorphisms.** If a diffeomorphism `ψ` pulls `σ₂` back to `σ`, then
`ψ '' A` is mostly Lagrangian for `σ₂` exactly when `A` is mostly Lagrangian for `σ`. The models of
the two manifolds may differ by a continuous linear equivalence `B`. -/
theorem _root_.Diffeomorph.isMostlyLagrangian_image_iff {E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] {σ₂ : SmoothTwoForm I₂ M₂}
    {hσ₂ : σ₂.IsNondegenerate} (ψ : M ≃ₘ⟮I, I₂⟯ M₂) (B : E ≃L[ℝ] E₂)
    (hB : B '' range I = range I₂) (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ) :
    hσ₂.IsMostlyLagrangian (ψ '' A) ↔ hσ.IsMostlyLagrangian A := by
  rw [IsMostlyLagrangian, ← B.toLinearEquiv.finrank_eq]
  exact ψ.isMostlySubmanifold_image_iff B hB fun x L ↦ by
    rw [← ψ.mfderivToContinuousLinearEquiv_toLinearMap (by simp),
      ← hσ.symplecticFormAt_transport ψ hψ, SymplecticForm.isLagrangian_map_transport_iff]

end TauCeti.SmoothTwoForm.IsNondegenerate

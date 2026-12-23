/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Manifold.MostlySubmanifold.Basic

/-!
# Mostly Legendrian subsets

Let `D` be a contact structure on a manifold `M` of dimension `2n + 1`. A closed subset `A` of `M`
is **mostly Legendrian** (`TauCeti.IsMostlyLegendrian`) when it is the union of a closed set `C`,
contained in the image of a smooth map from a second-countable manifold without boundary of
dimension `< n`, and a Legendrian submanifold `A \ C` of `M \ C`. These sets are the
stops of partially wrapped Fukaya categories for which the theorems on stop removal and generation
are stated.

The **Legendrian locus** of `A` (`TauCeti.legendrianLocus`) is the set of points of `A` near which
`A` is an embedded Legendrian submanifold. It is the largest Legendrian part among all the
decompositions of `A` as above.

Both notions are the case of `TauCeti.IsMostlySubmanifold` and `TauCeti.submanifoldLocus` in which
the tangent spaces lie in `D`, and are reducible to them, so the lemmas on those notions apply: for
instance `TauCeti.isMostlySubmanifold_iff_isLowerDimensional`,
`TauCeti.IsEmbeddedSubmanifoldWith.sdiff_subset_submanifoldLocus`,
`TauCeti.IsMostlySubmanifold.union` and `TauCeti.IsMostlySubmanifold.interior_eq_empty`.

## Main results

* `TauCeti.mem_legendrianLocus_iff`: the Legendrian locus in terms of Legendrian embeddings.
* `TauCeti.IsLegendrianEmbedding.isMostlyLegendrian_range`: the closed image of a Legendrian
  embedding of a manifold without boundary is mostly Legendrian.
* `TauCeti.IsSubmanifoldStratification.isMostlyLegendrian`: a closed subset of a
  second-countable contact manifold with a finite stratification by isotropic submanifolds is
  mostly Legendrian.
* `TauCeti.isMostlyLegendrian_iff_of_finrank_eq_one`: in dimension one, if the model has no
  boundary, the mostly Legendrian subsets are the closed discrete ones.
* `Diffeomorph.isMostlyLegendrian_image_iff`: invariance under contactomorphisms.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), Definition 1.7 and Example 1.9.
-/

public section

open Manifold Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} {A S : Set M} {x : M}

/-- The **Legendrian locus** of a subset `S` of a contact manifold: the points of `S` near which
`S` is an embedded Legendrian submanifold, that is a submanifold tangent to the contact structure
`D` of dimension `n` when `M` has dimension `2 n + 1`. -/
noncomputable abbrev legendrianLocus (D : Π x : M, Submodule ℝ (TangentSpace I x)) (S : Set M) :
    Set M :=
  submanifoldLocus I (finrank ℝ E / 2) (fun x L ↦ L ≤ D x) S

/-- A closed subset `A` of a contact manifold `M` of dimension `2 n + 1` is **mostly Legendrian**
when it is the union of a closed set `C` contained in the image of a smooth map from a
second-countable manifold without boundary of dimension `< n`, and of a Legendrian submanifold of
`M \ C`. -/
abbrev IsMostlyLegendrian (D : Π x : M, Submodule ℝ (TangentSpace I x)) (A : Set M) : Prop :=
  IsMostlySubmanifold I (finrank ℝ E / 2) (fun x L ↦ L ≤ D x) A

/-- **Dimension one.** In a one-dimensional contact manifold whose model has no boundary, the mostly
Legendrian subsets are the closed discrete subsets. -/
theorem isMostlyLegendrian_iff_of_finrank_eq_one [I.Boundaryless] [IsManifold I ∞ M]
    (hE : finrank ℝ E = 1) : IsMostlyLegendrian D A ↔ IsClosed A ∧ IsDiscrete A := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ hE
  rw [IsMostlyLegendrian, hE]
  exact isMostlySubmanifold_zero_iff fun x ↦ bot_le

/-- **Invariance under contactomorphisms.** If the differential of a diffeomorphism `ψ` carries `D`
onto `D₂`, then `ψ '' A` is mostly Legendrian for `D₂` exactly when `A` is mostly Legendrian for
`D`. The models of the two manifolds may differ by a continuous linear equivalence `B`. -/
theorem _root_.Diffeomorph.isMostlyLegendrian_image_iff {E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I ∞ M] [IsManifold I₂ ∞ M₂]
    {D₂ : Π x : M₂, Submodule ℝ (TangentSpace I₂ x)} (ψ : M ≃ₘ⟮I, I₂⟯ M₂)
    (B : E ≃L[ℝ] E₂) (hB : B '' range I = range I₂)
    (hψ : ∀ x (v : TangentSpace I x), v ∈ D x ↔ mfderiv I I₂ ψ x v ∈ D₂ (ψ x)) :
    IsMostlyLegendrian D₂ (ψ '' A) ↔ IsMostlyLegendrian D A := by
  rw [IsMostlyLegendrian, ← B.toLinearEquiv.finrank_eq]
  exact ψ.isMostlySubmanifold_image_iff B hB fun x L ↦ by
    rw [Submodule.map_le_iff_le_comap]
    exact forall₂_congr fun v _ ↦ (hψ x v).symm

variable [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 2 M]

/-- A point `x` of a subset `S` of a contact manifold lies in the Legendrian locus of `S` exactly
when `S ∩ U` is the image of a Legendrian embedding of a Euclidean space for some open
neighbourhood `U` of `x`. -/
theorem mem_legendrianLocus_iff (hD : IsContactDistribution I 1 D) : x ∈ legendrianLocus D S ↔
    x ∈ S ∧ ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ f : EuclideanSpace ℝ (Fin (finrank ℝ E / 2)) → M,
        IsLegendrianEmbedding (𝓡 (finrank ℝ E / 2)) D f ∧ range f = S ∩ U := by
  have : Nonempty M := ⟨x⟩
  have hE := Nat.two_mul_div_two_add_one_of_odd hD.odd_finrank
  rw [mem_submanifoldLocus]
  refine and_congr_right fun _ ↦ exists_congr fun U ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists_congr fun f ↦ ⟨fun ⟨hf, hfU, hL⟩ ↦ ?_, fun ⟨hf, hfU⟩ ↦ ?_⟩
  · exact ⟨⟨⟨hD, hf.isImmersion, isHorizontalMap_iff_range_mfderiv_le.2 hL, by simpa using hE⟩,
      hf.isEmbedding⟩, hfU⟩
  · exact ⟨hf.isSmoothEmbedding, hfU, isHorizontalMap_iff_range_mfderiv_le.1 hf.isHorizontalMap⟩

section Range

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] {f : N → M}

/-- The image of a Legendrian embedding of a manifold without boundary is an embedded submanifold
tangent to the contact structure. -/
theorem IsLegendrianEmbedding.isEmbeddedSubmanifoldWith_range (hf : IsLegendrianEmbedding J D f) :
    IsEmbeddedSubmanifoldWith I (finrank ℝ E / 2) (fun x L ↦ L ≤ D x) (range f) :=
  hf.isSmoothEmbedding.isEmbeddedSubmanifoldWith_range_of_finiteDimensional
    (fun _ ↦ by have := hf.two_mul_finrank_add_one; omega)
    (isHorizontalMap_iff_range_mfderiv_le.1 hf.isHorizontalMap)

/-- **Closed Legendrian submanifolds are mostly Legendrian.** If the image of a Legendrian embedding
of a manifold without boundary is closed, then it is mostly Legendrian. -/
theorem IsLegendrianEmbedding.isMostlyLegendrian_range (hf : IsLegendrianEmbedding J D f)
    (hclosed : IsClosed (range f)) : IsMostlyLegendrian D (range f) :=
  hf.isEmbeddedSubmanifoldWith_range.isMostlySubmanifold hclosed

end Range

/-- A nonempty embedded submanifold tangent to a contact structure on a manifold of dimension
`2 n + 1` has dimension at most `n`. -/
theorem IsEmbeddedSubmanifoldWith.le_finrank_div_two_of_isContactDistribution {k : ℕ}
    (h : IsEmbeddedSubmanifoldWith I k (fun x L ↦ L ≤ D x) S) (hD : IsContactDistribution I 1 D)
    (hS : S.Nonempty) : k ≤ finrank ℝ E / 2 := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨-, -, -, -, f, hf, -, hL⟩ := TauCeti.mem_submanifoldLocus.1 (h.mem_submanifoldLocus hx)
  have : IsManifold I (1 + 1) M := .of_le (n := 2) (by norm_num)
  have := (isHorizontalMap_iff_range_mfderiv_le.2 hL).two_mul_finrank_add_one_le hD le_rfl
    ((hf.contMDiff 0).of_le (by simp)) (hf.isImmersion.mfderiv_injective (by simp) 0)
  rw [finrank_euclideanSpace_fin] at this
  omega

/-- **Isotropically stratified sets are mostly Legendrian.** A closed subset of a second-countable
contact manifold, with a finite stratification by submanifolds tangent to the contact structure in
which the closure of a stratum meets the other strata only in strictly smaller dimension, is mostly
Legendrian. -/
theorem IsSubmanifoldStratification.isMostlyLegendrian [SecondCountableTopology M]
    {ι : Type*} [Finite ι] {S : ι → Set M} {dim : ι → ℕ}
    (h : IsSubmanifoldStratification I (fun x L ↦ L ≤ D x) S dim A)
    (hD : IsContactDistribution I 1 D) (hA : IsClosed A) : IsMostlyLegendrian D A :=
  h.isMostlySubmanifold hA fun i ↦
    (h.isEmbeddedSubmanifoldWith i).le_finrank_div_two_of_isContactDistribution hD

end TauCeti

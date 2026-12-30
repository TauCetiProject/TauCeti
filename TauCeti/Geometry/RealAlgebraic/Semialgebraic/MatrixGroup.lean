/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Subgroup
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Topology.Algebra.Group.FiniteCosets
import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicSet

/-!
# Semialgebraic pieces of a matrix group

Matrix multiplication is polynomial in the entries of the two factors. Thus a product
of sets with semialgebraic coordinate images has semialgebraic coordinate image.

For a subgroup `F`, one algebraic subgroup `H` contains each semialgebraic piece of
`F` near the identity. The neighborhood can depend on the piece. The identity component
of `H` lies in `F`. If the representation is a closed embedding into a real matrix group,
that component itself contains each such piece near the identity.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.
-/

public section

open Set MvPolynomial Topology Filter TauCeti
open scoped Pointwise

variable {G ι R : Type*} [Fintype ι] [CommRing R] [LinearOrder R]
  [HasSemialgebraicProjections R]

/-- The set of products of two semialgebraic sets of rectangular matrices is
semialgebraic when their inner dimensions agree. -/
theorem TauCeti.IsSemialgebraic.image2_matrix_mul {m n p : Type*}
    [Finite m] [Fintype n] [Finite p] {S : Set (m × n → R)} {T : Set (n × p → R)}
    (hs : IsSemialgebraic S) (ht : IsSemialgebraic T) :
    IsSemialgebraic (Set.image2 (fun a b (ij : m × p) ↦ ∑ k, a (ij.1, k) * b (k, ij.2)) S T) := by
  let f : m × p → MvPolynomial ((m × n) ⊕ (n × p)) R :=
    fun ij ↦ ∑ k, X (Sum.inl (ij.1, k)) * X (Sum.inr (k, ij.2))
  convert (hs.preimage_sumArrowEquivProdArrow_prod ht).image_eval f using 1
  rw [← Equiv.image_symm_eq_preimage, Set.image_image, ← Set.image_prod]
  apply Set.image_congr
  intro x _
  ext ij
  simp [f, Equiv.sumArrowEquivProdArrow]

variable [DecidableEq ι]

/-- The set of invertible matrices in matrix coordinates is semialgebraic. -/
theorem TauCeti.isSemialgebraic_range_matrixCoordinates_id {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] :
    IsSemialgebraic (range (matrixCoordinates (MonoidHom.id (Matrix.GeneralLinearGroup ι 𝕜)))) := by
  convert isSemialgebraic_eval_ne_zero (Matrix.mvPolynomialX ι ι 𝕜).det using 1
  ext x
  simp only [mem_ofPred_eq, Matrix.eval_det_mvPolynomialX]
  constructor
  · rintro ⟨g, rfl⟩
    simp only [matrixCoordinates_apply, MonoidHom.id_apply]
    exact g.det_ne_zero
  · intro h
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ h, ?_⟩
    funext ⟨i, j⟩
    simp only [matrixCoordinates_apply, MonoidHom.id_apply,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply]

/-- Products preserve semialgebraic coordinate images. -/
theorem TauCeti.IsSemialgebraic.image_matrixCoordinates_mul [MulOne G]
    {ρ : G →* Matrix.GeneralLinearGroup ι R} {S T : Set G}
    (hs : IsSemialgebraic (matrixCoordinates ρ '' S))
    (ht : IsSemialgebraic (matrixCoordinates ρ '' T)) :
    IsSemialgebraic (matrixCoordinates ρ '' (S * T)) := by
  convert hs.image2_matrix_mul ht using 1
  rw [← Set.image2_mul]
  apply Set.image_image2_distrib
  intro x y
  ext ij
  rw [matrixCoordinates_apply, map_mul, Units.val_mul, Matrix.mul_apply]
  simp only [matrixCoordinates_apply]

/-- A single algebraic subgroup contains each semialgebraic piece of `F` near the identity.
Its identity component lies in `F`. The subgroup `F` need not be closed. -/
theorem Subgroup.exists_isAlgebraicSet_eventually_mem_of_matrixCoordinates
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [IsDomain R] [IsNoetherianRing R] [TopologicalSpace R] [IsTopologicalRing R] [OrderTopology R]
    {ρ : G →* Matrix.GeneralLinearGroup ι R} (F : Subgroup G)
    (hc : Continuous (matrixCoordinates ρ)) (hi : Function.Injective (matrixCoordinates ρ)) :
    ∃ H : Subgroup G, IsAlgebraicSet (matrixCoordinates ρ) (H : Set G) ∧
      H.ambientConnectedComponentOfOne ≤ F ∧
      ∀ S : Set (ι × ι → R), IsSemialgebraic S → S ⊆ matrixCoordinates ρ '' (F : Set G) →
        ∀ᶠ x in 𝓝 (1 : G), matrixCoordinates ρ x ∈ S → x ∈ H := by
  obtain ⟨H, ha, hf, -, hs⟩ := exists_isAlgebraicSet_subgroup_of_isSemialgebraic
    (hasAlgebraicTranslates_matrixCoordinates ρ)
    (fun _ _ hS hT ↦ hS.image_matrixCoordinates_mul hT) hc hi F
  refine ⟨H, ha, hf, fun S hS h ↦ ?_⟩
  have he := image_preimage_eq_of_subset (h.trans (image_subset_range _ _))
  have ht : matrixCoordinates ρ ⁻¹' S ⊆ F :=
    (preimage_mono h).trans (hi.preimage_image _).subset
  obtain ⟨s, hfs⟩ := hs _ ht (he.symm ▸ hS)
  exact H.eventually_mem_of_finite_cosets (ha.isClosed hc) hfs

open Matrix
open scoped Matrix.Norms.Operator Manifold

/-- Suppose `ρ` is a closed embedding into a real matrix group. For each subgroup `F`,
one algebraic subgroup `H` works for all semialgebraic pieces of `F` in the coordinates
of `ρ`. Its identity component lies in `F` and contains each piece near the identity.
The neighborhood can depend on the piece. -/
theorem Subgroup.exists_isAlgebraicSet_eventually_mem_ambientConnectedComponentOfOne
    [Group G] [TopologicalSpace G] {ρ : G →* GeneralLinearGroup ι ℝ}
    (hρ : IsClosedEmbedding ρ) (F : Subgroup G) :
    letI := hρ.isInducing.isTopologicalGroup ρ
    ∃ H : Subgroup G, IsAlgebraicSet (matrixCoordinates ρ) (H : Set G) ∧
      H.ambientConnectedComponentOfOne ≤ F ∧
      ∀ S : Set (ι × ι → ℝ), IsSemialgebraic S → S ⊆ matrixCoordinates ρ '' (F : Set G) →
        ∀ᶠ g in 𝓝 (1 : G), matrixCoordinates ρ g ∈ S → g ∈ H.ambientConnectedComponentOfOne := by
  have := hρ.isInducing.isTopologicalGroup ρ
  have hcoord := continuous_matrixCoordinates hρ.continuous
  have hi : Function.Injective (matrixCoordinates ρ) := by
    intro g k h
    rw [matrixCoordinates_def, matrixCoordinates_def] at h
    exact hρ.injective (Units.ext (Function.uncurry_injective h))
  obtain ⟨H, ha, hc, he⟩ := F.exists_isAlgebraicSet_eventually_mem_of_matrixCoordinates hcoord hi
  have hemb : IsClosedEmbedding (ρ.comp H.subtype) :=
    hρ.comp (ha.isClosed hcoord).isClosedEmbedding_subtypeVal
  have := FiniteDimensional.completeSpace ℝ (Matrix ι ι ℝ)
  -- The operator norm and the matrix entries give definitionally equal topologies.
  -- Infer the charted space on units before specializing the ring to matrices.
  have hloc {A : Type _} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
      [CompleteSpace A] {φ : H →* Aˣ} (hφ : IsClosedEmbedding φ) : LocallyPathConnectedSpace H :=
    hφ.locallyPathConnectedSpace_of_lieGroup 𝓘(ℝ, A)
  have : LocallyPathConnectedSpace H := hloc (A := Matrix ι ι ℝ) hemb
  have h : ∀ᶠ x in 𝓝 (1 : H), x ∈ Subgroup.connectedComponentOfOne H :=
    isOpen_connectedComponent.mem_nhds mem_connectedComponent
  have hsub : 𝓝 (1 : H) = Filter.comap Subtype.val (𝓝 (1 : G)) := nhds_subtype _ _
  rw [hsub, eventually_comap] at h
  refine ⟨H, ha, hc, fun S hs hf ↦ ?_⟩
  filter_upwards [he S hs hf, h] with g hg hg'
  intro hgS
  exact Subgroup.mem_ambientConnectedComponentOfOne.mpr ⟨⟨g, hg hgS⟩, hg' _ rfl, rfl⟩

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Cotangent
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ConjugationWeight
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential
import TauCeti.Algebra.Lie.BaseChange.Perfect
import TauCeti.Algebra.Lie.Perfect
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Tangent

/-!
# The Lie algebra of a Chevalley group in characteristic zero is perfect

Let `D` be a Chevalley datum with group scheme `G_D` over `ℤ`, and let `K` be a commutative ring
containing `ℚ`. We prove that the Lie algebra of `G_D` over `K` is equal to its derived algebra.
There is no condition on the weight lattice of `D`.

The Lie algebra over `ℤ` is spanned by the Lie algebra of the torus and the root lines
(`TauCeti.DynkinType.ChevalleyDatum.range_dualCotangentMap_sup_iSup_range_eq_top`). A nonzero
multiple of every vector of these is a sum of brackets:

* the torus acts on the root line of `γ` through the differential of `γ`, which is not zero;
* the root vectors of a simple root and its negative bracket to the direction of the simple coroot
  in the torus, and the simple coroots are linearly independent.

These multiples are invertible in `K`. Over `ℤ`, and in small positive characteristic, the
Lie algebra need not be perfect: that of `SL₂` in characteristic two is not.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.free_cotangentSpace_coordinateHopfAlgebra`: the cotangent
  space of `G_D` at the identity is free over `ℤ`.
* `TauCeti.DynkinType.ChevalleyDatum.derivedSeries_dual_cotangentSpace_one_eq_top`: the Lie algebra
  of `G_D` over `K` is perfect.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §8.3 and §25.2.
* B. Conrad, *Reductive group schemes*, Theorem 5.1.13.
-/

public section

open scoped TensorProduct Matrix
open Derivation TauCeti.UniversalEnvelopingAlgebra

-- Use the `ℤ`-module structures of the coordinate algebra and its cotangent space, rather than
-- those of the underlying additive groups.
attribute [local instance high] Algebra.toModule Ideal.instModuleCotangentOfAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The coordinate algebra of the group scheme of a Chevalley datum is of finite type over `ℤ`. -/
instance finiteType_coordinateHopfAlgebra : Algebra.FiniteType ℤ D.coordinateHopfAlgebra :=
  inferInstanceAs (Algebra.FiniteType ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim ⧸ _))

/-- The cotangent space of the group scheme of a Chevalley datum at the identity is free over `ℤ`,
since it is the product of those of the torus and of the root subgroups. -/
instance free_cotangentSpace_coordinateHopfAlgebra :
    Module.Free ℤ (Bialgebra.CotangentSpace ℤ D.coordinateHopfAlgebra) := by
  have : Algebra.Smooth ℤ (MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ))) :=
    SplitTorus.algebraSmooth_coordinateRing ℤ (Fin t.rank)
  have : Module.Projective ℤ (Bialgebra.CotangentSpace ℤ D.coordinateHopfAlgebra) :=
    .of_equiv (LinearEquiv.ofBijective _ D.bijective_cotangentSpaceFamilyMap).symm
  exact Module.free_of_finite_type_torsion_free'

local notation "𝔤D" => Derivation ℤ D.coordinateHopfAlgebra
  (Bialgebra.CounitAlgebra ℤ D.coordinateHopfAlgebra ℤ)

/-- The simple coroot directions of the torus are brackets. -/
private theorem exists_lie_eq_derivationComp_torusCoordinateMap (i : Fin t.rank) :
    ∃ x y : 𝔤D, ⁅x, y⁆ = derivationComp D.torusCoordinateMap.hom
      (SplitTorus.tangentLinearEquiv.symm fun k ↦ (D.weightLatticeBasis k : Fin t.rank → ℤ) i) := by
  let X (j) := kostantToralRootVector (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
    D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight (B := ℤ) j
  refine ⟨X (.inl i), X (.inr i), ?_⟩
  apply HopfIdeal.quotientLieHom_injective (B := ℤ)
  apply (GeneralLinear.tangentLinearEquivMatrix D.dim).injective
  rw [LieHom.map_lie, GeneralLinear.tangentLinearEquivMatrix_apply,
    GeneralLinear.tangentLinearEquivMatrix_apply, GeneralLinear.tangentMatrix_lie,
    tangentMatrix_kostantToralRootVector, tangentMatrix_kostantToralRootVector,
    HopfIdeal.quotientLieHom_apply,
    GeneralLinear.tangentMatrix_derivationComp_of_weightTorus _ _ D.coordinateWeight ?_]
  · have h := lie_kostantRootGeneratorIntMatrix_eq_diagonal (t.lieBasis ht).rootGenerator
      (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice D.basis D.weight
      (i := .inl i) (j := .inr i) (c := i) ((t.lieBasis ht).isSl2Triple_rootGenerator i).lie_e_f
      D.isCartanWeightVector_basis
    have hid (A : Matrix (Fin D.dim) (Fin D.dim) ℤ) : A.map (Int.cast : ℤ → ℤ) = A := by
      ext
      simp
    simp only [LinearEquiv.apply_symm_apply, Int.cast_id, hid]
    rw [h]
    congr 1
    ext a
    simpa using (congrFun (D.sum_coordinateWeight_smul a) i).symm
  · rw [← CommHopfAlgCat.hom_mkQuotient, ← CommHopfAlgCat.hom_comp,
      D.mkQuotient_comp_torusCoordinateMap, GeneralLinear.hom_weightTorusCoordinateMap]

/-- The root lines of the Lie algebra over `ℤ` lie in the derived algebra up to nonzero multiples:
a tangent vector of the torus on which the root does not vanish scales the root line. -/
private theorem exists_smul_mem_derivedSeries_of_mem_range_rootSubgroupCoordinateMap
    {γ : Fin t.numRoots} {x : Module.Dual ℤ (Bialgebra.CotangentSpace ℤ D.coordinateHopfAlgebra)}
    (hx : x ∈ LinearMap.range (dualCotangentMap (D.rootSubgroupCoordinateMap γ).hom)) :
    ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ LieAlgebra.derivedSeries ℤ _ 1 := by
  have hγ : SplitTorus.weightCharacter (D.coordinateRoot γ) ≠ 1 := by
    simp
  obtain ⟨d, hd⟩ := SplitTorus.exists_derivation_ne_zero (R := ℤ) (B := ℤ) hγ
  refine ⟨_, hd, ?_⟩
  rw [← lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace d
    ((D.hasConjugationWeight_rootSubgroupCoordinateMap γ).range_dualCotangentMap_le hx)]
  exact LieSubmodule.lie_mem_lie trivial trivial

/-- The Lie algebra of the torus over `ℤ` lies in the derived algebra up to a nonzero multiple: the
simple coroots are linearly independent, and their directions are brackets. -/
private theorem exists_smul_mem_derivedSeries_of_mem_range_torusCoordinateMap
    {x : Module.Dual ℤ (Bialgebra.CotangentSpace ℤ D.coordinateHopfAlgebra)}
    (hx : x ∈ LinearMap.range (dualCotangentMap (R := ℤ) D.torusCoordinateMap.hom)) :
    ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ LieAlgebra.derivedSeries ℤ _ 1 := by
  obtain ⟨d, rfl⟩ := hx
  -- The matrix of the simple coroots in the coordinates of the torus.
  let P : Matrix (Fin t.rank) (Fin t.rank) ℤ :=
    .of fun k ↦ (D.weightLatticeBasis k : Fin t.rank → ℤ)
  have hP : P.det ≠ 0 := by
    rw [Ne, ← Matrix.exists_vecMul_eq_zero_iff]
    rintro ⟨v, hv, h⟩
    have hPv : P.vecMulLinear = D.weightLatticeEmbedding := by
      ext k i
      simp [P]
    refine hv (D.weightLatticeEmbedding_injective ?_)
    rw [map_zero, ← hPv, Matrix.vecMulLinear_apply, h]
  -- The differential of the torus, in coordinates.
  let ℓ : (Fin t.rank → ℤ) →ₗ[ℤ]
      Module.Dual ℤ (Bialgebra.CotangentSpace ℤ D.coordinateHopfAlgebra) :=
    dualCotangentMap (R := ℤ) D.torusCoordinateMap.hom ∘ₗ
      (cotangentLinearEquiv (B := ℤ)).symm.toLinearMap ∘ₗ
        SplitTorus.tangentLinearEquiv.symm.toLinearMap
  have hℓ (i : Fin t.rank) : ℓ (P.col i) ∈ LieAlgebra.derivedSeries ℤ _ 1 := by
    obtain ⟨x, y, h⟩ := D.exists_lie_eq_derivationComp_torusCoordinateMap i
    have : ℓ (P.col i) = ⁅cotangentDualLieEquiv.symm x, cotangentDualLieEquiv.symm y⁆ := by
      rw [← LieEquiv.map_lie, h, cotangentDualLieEquiv_symm_apply]
      apply (cotangentLinearEquiv (B := ℤ)).injective
      have hP' : P.col i = fun k ↦ (D.weightLatticeBasis k : Fin t.rank → ℤ) i := by ext k; simp [P]
      simp [ℓ, hP']
    rw [this]
    exact LieSubmodule.lie_mem_lie trivial trivial
  obtain ⟨v, rfl⟩ : ∃ v, (cotangentLinearEquiv (B := ℤ)).symm
      (SplitTorus.tangentLinearEquiv.symm v) = d :=
    ⟨SplitTorus.tangentLinearEquiv (cotangentLinearEquiv (B := ℤ) d), by simp⟩
  refine ⟨P.det, hP, ?_⟩
  -- `det P • v` is a combination of the columns of `P`, by Cramer's rule.
  have hv : P.det • v ∈ Submodule.span ℤ (Set.range P.col) := by
    rw [← Matrix.range_mulVecLin]
    exact ⟨P.adjugate *ᵥ v, by simp [Matrix.mul_adjugate]⟩
  have hle : Submodule.span ℤ (Set.range P.col) ≤
      (LieAlgebra.derivedSeries ℤ _ 1).toSubmodule.comap ℓ :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hℓ)
  exact (_root_.map_smul ℓ _ _) ▸ hle hv

/-- **The Lie algebra of a Chevalley group in characteristic zero is perfect.** -/
theorem derivedSeries_dual_cotangentSpace_one_eq_top (K : Type*) [CommRing K] [Algebra ℚ K] :
    LieAlgebra.derivedSeries K
      (Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra))) 1 = ⊤ := by
  let L := Module.Dual ℤ (Bialgebra.CotangentSpace ℤ D.coordinateHopfAlgebra)
  have hK : LieAlgebra.derivedSeries K (K ⊗[ℤ] L) 1 = ⊤ := by
    refine LieAlgebra.ExtendScalars.derivedSeries_one_eq_top_of_span_eq_top
      (S := LinearMap.range (dualCotangentMap (R := ℤ) D.torusCoordinateMap.hom) ∪
        ⋃ γ, LinearMap.range (dualCotangentMap (D.rootSubgroupCoordinateMap γ).hom)) ?_ ?_
    · rw [Submodule.span_union, Submodule.span_iUnion]
      simpa only [Submodule.span_eq] using D.range_dualCotangentMap_sup_iSup_range_eq_top
    · have hunit {n : ℤ} (hn : n ≠ 0) : IsUnit (algebraMap ℤ K n) := by
        rw [IsScalarTower.algebraMap_apply ℤ ℚ K]
        exact (isUnit_iff_ne_zero.2 (by simpa using hn)).map (algebraMap ℚ K)
      rintro x (hx | hx)
      · obtain ⟨n, hn, h⟩ := D.exists_smul_mem_derivedSeries_of_mem_range_torusCoordinateMap hx
        exact ⟨n, hunit hn, h⟩
      · obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hx
        obtain ⟨n, hn, h⟩ :=
          D.exists_smul_mem_derivedSeries_of_mem_range_rootSubgroupCoordinateMap hγ
        exact ⟨n, hunit hn, h⟩
  let e : K ⊗[ℤ] L ≃ₗ⁅K⁆
      Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)) :=
    (tangentScalarExtensionLieEquiv (R := ℤ) (H := D.coordinateHopfAlgebra) (B := K)).trans
      ((tangentBaseChangeLieEquiv (R := ℤ) (K := K) (H := D.coordinateHopfAlgebra)).trans
        cotangentDualLieEquiv.symm)
  exact LieHom.derivedSeries_eq_top_of_surjective e.toLieHom e.surjective hK

end TauCeti.DynkinType.ChevalleyDatum

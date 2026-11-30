/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Datum
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Torus.Restriction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The actual torus and the full-weight parametrization of a Chevalley datum

A Chevalley datum `D` has character lattice `Λ(D)`, the integral span of its weights inside
`P = Fin t.rank → ℤ`. Its chosen basis identifies `Hom(Λ(D), Aˣ)` with `Fin t.rank → Aˣ`.
Reading the weights in `P` instead parametrizes only the image of restriction
`Hom(P, Aˣ) → Hom(Λ(D), Aˣ)`.

`ChevalleyDatum.fullWeightTorusRestriction` is this restriction map in the chosen coordinates.
The factorization `ChevalleyDatum.kostantTorusMatrix_weight` and the range criterion
`ChevalleyDatum.kostantTorusMatrix_mem_fullWeight_range_iff` compare the two matrix tori without
identifying them over an arbitrary ring. The kernel consists precisely of the characters of `P`
that annihilate `Λ(D)`. If the units are divisible, restriction is surjective and the two images
agree. This applies in particular over an algebraically closed field, but not in general over
`ℚ`.

Over every commutative ring the actual torus is injective on points
(`ChevalleyDatum.torusPoints_injective`), because the coordinate weights span the character
lattice.

The character evaluation and extension arguments use the general lattice-duality API
`TauCeti.torusCharacter_torusPointMap` and `TauCeti.torusPointMap_surjective_of_injective`.

The simple coordinate roots are `ℤ`-linearly independent
(`ChevalleyDatum.linearIndependent_coordinateRoot_simpleIndex`), and over an infinite field every
root character is nontrivial at some torus parameter
(`ChevalleyDatum.exists_torusCharacter_coordinateRoot_ne_one`). The Weyl-group action on the
actual character lattice `Λ(D)` in the chosen basis `D.weightLatticeBasis` is recorded by
`ChevalleyDatum.weylCharacterAut` (with `ChevalleyDatum.weightLatticeEmbedding_weylCharacterAut`
and `ChevalleyDatum.weylCharacterAut_coordinateRoot`).

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 28(c).
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

open _root_.TauCeti.UniversalEnvelopingAlgebra

noncomputable section

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The inclusion `Λ(D) ↪ P`, with the source written in the chosen basis of `Λ(D)`. -/
def weightLatticeEmbedding : Module.End ℤ (Fin t.rank → ℤ) :=
  D.weightLattice.subtype ∘ₗ D.weightLatticeBasis.equivFun.symm.toLinearMap

/-- Including the coordinates of a lattice element recovers its ambient weight. -/
@[simp]
theorem weightLatticeEmbedding_repr (μ : D.weightLattice) :
    D.weightLatticeEmbedding (D.weightLatticeBasis.repr μ) = (μ : Fin t.rank → ℤ) := by
  simp [weightLatticeEmbedding]

/-- The coordinate lattice inclusion has image exactly the weight lattice. -/
theorem range_weightLatticeEmbedding :
    LinearMap.range D.weightLatticeEmbedding = D.weightLattice := by
  rw [weightLatticeEmbedding, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

/-- The coordinate lattice inclusion sends a standard basis vector to the corresponding chosen
basis vector of `Λ(D)`, read in the full weight lattice. -/
@[simp]
theorem weightLatticeEmbedding_single (i : Fin t.rank) :
    D.weightLatticeEmbedding (Pi.single i 1) = (D.weightLatticeBasis i : Fin t.rank → ℤ) := by
  simp [weightLatticeEmbedding]

/-- Reconstructing a coordinate weight through the lattice inclusion recovers its original weight.
-/
@[simp]
theorem weightLatticeEmbedding_coordinateWeight (j : Fin D.dim) :
    D.weightLatticeEmbedding (D.coordinateWeight j) = D.weight j := by
  rw [← D.weightLatticeBasis.equivFun.apply_symm_apply (D.coordinateWeight j),
    Module.Basis.equivFun_apply, weightLatticeEmbedding_repr]
  simpa only [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul] using
    D.sum_coordinateWeight_smul j

/-- Embedding `D.coordinateRoot γ` from the chosen basis of `Λ(D)` into the full weight lattice
recovers the root of `t.simplyConnectedRootDatum ht`. -/
@[simp]
theorem weightLatticeEmbedding_coordinateRoot (γ : Fin t.numRoots) :
    D.weightLatticeEmbedding (D.coordinateRoot γ) = (t.simplyConnectedRootDatum ht).root γ := by
  rw [coordinateRoot_def, weightLatticeEmbedding_repr]

/-- The coordinate lattice inclusion is injective, even when the weight lattice is proper. -/
theorem weightLatticeEmbedding_injective : Function.Injective D.weightLatticeEmbedding :=
  Subtype.val_injective.comp D.weightLatticeBasis.equivFun.symm.injective

/-- The simple coordinate roots of any Chevalley datum are `ℤ`-linearly independent. -/
theorem linearIndependent_coordinateRoot_simpleIndex :
    LinearIndependent ℤ (fun i : Fin t.rank => D.coordinateRoot (t.simpleIndex ht i)) := by
  have hroot : LinearIndependent ℤ
      (fun i : Fin t.rank => (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) := by
    simpa only [Function.comp_def, coe_simpleSupportEquivSimplyConnectedBase_apply] using
      (t.simplyConnectedBase ht).linearIndepOn_root.linearIndependent.comp
        (t.simpleSupportEquivSimplyConnectedBase ht)
        (t.simpleSupportEquivSimplyConnectedBase ht).injective
  refine LinearIndependent.of_comp D.weightLatticeEmbedding ?_
  simpa only [Function.comp_def, D.weightLatticeEmbedding_coordinateRoot] using hroot

/-- Over an infinite field, every root character of a Chevalley datum is nontrivial at some torus
parameter. -/
theorem exists_torusCharacter_coordinateRoot_ne_one {K : Type*} [Field K] [Infinite K]
    (γ : Fin t.numRoots) :
    ∃ s : Fin t.rank → Kˣ, torusCharacter s (D.coordinateRoot γ) ≠ 1 := by
  obtain ⟨s, hs⟩ := exists_torusCharacter_ne (K := K) (D.coordinateRoot_ne_zero γ)
  exact ⟨s, by simpa only [torusCharacter_zero] using hs⟩

private theorem weylGroup_map_weightLattice (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    D.weightLattice.map (DistribMulAction.toModuleAut ℤ (Fin t.rank → ℤ) w).toLinearMap =
      D.weightLattice :=
  le_antisymm
    (Submodule.map_le_iff_le_comap.mpr fun _ hμ => D.weylGroup_smul_mem_weightLattice w hμ)
    fun μ hμ => ⟨w⁻¹ • μ, D.weylGroup_smul_mem_weightLattice w⁻¹ hμ, smul_inv_smul w μ⟩

private def weylCharacterEquiv (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    (Fin t.rank → ℤ) ≃ₗ[ℤ] (Fin t.rank → ℤ) :=
  (D.weightLatticeBasis.equivFun.symm.trans
    ((DistribMulAction.toModuleAut ℤ (Fin t.rank → ℤ) w).ofSubmodules
      D.weightLattice D.weightLattice (D.weylGroup_map_weightLattice w))).trans
    D.weightLatticeBasis.equivFun

private theorem weightLatticeEmbedding_weylCharacterEquiv
    (w : (t.simplyConnectedRootDatum ht).weylGroup) (χ : Fin t.rank → ℤ) :
    D.weightLatticeEmbedding (D.weylCharacterEquiv w χ) = w • D.weightLatticeEmbedding χ := by
  simp only [weightLatticeEmbedding, weylCharacterEquiv, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Submodule.coe_subtype, LinearEquiv.ofSubmodules_apply,
    DistribMulAction.toModuleAut_apply, DistribMulAction.toLinearEquiv_apply]

/-- The Weyl-group action on the actual character lattice `Λ(D)`, written in the chosen basis
`D.weightLatticeBasis`. -/
def weylCharacterAut :
    (t.simplyConnectedRootDatum ht).weylGroup →*
      ((Fin t.rank → ℤ) ≃ₗ[ℤ] (Fin t.rank → ℤ)) where
  toFun := D.weylCharacterEquiv
  map_one' := LinearEquiv.ext fun χ => D.weightLatticeEmbedding_injective <| by
    rw [LinearEquiv.one_eq_refl, LinearEquiv.refl_apply,
      D.weightLatticeEmbedding_weylCharacterEquiv, one_smul]
  map_mul' w₁ w₂ := LinearEquiv.ext fun χ => D.weightLatticeEmbedding_injective <| by
    rw [LinearEquiv.mul_eq_trans, LinearEquiv.trans_apply,
      D.weightLatticeEmbedding_weylCharacterEquiv,
      D.weightLatticeEmbedding_weylCharacterEquiv,
      D.weightLatticeEmbedding_weylCharacterEquiv, mul_smul]

/-- Applying `weylCharacterAut` in the chosen basis matches the ambient Weyl action on `Λ(D)`. -/
@[simp]
theorem weightLatticeEmbedding_weylCharacterAut
    (w : (t.simplyConnectedRootDatum ht).weylGroup) (χ : Fin t.rank → ℤ) :
    D.weightLatticeEmbedding (D.weylCharacterAut w χ) = w • D.weightLatticeEmbedding χ :=
  D.weightLatticeEmbedding_weylCharacterEquiv w χ

/-- Evaluating `weylCharacterAut` on a coordinate root gives the coordinate root of the
permuted root. -/
@[simp]
theorem weylCharacterAut_coordinateRoot
    (w : (t.simplyConnectedRootDatum ht).weylGroup) (γ : Fin t.numRoots) :
    D.weylCharacterAut w (D.coordinateRoot γ) =
      D.coordinateRoot ((t.simplyConnectedRootDatum ht).weylGroupToPerm w γ) := by
  apply D.weightLatticeEmbedding_injective
  rw [D.weightLatticeEmbedding_weylCharacterAut, D.weightLatticeEmbedding_coordinateRoot,
    D.weightLatticeEmbedding_coordinateRoot, RootPairing.weylGroup_apply_root]

variable (A : Type*) [CommRing A]

/-- Restriction `Hom(P, Aˣ) → Hom(Λ(D), Aˣ)` in the chosen coordinates of the character lattice.
Its range need not be the whole torus over an arbitrary ring. -/
def fullWeightTorusRestriction : (Fin t.rank → Aˣ) →* (Fin t.rank → Aˣ) :=
  torusPointMap D.weightLatticeEmbedding

/-- The restricted parameter at a basis vector is evaluation of that vector as a character of the
full weight lattice. -/
@[simp]
theorem fullWeightTorusRestriction_apply (s : Fin t.rank → Aˣ) (i : Fin t.rank) :
    D.fullWeightTorusRestriction A s i =
      torusCharacter s (D.weightLatticeBasis i : Fin t.rank → ℤ) := by
  simp [fullWeightTorusRestriction, torusPointMap_apply]

/-- When the chosen basis of the weight lattice is the standard basis of fundamental weights,
restriction from the full weight lattice is the identity on torus parameters. -/
theorem fullWeightTorusRestriction_eq_of_coe_weightLatticeBasis
    (hb : ∀ i, (D.weightLatticeBasis i : Fin t.rank → ℤ) = Pi.single i 1)
    (s : Fin t.rank → Aˣ) :
    D.fullWeightTorusRestriction A s = s := by
  funext i
  rw [D.fullWeightTorusRestriction_apply, hb, torusCharacter_single, zpow_one]

/-- Restriction is characterized by evaluation on every character of the actual weight lattice. -/
@[simp]
theorem torusCharacter_fullWeightTorusRestriction (s : Fin t.rank → Aˣ)
    (μ : D.weightLattice) :
    torusCharacter (D.fullWeightTorusRestriction A s) (D.weightLatticeBasis.repr μ) =
      torusCharacter s (μ : Fin t.rank → ℤ) := by
  simp [fullWeightTorusRestriction, torusCharacter_torusPointMap]

/-- The kernel of full-weight restriction is the group of characters that are trivial on `Λ(D)`;
these are exactly the characters that factor through `P / Λ(D)`. -/
theorem mem_ker_fullWeightTorusRestriction_iff (s : Fin t.rank → Aˣ) :
    s ∈ (D.fullWeightTorusRestriction A).ker ↔
      ∀ μ : D.weightLattice, torusCharacter s (μ : Fin t.rank → ℤ) = 1 := by
  rw [fullWeightTorusRestriction, mem_ker_torusPointMap_iff,
    Subtype.forall, ← D.range_weightLatticeEmbedding]
  simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- **The full-weight parametrization factors through the actual torus.** Its weights are the
original weights, whereas the actual torus acts through their coordinates in `Λ(D)`. -/
theorem kostantTorusMatrix_weight (s : Fin t.rank → Aˣ) :
    kostantTorusMatrix D.lattice D.basis D.weight s =
      kostantTorusMatrix D.lattice D.basis D.coordinateWeight
        (D.fullWeightTorusRestriction A s) := by
  simpa only [fullWeightTorusRestriction, weightLatticeEmbedding_coordinateWeight] using
    (kostantTorusMatrix_torusPointMap D.lattice D.basis D.coordinateWeight
      D.weightLatticeEmbedding s).symm

/-- A point of the actual torus is reached by the full-weight parametrization if and only if its
parameter extends to the full weight lattice. This criterion does not assume divisible units. -/
theorem kostantTorusMatrix_mem_fullWeight_range_iff (s : Fin t.rank → Aˣ) :
    kostantTorusMatrix D.lattice D.basis D.coordinateWeight s ∈
        (kostantTorusMatrix D.lattice D.basis D.weight (A := A)).range ↔
      s ∈ (D.fullWeightTorusRestriction A).range := by
  simpa only [fullWeightTorusRestriction, weightLatticeEmbedding_coordinateWeight] using
    kostantTorusMatrix_mem_range_iff D.lattice D.basis D.coordinateWeight
      D.span_range_coordinateWeight_eq_top D.weightLatticeEmbedding s

/-- Divisible units let every character of `Λ(D)` extend to `P`, so full-weight restriction is
surjective. In particular this applies to algebraically closed fields. -/
theorem fullWeightTorusRestriction_surjective [RootableBy Aˣ ℕ] :
    Function.Surjective (D.fullWeightTorusRestriction A) :=
  torusPointMap_surjective_of_injective D.weightLatticeEmbedding_injective

/-- If the weights span the full weight lattice, every actual torus parameter comes from a
full-weight parameter over every commutative ring. No divisibility assumption is needed. -/
theorem fullWeightTorusRestriction_surjective_of_weightLattice_eq_top
    (hD : D.weightLattice = ⊤) :
    Function.Surjective (D.fullWeightTorusRestriction A) := by
  let e := LinearEquiv.ofBijective D.weightLatticeEmbedding
    ⟨D.weightLatticeEmbedding_injective,
      LinearMap.range_eq_top.mp (D.range_weightLatticeEmbedding.trans hD)⟩
  exact torusPointMap_surjective_of_leftInverse e.symm.toLinearMap e.symm_comp

/-- Over a ring with divisible units, the full-weight parametrization reaches every point of the
actual torus of a Chevalley datum. No equality over general rings is asserted. -/
theorem range_kostantTorusMatrix_weight_eq [RootableBy Aˣ ℕ] :
    (kostantTorusMatrix D.lattice D.basis D.weight (A := A)).range =
      (kostantTorusMatrix D.lattice D.basis D.coordinateWeight (A := A)).range := by
  simpa only [weightLatticeEmbedding_coordinateWeight] using
    range_kostantTorusMatrix_eq_of_injective D.lattice D.basis D.coordinateWeight
      (A := A) D.weightLatticeEmbedding_injective

/-- **The actual torus is injective on points.** Its coordinate weights span the character
lattice, so distinct parameters act differently on the weight basis, over every commutative
ring. -/
theorem torusPoints_injective : Function.Injective (D.torusPoints A) := by
  intro s s' h
  have hmatrix := congrArg Subtype.val h
  rw [coe_torusPoints, coe_torusPoints, ← basisMatrix_kostantTorusPoints,
    ← basisMatrix_kostantTorusPoints] at hmatrix
  exact kostantTorusPoints_injective D.lattice D.basis D.coordinateWeight
    D.span_range_coordinateWeight_eq_top
    (Units.map_injective (MulEquiv.injective _) hmatrix)

/-- Points of the actual torus commute with one another over every commutative ring. -/
@[simp] theorem torusPoints_conj_torusPoints (r s : Fin t.rank → Aˣ) :
    D.torusPoints A r * D.torusPoints A s * (D.torusPoints A r)⁻¹ = D.torusPoints A s := by
  rw [← map_inv, ← map_mul, ← map_mul]; exact congrArg (D.torusPoints A) (by ext j; simp)

end

end TauCeti.DynkinType.ChevalleyDatum

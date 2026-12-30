/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Datum
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Torus.Restriction
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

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
`ℚ`. If instead the weights span the full weight lattice, restriction is bijective over every
commutative ring.

Over every commutative ring the actual torus is injective on points
(`ChevalleyDatum.torusPoints_injective`), because the coordinate weights span the character
lattice.

The simple roots are linearly independent, so a group of characters of the actual torus containing
them has finite index (`ChevalleyDatum.finite_quotient_of_weightCharacter_coordinateRoot_mem`).

The character evaluation and extension arguments use the general lattice-duality API
`TauCeti.torusCharacter_torusPointMap` and `TauCeti.torusPointMap_surjective_of_injective`.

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

/-- The coordinate roots of the simple roots are linearly independent in the chosen coordinates of
`Λ(D)`, because the lattice inclusion carries them to the simple roots. -/
theorem linearIndependent_coordinateRoot_simpleIndex :
    LinearIndependent ℤ fun i => D.coordinateRoot (t.simpleIndex ht i) :=
  LinearIndependent.of_comp D.weightLatticeEmbedding (by
    simpa only [Function.comp_def, weightLatticeEmbedding_coordinateRoot] using
      (t.simplyConnectedBase ht).linearIndepOn_root.comp
        (fun i => ⟨t.simpleIndex ht i, by
          rw [← support_rationalBase]; exact simpleIndex_mem_support i⟩)
        (fun i j h => t.simpleIndex_injective ht (congrArg Subtype.val h)))

/-- A group of characters of the torus of a Chevalley datum that contains the simple roots has
finite index in the character group. -/
theorem finite_quotient_of_weightCharacter_coordinateRoot_mem
    {S : Subgroup (Multiplicative (Fin t.rank →₀ ℤ))}
    (hS : ∀ i, SplitTorus.weightCharacter (D.coordinateRoot (t.simpleIndex ht i)) ∈ S) :
    Finite (Multiplicative (Fin t.rank →₀ ℤ) ⧸ S) := by
  let A : AddSubgroup (Fin t.rank →₀ ℤ) := Subgroup.toAddSubgroup' S
  let N : Submodule ℤ (Fin t.rank →₀ ℤ) := A.toIntSubmodule
  have hN {m : Fin t.rank →₀ ℤ} : m ∈ N ↔ Multiplicative.ofAdd m ∈ S := by
    rw [← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe,
      Subgroup.mem_toAddSubgroup']
  let v (i : Fin t.rank) : N :=
    ⟨Finsupp.equivFunOnFinite.symm (D.coordinateRoot (t.simpleIndex ht i)), by
      simpa [hN, SplitTorus.weightCharacter_def] using hS i⟩
  have hv : LinearIndependent ℤ v := by
    refine LinearIndependent.of_comp
      ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin t.rank)).toLinearMap ∘ₗ N.subtype) ?_
    convert D.linearIndependent_coordinateRoot_simpleIndex with i
    ext j
    simp [v]
  have : Finite ((Fin t.rank →₀ ℤ) ⧸ N) :=
    Submodule.finiteQuotientOfFreeOfRankEq N <| le_antisymm N.finrank_le <| by
      simpa using hv.fintype_card_le_finrank
  have hA : A.FiniteIndex := by
    -- The quotient by a submodule is defined as the quotient by its additive subgroup.
    have : Finite ((Fin t.rank →₀ ℤ) ⧸ N.toAddSubgroup) := ‹_›
    rw [← AddSubgroup.toIntSubmodule_toAddSubgroup A]
    exact AddSubgroup.finiteIndex_of_finite_quotient
  have : S.FiniteIndex := by
    rwa [← AddSubgroup.finiteIndex_toSubgroup_iff, AddSubgroup.toSubgroup.apply_symm_apply] at hA
  infer_instance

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

/-- Restriction from the full weight lattice preserves the value of every root character. -/
@[simp]
theorem torusCharacter_fullWeightTorusRestriction_coordinateRoot (s : Fin t.rank → Aˣ)
    (γ : Fin t.numRoots) :
    torusCharacter (D.fullWeightTorusRestriction A s) (D.coordinateRoot γ) =
      torusCharacter s ((t.simplyConnectedRootDatum ht).root γ) := by
  rw [coordinateRoot_def, torusCharacter_fullWeightTorusRestriction]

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
theorem fullWeightTorusRestriction_surjective [IsRootableBy Aˣ ℕ] :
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

/-- If the weights span the full weight lattice, full-weight restriction is injective over every
commutative ring, so together with `fullWeightTorusRestriction_surjective_of_weightLattice_eq_top`
it is bijective: the actual torus is the full-weight torus. -/
theorem fullWeightTorusRestriction_injective_of_weightLattice_eq_top
    (hD : D.weightLattice = ⊤) :
    Function.Injective (D.fullWeightTorusRestriction A) := by
  let e := LinearEquiv.ofBijective D.weightLatticeEmbedding
    ⟨D.weightLatticeEmbedding_injective,
      LinearMap.range_eq_top.mp (D.range_weightLatticeEmbedding.trans hD)⟩
  -- `e` is the embedding `Λ(D) → P` itself, so `e.comp_symm` states that `e.symm` is its inverse.
  have hc : D.weightLatticeEmbedding ∘ₗ e.symm.toLinearMap = LinearMap.id := e.comp_symm
  have h : (torusPointMap e.symm.toLinearMap).comp (D.fullWeightTorusRestriction A) =
      MonoidHom.id _ := by
    rw [fullWeightTorusRestriction, ← torusPointMap_comp, hc, torusPointMap_id]
  exact Function.LeftInverse.injective (DFunLike.congr_fun h)

/-- Over a ring with divisible units, the full-weight parametrization reaches every point of the
actual torus of a Chevalley datum. No equality over general rings is asserted. -/
theorem range_kostantTorusMatrix_weight_eq [IsRootableBy Aˣ ℕ] :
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

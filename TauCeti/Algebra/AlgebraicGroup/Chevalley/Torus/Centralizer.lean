/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Borel
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Blocks
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight
import TauCeti.Algebra.Group.Subgroup.ModularLaw
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# The torus of a Chevalley group is its own centralizer

Let `D` be a Chevalley datum, let `G_D` be its group scheme over `ℤ` and let `T_D` be its torus. A
matrix that commutes with the torus preserves the weight spaces, but it can act on a weight space by
any matrix. This file shows that a point of `G_D` preserving the weight spaces already lies in
`T_D`. Hence `T_D` is its own centralizer. It is also its own normalizer in the Borel-type subgroup.

The reason is the big cell `U⁻ T U`. A matrix that preserves the weight spaces is block diagonal, so
its leading block minors are units, and a point of `G_D` with this property lies in the big cell.
Its factorization `v t u` is a block LDU factorization of a block-diagonal matrix, so `v = u = 1`.
No translate of the big cell is used, and the group need not be known to be smooth or connected.

The points over a field `K` detect the centralizer only if `K` is infinite, because then a torus
point separates two given weights. Over the field with two elements the torus has only one point.
Over a general ring one therefore commutes with the torus points over all algebras.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.mem_range_torusPoints_iff`: over every commutative ring, the
  torus consists of the points that preserve the weight spaces.
* `TauCeti.DynkinType.ChevalleyDatum.mem_range_torusPoints_iff_forall_commute`: over every
  commutative ring, the torus is its own centralizer as a group functor.
* `TauCeti.DynkinType.ChevalleyDatum.centralizer_range_torusPoints`: over an infinite field, the
  torus is its own centralizer.
* `TauCeti.DynkinType.ChevalleyDatum.borelSubgroup_inf_normalizer_range_torusPoints`: over an
  infinite field, the torus is its own normalizer in the Borel-type subgroup.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, 1.13 and 4.1.2.
* B. Conrad, *Reductive group schemes*, Theorem 5.1.13.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 28.
* R. W. Carter, *Simple Groups of Lie Type*, §7.1.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra WithConv

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Over any commutative ring, any positive point normalizing the actual torus `T_D(A)`
centralizes it. -/
theorem positivePoints_inf_normalizer_range_torusPoints_le_centralizer
    (A : Type v) [CommRing A] :
    D.positivePoints A ⊓ Subgroup.normalizer (Set.range (D.torusPoints A)) ≤
      Subgroup.centralizer (Set.range (D.torusPoints A)) := by
  simpa only [MonoidHom.coe_range] using
    inf_normalizer_le_centralizer_of_inf_eq_bot
      (D.range_torusPoints_le_normalizer_positivePoints A)
      (D.positivePoints_inf_range_torusPoints_eq_bot A)

/-- **The torus is the group of points that preserve the weight spaces.** Over every commutative
ring, a point of `G_D` lies in the torus exactly when its matrix has no entry between basis vectors
of different weights. The torus consists of diagonal matrices whose entries are the values of the
weights at one torus parameter. A block-diagonal matrix in `GL` need not have this form, but a
block-diagonal point of `G_D` does. -/
theorem mem_range_torusPoints_iff {A : Type v} [CommRing A] {g : D.points A} :
    g ∈ (D.torusPoints A).range ↔ ∀ i j, D.weight i ≠ D.weight j →
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) i j =
        0 := by
  let b := orderedWeightBlock (t.weightDegree ht) D.weight
  constructor
  · rintro ⟨s, rfl⟩ i j hij
    rw [coe_torusPoints, kostantTorusMatrix_apply, Matrix.GeneralLinearGroup.coe_diagonal_apply,
      Matrix.diagonal_apply_ne _ fun h ↦ hij (congrArg D.weight h)]
  · intro hg
    -- The matrix is block diagonal for the blocks of the big cell, so its leading minors are units.
    have hb {i j : Fin D.dim} (h : b i ≠ b j) : D.weight i ≠ D.weight j :=
      fun hw ↦ h ((orderedWeightBlock_eq_iff _ _).mpr hw)
    have hup : Matrix.BlockTriangular
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) b :=
      fun i j hij ↦ hg i j (hb hij.ne')
    have hlow : Matrix.BlockTriangular
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)
        (OrderDual.toDual ∘ b) := fun i j hij ↦ hg i j (hb (OrderDual.toDual_lt_toDual.mp hij).ne)
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (g : Matrix.GeneralLinearGroup (Fin D.dim) A).isUnit
    have hminor := (Matrix.exists_blockLDU_iff (b := b) _).mpr ⟨1, _, 1,
      Matrix.blockUnitriangular_one, hup, hlow, Matrix.blockUnitriangular_one, hdet,
      by rw [Matrix.one_mul, Matrix.mul_one]⟩
    have hcell : g ∈ Set.range (D.bigCellMul A) := by
      refine D.mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp.mpr fun a ↦ ?_
      obtain ⟨⟨_, j, rfl⟩, rfl⟩ :=
        (orderedWeightBlockEquiv (t.weightDegree ht) D.weight).surjective a
      simpa only [b, orderedWeightBlockEquiv_apply] using hminor j
    -- Compare the big-cell factorization `v * t * u` with the trivial one `1 * g * 1`.
    obtain ⟨v, hv, s, u, hu, rfl⟩ := D.mem_range_bigCellMul_iff.mp hcell
    refine ⟨s, Subtype.ext (Units.ext ?_)⟩
    exact (Matrix.eq_of_blockLDU_eq (D.blockUnitriangular_toDual_of_mem_negativePoints _ hv)
      (D.blockTriangular_torusPoints _ b _)
      (D.blockTriangular_torusPoints _ (OrderDual.toDual ∘ b) _)
      (D.blockUnitriangular_of_mem_positivePoints _ hu)
      Matrix.blockUnitriangular_one hup hlow Matrix.blockUnitriangular_one
      ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _))
      (by simp only [Subgroup.coe_mul, Units.val_mul, Matrix.one_mul, Matrix.mul_one])).2.1

/-- **The torus of a Chevalley group scheme over `ℤ` is its own centralizer.** A point over a
commutative ring `A` lies in the torus exactly when, over every `A`-algebra, it commutes with all
points of the torus. The extensions of `A` are needed: over a field with two elements the torus has
only one point. -/
theorem mem_range_torusPoints_iff_forall_commute {A : Type v} [CommRing A] {g : D.points A} :
    g ∈ (D.torusPoints A).range ↔ ∀ (B : Type v) [CommRing B] (f : A →+* B) (s : Fin t.rank → Bˣ),
      Commute ((D.pointsPresentation A).map (D.pointsPresentation B) f g) (D.torusPoints B s) := by
  constructor
  · rintro ⟨r, rfl⟩ B _ f s
    rw [map_torusPoints]
    exact (Commute.all _ s).map _
  · intro h
    refine D.mem_range_torusPoints_iff.mpr fun i j hij ↦ ?_
    -- Commute with the universal point of the torus, whose characters are distinct monomials.
    let q : WithConv (MonoidAlgebra A (Multiplicative (Fin t.rank →₀ ℤ)) →ₐ[A]
      MonoidAlgebra A (Multiplicative (Fin t.rank →₀ ℤ))) := toConv (AlgHom.id A _)
    have hq (μ : Fin t.rank → ℤ) : ((torusCharacter (SplitTorus.pointsMulEquiv q) μ :
        (MonoidAlgebra A (Multiplicative (Fin t.rank →₀ ℤ)))ˣ) :
          MonoidAlgebra A (Multiplicative (Fin t.rank →₀ ℤ))) =
        MonoidAlgebra.single (SplitTorus.weightCharacter μ) 1 := by
      rw [← SplitTorus.charOfPoint_weightCharacter, DiagonalizableGroup.charOfPoint_apply_coe]
      simp [q]
    have hc := congrArg Subtype.val (h _ (algebraMap A _) (SplitTorus.pointsMulEquiv q)).eq
    rw [Subgroup.coe_mul, Subgroup.coe_mul, GeneralLinear.IntegralPointsPresentation.coe_map,
      coe_torusPoints, kostantTorusMatrix_apply] at hc
    replace hc := congrArg (fun x : Matrix.GeneralLinearGroup _ _ ↦ x.val i j) hc
    simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.GeneralLinearGroup.map_apply, hq, MonoidAlgebra.coe_algebraMap,
      Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
      MonoidAlgebra.single_mul_single, one_mul, mul_one] at hc
    have hne : D.coordinateWeight i ≠ D.coordinateWeight j := fun h ↦ hij (by
      simpa only [D.weightLatticeEmbedding_coordinateWeight] using
        congrArg D.weightLatticeEmbedding h)
    by_contra h0
    exact hne (SplitTorus.weightCharacter_injective
      ((MonoidAlgebra.single_inj.mp hc).resolve_right fun h' ↦ h0 h'.1).1).symm

variable (K : Type v) [Field K] [Infinite K]

/-- Over an infinite field, centralizing the actual torus means preserving every weight space.
This allows arbitrary weight multiplicities and arbitrary character lattices. -/
theorem mem_centralizer_range_torusPoints_iff (g : D.points K) :
    g ∈ Subgroup.centralizer (Set.range (D.torusPoints K)) ↔
      ∀ i j, D.weight i ≠ D.weight j →
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)
          i j = 0 := by
  rw [mem_centralizer_range_iff_apply_eq_zero_of_coe_eq_diagGL
      (fun s => (D.coe_torusPoints K s).trans
        (kostantTorusMatrix_apply D.lattice D.basis D.coordinateWeight s))]
  constructor
  · intro hg i j hij
    have hcoord : D.coordinateWeight i ≠ D.coordinateWeight j := by
      intro heq
      apply hij
      simpa only [D.weightLatticeEmbedding_coordinateWeight] using
        congrArg D.weightLatticeEmbedding heq
    exact hg i j (exists_torusCharacter_ne hcoord)
  · rintro hg i j ⟨s, hs⟩
    apply hg i j
    intro heq
    have hcoord : D.coordinateWeight i = D.coordinateWeight j :=
      D.weightLatticeEmbedding_injective (by simpa only
        [D.weightLatticeEmbedding_coordinateWeight] using heq)
    exact hs (congrArg (torusCharacter s) hcoord)

/-- **The torus of a Chevalley group is its own centralizer** in the group of points over an
infinite field. -/
@[simp]
theorem centralizer_range_torusPoints :
    Subgroup.centralizer (Set.range (D.torusPoints K)) = (D.torusPoints K).range := by
  ext g
  rw [mem_centralizer_range_torusPoints_iff, mem_range_torusPoints_iff]

/-- Over an infinite field, no nonidentity positive point normalizes the actual torus. -/
@[simp]
theorem positivePoints_inf_normalizer_range_torusPoints :
    D.positivePoints K ⊓ Subgroup.normalizer (Set.range (D.torusPoints K)) = ⊥ := by
  rw [← le_bot_iff, ← D.positivePoints_inf_range_torusPoints_eq_bot K,
    ← D.centralizer_range_torusPoints K]
  exact le_inf inf_le_left
    (D.positivePoints_inf_normalizer_range_torusPoints_le_centralizer K)

/-- Over an infinite field, the actual torus is self-normalizing inside the Borel-type
subgroup. -/
@[simp]
theorem borelSubgroup_inf_normalizer_range_torusPoints :
    D.borelSubgroup K ⊓ Subgroup.normalizer (Set.range (D.torusPoints K)) =
      (D.torusPoints K).range := by
  have hT : (D.torusPoints K).range ≤ Subgroup.normalizer (Set.range (D.torusPoints K)) := by
    simpa only [MonoidHom.coe_range] using (D.torusPoints K).range.le_normalizer
  rw [D.borelSubgroup_def, inf_comm,
    ← Subgroup.inf_sup_assoc_of_le
      (Subgroup.coe_mul_of_right_le_normalizer_left _ _
        (D.range_torusPoints_le_normalizer_positivePoints K))
      hT,
    inf_comm, D.positivePoints_inf_normalizer_range_torusPoints K, bot_sup_eq]

end TauCeti.DynkinType.ChevalleyDatum

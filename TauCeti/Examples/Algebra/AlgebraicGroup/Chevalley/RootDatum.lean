/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.RootDatum.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.RootDatum.Character
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.RootDatum.DirectSum
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.RootDatum.Standard
public import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.Basic
public import TauCeti.Examples.Algebra.Lie.Kostant.GeneralLinearTwo
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Basic
import TauCeti.Data.Fin.DistinctPairs.Two
import TauCeti.LinearAlgebra.RootSystem.TwoRoots

/-!
# Realizations of root data with at most two roots

The realizations of this file are defined for an arbitrary table of Chevalley constants. They
specialize the realization of a character, the standard module and the adjoint module.

* For the datum without roots on `ℤ`, the character `1` generates the character lattice, and the
  group scheme of its realization is the split torus of rank one, the multiplicative group.
* The standard module of `GL₂` and that of the simply connected datum of type `A₁` have weights
  which generate the character lattice. The torus acts on the root subgroup of the first root
  through `t₀ t₁⁻¹` in the first case and through `t²` in the second.
* The determinant of `GL₂` has a weight which does not generate the character lattice, and both root
  vectors act by zero on it.
* The weights of the adjoint module of the simply connected datum of type `A₁` generate the even
  characters only, but its root subgroups are still closed subgroup schemes.
-/

public section

open CategoryTheory AlgebraicGeometry Module RootPairing
open RootPairing.ChevalleyConstants
open TauCeti.DynkinType (root_typeAIndexEquiv coroot_typeAIndexEquiv typeAIndexEquiv
  typeASimplyConnectedRootDatum toLinearMap_typeASimplyConnectedRootDatum)
open scoped TensorProduct

namespace TauCeti.Examples.ChevalleyRootDatum

/-! ### The multiplicative group -/

-- The datum without roots on `ℤ`, with the generator `1` of the character lattice.
example (P : RootPairing Empty ℤ ℤ ℤ) :
    IsIso ((ofIsEmpty P).characterRealization (Basis.singleton (Fin 1) ℤ) 1 isEmptyElim).torus :=
  isIso_torus_characterRealization _ 1 _ Ideal.span_singleton_one

/-! ### The standard module of `GL₂` -/

section GeneralLinearTwo

/-- The two coordinate characters of the diagonal torus of `GL₂`. -/
noncomputable def glTwoWeight (a : Fin 2) : ULift.{0} (Fin 2) →₀ ℤ :=
  Finsupp.single (ULift.up a) 1

/-- The coordinates of the coordinate characters. -/
@[simp]
theorem glTwoWeight_apply (a : Fin 2) (b : ULift.{0} (Fin 2)) :
    glTwoWeight a b = if a = b.down then 1 else 0 := by
  simp [glTwoWeight, Finsupp.single_apply, ULift.ext_iff, eq_comm]

theorem glTwo_root : (GeneralLinear.diagonalRootDatum 2).root (glTwoRoots 0) =
    glTwoWeight 0 - glTwoWeight 1 := by
  ext ⟨a⟩
  fin_cases a <;> simp [glTwoWeight]

theorem glTwo_toLinearMap (a b : Fin 2) :
    (GeneralLinear.diagonalRootDatum 2).toLinearMap (glTwoWeight a) (glTwoCocharacters b) =
      if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [glTwoWeight]

theorem glTwo_coroot : (GeneralLinear.diagonalRootDatum 2).toLinearMap (glTwoWeight 0)
    ((GeneralLinear.diagonalRootDatum 2).coroot (glTwoRoots 0)) = 1 := by
  simp [glTwoWeight]

variable (c : (GeneralLinear.diagonalRootDatum.{0} 2).ChevalleyConstants)

/-- The standard module `ℚ²` of `GL₂`, with the lattice `ℤ²`. -/
noncomputable abbrev glTwoStandard : Realization c glTwoCocharacters :=
  c.standardRealization glTwoRoots glTwoWeight glTwo_root glTwo_coroot glTwoCocharacters

/-- The weights of the standard module of `GL₂` generate the character lattice. -/
theorem weightLattice_glTwoStandard : (glTwoStandard c).weightLattice = ⊤ := by
  have h : glTwoWeight = Finsupp.basisSingleOne ∘ Equiv.ulift.symm := by
    ext1 a
    simp [glTwoWeight]
  rw [weightLattice_standardRealization, h, EquivLike.range_comp, Basis.span_eq]

-- `t * x_α(u) * t⁻¹ = x_α(t₀ t₁⁻¹ u)`.
example (A : Type) [CommRing A] (t : Fin 2 → Aˣ) (u : A) :
    (glTwoStandard c).torusPoints A t *
        (glTwoStandard c).rootSubgroupPoints (glTwoRoots 0) A (.ofAdd u) *
        ((glTwoStandard c).torusPoints A t)⁻¹ =
      (glTwoStandard c).rootSubgroupPoints (glTwoRoots 0) A
        (.ofAdd ((t 0 * (t 1)⁻¹ : Aˣ) * u)) := by
  have h : ∏ j, t j ^ (GeneralLinear.diagonalRootDatum 2).toLinearMap
      ((GeneralLinear.diagonalRootDatum 2).root (glTwoRoots 0)) (glTwoCocharacters j) =
        t 0 * (t 1)⁻¹ := by
    simp only [Fin.prod_univ_two, glTwo_root, map_sub, LinearMap.sub_apply, glTwo_toLinearMap]
    simp
  rw [Realization.torusPoints_conj_rootSubgroupPoints, h]

/-- The determinant character of `GL₂`. -/
noncomputable def glTwoDet : ULift.{0} (Fin 2) →₀ ℤ := glTwoWeight 0 + glTwoWeight 1

/-- The determinant is the sum of the two coordinate characters. -/
theorem glTwoDet_def : glTwoDet = glTwoWeight 0 + glTwoWeight 1 :=
  (rfl)

theorem glTwoDet_coroot (i : GeneralLinear.DiagonalRootIndex.{0} 2) :
    (GeneralLinear.diagonalRootDatum 2).toLinearMap glTwoDet
      ((GeneralLinear.diagonalRootDatum 2).coroot i) = 0 := by
  obtain ⟨a, rfl⟩ := glTwoRoots.surjective i
  fin_cases a <;> simp [glTwoDet, glTwoWeight]

/-- The determinant of `GL₂` as a realization. -/
noncomputable abbrev glTwoDeterminant : Realization c glTwoCocharacters :=
  c.characterRealization glTwoCocharacters glTwoDet glTwoDet_coroot

-- Both root vectors act by zero on the determinant.
example (a : Fin 2) :
    (glTwoDeterminant c).representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
      ((1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (glTwoRoots a))) = 0 :=
  characterRealization_root ..

/-- The determinant alone does not generate the character lattice of `GL₂`. -/
theorem weightLattice_glTwoDeterminant_ne_top : (glTwoDeterminant c).weightLattice ≠ ⊤ := by
  intro h
  obtain ⟨a, ha⟩ := Realization.exists_toLinearMap_weight_coroot_ne_zero
    (Realization.span_tmul_weight_eq_top h) (glTwoRoots 0)
  exact ha (by rw [weight_characterRealization, glTwoDet_coroot])

-- Together with the standard module the determinant generates the character lattice.
example : ((glTwoDeterminant c).prod (glTwoStandard c)).weightLattice = ⊤ := by
  rw [Realization.weightLattice_prod, weightLattice_glTwoStandard, sup_top_eq]

end GeneralLinearTwo

/-! ### The simply connected datum of type `A₁` -/

section TypeAOne

/-- The two roots of type `A₁`: first `α`, then `-α`. -/
noncomputable def typeAOneRoots : Fin 2 ≃ Fin (1 * (1 + 1)) :=
  finTwoDistinctPairsEquiv.trans (typeAIndexEquiv 1)

theorem typeAOne_root_apply (k : Fin 1) :
    (typeASimplyConnectedRootDatum 1).root (typeAOneRoots 0) k = 2 := by
  rw [Subsingleton.elim k 0]
  exact (root_typeAIndexEquiv _ _).trans (by simp)

theorem typeAOne_root : (typeASimplyConnectedRootDatum 1).root (typeAOneRoots 0) =
    SlStd.weight 1 0 - SlStd.weight 1 1 := by
  ext k
  rw [typeAOne_root_apply, Subsingleton.elim k 0]
  simp

theorem typeAOne_coroot : (typeASimplyConnectedRootDatum 1).toLinearMap (SlStd.weight 1 0)
    ((typeASimplyConnectedRootDatum 1).coroot (typeAOneRoots 0)) = 1 := by
  have h : (typeASimplyConnectedRootDatum 1).coroot (typeAOneRoots 0) 0 = 1 :=
    (coroot_typeAIndexEquiv _ _).trans (by simp)
  simp [h, dotProduct]

variable (c : (typeASimplyConnectedRootDatum 1).ChevalleyConstants)

/-- The standard module `ℚ²` of the simply connected datum of type `A₁`, with the lattice `ℤ²`. Its
weights are the fundamental weight and its negative. -/
noncomputable abbrev typeAOneStandard : Realization c (Pi.basisFun ℤ (Fin 1)) :=
  c.standardRealization typeAOneRoots (SlStd.weight 1) typeAOne_root typeAOne_coroot _

/-- The weights of the standard module generate the character lattice of the simply connected datum
of type `A₁`. -/
theorem weightLattice_typeAOneStandard : (typeAOneStandard c).weightLattice = ⊤ := by
  rw [weightLattice_standardRealization]
  exact SlStd.span_range_weight_eq_top 1

-- `t * x_α(u) * t⁻¹ = x_α(t² u)`.
example (A : Type) [CommRing A] (t : Fin 1 → Aˣ) (u : A) :
    (typeAOneStandard c).torusPoints A t *
        (typeAOneStandard c).rootSubgroupPoints (typeAOneRoots 0) A (.ofAdd u) *
        ((typeAOneStandard c).torusPoints A t)⁻¹ =
      (typeAOneStandard c).rootSubgroupPoints (typeAOneRoots 0) A
        (.ofAdd ((t 0 ^ 2 : Aˣ) * u)) := by
  have h : ∏ j, t j ^ (typeASimplyConnectedRootDatum 1).toLinearMap
      ((typeASimplyConnectedRootDatum 1).root (typeAOneRoots 0)) (Pi.basisFun ℤ (Fin 1) j) =
        t 0 ^ 2 := by
    rw [Fin.prod_univ_one, toLinearMap_typeASimplyConnectedRootDatum, Pi.basisFun_apply,
      dotProduct_single_one, typeAOne_root_apply, zpow_ofNat]
  rw [Realization.torusPoints_conj_rootSubgroupPoints, h]

/-- **The weights of the adjoint module of the simply connected datum of type `A₁`** generate the
even multiples of the fundamental weight only. -/
theorem mem_weightLattice_adjointRealization_typeAOne
    (c : (typeASimplyConnectedRootDatum 1).ChevalleyConstants) (x : Fin 1 → ℤ) :
    x ∈ (c.adjointRealization typeAOneRoots (Pi.basisFun ℤ (Fin 1))).weightLattice ↔
      Even (x 0) := by
  rw [weightLattice_adjointRealization]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := typeAOneRoots.surjective i
      fin_cases a
      · exact ⟨1, by rw [Fin.zero_eta, typeAOne_root_apply]; norm_num⟩
      · refine ⟨-1, ?_⟩
        rw [Fin.mk_one, root_one_of_equiv_fin_two, Pi.neg_apply, typeAOne_root_apply]
        norm_num
    | zero => exact Even.zero
    | add x y _ _ hx hy => exact hx.add hy
    | smul n x _ hx => exact hx.mul_left n
  · rintro ⟨n, hn⟩
    have hx : x = n • (typeASimplyConnectedRootDatum 1).root (typeAOneRoots 0) := by
      ext k
      fin_cases k
      rw [Pi.smul_apply, typeAOne_root_apply]
      simp only [Fin.zero_eta, hn, smul_eq_mul]
      ring
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

-- The root subgroups on the adjoint module are closed although its weights do not generate the
-- character lattice.
example (c : (typeASimplyConnectedRootDatum 1).ChevalleyConstants) (i : Fin (1 * (1 + 1))) :
    IsClosedImmersion ((c.adjointRealization typeAOneRoots
      (Pi.basisFun ℤ (Fin 1))).rootSubgroup i).hom.hom.left :=
  Realization.isClosedImmersion_rootSubgroup
    (exists_toLinearMap_weight_adjointRealization_ne_zero ..)

end TypeAOne

end TauCeti.Examples.ChevalleyRootDatum

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.RingTheory.Norm.Units
import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Reduction
import TauCeti.RingTheory.NormTrace.Evaluation
import TauCeti.Topology.Algebra.Algebra.Norm.Basic
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeftMulMatrix
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Units of idele norm one in an algebra over the adeles

Let `K` be a number field and `A` an algebra over the adele ring `𝔸[K]`. The algebra norm of a unit
of `A` is an idele, and the units for which this idele has norm `1` form a normal subgroup `A¹` of
`Aˣ`, closed for the module topology. The scalars supply the rest: `Aˣ = 𝔸[K]ˣ A¹`, because the
algebra norm of a scalar `z` is `z ^ n`, for `n` the rank of `A`, and the idele norm is onto the
positive reals.

The algebras of interest are the adelic points `A = D(𝔸)` of a finite-dimensional `K`-algebra `D`.
Rather than fixing the model `𝔸[K] ⊗[K] D`, the statements take a homomorphism `f : D → A` which
makes `A` the base change of `D`. This includes a quaternion algebra over `𝔸[K]` with parameters
in `K`. Then `Dˣ` is a discrete subgroup of `Aˣ`, and the product formula places it in `A¹`.

For a central simple algebra `D` of degree `d`, the algebra norm is the `d`-th power of the reduced
norm, so `A¹` is also the group of units whose reduced norm has idele norm `1`.

## Main definitions

* `TauCeti.GlobalNumberFields.normOneUnits`: the subgroup `A¹` of `Aˣ`.

## Main results

* `TauCeti.GlobalNumberFields.isClosed_normOneUnits`: `A¹` is closed.
* `TauCeti.GlobalNumberFields.locallyCompactSpace_normOneUnits`: `A¹` is locally compact, for `A`
  free of finite rank.
* `TauCeti.GlobalNumberFields.range_unitsMap_algebraMap_sup_normOneUnits_eq_top`: `𝔸[K]ˣ A¹ = Aˣ`.
* `TauCeti.GlobalNumberFields.isCompact_setOf_mem_and_le_ideleNorm_normUnits`: the units in a
  compact subset of `A` whose norm is bounded below form a compact subset of `Aˣ`.
* `TauCeti.GlobalNumberFields.unitsMap_mem_normOneUnits`: the product formula, `Dˣ ≤ A¹`.
* `TauCeti.GlobalNumberFields.discreteTopology_range_unitsMap`: `Dˣ` is discrete in `Aˣ`.

## References

* A. Weil, *Basic Number Theory*, 3rd ed., Springer (1974), Chapter IV, §3.
-/

public section

open Matrix Module NumberField
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

section NormOne

variable (K) (A : Type*) [Ring A] [Algebra 𝔸[K] A]

/-- The units of an `𝔸[K]`-algebra `A` whose algebra norm is an idele of norm `1`. -/
noncomputable def normOneUnits : Subgroup Aˣ :=
  (ideleNorm.comp (Algebra.normUnits 𝔸[K])).ker

variable {K A}

-- Low priority, so that `simp` first tries the lemmas that place particular units in the subgroup.
/-- A unit lies in `normOneUnits K A` exactly when its algebra norm has idele norm `1`. -/
@[simp low]
theorem mem_normOneUnits_iff {g : Aˣ} :
    g ∈ normOneUnits K A ↔ ideleNorm (Algebra.normUnits 𝔸[K] g) = 1 := by
  rw [normOneUnits, MonoidHom.mem_ker, MonoidHom.comp_apply]

/-- If `A` has no finite basis over the adeles, then its algebra norm is trivial, so every unit has
norm one. -/
theorem mem_normOneUnits_of_not_exists_basis (h : ¬∃ s : Finset A, Nonempty (Basis s 𝔸[K] A))
    (g : Aˣ) : g ∈ normOneUnits K A := by
  have hg := normUnits_mem_normGroup 𝔸[K] A g
  rw [normGroup_eq_bot_of_not_exists_basis h, Subgroup.mem_bot] at hg
  rw [mem_normOneUnits_iff, hg, map_one]

variable (K A)

/-- The units of norm one form a normal subgroup. -/
instance normal_normOneUnits : (normOneUnits K A).Normal :=
  MonoidHom.normal_ker _

/-- The units of norm one form a closed subgroup, for the module topology. -/
instance isClosed_normOneUnits [TopologicalSpace A] [IsModuleTopology 𝔸[K] A] :
    IsClosed (normOneUnits K A : Set Aˣ) := by
  have h : Continuous (Algebra.normUnits 𝔸[K] : Aˣ → 𝔸[K]ˣ) := by
    rw [← Algebra.unitsMap_norm_eq_normUnits]
    exact Units.continuous_map (continuous_algebraNorm 𝔸[K] A)
  exact isClosed_singleton.preimage (continuous_ideleNorm.comp h)

/-- The units of norm one form a locally compact group, for `A` free of finite rank with the module
topology. -/
instance locallyCompactSpace_normOneUnits [Module.Free 𝔸[K] A] [Module.Finite 𝔸[K] A]
    [TopologicalSpace A] [IsModuleTopology 𝔸[K] A] : LocallyCompactSpace (normOneUnits K A) := by
  let b := Free.chooseBasis 𝔸[K] A
  have := IsModuleTopology.isTopologicalRing 𝔸[K] A
  have := ModuleTopology.t2Space b
  have := ModuleTopology.locallyCompactSpace b
  exact (isClosed_normOneUnits K A).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- **Scaling into norm one.** Every unit is the product of a scalar unit and a unit of norm
one. -/
theorem range_unitsMap_algebraMap_sup_normOneUnits_eq_top :
    (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A)).range ⊔ normOneUnits K A = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  by_cases h : ∃ s : Finset A, Nonempty (Basis s 𝔸[K] A)
  swap
  · exact Subgroup.mem_sup_right (mem_normOneUnits_of_not_exists_basis h g)
  obtain ⟨s, ⟨b⟩⟩ := h
  obtain hs | hs := eq_or_ne (Fintype.card s) 0
  · have : IsEmpty s := Fintype.card_eq_zero_iff.1 hs
    have : Subsingleton A := b.repr.toEquiv.subsingleton
    exact Subsingleton.elim 1 g ▸ one_mem _
  -- Take a scalar `z` whose idele norm is the `n`-th root of the idele norm of the norm of `g`.
  set c := ideleNorm (Algebra.normUnits 𝔸[K] g) with hc
  obtain ⟨z, hz⟩ := ideleNorm_surjective (K := K)
    (Units.mk0 (c.val ^ (Fintype.card s : ℝ)⁻¹) (NNReal.rpow_pos c.ne_zero.bot_lt).ne')
  have : Module.Free 𝔸[K] A := .of_basis b
  have hz' : ideleNorm (Algebra.normUnits 𝔸[K]
      (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A) z)) = c := by
    rw [Algebra.normUnits_unitsMap_algebraMap, finrank_eq_card_basis b, map_pow, hz]
    exact Units.ext (NNReal.rpow_inv_natCast_pow _ hs)
  rw [← mul_inv_cancel_left (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A) z) g]
  refine Subgroup.mul_mem_sup ⟨z, rfl⟩ (mem_normOneUnits_iff.2 ?_)
  simp only [map_mul, map_inv, hz', ← hc, inv_mul_cancel]

variable {K A} in
/-- **Units in a compact set with norm bounded below form a compact set.** Let `A` be an algebra
over the adeles, free of finite rank, and let `C` be a compact subset of `A` and `c > 0`. Then the
units of `A` in `C` whose algebra norm has idele norm at least `c` form a compact subset of `Aˣ`. -/
theorem isCompact_setOf_mem_and_le_ideleNorm_normUnits [Module.Free 𝔸[K] A]
    [Module.Finite 𝔸[K] A] [TopologicalSpace A] [IsModuleTopology 𝔸[K] A] {C : Set A}
    (hC : IsCompact C) {c : ℝ} (hc : 0 < c) :
    IsCompact {u : Aˣ | (u : A) ∈ C ∧ c ≤ ((ideleNorm (Algebra.normUnits 𝔸[K] u) : ℝ≥0) : ℝ)} := by
  classical
  let b := Free.chooseBasis 𝔸[K] A
  convert (isClosedEmbedding_unitsLeftMulMatrix b).isCompact_preimage
    (GeneralLinearGroup.isCompact_setOf_mem_and_le_ideleNorm_det
      (hC.image (Algebra.continuous_leftMulMatrix b)) hc) using 1
  ext u
  simp [(Algebra.leftMulMatrix_injective b).eq_iff]

end NormOne

section RationalPoints

variable {D A : Type*} [Ring D] [Algebra K D] [Ring A] [Algebra 𝔸[K] A]
  [Algebra K A] [IsScalarTower K 𝔸[K] A] {f : D →ₐ[K] A}

/-- **The product formula.** If `A` is the base change of `D` to the adeles, then the units of `D`
have norm one in `A`. -/
theorem unitsMap_mem_normOneUnits (hf : IsBaseChange 𝔸[K] f.toLinearMap) (ξ : Dˣ) :
    Units.map (f : D →* A) ξ ∈ normOneUnits K A := by
  by_cases h : ∃ s : Finset A, Nonempty (Basis s 𝔸[K] A)
  swap
  · exact mem_normOneUnits_of_not_exists_basis h _
  obtain ⟨s, ⟨c⟩⟩ := h
  have : FiniteDimensional K D := by
    let b := Basis.ofVectorSpace K D
    have : Module.Finite 𝔸[K] A := .of_basis c
    have := Module.Finite.finite_basis (hf.basis b)
    exact .of_basis b
  rw [mem_normOneUnits_iff, ← ideleNorm_unitEmbedding (Algebra.normUnits K ξ)]
  let b := finBasis K D
  refine congrArg ideleNorm (Units.ext ?_)
  rw [IdeleGroup.val_unitEmbedding_apply, Algebra.coe_normUnits, Algebra.coe_normUnits]
  exact (b.map_norm_eq_norm (hf.basis b) (algebraMap K 𝔸[K]) f.toRingHom
    (fun r ↦ (f.commutes r).trans (IsScalarTower.algebraMap_apply K 𝔸[K] A r))
    (hf.basis_apply b) (ξ : D)).symm

variable [FiniteDimensional K D] [TopologicalSpace A] [IsModuleTopology 𝔸[K] A]

/-- If `A` is the base change to the adeles of a finite-dimensional `K`-algebra `D`, then the units
of `D` form a discrete subgroup of `Aˣ`. -/
theorem discreteTopology_range_unitsMap (hf : IsBaseChange 𝔸[K] f.toLinearMap) :
    DiscreteTopology (Units.map (f : D →* A)).range := by
  let b := hf.basis (finBasis K D)
  have : Module.Finite 𝔸[K] A := .of_basis b
  have := IsModuleTopology.isTopologicalRing 𝔸[K] A
  have := ModuleTopology.t2Space b
  have := ModuleTopology.locallyCompactSpace b
  obtain ⟨U, hU, hU1⟩ := exists_compact_mem_nhds (1 : Aˣ)
  exact (Units.map (f : D →* A)).discreteTopology_range_of_finite_preimage hU1
    (((finite_setOf_apply_mem_of_isCompact hf (hU.image Units.continuous_val)).preimage
      Units.val_injective.injOn).subset fun ξ hξ ↦ ⟨_, hξ, rfl⟩)

end RationalPoints

end TauCeti.GlobalNumberFields

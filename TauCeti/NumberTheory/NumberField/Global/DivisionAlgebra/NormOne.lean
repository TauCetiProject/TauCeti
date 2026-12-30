/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.RingTheory.NormTrace.Evaluation
import TauCeti.Topology.Algebra.Algebra.Norm.Basic
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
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
* `TauCeti.GlobalNumberFields.range_unitsMap_algebraMap_sup_normOneUnits`: `𝔸[K]ˣ A¹ = Aˣ`.
* `TauCeti.GlobalNumberFields.unitsMap_mem_normOneUnits`: the product formula, `Dˣ ≤ A¹`.
* `TauCeti.GlobalNumberFields.finite_setOf_apply_mem_of_isCompact`: `D` meets a compact subset of
  `A` in a finite set.
* `TauCeti.GlobalNumberFields.discreteTopology_range_unitsMap`: `Dˣ` is discrete in `Aˣ`.

## References

* A. Weil, *Basic Number Theory*, 3rd ed., Springer (1974), Chapter IV, §3.
-/

public section

open Module NumberField
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

section NormOne

variable (K) (A : Type*) [Ring A] [Algebra 𝔸[K] A]

/-- The units of an `𝔸[K]`-algebra `A` whose algebra norm is an idele of norm `1`. -/
noncomputable def normOneUnits : Subgroup Aˣ :=
  (ideleNorm.comp (Units.map (Algebra.norm 𝔸[K] : A →* 𝔸[K]))).ker

variable {K A}

/-- A unit lies in `normOneUnits K A` exactly when its algebra norm has idele norm `1`. -/
@[simp]
theorem mem_normOneUnits_iff {g : Aˣ} :
    g ∈ normOneUnits K A ↔ ideleNorm (Units.map (Algebra.norm 𝔸[K] : A →* 𝔸[K]) g) = 1 := by
  rw [normOneUnits, MonoidHom.mem_ker, MonoidHom.comp_apply]

/-- If `A` has no finite basis over the adeles, then its algebra norm is trivial, so every unit has
norm one. -/
theorem mem_normOneUnits_of_not_exists_basis (h : ¬∃ s : Finset A, Nonempty (Basis s 𝔸[K] A))
    (g : Aˣ) : g ∈ normOneUnits K A := by
  rw [mem_normOneUnits_iff, show Units.map (Algebra.norm 𝔸[K] : A →* 𝔸[K]) g = 1 from
    Units.ext (Algebra.norm_eq_one_of_not_exists_basis _ h _), map_one]

variable (K A)

/-- The units of norm one form a normal subgroup. -/
instance normal_normOneUnits : (normOneUnits K A).Normal :=
  MonoidHom.normal_ker _

/-- The units of norm one form a closed subgroup, for the module topology. -/
theorem isClosed_normOneUnits [TopologicalSpace A] [IsModuleTopology 𝔸[K] A] :
    IsClosed (normOneUnits K A : Set Aˣ) :=
  isClosed_singleton.preimage <|
    continuous_ideleNorm.comp (Units.continuous_map (continuous_algebraNorm 𝔸[K] A))

/-- **Scaling into norm one.** Every unit is the product of a scalar unit and a unit of norm
one. -/
theorem range_unitsMap_algebraMap_sup_normOneUnits :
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
  set c := ideleNorm (Units.map (Algebra.norm 𝔸[K] : A →* 𝔸[K]) g) with hc
  obtain ⟨z, hz⟩ := ideleNorm_surjective (K := K)
    (Units.mk0 (c.val ^ (Fintype.card s : ℝ)⁻¹) (NNReal.rpow_pos c.ne_zero.bot_lt).ne')
  have hz' : ideleNorm (Units.map (Algebra.norm 𝔸[K] : A →* 𝔸[K])
      (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A) z)) = c := by
    rw [show Units.map (Algebra.norm 𝔸[K] : A →* 𝔸[K])
        (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A) z) = z ^ Fintype.card s from
      Units.ext (by simp [Algebra.norm_algebraMap_of_basis b]), map_pow, hz]
    exact Units.ext (NNReal.rpow_inv_natCast_pow _ hs)
  rw [← mul_inv_cancel_left (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A) z) g]
  refine Subgroup.mul_mem_sup ⟨z, rfl⟩ (mem_normOneUnits_iff.2 ?_)
  rw [map_mul, map_mul, map_inv, map_inv, hz', ← hc, inv_mul_cancel]

/-- The scalars of norm one are central in the units of norm one. -/
theorem subgroupOf_range_unitsMap_algebraMap_le_center :
    (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A)).range.subgroupOf (normOneUnits K A) ≤
      Subgroup.center (normOneUnits K A) := by
  rintro ⟨_, _⟩ ⟨z, rfl⟩
  refine Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext (Units.ext ?_)
  exact (Algebra.commutes (z : 𝔸[K]) ((g : Aˣ) : A)).symm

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
  rw [mem_normOneUnits_iff, ← ideleNorm_unitEmbedding (Units.map (Algebra.norm K : D →* K) ξ)]
  let b := finBasis K D
  refine congrArg ideleNorm (Units.ext ?_)
  exact (b.map_norm_eq_norm (hf.basis b) (algebraMap K 𝔸[K]) f.toRingHom
    (fun r ↦ (f.commutes r).trans (IsScalarTower.algebraMap_apply K 𝔸[K] A r))
    (hf.basis_apply b) (ξ : D)).symm

variable [FiniteDimensional K D] [TopologicalSpace A] [IsModuleTopology 𝔸[K] A]

/-- If `A` is the base change of `D` to the adeles, then a compact subset of `A` contains the image
of only finitely many elements of `D`. -/
theorem finite_setOf_apply_mem_of_isCompact (hf : IsBaseChange 𝔸[K] f.toLinearMap) {s : Set A}
    (hs : IsCompact s) : {d : D | f d ∈ s}.Finite := by
  let b := finBasis K D
  have := IsModuleTopology.toContinuousAdd 𝔸[K] A
  let e := ModuleTopology.equivFunHomeomorph (hf.basis b)
  refine ((finite_setOf_comp_mem_of_isCompact (hs.image e.continuous)).preimage
    b.equivFun.injective.injOn).subset fun d hd ↦ ⟨_, hd, funext fun i ↦ ?_⟩
  simpa [e] using hf.basis_repr_comp_apply b d i

/-- If `A` is the base change of `D` to the adeles, then the units of `D` form a discrete subgroup
of `Aˣ`. -/
theorem discreteTopology_range_unitsMap (hf : IsBaseChange 𝔸[K] f.toLinearMap) :
    DiscreteTopology (Units.map (f : D →* A)).range := by
  let b := hf.basis (finBasis K D)
  have : Module.Finite 𝔸[K] A := .of_basis b
  have := IsModuleTopology.isTopologicalRing 𝔸[K] A
  have := ModuleTopology.t2Space b
  have := ModuleTopology.locallyCompactSpace b
  obtain ⟨U, hU, hU1⟩ := exists_compact_mem_nhds (1 : Aˣ)
  refine ((Units.map (f : D →* A)).range.discreteTopology_iff_finite_inter_of_isCompact hU hU1).2 ?_
  refine (((finite_setOf_apply_mem_of_isCompact hf (hU.image Units.continuous_val)).preimage
    Units.val_injective.injOn).image (Units.map (f : D →* A))).subset ?_
  rintro _ ⟨⟨ξ, rfl⟩, hξ⟩
  exact ⟨ξ, ⟨_, hξ, rfl⟩, rfl⟩

end RationalPoints

end TauCeti.GlobalNumberFields

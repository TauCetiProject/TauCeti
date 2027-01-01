/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.LocalField.Uniformizer
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.NumberTheory.LocalField.Units.Shell
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar

/-!
# Powers of a scalar uniformizer in the general linear group

Let `F` be a nonarchimedean local field and `ϖ` a uniformizer. The powers of the scalar matrix `ϖ`
form a discrete central subgroup of `GL_n(F)`, on which the valuation of the determinant is `n`
times the exponent. A set which is stable under this subgroup, and on which the elements with
determinant of a given valuation form a compact set, is compact modulo the subgroup, since a power
of `ϖ` moves the valuation of the determinant into `[0, n)`.

For the same reason the open subgroup of the matrices whose determinant is a unit, which meets the
centre in the compact group of the scalar matrices with entries in `𝒪[F]ˣ`, generates together with
the powers of `ϖ` a subgroup of finite index.

## Main definitions

* `TauCeti.unitDetSubgroup`: the subgroup of the matrices whose determinant is a unit of the ring of
  integers.

## Main results

* `TauCeti.normalizedValuation_det_scalar_zpow`: the valuation of the determinant of a power of the
  scalar matrix `ϖ`.
* `TauCeti.discreteTopology_zpowers_scalar`: the powers of the scalar matrix `ϖ` form a discrete
  subgroup.
* `TauCeti.exists_isCompact_subset_zpowers_scalar_mul`: compactness modulo this subgroup.
* `TauCeti.isOpen_unitDetSubgroup`, `TauCeti.isCompact_unitDetSubgroup_inf_center`,
  `TauCeti.finiteIndex_unitDetSubgroup_sup_center`: the subgroup of the matrices whose determinant
  is a unit is open, meets the centre in a compact subgroup, and has finite index modulo the centre.
* `TauCeti.finiteIndex_unitDetSubgroup_sup_zpowers_scalar`: it has finite index already modulo the
  powers of the scalar matrix `ϖ`.
-/

public section

open Matrix ValuativeRel
open Matrix.GeneralLinearGroup (scalar det)

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ϖ : Fˣ}

/-- The determinant of the `k`-th power of the scalar matrix `ϖ` in `GL_n(F)` has valuation
`n k`. -/
theorem normalizedValuation_det_scalar_zpow (hϖ : IsUniformizer F ϖ) (k : ℤ) :
    normalizedValuation F (det (scalar ι ϖ ^ k)) = .ofAdd (Fintype.card ι * k) := by
  rw [map_zpow, map_zpow, GeneralLinearGroup.det_scalar, map_pow, (isUniformizer_def ϖ).1 hϖ,
    ← ofAdd_nsmul, ← ofAdd_zsmul]
  simp [mul_comm]

variable (ι) in
/-- The powers of the scalar matrix `ϖ` form a discrete subgroup of `GL_n(F)`. -/
theorem discreteTopology_zpowers_scalar (hϖ : IsUniformizer F ϖ) :
    DiscreteTopology (Subgroup.zpowers (scalar ι ϖ)) := by
  cases isEmpty_or_nonempty ι
  · infer_instance
  refine .of_continuous_injective
    (f := fun g : Subgroup.zpowers (scalar ι ϖ) ↦ normalizedValuation F (det g.val))
    ((TauCeti.continuous_normalizedValuation F).comp
      (GeneralLinearGroup.continuous_det.comp continuous_subtypeVal)) ?_
  rintro ⟨_, k, rfl⟩ ⟨_, l, rfl⟩ h
  have h' : k = l := by
    simpa only [normalizedValuation_det_scalar_zpow hϖ, EmbeddingLike.apply_eq_iff_eq,
      mul_eq_mul_left_iff, Nat.cast_eq_zero, Fintype.card_ne_zero, or_false] using h
  simp [h']

open scoped Pointwise in
/-- **Compactness modulo the powers of a scalar uniformizer.** Let `S` be a set of elements of
`GL_n(F)`, stable under multiplication by the powers of the scalar matrix `ϖ`, whose elements with
determinant of a given valuation form a compact set. Then `S` is contained in the product of the
powers of the scalar matrix `ϖ` with a compact subset of `S`. -/
theorem exists_isCompact_subset_zpowers_scalar_mul (hϖ : IsUniformizer F ϖ) {S : Set (GL ι F)}
    (hS : ∀ a ∈ Subgroup.zpowers (scalar ι ϖ), ∀ g ∈ S, a * g ∈ S)
    (hSc : ∀ n : ℤ, IsCompact {g | g ∈ S ∧ normalizedValuation F (det g) = .ofAdd n}) :
    ∃ C ⊆ S, IsCompact C ∧ S ⊆ (Subgroup.zpowers (scalar ι ϖ) : Set (GL ι F)) * C := by
  cases isEmpty_or_nonempty ι
  · exact ⟨S, subset_rfl, S.toFinite.isCompact, Set.subset_mul_right _ (one_mem _)⟩
  -- Up to a power of `ϖ`, the determinant has valuation in `[0, n)`.
  refine ⟨⋃ i ∈ Set.Ico (0 : ℤ) (Fintype.card ι),
    {g | g ∈ S ∧ normalizedValuation F (det g) = .ofAdd i}, Set.iUnion₂_subset fun _ _ _ ↦ And.left,
    (Set.finite_Ico _ _).isCompact_biUnion fun i _ ↦ hSc i, fun g hg ↦ ?_⟩
  have hn : (0 : ℤ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set m := (normalizedValuation F (det g)).toAdd with hm
  refine ⟨scalar ι ϖ ^ (m / Fintype.card ι), zpow_mem (Subgroup.mem_zpowers _) _,
    (scalar ι ϖ ^ (m / Fintype.card ι))⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
  refine Set.mem_biUnion (x := m % Fintype.card ι)
    ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
    ⟨hS _ (inv_mem (zpow_mem (Subgroup.mem_zpowers _) _)) g hg, ?_⟩
  apply Multiplicative.toAdd.injective
  simp only [map_mul, map_inv, normalizedValuation_det_scalar_zpow hϖ, toAdd_mul, toAdd_inv,
    toAdd_ofAdd, Int.emod_def, ← hm]
  ring

variable (F ι) in
/-- The subgroup of the elements of `GL_n(F)` whose determinant is a unit of the ring of integers.
This is the kernel of the valuation of the determinant. -/
noncomputable def unitDetSubgroup : Subgroup (GL ι F) :=
  ((normalizedValuation F).comp det).ker

variable (F ι) in
/-- `unitDetSubgroup F ι` is the kernel of the valuation of the determinant. -/
theorem unitDetSubgroup_def : unitDetSubgroup F ι = ((normalizedValuation F).comp det).ker :=
  (rfl)

@[simp]
theorem mem_unitDetSubgroup {g : GL ι F} :
    g ∈ unitDetSubgroup F ι ↔ normalizedValuation F (det g) = 1 :=
  (Iff.rfl)

instance normal_unitDetSubgroup : (unitDetSubgroup F ι).Normal :=
  MonoidHom.normal_ker _

/-- The quotient of `GL_n(F)` by the subgroup of the elements whose determinant is a unit is
commutative, as it embeds into `ℤ`. -/
instance isMulCommutative_quotient_unitDetSubgroup :
    IsMulCommutative (GL ι F ⧸ unitDetSubgroup F ι) :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le.2
    (Group.Abelianization.commutator_le_ker _)

variable (F ι) in
/-- The elements of `GL_n(F)` whose determinant is a unit form an open subgroup. -/
theorem isOpen_unitDetSubgroup : IsOpen (unitDetSubgroup F ι : Set (GL ι F)) := by
  rw [unitDetSubgroup_def, MonoidHom.coe_ker]
  exact (isOpen_discrete {1}).preimage
    ((continuous_normalizedValuation F).comp GeneralLinearGroup.continuous_det)

variable (F ι) in
/-- The scalar matrices in `GL_n(F)` whose determinant is a unit form a compact subgroup. -/
theorem isCompact_unitDetSubgroup_inf_center :
    IsCompact ((unitDetSubgroup F ι ⊓ Subgroup.center (GL ι F) : Subgroup (GL ι F)) :
      Set (GL ι F)) := by
  cases isEmpty_or_nonempty ι
  · exact (Set.toFinite _).isCompact
  convert (isCompact_valuationShell (K := F) 0).image
    (GeneralLinearGroup.continuous_scalar (n := ι)) using 1
  ext g
  simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
    GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range, Set.mem_image,
    mem_valuationShell, mem_unitDetSubgroup]
  constructor
  · rintro ⟨h, a, rfl⟩
    exact ⟨a, by simpa [← toAdd_eq_zero] using h, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨by simp [← toAdd_eq_zero, ha], a, rfl⟩

/-- The elements of `GL_n(F)` whose determinant is a unit generate together with the powers of the
scalar matrix `ϖ` a subgroup of finite index, since this matrix moves the valuation of the
determinant by `n`. -/
theorem finiteIndex_unitDetSubgroup_sup_zpowers_scalar (hϖ : IsUniformizer F ϖ) :
    (unitDetSubgroup F ι ⊔ Subgroup.zpowers (scalar ι ϖ)).FiniteIndex := by
  cases isEmpty_or_nonempty ι
  · infer_instance
  let φ : GL ι F →* Multiplicative (ZMod (Fintype.card ι)) :=
    (normalizedValuationMod F (Fintype.card ι)).toMultiplicativeRight.comp det
  refine Subgroup.finiteIndex_of_le (H := φ.ker) fun g hg ↦ ?_
  have h0 : ((normalizedValuation F (det g)).toAdd : ZMod (Fintype.card ι)) = 0 := by
    simpa [φ, MonoidHom.mem_ker, ← toAdd_eq_zero] using hg
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
  refine Subgroup.mem_sup_of_normal_left.2
    ⟨g * (scalar ι ϖ ^ m)⁻¹, ?_, scalar ι ϖ ^ m, zpow_mem (Subgroup.mem_zpowers _) m, by simp⟩
  rw [mem_unitDetSubgroup, map_mul, map_mul, map_inv, map_inv,
    normalizedValuation_det_scalar_zpow hϖ, ← hm]
  simp

/-- The elements of `GL_n(F)` whose determinant is a unit generate together with the centre a
subgroup of finite index. -/
instance finiteIndex_unitDetSubgroup_sup_center :
    (unitDetSubgroup F ι ⊔ Subgroup.center (GL ι F)).FiniteIndex := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have := finiteIndex_unitDetSubgroup_sup_zpowers_scalar (ι := ι) hϖ
  exact Subgroup.finiteIndex_of_le (H := unitDetSubgroup F ι ⊔ Subgroup.zpowers (scalar ι ϖ))
    (sup_le_sup_left (Subgroup.zpowers_le.2 (scalar_mem_center ϖ)) _)

end TauCeti

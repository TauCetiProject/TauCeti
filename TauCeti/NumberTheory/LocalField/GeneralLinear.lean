/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.KottwitzInvariant
public import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.LocalField.Units.Decomposition

/-!
# The valuation of the determinant on the general linear group of a local field

Let `F` be a nonarchimedean local field and `ϖ` a uniformizer. The kernel of the Kottwitz
homomorphism of `GL_n(F)` consists of the matrices whose determinant has valuation zero.

The powers of the scalar matrix `ϖ` form a discrete central subgroup of `GL_n(F)`, on which the
valuation of the determinant is `n` times the exponent. A set which is stable under this subgroup,
and on which the elements with determinant of a given valuation form a compact set, is compact
modulo the subgroup, since a power of `ϖ` moves the valuation of the determinant into `[0, n)`.

## Main results

* `TauCeti.mem_ker_kottwitzHom_discreteNormalization_iff`: the kernel of the Kottwitz homomorphism
  in terms of the normalized valuation.
* `TauCeti.normalizedValuation_det_scalar_zpow`: the valuation of the determinant of a power of the
  scalar matrix `ϖ`.
* `TauCeti.discreteTopology_zpowers_scalar`: the powers of the scalar matrix `ϖ` form a discrete
  subgroup.
* `TauCeti.exists_isCompact_subset_zpowers_scalar_mul`: compactness modulo this subgroup.
-/

public section

open Matrix ValuativeRel
open Matrix.GeneralLinearGroup (scalar det)

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ϖ : Fˣ}

/-- A matrix lies in the kernel of the Kottwitz homomorphism for the normalization of the valuation
of `F` if and only if the normalized valuation of its determinant is trivial. -/
theorem mem_ker_kottwitzHom_discreteNormalization_iff {g : GL ι F} :
    g ∈ (GeneralLinearGroup.kottwitzHom (valuation F).discreteNormalization).ker ↔
      normalizedValuation F (det g) = 1 := by
  rw [GeneralLinearGroup.mem_ker_kottwitzHom_iff, ← GeneralLinearGroup.val_det_apply,
    ← toAdd_normalizedValuation_eq_ord, toAdd_eq_zero]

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

end TauCeti

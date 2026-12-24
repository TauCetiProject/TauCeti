/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.AdjointGroup
public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Topology.Algebra.Lie.Automorphism
import TauCeti.Algebra.Lie.CartanInvolution.Conjugacy
import TauCeti.Geometry.Lie.AutomorphismGroup
import TauCeti.Topology.Algebra.QuadraticForm.OrthogonalGroup.Real

/-!
# The adjoint group and a Cartan involution

Let `L` be a finite-dimensional real or complex Lie algebra with adjoint group `Int(L)`
(`LieAlgebra.adjointGroup`), and `θ` an automorphism of `L`. Conjugation `φ ↦ θ φ θ⁻¹` is an
automorphism of `Int(L)` (`LieEquiv.adjointGroupCongr`), and an involution when `θ` is. Its fixed
group is denoted `K_θ` (`LieEquiv.adjointFixedSubgroup`): the inner automorphisms commuting with
`θ`. If the centre of `L` is trivial, the one-parameter groups `t ↦ e^{t ad X}` inside `K_θ` are
those with `X` in the fixed subalgebra `𝔨` of `θ`.

Now let `θ` be a Cartan involution of a real Lie algebra. Automorphisms commuting with `θ` are
orthogonal for the inner product `B_θ(x, y) = -B(x, θ y)`, so they form a compact group; as `Int(L)`
is closed in the automorphism group, `K_θ` is compact. The `B_θ`-adjoint of an automorphism `φ` is
`θ φ⁻¹ θ⁻¹`, so `Int(L)` is stable under it. Any two Cartan involutions are conjugate by an element
of `Int(L)`.

## Main definitions

* `LieEquiv.adjointFixedSubgroup`: the subgroup `K_θ` of `Int(L)` fixed by conjugation by `θ`.

## Main results

* `LieEquiv.adjointGroupCongr_apply_eq_self_iff`: `K_θ` consists of the fixed points in `Int(L)` of
  the automorphism `φ ↦ θ φ θ⁻¹`.
* `LieEquiv.map_conj_adjointFixedSubgroup`: `e K_θ e⁻¹ = K_{e θ e⁻¹}` for an isomorphism `e`.
* `LieEquiv.forall_normedExp_smul_ad_mem_adjointFixedSubgroup_iff`: if the centre of `L` is trivial,
  `e^{t ad X} ∈ K_θ` for all `t` exactly when `X ∈ 𝔨`.
* `LieEquiv.exists_mem_adjointGroup_isAdjointPair_twistedKillingForm`: the adjoint group is stable
  under `B_θ`-adjoints.
* `LieEquiv.IsCartanInvolution.isCompact_centralizer`: the automorphisms commuting with a Cartan
  involution form a compact group.
* `LieEquiv.IsCartanInvolution.isCompact_adjointFixedSubgroup`: `K_θ` is compact.
* `LieAlgebra.isCompact_adjointGroup_of_killingForm_neg`: the adjoint group of a Lie algebra with
  negative definite Killing form (a compact semisimple Lie algebra) is compact.
* `LieEquiv.IsCartanInvolution.exists_mem_adjointGroup_conj_eq`: any two Cartan involutions are
  conjugate under `Int(L)`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §2.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter III, §7.
-/

public section

open LieAlgebra Module

/-! ### Adjoints for the twisted Killing form -/

/-- **The adjoint group is stable under adjoints** for the twisted Killing form `B_θ` of an
automorphism `θ`. -/
theorem LieEquiv.exists_mem_adjointGroup_isAdjointPair_twistedKillingForm {𝕜 L : Type*} [RCLike 𝕜]
    [LieRing L] [LieAlgebra 𝕜 L] [FiniteDimensional 𝕜 L] (θ : L ≃ₗ⁅𝕜⁆ L) {φ : L ≃ₗ⁅𝕜⁆ L}
    (hφ : φ ∈ adjointGroup 𝕜 L) :
    ∃ ψ ∈ adjointGroup 𝕜 L,
      LinearMap.IsAdjointPair θ.twistedKillingForm θ.twistedKillingForm φ ψ :=
  ⟨θ.symm.conj φ.symm,
    θ.symm.conj_mem_adjointGroup_iff.mpr (by simpa only [LieEquiv.inv_eq_symm] using inv_mem hφ),
    θ.isAdjointPair_twistedKillingForm φ⟩

namespace LieEquiv

/-! ### The fixed group `K_θ` -/

section RCLike

variable {𝕜 L : Type*} [RCLike 𝕜] [LieRing L] [LieAlgebra 𝕜 L] [FiniteDimensional 𝕜 L]

/-- The subgroup `K_θ` of the adjoint group fixed by conjugation `φ ↦ θ φ θ⁻¹` by an automorphism
`θ`: the inner automorphisms commuting with `θ`. For a Cartan involution `θ` it is compact
(`LieEquiv.IsCartanInvolution.isCompact_adjointFixedSubgroup`). -/
noncomputable def adjointFixedSubgroup (θ : L ≃ₗ⁅𝕜⁆ L) : Subgroup (L ≃ₗ⁅𝕜⁆ L) :=
  adjointGroup 𝕜 L ⊓ Subgroup.centralizer {θ}

theorem adjointFixedSubgroup_def (θ : L ≃ₗ⁅𝕜⁆ L) :
    θ.adjointFixedSubgroup = adjointGroup 𝕜 L ⊓ Subgroup.centralizer {θ} :=
  (rfl)

variable {θ k : L ≃ₗ⁅𝕜⁆ L}

/-- `K_θ` consists of the elements of the adjoint group fixed by conjugation by `θ`. -/
theorem mem_adjointFixedSubgroup :
    k ∈ θ.adjointFixedSubgroup ↔ k ∈ adjointGroup 𝕜 L ∧ θ.conj k = k := by
  rw [adjointFixedSubgroup_def, Subgroup.mem_inf, mem_centralizer_singleton_iff_conj_eq]

/-- **`K_θ` is the group of fixed points of the automorphism `φ ↦ θ φ θ⁻¹` of `Int(L)`.** -/
@[simp]
theorem adjointGroupCongr_apply_eq_self_iff {φ : adjointGroup 𝕜 L} :
    θ.adjointGroupCongr φ = φ ↔ (φ : L ≃ₗ⁅𝕜⁆ L) ∈ θ.adjointFixedSubgroup := by
  simp [mem_adjointFixedSubgroup, Subtype.ext_iff]

theorem adjointFixedSubgroup_le : θ.adjointFixedSubgroup ≤ adjointGroup 𝕜 L :=
  inf_le_left

/-- The elements of `K_θ` commute with `θ`. -/
theorem adjointFixedSubgroup_le_centralizer :
    θ.adjointFixedSubgroup ≤ Subgroup.centralizer {θ} :=
  inf_le_right

/-- For the identity automorphism, `K_θ` is the whole adjoint group. -/
@[simp]
theorem adjointFixedSubgroup_refl :
    (LieEquiv.refl : L ≃ₗ⁅𝕜⁆ L).adjointFixedSubgroup = adjointGroup 𝕜 L := by
  ext k
  simp [mem_adjointFixedSubgroup]

/-- An isomorphism `e` carries `K_θ` onto the group `K_{e θ e⁻¹}`. -/
theorem map_conj_adjointFixedSubgroup {L' : Type*} [LieRing L'] [LieAlgebra 𝕜 L']
    [FiniteDimensional 𝕜 L'] (e : L ≃ₗ⁅𝕜⁆ L') (θ : L ≃ₗ⁅𝕜⁆ L) :
    θ.adjointFixedSubgroup.map e.conj.toMonoidHom = (e.conj θ).adjointFixedSubgroup := by
  ext φ
  obtain ⟨k, rfl⟩ := e.conj.surjective φ
  have h : (e.conj θ).conj (e.conj k) = e.conj (θ.conj k) := by
    simp only [conj_eq_mul_mul_inv (e.conj θ), conj_eq_mul_mul_inv θ, map_mul, map_inv]
  refine (Subgroup.mem_map_iff_mem e.conj.injective).trans ?_
  rw [mem_adjointFixedSubgroup, mem_adjointFixedSubgroup, LieEquiv.conj_mem_adjointGroup_iff, h,
    e.conj.injective.eq_iff]

/-- For `X` in the fixed subalgebra `𝔨` of `θ`, the exponential `e^{ad X}` lies in `K_θ`. -/
theorem normedExp_ad_mem_adjointFixedSubgroup {X : L} (hX : X ∈ θ.toLieHom.fixedSubalgebra) :
    (LieDerivation.ad 𝕜 L X).normedExp ∈ θ.adjointFixedSubgroup := by
  have h : θ X = X := by simpa using hX
  simp [mem_adjointFixedSubgroup, h]

/-- **The one-parameter groups `t ↦ e^{t ad X}` in `K_θ` are those with `X ∈ 𝔨`**: if the centre of
`L` is trivial, `e^{t ad X}` lies in `K_θ` for all `t` exactly when `X` is in the fixed subalgebra
`𝔨` of `θ`. -/
theorem forall_normedExp_smul_ad_mem_adjointFixedSubgroup_iff (hL : center 𝕜 L = ⊥) {X : L} :
    (∀ t : 𝕜, (t • LieDerivation.ad 𝕜 L X).normedExp ∈ θ.adjointFixedSubgroup) ↔
      X ∈ θ.toLieHom.fixedSubalgebra := by
  refine ⟨fun h ↦ ?_, fun hX t ↦ ?_⟩
  · have had : LieDerivation.ad 𝕜 L (θ X) = LieDerivation.ad 𝕜 L X :=
      LieDerivation.eq_of_forall_normedExp_smul_eq fun t ↦ by
        simpa [← map_smul] using (mem_adjointFixedSubgroup.mp (h t)).2
    simpa using LieDerivation.injective_ad_of_center_eq_bot hL had
  · rw [← map_smul]
    exact normedExp_ad_mem_adjointFixedSubgroup (SMulMemClass.smul_mem t hX)

end RCLike

namespace IsCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {θ θ' : L ≃ₗ⁅ℝ⁆ L}

/-! ### Compactness -/

omit [FiniteDimensional ℝ L] in
/-- **The automorphisms commuting with a Cartan involution form a compact group**: they are
orthogonal for the inner product `B_θ`. -/
theorem isCompact_centralizer (hθ : θ.IsCartanInvolution) :
    IsCompact (Subgroup.centralizer {θ} : Set (L ≃ₗ⁅ℝ⁆ L)) := by
  have := hθ.finiteDimensional
  have hO := (QuadraticForm.isCompact_orthogonalGroup_iff_posDef_or_negDef
    θ.twistedKillingForm.toQuadraticMap).mpr (.inl hθ.posDef_twistedKillingForm)
  refine ((TauCeti.isClosedEmbedding_toLinearEquivMonoidHom ℝ L).isCompact_preimage
    hO).of_isClosed_subset (Set.isClosed_centralizer {θ}) fun k hk ↦ ?_
  refine TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun x ↦ ?_
  simpa using twistedKillingForm_map_map_of_commute (apply_comm_of_mem_centralizer hk) x x

/-- **The group `K_θ` of a Cartan involution is compact.** -/
theorem isCompact_adjointFixedSubgroup (hθ : θ.IsCartanInvolution) :
    IsCompact (θ.adjointFixedSubgroup : Set (L ≃ₗ⁅ℝ⁆ L)) := by
  have := hθ.isKilling
  rw [adjointFixedSubgroup_def, Subgroup.coe_inf]
  exact hθ.isCompact_centralizer.inter_left (isClosed_adjointGroup L)

/-! ### Conjugacy of Cartan involutions -/

/-- **Any two Cartan involutions are conjugate under the adjoint group.** -/
theorem exists_mem_adjointGroup_conj_eq (hθ : θ.IsCartanInvolution)
    (hθ' : θ'.IsCartanInvolution) : ∃ φ ∈ adjointGroup ℝ L, φ.conj θ = θ' := by
  obtain ⟨Z, -, hZ⟩ := hθ.exists_conj_normedExp_ad_eq hθ'
  exact ⟨_, normedExp_ad_mem_adjointGroup Z, hZ⟩

end IsCartanInvolution

end LieEquiv

/-- **The adjoint group of a Lie algebra with negative definite Killing form** (a compact semisimple
Lie algebra) **is compact**: the identity is a Cartan involution and `Int(L)` is its group `K_θ`. -/
theorem LieAlgebra.isCompact_adjointGroup_of_killingForm_neg {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (h : ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0) :
    IsCompact (adjointGroup ℝ L : Set (L ≃ₗ⁅ℝ⁆ L)) := by
  have hθ := LieEquiv.IsCartanInvolution.one_iff_killingForm_neg.mpr h
  rw [LieEquiv.one_eq_refl] at hθ
  simpa using hθ.isCompact_adjointFixedSubgroup

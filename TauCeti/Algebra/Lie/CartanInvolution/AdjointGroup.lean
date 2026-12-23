/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.Algebra.Lie.AdjointAction.AdjointGroup
public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Topology.Algebra.Lie.Automorphism
import TauCeti.Algebra.Lie.CartanInvolution.Conjugacy
import TauCeti.Geometry.Lie.Adjoint.AdjointGroup
import TauCeti.Topology.Algebra.QuadraticForm.OrthogonalGroup.Real

/-!
# The adjoint group and a Cartan involution

Let `L` be a finite-dimensional real or complex Lie algebra with adjoint group `Int(L)`
(`LieAlgebra.adjointGroup`), and `θ` an automorphism of `L`. Conjugation `φ ↦ θ φ θ⁻¹` preserves
`Int(L)`. Its fixed group is denoted `K_θ` (`LieEquiv.adjointFixedSubgroup`): the inner
automorphisms commuting with `θ`. If the centre of `L` is trivial, the one-parameter groups
`t ↦ e^{t ad X}` inside `K_θ` are those with `X` in the fixed subalgebra `𝔨` of `θ`, so the Lie
algebra of `K_θ` is `ad 𝔨`.

Now let `θ` be a Cartan involution of a real Lie algebra. Automorphisms commuting with `θ` are
orthogonal for the inner product `B_θ(x, y) = -B(x, θ y)`, so they form a compact group; as `Int(L)`
is closed in the automorphism group, `K_θ` is compact. The `B_θ`-adjoint of an automorphism `φ` is
`θ φ⁻¹ θ⁻¹`, so `Int(L)` is stable under it. Any two Cartan involutions are conjugate by an element
of `Int(L)`.

## Main definitions

* `LieEquiv.adjointFixedSubgroup`: the subgroup `K_θ` of `Int(L)` fixed by conjugation by `θ`.

## Main results

* `LieEquiv.map_conj_adjointFixedSubgroup`: `e K_θ e⁻¹ = K_{e θ e⁻¹}` for an isomorphism `e`.
* `LieEquiv.forall_normedExp_smul_ad_mem_adjointFixedSubgroup_iff`: `e^{t ad X} ∈ K_θ` for all `t`
  exactly when `X ∈ 𝔨`.
* `LieEquiv.isAdjointPair_twistedKillingForm`: the `B_θ`-adjoint of `φ` is `θ⁻¹ φ⁻¹ θ`; the
  adjoint group is stable under it (`LieAlgebra.exists_isAdjointPair_mem_adjointGroup`).
* `LieEquiv.IsCartanInvolution.isCompact_centralizer`: the automorphisms commuting with a Cartan
  involution form a compact group.
* `LieEquiv.IsCartanInvolution.isCompact_adjointFixedSubgroup`: `K_θ` is compact.
* `LieAlgebra.isCompact_adjointGroup_of_killingForm_neg`: the adjoint group of a compact Lie algebra
  is compact.
* `LieEquiv.IsCartanInvolution.exists_mem_adjointGroup_conj_eq`: any two Cartan involutions are
  conjugate under `Int(L)`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §2.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter III, §7.
-/

public section

open LieAlgebra Module

/-! ### Adjoints for the twisted Killing form -/

/-- For an automorphism `θ` of a Lie algebra, the adjoint of an automorphism `φ` with respect to the
twisted Killing form `B_θ(x, y) = -B(x, θ y)` is `θ⁻¹ φ⁻¹ θ`. -/
theorem LieEquiv.isAdjointPair_twistedKillingForm {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (θ φ : L ≃ₗ⁅R⁆ L) :
    LinearMap.IsAdjointPair θ.twistedKillingForm θ.twistedKillingForm φ
      (θ.symm.conj φ.symm) := by
  intro x y
  rw [twistedKillingForm_apply, twistedKillingForm_apply, conj_apply, apply_symm_apply, symm_symm,
    ← killingForm_of_equiv_apply φ x, apply_symm_apply]

/-- **The adjoint group is stable under adjoints** for the twisted Killing form `B_θ` of an
automorphism `θ`. -/
theorem LieAlgebra.exists_isAdjointPair_mem_adjointGroup {𝕜 L : Type*} [RCLike 𝕜] [LieRing L]
    [LieAlgebra 𝕜 L] [FiniteDimensional 𝕜 L] (θ : L ≃ₗ⁅𝕜⁆ L) {φ : L ≃ₗ⁅𝕜⁆ L}
    (hφ : φ ∈ adjointGroup 𝕜 L) :
    ∃ ψ ∈ adjointGroup 𝕜 L,
      LinearMap.IsAdjointPair θ.twistedKillingForm θ.twistedKillingForm φ ψ :=
  ⟨_, (conj_mem_adjointGroup_iff θ.symm).mpr (inv_mem hφ), θ.isAdjointPair_twistedKillingForm φ⟩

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
  rw [adjointFixedSubgroup_def, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ LieEquiv.ext fun x ↦ ?_, fun h ↦ LieEquiv.ext fun x ↦ ?_⟩
  · simpa using (DFunLike.congr_fun h (θ.symm x)).symm
  · simpa using (DFunLike.congr_fun h (θ x)).symm

theorem adjointFixedSubgroup_le : θ.adjointFixedSubgroup ≤ adjointGroup 𝕜 L :=
  inf_le_left

/-- The elements of `K_θ` commute with `θ`. -/
theorem apply_comm_of_mem_adjointFixedSubgroup (hk : k ∈ θ.adjointFixedSubgroup) (x : L) :
    θ (k x) = k (θ x) := by
  simpa using DFunLike.congr_fun (mem_adjointFixedSubgroup.mp hk).2 (θ x)

/-- Conjugation by an element of `K_θ` fixes `θ`. -/
theorem conj_eq_of_mem_adjointFixedSubgroup (hk : k ∈ θ.adjointFixedSubgroup) : k.conj θ = θ :=
  LieEquiv.ext fun x ↦ by
    rw [conj_apply, ← apply_comm_of_mem_adjointFixedSubgroup hk, apply_symm_apply]

/-- The elements of `K_θ` preserve the `-1`-eigenspace `𝔭` of `θ`. -/
theorem apply_mem_cartanP_of_mem_adjointFixedSubgroup (hk : k ∈ θ.adjointFixedSubgroup) {x : L}
    (hx : x ∈ θ.cartanP) : k x ∈ θ.cartanP := by
  rw [mem_cartanP, apply_comm_of_mem_adjointFixedSubgroup hk, mem_cartanP.mp hx, map_neg]

/-- For the identity automorphism, `K_θ` is the whole adjoint group. -/
@[simp]
theorem adjointFixedSubgroup_refl :
    (LieEquiv.refl : L ≃ₗ⁅𝕜⁆ L).adjointFixedSubgroup = adjointGroup 𝕜 L := by
  ext k
  have h : (LieEquiv.refl : L ≃ₗ⁅𝕜⁆ L).conj k = k := LieEquiv.ext fun x ↦ by
    simp
  simp [mem_adjointFixedSubgroup, h]

/-- An isomorphism `e` carries `K_θ` onto the group `K_{e θ e⁻¹}`. -/
theorem map_conj_adjointFixedSubgroup {L' : Type*} [LieRing L'] [LieAlgebra 𝕜 L']
    [FiniteDimensional 𝕜 L'] (e : L ≃ₗ⁅𝕜⁆ L') (θ : L ≃ₗ⁅𝕜⁆ L) :
    θ.adjointFixedSubgroup.map e.conj.toMonoidHom = (e.conj θ).adjointFixedSubgroup := by
  ext φ
  obtain ⟨k, rfl⟩ := e.conj.surjective φ
  have h : (e.conj θ).conj (e.conj k) = e.conj (θ.conj k) := LieEquiv.ext fun x ↦ by
    have hx : (e.conj θ).symm x = e (θ.symm (e.symm x)) := by simp [LieEquiv.symm_apply_eq]
    simp [hx]
  refine (Subgroup.mem_map_iff_mem e.conj.injective).trans ?_
  rw [mem_adjointFixedSubgroup, mem_adjointFixedSubgroup, conj_mem_adjointGroup_iff, h,
    e.conj.injective.eq_iff]

/-- For `X` in the fixed subalgebra `𝔨` of `θ`, the exponential `e^{ad X}` lies in `K_θ`. -/
theorem normedExp_ad_mem_adjointFixedSubgroup {X : L} (hX : X ∈ θ.toLieHom.fixedSubalgebra) :
    (LieDerivation.ad 𝕜 L X).normedExp ∈ θ.adjointFixedSubgroup := by
  have h : θ X = X := by simpa using hX
  simp [mem_adjointFixedSubgroup, h]

/-- **The Lie algebra of `K_θ` is `ad 𝔨`**: if the centre of `L` is trivial, the one-parameter group
`t ↦ e^{t ad X}` lies in `K_θ` exactly when `X` is in the fixed subalgebra `𝔨` of `θ`. -/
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

/-- **The automorphisms commuting with a Cartan involution form a compact group**: they are
orthogonal for the inner product `B_θ`. -/
theorem isCompact_centralizer (hθ : θ.IsCartanInvolution) :
    IsCompact (Subgroup.centralizer {θ} : Set (L ≃ₗ⁅ℝ⁆ L)) := by
  have hO := (QuadraticForm.isCompact_orthogonalGroup_iff_posDef_or_negDef
    θ.twistedKillingForm.toQuadraticMap).mpr (.inl hθ.posDef_twistedKillingForm)
  refine ((TauCeti.isClosedEmbedding_toLinearEquivMonoidHom ℝ L).isCompact_preimage
    hO).of_isClosed_subset (Set.isClosed_centralizer {θ}) fun k hk ↦ ?_
  have hkθ (x : L) : θ (k x) = k (θ x) :=
    (DFunLike.congr_fun (Subgroup.mem_centralizer_singleton_iff.mp hk) x).symm
  refine TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun x ↦ ?_
  simpa using twistedKillingForm_map_map_of_commute hkθ x x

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

/-- **The adjoint group of a compact Lie algebra is compact**: if the Killing form is negative
definite, the identity is a Cartan involution and `Int(L)` is its group `K_θ`. -/
theorem LieAlgebra.isCompact_adjointGroup_of_killingForm_neg {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (h : ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0) :
    IsCompact (adjointGroup ℝ L : Set (L ≃ₗ⁅ℝ⁆ L)) := by
  have hθ := LieEquiv.IsCartanInvolution.one_iff_killingForm_neg.mpr h
  rw [LieEquiv.one_eq_refl] at hθ
  simpa using hθ.isCompact_adjointFixedSubgroup

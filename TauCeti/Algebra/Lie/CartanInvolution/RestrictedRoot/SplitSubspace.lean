/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.AdjointGroup
public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
import TauCeti.Algebra.Lie.CartanInvolution.Hyperbolic
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Conjugacy
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RealRank
import TauCeti.Algebra.Lie.CompactRealForm.Commute
import TauCeti.Algebra.Lie.Killing.Basic

/-!
# `ℝ`-split abelian subspaces and the real rank

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, let `𝔞` be a maximal abelian subspace of
its `-1`-eigenspace `𝔭`, and let `Int(𝔤₀)` be the adjoint group. An abelian subspace of `𝔤₀` is
`ℝ`-*split* if `ad H` is diagonalizable over `ℝ` for each of its elements `H`, written
`⨆ c : ℝ, (ad ℝ L H).eigenspace c = ⊤`.

This file shows that `𝔞` is, up to conjugacy, the only maximal `ℝ`-split abelian subspace of `𝔤₀`:
every `ℝ`-split abelian subspace is conjugate into `𝔞`, and the real rank is the largest dimension
of such a subspace. This describes the real rank without mentioning Cartan involutions.

## Main results

* `LieEquiv.IsMaximalAbelianInP.exists_mem_adjointGroup_map_le`: every `ℝ`-split abelian subspace is
  conjugate into `𝔞`.
* `LieEquiv.IsMaximalAbelianInP.maximal_iff_exists_mem_adjointGroup_map_eq`: the maximal `ℝ`-split
  abelian subspaces are exactly the conjugates of `𝔞`.
* `LieAlgebra.finrank_le_realRank_of_iSup_eigenspace_ad_eq_top`,
  `LieAlgebra.isGreatest_realRank`: if the Killing form is nondegenerate, the real rank is the
  largest dimension of an `ℝ`-split abelian subspace.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §5, and Chapter VII, §2.
-/

public section

open LieAlgebra Module

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 𝔟 : Submodule ℝ L}

/-- **Every `ℝ`-split abelian subspace is conjugate into `𝔞`.** Let `𝔞` be a maximal abelian
subspace of the `-1`-eigenspace of a Cartan involution, and `𝔟` an abelian subspace all of whose
elements `H` have `ad H` diagonalizable over `ℝ`. Some element of the adjoint group carries `𝔟` into
`𝔞`. -/
theorem LieEquiv.IsMaximalAbelianInP.exists_mem_adjointGroup_map_le [FiniteDimensional ℝ L]
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution) (hab : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0)
    (hdiag : ∀ H ∈ 𝔟, ⨆ c : ℝ, (ad ℝ L H).eigenspace c = ⊤) :
    ∃ φ ∈ adjointGroup ℝ L, 𝔟.map (φ.toLinearEquiv : L →ₗ[ℝ] L) ≤ 𝔞 := by
  obtain ⟨φ, hφ, hφ𝔟⟩ := hθ.exists_mem_adjointGroup_map_le_cartanP hab hdiag
  obtain ⟨𝔞', hle, h𝔞'⟩ := θ.exists_isMaximalAbelianInP_ge hφ𝔟 (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv, ← map_lie, hab x hx y hy,
      map_zero])
  obtain ⟨k, hk, hk𝔞⟩ := h𝔞'.exists_mem_adjointFixedSubgroup_map_eq hθ h𝔞
  refine ⟨k * φ, mul_mem (adjointFixedSubgroup_le hk) hφ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hk𝔞.le ⟨φ x, hle ⟨x, hx, by simp⟩, by simp⟩

/-- If the Killing form is nondegenerate, then an `ℝ`-split abelian subspace, one all of whose
elements `H` have `ad H` diagonalizable over `ℝ`, has dimension at most the real rank. -/
theorem LieAlgebra.finrank_le_realRank_of_iSup_eigenspace_ad_eq_top [IsKilling ℝ L]
    (hab : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0)
    (hdiag : ∀ H ∈ 𝔟, ⨆ c : ℝ, (ad ℝ L H).eigenspace c = ⊤) : finrank ℝ 𝔟 ≤ realRank L := by
  have : FiniteDimensional ℝ L := TauCeti.finite_of_isKilling
  obtain ⟨θ, hθ⟩ := TauCeti.exists_isCartanInvolution L
  obtain ⟨𝔞, h𝔞⟩ := θ.exists_isMaximalAbelianInP
  obtain ⟨φ, -, hφ⟩ := h𝔞.exists_mem_adjointGroup_map_le hθ hab hdiag
  rw [← h𝔞.finrank_eq_realRank hθ, ← φ.toLinearEquiv.finrank_map_eq 𝔟]
  exact Submodule.finrank_mono hφ

/-- **The real rank is the largest dimension of an `ℝ`-split abelian subspace** if the Killing form
is nondegenerate. Such a subspace is an abelian one all of whose elements `H` have `ad H`
diagonalizable over `ℝ`. -/
theorem LieAlgebra.isGreatest_realRank [IsKilling ℝ L] :
    IsGreatest {n | ∃ 𝔟 : Submodule ℝ L, (∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0) ∧
      (∀ H ∈ 𝔟, ⨆ c : ℝ, (ad ℝ L H).eigenspace c = ⊤) ∧ finrank ℝ 𝔟 = n} (realRank L) := by
  have : FiniteDimensional ℝ L := TauCeti.finite_of_isKilling
  obtain ⟨θ, hθ⟩ := TauCeti.exists_isCartanInvolution L
  obtain ⟨𝔞, h𝔞⟩ := θ.exists_isMaximalAbelianInP
  refine ⟨⟨𝔞, fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy,
    fun _ hH ↦ hθ.iSup_eigenspace_ad_eq_top (h𝔞.le_cartanP hH), h𝔞.finrank_eq_realRank hθ⟩, ?_⟩
  rintro _ ⟨𝔟, hab, hdiag, rfl⟩
  exact finrank_le_realRank_of_iSup_eigenspace_ad_eq_top hab hdiag

/-- **The maximal `ℝ`-split abelian subspaces are the conjugates of `𝔞`.** Let `𝔞` be a maximal
abelian subspace of the `-1`-eigenspace of a Cartan involution. A subspace is maximal among the
abelian subspaces all of whose elements `H` have `ad H` diagonalizable over `ℝ` exactly when it is
the image of `𝔞` under an element of the adjoint group. -/
theorem LieEquiv.IsMaximalAbelianInP.maximal_iff_exists_mem_adjointGroup_map_eq
    [FiniteDimensional ℝ L] (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution) :
    Maximal (fun 𝔟 : Submodule ℝ L ↦ (∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0) ∧
      ∀ H ∈ 𝔟, ⨆ c : ℝ, (ad ℝ L H).eigenspace c = ⊤) 𝔟 ↔
      ∃ φ ∈ adjointGroup ℝ L, 𝔞.map (φ.toLinearEquiv : L →ₗ[ℝ] L) = 𝔟 := by
  have := hθ.isKilling
  have hsplit (φ : L ≃ₗ⁅ℝ⁆ L) :
      (∀ x ∈ 𝔞.map (φ.toLinearEquiv : L →ₗ[ℝ] L), ∀ y ∈ 𝔞.map (φ.toLinearEquiv : L →ₗ[ℝ] L),
        ⁅x, y⁆ = 0) ∧ ∀ H ∈ 𝔞.map (φ.toLinearEquiv : L →ₗ[ℝ] L),
        ⨆ c : ℝ, (ad ℝ L H).eigenspace c = ⊤ := by
    have h := h𝔞.map φ
    exact ⟨fun _ hx _ hy ↦ h.lie_eq_zero hx hy,
      fun _ hH ↦ (hθ.conj φ).iSup_eigenspace_ad_eq_top (h.le_cartanP hH)⟩
  constructor
  · intro h𝔟
    obtain ⟨φ, hφ, hle⟩ := h𝔞.exists_mem_adjointGroup_map_le hθ h𝔟.prop.1 h𝔟.prop.2
    refine ⟨φ⁻¹, inv_mem hφ, (h𝔟.eq_of_le (hsplit φ⁻¹) fun x hx ↦ ?_).symm⟩
    exact ⟨φ x, hle ⟨x, hx, by simp⟩, by simp [LieEquiv.inv_eq_symm]⟩
  · rintro ⟨φ, -, rfl⟩
    refine ⟨hsplit φ, fun 𝔠 h𝔠 hle ↦ (Submodule.eq_of_le_of_finrank_le hle ?_).ge⟩
    rw [φ.toLinearEquiv.finrank_map_eq, h𝔞.finrank_eq_realRank hθ]
    exact finrank_le_realRank_of_iSup_eigenspace_ad_eq_top h𝔠.1 h𝔠.2

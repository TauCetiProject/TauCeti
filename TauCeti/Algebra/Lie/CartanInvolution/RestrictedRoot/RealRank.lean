/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TauCeti.Algebra.Lie.CartanInvolution.Ideal
public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
import TauCeti.Algebra.Lie.CartanInvolution.Conjugacy
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Conjugacy
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RootPairing
import TauCeti.Algebra.Lie.CompactRealForm.Commute
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Submodule.Decomposition
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# The real rank does not depend on choices

The real rank `LieAlgebra.realRank L` of a real Lie algebra `L` is defined as the supremum of
`finrank ℝ 𝔞` over the Cartan involutions `θ` of `L` and the maximal abelian subspaces `𝔞` of their
`-1`-eigenspaces `𝔭`. This file proves that every choice of `θ` and `𝔞` gives the same value
(`LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank`): any two Cartan involutions are conjugate
(`LieEquiv.IsCartanInvolution.exists_conj_normedExp_ad_eq`), and the conjugating automorphism
carries maximal abelian subspaces of `𝔭_θ` to those of `𝔭_θ'`; for one `θ` any two maximal abelian
subspaces of `𝔭` are conjugate (`LieEquiv.IsMaximalAbelianInP.finrank_eq`).

Consequently the real rank is the dimension of the span of the restricted roots, that is the rank
of the restricted root system; it vanishes exactly for the compact Lie algebras; and it is additive
over a decomposition of `L` into ideals, in particular over the simple ideals of `L`. For the last
statement, a maximal abelian subspace `𝔞` of `𝔭` is the direct sum of its intersections with the
ideals, and these are maximal abelian in the `-1`-eigenspaces of the restrictions of `θ`.

## Main results

* `LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank`: `finrank ℝ 𝔞` is the real rank, for every
  Cartan involution `θ` and every maximal abelian subspace `𝔞` of `𝔭`.
* `LieEquiv.IsMaximalAbelianInP.finrank_rootSpan_restrictedRootPairing`: the real rank is the rank
  of the restricted root system.
* `LieAlgebra.realRank_eq_zero_iff`: the real rank is zero exactly when the Killing form is negative
  definite.
* `LieEquiv.IsMaximalAbelianInP.comap_subtype_of_isInternal`,
  `LieEquiv.IsMaximalAbelianInP.finrank_eq_sum_of_isInternal`: maximal abelian subspaces of `𝔭`
  split along a decomposition into ideals.
* `LieAlgebra.realRank_eq_sum_of_isInternal`, `LieAlgebra.realRank_eq_sum_atoms`: the real rank is
  additive over a decomposition into ideals, and over the simple ideals.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §§2, 4 and 5.
-/

public section

open LieAlgebra Module Submodule

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}

namespace LieEquiv.IsMaximalAbelianInP

/-- **The real rank does not depend on choices**: for every Cartan involution `θ` and every
maximal abelian subspace `𝔞` of its `-1`-eigenspace `𝔭`, the dimension of `𝔞` is the real rank. -/
theorem finrank_eq_realRank (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution) :
    finrank ℝ 𝔞 = realRank L := by
  have := hθ.finiteDimensional
  obtain ⟨θ', hθ', 𝔞', h𝔞', hr⟩ := exists_finrank_eq_realRank hθ
  obtain ⟨Z, -, hZ⟩ := hθ.exists_conj_normedExp_ad_eq hθ'
  have hmap := h𝔞.map (LieDerivation.ad ℝ L Z).normedExp
  rw [hZ] at hmap
  rw [← hr, h𝔞'.finrank_eq hθ' hmap, LinearEquiv.finrank_map_eq]

/-- **The real rank is the rank of the restricted root system**: the restricted roots of a maximal
abelian subspace `𝔞` of `𝔭` span a space of dimension the real rank, namely the dual of `𝔞`. -/
theorem finrank_rootSpan_restrictedRootPairing (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (hθ : θ.IsCartanInvolution) :
    finrank ℝ ((hθ.restrictedRootPairing h𝔞).rootSpan ℝ) = realRank L := by
  have := hθ.finiteDimensional
  rw [RootPairing.rootSpan, RootPairing.IsRootSystem.span_root_eq_top, finrank_top,
    Subspace.dual_finrank_eq, h𝔞.finrank_eq_realRank hθ]

/-! ### Decompositions into ideals -/

section IsInternal

variable {ι : Type*} [DecidableEq ι] {I : ι → LieIdeal ℝ L}

/-- The projection of an element of `𝔞` to a summand of a decomposition into ideals is in `𝔞`. -/
private theorem lieModuleProjection_mem (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (hθ : θ.IsCartanInvolution) (h : DirectSum.IsInternal fun i ↦ (I i).toSubmodule) (i : ι)
    {x : L} (hx : x ∈ 𝔞) : h.lieModuleProjection i x ∈ 𝔞 := by
  have hmem : h.lieModuleProjection i x ∈ I i := by
    rw [← h.lieModuleProjection_range i]
    exact (LieModuleHom.mem_range _ _).mpr ⟨x, rfl⟩
  have hker : x - h.lieModuleProjection i x ∈ (h.lieModuleProjection i).ker := by
    rw [LieModuleHom.mem_ker, map_sub, h.lieModuleProjection_apply_apply, sub_self]
  -- `θ` preserves the ideal `I i` and the kernel of the projection, so it commutes with the
  -- projection.
  have hθp : θ (h.lieModuleProjection i x) = h.lieModuleProjection i (θ x) := by
    have h0 := LieModuleHom.mem_ker.mp (hθ.apply_mem hker)
    rw [map_sub, map_sub, h.lieModuleProjection_apply_of_mem i (hθ.apply_mem hmem)] at h0
    exact (sub_eq_zero.mp h0).symm
  refine (isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔞).mem_of_forall_lie_eq_zero ?_
    fun a ha ↦ ?_
  · rw [mem_cartanP, hθp, mem_cartanP.mp (h𝔞.le_cartanP hx), map_neg]
  · rw [← LieModuleHom.map_lie, h𝔞.lie_eq_zero ha hx, map_zero]

/-- **Maximal abelian subspaces and ideals.** If `L` is the direct sum of the ideals `I i` and `𝔞`
is a maximal abelian subspace of the `-1`-eigenspace of a Cartan involution `θ`, then `𝔞 ∩ I i` is a
maximal abelian subspace of the `-1`-eigenspace of the restriction of `θ` to `I i`. -/
theorem comap_subtype_of_isInternal (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (hθ : θ.IsCartanInvolution) (h : DirectSum.IsInternal fun i ↦ (I i).toSubmodule) (i : ι) :
    (hθ.restrictIdeal (I i)).IsMaximalAbelianInP (𝔞.comap (I i).toSubmodule.subtype) := by
  refine isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr <| .mk
    (fun x hx ↦ hθ.mem_cartanP_restrictIdeal.mpr (h𝔞.le_cartanP hx))
    (fun x hx y hy ↦ Subtype.ext (h𝔞.lie_eq_zero hx hy)) fun 𝔟 h𝔟 hab hle y hy ↦ ?_
  refine (isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔞).mem_of_forall_lie_eq_zero
    (hθ.mem_cartanP_restrictIdeal.mp (h𝔟 hy)) fun a ha ↦ ?_
  -- `[y, a]` lies in `I i`, so it is `[y, aᵢ]`, with `aᵢ ∈ 𝔞 ∩ I i ⊆ 𝔟`.
  have hai : h.lieModuleProjection i a ∈ I i := by
    rw [← h.lieModuleProjection_range i]
    exact (LieModuleHom.mem_range _ _).mpr ⟨a, rfl⟩
  have hya : ⁅(y : L), a⁆ = 0 := by
    rw [← h.lieModuleProjection_apply_of_mem i (lie_mem_left ℝ L (I i) y a y.property),
      LieModuleHom.map_lie]
    exact congrArg Subtype.val
      (hab y hy ⟨_, hai⟩ (hle (h𝔞.lieModuleProjection_mem hθ h i ha)))
  rw [← lie_skew, neg_eq_zero]
  exact hya

/-- **Dimensions split along ideals.** If `L` is the direct sum of the ideals `I i` and `𝔞` is a
maximal abelian subspace of the `-1`-eigenspace of a Cartan involution, then `dim 𝔞` is the sum of
the dimensions of the `𝔞 ∩ I i`. -/
theorem finrank_eq_sum_of_isInternal [Fintype ι] (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (hθ : θ.IsCartanInvolution) (h : DirectSum.IsInternal fun i ↦ (I i).toSubmodule) :
    finrank ℝ 𝔞 = ∑ i, finrank ℝ (𝔞.comap (I i).toSubmodule.subtype) := by
  have := hθ.finiteDimensional
  have hsup : ⨆ i, 𝔞 ⊓ (I i).toSubmodule = 𝔞 := by
    refine le_antisymm (iSup_le fun i ↦ inf_le_left) fun x hx ↦ ?_
    rw [← h.sum_lieModuleProjection_apply x]
    refine sum_mem fun i _ ↦ mem_iSup_of_mem i ⟨h𝔞.lieModuleProjection_mem hθ h i hx, ?_⟩
    rw [LieSubmodule.coe_toSubmodule, SetLike.mem_coe, ← h.lieModuleProjection_range i]
    exact (LieModuleHom.mem_range _ _).mpr ⟨x, rfl⟩
  have hind : iSupIndep fun i ↦ 𝔞 ⊓ (I i).toSubmodule :=
    h.submodule_iSupIndep.mono fun _ ↦ inf_le_right
  conv_lhs => rw [← hsup, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inf_comm, ← map_comap_subtype, finrank_map_subtype_eq]

end IsInternal

end LieEquiv.IsMaximalAbelianInP

namespace LieAlgebra

variable [IsKilling ℝ L]

/-- **Real rank zero is compactness.** A real Lie algebra with nondegenerate Killing form has real
rank `0` exactly when its Killing form is negative definite. -/
theorem realRank_eq_zero_iff : realRank L = 0 ↔ ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0 :=
  let ⟨_, hθ⟩ := TauCeti.exists_isCartanInvolution L
  realRank_eq_zero_iff_of_isCartanInvolution hθ

/-- **The real rank is additive over ideals.** If a real Lie algebra with nondegenerate Killing form
is the direct sum of the ideals `I i`, then its real rank is the sum of their real ranks. -/
theorem realRank_eq_sum_of_isInternal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : ι → LieIdeal ℝ L} (h : DirectSum.IsInternal fun i ↦ (I i).toSubmodule) :
    realRank L = ∑ i, realRank (I i) := by
  obtain ⟨θ, hθ⟩ := TauCeti.exists_isCartanInvolution L
  obtain ⟨𝔞, h𝔞⟩ := θ.exists_isMaximalAbelianInP
  rw [← h𝔞.finrank_eq_realRank hθ, h𝔞.finrank_eq_sum_of_isInternal hθ h]
  exact Finset.sum_congr rfl fun i _ ↦
    (h𝔞.comap_subtype_of_isInternal hθ h i).finrank_eq_realRank
      (hθ.isCartanInvolution_restrictIdeal (I i))

/-- **The real rank is additive over the simple ideals** of a real semisimple Lie algebra. -/
theorem realRank_eq_sum_atoms [Fintype {I : LieIdeal ℝ L // IsAtom I}] :
    realRank L = ∑ I : {I : LieIdeal ℝ L // IsAtom I}, realRank (I : LieIdeal ℝ L) := by
  classical
  have : FiniteDimensional ℝ L := TauCeti.finite_of_isKilling
  exact realRank_eq_sum_of_isInternal IsSemisimple.isInternal_atoms

end LieAlgebra

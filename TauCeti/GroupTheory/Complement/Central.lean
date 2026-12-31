/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Complement.Gaschutz

/-!
# When crossed transfer of a projection is ordinary transfer

Let `N` be normal in `H` and let `K` be a local complement of `N` in `H`. The left projection
is multiplicative precisely when `K` centralizes `N`
(`Subgroup.IsLocalComplement.leftProjection_mul_iff_le_centralizer`).
Passing from `H` to `G` changes this test. For abelian normal `N` of order prime to the index
of `H`, the crossed transfer of the projection is multiplicative exactly when all of `G`
centralizes `N`.

For central `N` the local projection is the right projection for the reversed pair. At coprime
index the kernel of its ordinary transfer `MonoidHom.transfer` is the Gaschütz complement.
Thus this complement is normal and independent of the transversal. The comparison uses
`TauCeti.crossedTransfer_eq_transfer` and the normalized projection formula for
`Subgroup.IsLocalComplement.gaschutzComplement`.
-/

public section

open scoped IsMulCommutative
open TauCeti

namespace Subgroup.IsLocalComplement

variable {G : Type*} [Group G] {N K H : Subgroup G} [H.FiniteIndex]
  (h : N.IsLocalComplement K H) (t : G ⧸ H → G)
  (ht : ∀ u : G ⧸ H, (QuotientGroup.mk (t u) : G ⧸ H) = u)

attribute [local instance] Subgroup.conjugationAction

/-- For central `N`, the crossed transfer of the local projection is the classical transfer
of the homomorphism projecting to `N` along `K`, for every transversal and every finite index. -/
theorem crossedTransfer_leftProjection_eq_transfer (hZ : N ≤ center G) :
    let hN := normal_of_le_center hZ
    let hcomm := le_centralizer_iff_isMulCommutative.mp (hZ.trans (center_le_centralizer _))
    let hK := h.symm.normal_subgroupOf_iff_right_le_normalizer.mpr
      (hZ.trans (center_le_normalizer _))
    crossedTransfer H t ht h.leftProjection = ⇑h.symm.rightProjection.transfer := by
  intro hN hcomm hK
  rw [h.leftProjection_eq_symm_rightProjection]
  apply crossedTransfer_eq_transfer
  intro g n
  apply Subtype.ext
  rw [coe_conjugationAction_smul, mul_inv_eq_iff_eq_mul]
  exact mem_center_iff.mp (hZ n.property) g

/-- For a central subgroup of order prime to the index, the Gaschütz complement is the
kernel of the ordinary transfer of the projection. -/
theorem gaschutzComplement_eq_ker_transfer (hZ : N ≤ center G)
    (hcop : Nat.Coprime H.index (Nat.card N)) :
    let hN := normal_of_le_center hZ
    let hcomm := le_centralizer_iff_isMulCommutative.mp (hZ.trans (center_le_centralizer _))
    let hK := h.symm.normal_subgroupOf_iff_right_le_normalizer.mpr
      (hZ.trans (center_le_normalizer _))
    h.gaschutzComplement t ht = h.symm.rightProjection.transfer.ker := by
  intro hN hcomm hK
  ext g
  rw [h.mem_gaschutzComplement t ht hcop, h.crossedTransfer_leftProjection_eq_transfer t ht hZ,
    MonoidHom.mem_ker]

/-- At coprime index, the crossed transfer of the projection along a local complement of
an abelian normal subgroup is multiplicative if and only if the subgroup is central in `G`. -/
theorem crossedTransfer_leftProjection_mul_iff_le_center [N.Normal] [IsMulCommutative N]
    (hcop : Nat.Coprime H.index (Nat.card N)) :
    (∀ x y : G, crossedTransfer H t ht h.leftProjection (x * y) =
      crossedTransfer H t ht h.leftProjection x * crossedTransfer H t ht h.leftProjection y) ↔
      N ≤ center G := by
  constructor
  · intro hm
    have hD := h.isComplement'_gaschutzComplement t ht hcop
    have htop := isLocalComplement_top_iff.mpr hD
    -- Raising to the inverse exponent gives the projection along the global complement.
    have hc : h.gaschutzComplement t ht ≤ centralizer (N : Set G) := by
      apply htop.leftProjection_mul_iff_le_centralizer.mp
      intro x y
      simp only [htop.leftProjection_top_eq_crossedProjection, coe_mul,
        h.crossedProjection_gaschutzComplement t ht hcop, hm, mul_pow]
    exact centralizer_eq_top_iff_subset.mp (top_unique <|
      hD.sup_eq_top ▸ sup_le (le_centralizer N) hc)
  · intro hZ x y
    rw [h.crossedTransfer_leftProjection_eq_transfer t ht hZ, map_mul]

end Subgroup.IsLocalComplement

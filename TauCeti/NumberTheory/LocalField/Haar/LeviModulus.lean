/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
public import TauCeti.NumberTheory.LocalField.Haar.ParabolicModulus
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.StrictlyTriangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Extension
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# The modulus of parabolic subgroups of a standard Levi subgroup of `GL m F`

Let `F` be a nonarchimedean local field, `b` a ranking of the index type `m` and `b'` a finer
ranking. The parabolic subgroup `Q` of `GL m F` defined by `b'` is contained in the parabolic
subgroup `P` defined by `b`. Let `M` be the Levi subgroup of `P`. Then `Q ∩ M` is a parabolic
subgroup of `M` with unipotent radical `N_Q ∩ M`, where `N_Q` is the unipotent radical of `Q`. This
file shows that conjugation by an element of `Q ∩ M` scales the Haar measures of `N_Q ∩ M` by a
power of the order `q` of the residue field. So the square root of the modulus character of `Q ∩ M`
is defined over every ring with a chosen square root of `q`, as for `P` and `Q`.

## Main results

* `TauCeti.locallyCompactSpace_subgroupOf_leviSubgroup`: the group `N_Q ∩ M` is locally compact.
* `TauCeti.exists_conjModulus_subgroupOf_leviSubgroup_eq_zpow`: the modulus of conjugation on
  `N_Q ∩ M` takes values in the powers of `q`.
* `TauCeti.conjModulus_unitriangularSubgroup_eq_one_of_mem`: conjugation by an element of `P` that
  is block upper unitriangular for some ranking has modulus `1` on the unipotent radical of `P`.
* `Units.blockModulusChar_inclusion_leviProjection`: the modulus character of `P` depends only on
  the block diagonal part of a matrix.
-/

public section

open Matrix Topology ValuativeRel

namespace TauCeti

variable {m α β : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] [LinearOrder β]

omit [LinearOrder α] in
/-- The block upper triangular matrices for `b'` in the Levi subgroup of `b` normalize the block
upper unitriangular matrices for `b'` in that Levi subgroup. -/
theorem subgroupOf_leviSubgroup_le_normalizer (R : Type*) [CommRing R] (b : m → α) (b' : m → β) :
    (blockTriangularGroup R b').subgroupOf (leviSubgroup b R) ≤ Subgroup.normalizer
      ((unitriangularSubgroup b' R).subgroupOf (leviSubgroup b R) : Set (leviSubgroup b R)) :=
  Subgroup.le_normalizer_iff.2 fun p hp u hu ↦
    Subgroup.le_normalizer_iff.1 (blockTriangularGroup_le_normalizer_unitriangularSubgroup R b')
      p hp u hu

omit [LinearOrder α] in
/-- The block upper unitriangular matrices for `b'` in the Levi subgroup of `b` form a normal
subgroup of the block upper triangular ones. -/
instance normal_subgroupOf_leviSubgroup (R : Type*) [CommRing R] (b : m → α) (b' : m → β) :
    (((unitriangularSubgroup b' R).subgroupOf (leviSubgroup b R)).subgroupOf
      ((blockTriangularGroup R b').subgroupOf (leviSubgroup b R))).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer (subgroupOf_leviSubgroup_le_normalizer R b b')

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {b : m → α} {b' : m → β}

/-- The unipotent radical `N_Q ∩ M` of a parabolic subgroup of a standard Levi subgroup `M` of
`GL m F` is locally compact. -/
instance locallyCompactSpace_subgroupOf_leviSubgroup :
    LocallyCompactSpace ((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)) := by
  -- It is a closed subgroup of the unipotent radical of the parabolic subgroup for `b'`.
  let f : (unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F) → unitriangularSubgroup b' F :=
    fun u ↦ ⟨u, u.property⟩
  have hf : IsClosedEmbedding f := by
    refine ⟨⟨?_, fun _ _ h ↦ Subtype.ext (Subtype.ext ?_)⟩, ?_⟩
    · exact IsInducing.subtypeVal.of_comp_iff.1
        (IsInducing.subtypeVal.comp IsInducing.subtypeVal : IsInducing fun
          u : (unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F) ↦ (u : GL m F))
    · exact congrArg (fun u : unitriangularSubgroup b' F ↦ (u : GL m F)) h
    · have hr : Set.range f = Subtype.val ⁻¹' (leviSubgroup b F : Set (GL m F)) :=
        Set.ext fun u ↦ ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.val.property,
          fun hu ↦ ⟨⟨⟨u, hu⟩, u.property⟩, rfl⟩⟩
      rw [hr]
      exact isClosed_leviSubgroup.preimage continuous_subtypeVal
  exact hf.locallyCompactSpace

/-- **The modulus of a parabolic subgroup `Q ∩ M` of a standard Levi subgroup** `M` of `GL m F`
takes values in the powers of the order `q` of the residue field of `F`, for a ranking `b'` finer
than `b`. -/
theorem exists_conjModulus_subgroupOf_leviSubgroup_eq_zpow (h : ∀ i j, b i < b j → b' i < b' j)
    (p : (blockTriangularGroup F b').subgroupOf (leviSubgroup b F)) :
    ∃ k : ℤ, ((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)).conjModulus
      (Subgroup.inclusion (subgroupOf_leviSubgroup_le_normalizer F b b') p) =
        (Nat.card 𝓀[F] : ℚ≥0) ^ k := by
  have hQP := blockTriangularGroup_le_of_lt_imp_lt (R := F) h
  let x : blockTriangularGroup F b := ⟨p, hQP p.property⟩
  have hx : leviProjection b F x = p := leviProjection_inclusion p.val
  have he : ⇑(continuousLeviProjection b F) = leviProjection b F :=
    funext continuousLeviProjection_apply
  have hO : IsOpenQuotientMap (leviProjection b F) :=
    he ▸ isOpenQuotientMap_continuousLeviProjection (b := b) (R := F)
  -- The modulus of `Q` is the product of the moduli of `P` and `Q ∩ M`.
  have key := Subgroup.conjModulus_eq_mul (N := unitriangularSubgroup b F)
    (N' := unitriangularSubgroup b' F)
    (S := (unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)) (φ := leviProjection b F) hO
    (unitriangularSubgroup_le_blockTriangularGroup _)
    ((unitriangularSubgroup_le_blockTriangularGroup _).trans hQP)
    (fun p ↦ (leviProjection_eq_one_iff p).symm)
    (fun p ↦ (leviProjection_mem_unitriangularSubgroup_iff h p).symm) (p := x)
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b x.property)
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b' p.property)
    (hx ▸ subgroupOf_leviSubgroup_le_normalizer F b b' p.property)
  have h₁ := conjModulus_unitriangularSubgroup_eq_zpow x
  have h₂ := conjModulus_unitriangularSubgroup_eq_zpow (b := b') ⟨(p : GL m F), p.property⟩
  have hq : (Nat.card 𝓀[F] : ℚ≥0) ≠ 0 :=
    (zero_lt_one.trans (one_lt_natCard_residueField (K := F) (R := ℚ≥0))).ne'
  have hp : (⟨leviProjection b F x, hx ▸ subgroupOf_leviSubgroup_le_normalizer F b b' p.property⟩ :
      Subgroup.normalizer ((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F) :
        Set (leviSubgroup b F))) =
      Subgroup.inclusion (subgroupOf_leviSubgroup_le_normalizer F b b') p := Subtype.ext hx
  rw [hp] at key
  exact ⟨_, (eq_div_of_mul_eq (h₁ ▸ zpow_ne_zero _ hq) ((mul_comm _ _).trans key.symm)).trans
    ((congrArg₂ (· / ·) h₂ h₁).trans (zpow_sub₀ hq _ _).symm)⟩

/-- If a block upper triangular matrix `p` for `b` is block upper unitriangular for some ranking
`b'`, then conjugation by `p` has modulus `1` on the block upper unitriangular group for `b`. -/
theorem conjModulus_unitriangularSubgroup_eq_one_of_mem {p : blockTriangularGroup F b}
    (hp : (p : GL m F) ∈ unitriangularSubgroup b' F) :
    (unitriangularSubgroup b F).conjModulus
      (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b) p) =
        1 := by
  rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le] at hp
  -- The diagonal blocks of `p` for `b` are block upper unitriangular for `b'`.
  have hdet (a : α) : GeneralLinearGroup.det (BlockTriangularGroup.diagBlock b a p) = 1 := by
    refine Units.ext ?_
    rw [GeneralLinearGroup.val_det_apply, BlockTriangularGroup.coe_diagBlock]
    refine BlockUnitriangular.det_eq_one (b := fun i : {i // b i = a} ↦ b' i) <|
      blockUnitriangular_iff_forall_le.2 fun i j hij ↦ (hp i j hij).trans ?_
    rcases eq_or_ne i j with rfl | hne
    · exact (one_apply_eq _).trans (one_apply_eq _).symm
    · exact (one_apply_ne (Subtype.coe_ne_coe.2 hne)).trans (one_apply_ne hne).symm
  rw [conjModulus_unitriangularSubgroup_eq_zpow, blockRadicalAdDet_eq_prod]
  simp [hdet]

end TauCeti

open TauCeti in
/-- The modulus character of a standard parabolic subgroup of `GL m F` depends only on the block
diagonal part of a matrix. -/
theorem Units.blockModulusChar_inclusion_leviProjection {m α F A : Type*} [Fintype m]
    [DecidableEq m] [LinearOrder α] [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Monoid A] {b : m → α} (u : Aˣ) (p : blockTriangularGroup F b) :
    blockModulusChar F b u
        (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup (leviProjection b F p)) =
      blockModulusChar F b u p := by
  -- `p` differs from its block diagonal part by an element of the unipotent radical.
  let t := Subgroup.inclusion leviSubgroup_le_blockTriangularGroup (leviProjection b F p)
  have h : leviProjection b F (t * p⁻¹) = 1 := by
    rw [map_mul, map_inv, leviProjection_inclusion, mul_inv_cancel]
  have h' := blockModulusChar_eq_one_of_mem_unitriangularSubgroup u
    ((leviProjection_eq_one_iff _).1 h)
  rwa [map_mul, map_inv, _root_.mul_inv_eq_one] at h'

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
public import TauCeti.Order.Compare
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.StrictlyTriangular
import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Extension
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

* `TauCeti.exists_conjModulus_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_zpow`: the modulus
  of conjugation on `N_Q ∩ M` takes values in the powers of `q`.
* `TauCeti.conjModulus_unitriangularSubgroup_eq_one_of_mem`: conjugation by an element of `P` that
  is block upper unitriangular for some ranking has modulus `1` on the unipotent radical of `P`.
* `TauCeti.blockModulusChar_eq_mul_modulusChar`: on the Levi subgroup of `Q`, the modulus character
  of `Q` is the product of those of `P` and of `Q ∩ M`, also for a square root of `q`.
* `TauCeti.modulusChar_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_one_of_mem_range_map`: the
  modulus character of `Q ∩ M` is trivial at the integral elements of the Levi subgroup of `Q`.
-/

public section

open Matrix Topology ValuativeRel

namespace TauCeti

variable {m α β : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] [LinearOrder β]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {b : m → α} {b' : m → β}

/-- **The modulus of a parabolic subgroup `Q ∩ M` of a standard Levi subgroup** `M` of `GL m F`
takes values in the powers of the order `q` of the residue field of `F`, for a ranking `b'` finer
than `b`. -/
theorem exists_conjModulus_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_zpow
    (h : ∀ i j, b i < b j → b' i < b' j)
    (p : (blockTriangularGroup F b').subgroupOf (leviSubgroup b F)) :
    ∃ k : ℤ, ((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)).conjModulus
      (Subgroup.inclusion (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b') p) =
        (Nat.card 𝓀[F] : ℚ≥0) ^ k := by
  have hQP := blockTriangularGroup_le_of_lt_imp_lt (R := F) h
  let x : blockTriangularGroup F b := ⟨p, hQP p.property⟩
  have hx : leviProjection b F x = p := leviProjection_inclusion p.val
  have hO : IsOpenQuotientMap (leviProjection b F) :=
    coe_continuousLeviProjection (b := b) (R := F) ▸
      isOpenQuotientMap_continuousLeviProjection (b := b) (R := F)
  -- The modulus of `Q` is the product of the moduli of `P` and `Q ∩ M`.
  have key := Subgroup.conjModulus_eq_mul (N := unitriangularSubgroup b F)
    (N' := unitriangularSubgroup b' F)
    (S := (unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)) (φ := leviProjection b F)
    hO.continuous hO.isOpenMap (unitriangularSubgroup_le_blockTriangularGroup _)
    ((unitriangularSubgroup_le_blockTriangularGroup _).trans hQP)
    (fun p ↦ (leviProjection_eq_one_iff p).symm)
    (fun p ↦ (leviProjection_mem_unitriangularSubgroup_iff h p).symm) (p := x)
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b x.property)
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b' p.property)
    (hx ▸ blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b' p.property)
  have h₁ := conjModulus_unitriangularSubgroup_eq_zpow x
  have h₂ := conjModulus_unitriangularSubgroup_eq_zpow (b := b') ⟨(p : GL m F), p.property⟩
  have hq : (Nat.card 𝓀[F] : ℚ≥0) ≠ 0 :=
    (zero_lt_one.trans (one_lt_natCard_residueField (K := F) (R := ℚ≥0))).ne'
  have hp : (⟨leviProjection b F x,
        hx ▸ blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b' p.property⟩ :
      Subgroup.normalizer ((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F) :
        Set (leviSubgroup b F))) =
      Subgroup.inclusion (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b') p :=
    Subtype.ext hx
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
  simp [conjModulus_unitriangularSubgroup_eq_zpow,
    blockRadicalAdDet_eq_one_of_mem_unitriangularSubgroup p hp]

/-- **The modulus character in stages.** Let `b'` be a ranking finer than `b`, with parabolic
subgroups `Q ≤ P`, and let `M` be the Levi subgroup of `P`. On the Levi subgroup of `Q`, the modulus
character of `Q` is the product of those of `P` and of the parabolic subgroup `Q ∩ M` of `M`, for
the same unit `u`. For a square root `u` of `q` this is `δ_Q^{1/2} = δ_P^{1/2} δ_{Q ∩ M}^{1/2}`. -/
theorem blockModulusChar_eq_mul_modulusChar (h : ∀ i j, b i < b j → b' i < b' j) {A : Type*}
    [Monoid A] (u : Aˣ) (g : leviSubgroup b' F) :
    blockModulusChar F b' u (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup g) =
      blockModulusChar F b u (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup
        (Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq (eq_imp_eq_of_lt_imp_lt h)) g)) *
      ((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)).modulusChar
        (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b')
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (exists_conjModulus_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_zpow h) u
        (leviSubgroupLeviInclusion F h g) := by
  have hO : IsOpenQuotientMap (leviProjection b F) :=
    coe_continuousLeviProjection (b := b) (R := F) ▸
      isOpenQuotientMap_continuousLeviProjection (b := b) (R := F)
  rw [Units.blockModulusChar_def, Units.blockModulusChar_def]
  exact Subgroup.modulusChar_eq_mul (φ := leviProjection b F) hO.continuous hO.isOpenMap
    (unitriangularSubgroup_le_blockTriangularGroup _)
    ((unitriangularSubgroup_le_blockTriangularGroup _).trans
      (blockTriangularGroup_le_of_lt_imp_lt h))
    (fun p ↦ (leviProjection_eq_one_iff p).symm)
    (fun p ↦ (leviProjection_mem_unitriangularSubgroup_iff h p).symm)
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b')
    (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b')
    (one_lt_natCard_residueField (K := F) (R := ℕ)) _ _ _ u rfl
    (Subtype.ext (coe_leviSubgroupLeviInclusion h g) |>.trans (leviProjection_inclusion _).symm)

/-- Let `b'` be a ranking finer than `b`, with parabolic subgroups `Q ≤ P`, and let `M` be the Levi
subgroup of `P`. The modulus character of the parabolic subgroup `Q ∩ M` of `M`, and its square
roots, are trivial at the elements of the Levi subgroup of `Q` in `GL_m(𝒪)`. -/
theorem modulusChar_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_one_of_mem_range_map
    (h : ∀ i j, b i < b j → b' i < b' j) {A : Type*} [Monoid A] (u : Aˣ) {g : leviSubgroup b' F}
    (hg : (g : GL m F) ∈ (GeneralLinearGroup.map (n := m) (algebraMap 𝒪[F] F)).range) :
    ((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)).modulusChar
      (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b')
      (one_lt_natCard_residueField (K := F) (R := ℕ))
      (exists_conjModulus_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_zpow h) u
      (leviSubgroupLeviInclusion F h g) = 1 := by
  have key := blockModulusChar_eq_mul_modulusChar h u g
  rw [Units.blockModulusChar_eq_one_of_mem_range_map u (by rwa [Subgroup.coe_inclusion]),
    Units.blockModulusChar_eq_one_of_mem_range_map u
      (by rwa [Subgroup.coe_inclusion, Subgroup.coe_inclusion]), one_mul] at key
  exact key.symm

end TauCeti

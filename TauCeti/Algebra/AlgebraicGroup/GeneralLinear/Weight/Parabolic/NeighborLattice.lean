/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Parahoric
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit
public import TauCeti.RingTheory.LocalRing.ResidueField.Pi
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.Residue.Submodule

/-!
# Two-block parahoric cosets as neighboring lattices

Let `R` be a commutative local ring with residue field `κ` and maximal ideal `𝔪`. The
standard neighbor of type `r` is the submodule of `R^k` with its first `r` coordinates in `𝔪`.
The two-block parahoric cosets index its translates, namely the submodules between `𝔪 R^k`
and `R^k` whose reduced image has codimension `r`. The comparison sends a coset of `g` to the
image under multiplication by `g` on column vectors. This is the lattice interpretation of
parahoric edge labels in the minuscule Hecke correspondence.

The edge labels use the two-block convention of `New.ParahoricCosets` in
[lsernau/grh-lean, `New/UpperBound/ElementaryDivisors/Edges.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/Edges.lean
-/

public section

open IsLocalRing Matrix Module MulAction
open scoped Pointwise

namespace TauCeti.GeneralLinear

variable {R : Type*} [CommRing R] [IsLocalRing R] {k r : ℕ}

/-- The standard neighbor, with its first `r` coordinates in the maximal ideal. -/
def standardParahoricLattice (R : Type*) [CommRing R] [IsLocalRing R] (k r : ℕ) :
    Submodule R (Fin k → R) :=
  Submodule.pi {i : Fin k | (i : ℕ) < r} fun _ ↦ (maximalIdeal R : Submodule R R)

/-- Membership in the standard neighbor tests only coordinates below the block boundary. -/
@[simp]
theorem mem_standardParahoricLattice {v : Fin k → R} :
    v ∈ standardParahoricLattice R k r ↔ ∀ i : Fin k, (i : ℕ) < r → v i ∈ maximalIdeal R :=
  Submodule.mem_pi

/-- The standard neighbor as a coordinatewise product of submodules. -/
theorem standardParahoricLattice_def :
    standardParahoricLattice R k r =
      Submodule.pi {i : Fin k | (i : ℕ) < r} fun _ ↦ (maximalIdeal R : Submodule R R) :=
  (rfl)

/-- The two-block parahoric modulo the maximal ideal is the stabilizer of the standard neighbor. -/
theorem parahoricSubgroup_twoBlockLabel_maximalIdeal_eq_stabilizer :
    parahoricSubgroup (twoBlockLabel r) (maximalIdeal R) =
      stabilizer (GL (Fin k) R) (standardParahoricLattice R k r) := by
  rw [standardParahoricLattice_def, parahoricSubgroup_twoBlockLabel_eq_stabilizer]

/-- The standard neighbor is the inverse image of the zero-prefix subspace under reduction. -/
theorem standardParahoricLattice_eq_comap :
    standardParahoricLattice R k r =
      (zeroPrefixSubspace (ResidueField R) k r).comap (residuePi R (Fin k)) := by
  ext v
  simp [residue_eq_zero_iff]

/-- The residue image of the standard neighbor is the zero-prefix subspace. -/
@[simp]
theorem map_standardParahoricLattice_residuePi :
    (standardParahoricLattice R k r).map (residuePi R (Fin k)) =
      zeroPrefixSubspace (ResidueField R) k r := by
  rw [standardParahoricLattice_eq_comap, Submodule.map_comap_eq_of_surjective residuePi_surjective]

/-- The standard neighbor contains the maximal ideal multiple of the ambient module. -/
theorem maximalIdeal_smul_top_le_standardParahoricLattice :
    maximalIdeal R • (⊤ : Submodule R (Fin k → R)) ≤ standardParahoricLattice R k r := by
  rw [standardParahoricLattice_eq_comap, ← ker_residuePi]
  exact LinearMap.ker_le_comap _

private theorem mem_orbit_standardParahoricLattice_iff (hr : r ≤ k)
    (L : Submodule R (Fin k → R)) :
    L ∈ orbit (GL (Fin k) R) (standardParahoricLattice R k r) ↔
      maximalIdeal R • ⊤ ≤ L ∧
        finrank (ResidueField R) ((Fin k → ResidueField R) ⧸ L.map (residuePi R (Fin k))) = r := by
  have hcodim (P : Submodule (ResidueField R) (Fin k → ResidueField R)) :
      P ∈ orbit (GL (Fin k) (ResidueField R)) (zeroPrefixSubspace (ResidueField R) k r) ↔
        finrank (ResidueField R) ((Fin k → ResidueField R) ⧸ P) = r := by
    rw [GeneralLinearGroup.orbit_submodule_eq, Set.mem_ofPred_eq, finrank_zeroPrefixSubspace]
    have hP := Submodule.finrank_quotient_add_finrank P
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at hP
    omega
  have htranslate (g : GL (Fin k) R) : g • standardParahoricLattice R k r =
      (GeneralLinearGroup.map (residue R) g • zeroPrefixSubspace (ResidueField R) k r).comap
        (residuePi R (Fin k)) := by
    rw [standardParahoricLattice_eq_comap]
    simpa only [SetLike.ext_iff, Submodule.mem_comap, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_map, Units.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVecLin_apply,
      GeneralLinearGroup.val_map_apply] using
        (g.comap_residuePi_map_mulVecLin (zeroPrefixSubspace (ResidueField R) k r)).symm
  have hred := GeneralLinearGroup.map_surjective (n := Fin k) (residue R) residue_surjective
  simp only [mem_orbit_iff, htranslate]
  rw [← hred.exists (p := fun g ↦
    (g • zeroPrefixSubspace (ResidueField R) k r).comap (residuePi R (Fin k)) = L)]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← ker_residuePi]
      exact LinearMap.ker_le_comap _
    · rw [Submodule.map_comap_eq_of_surjective residuePi_surjective,
        ← hcodim]
      exact mem_orbit_iff.mpr ⟨g, rfl⟩
  · rintro ⟨hker, hdim⟩
    have hker' : LinearMap.ker (residuePi R (Fin k)) ≤ L := by simpa only [ker_residuePi] using hker
    let L' : Set.Ici (LinearMap.ker (residuePi R (Fin k))) := ⟨L, hker'⟩
    obtain ⟨P, hP⟩ :=
      (LinearMap.submoduleComapOrderIsoOfSurjective _ residuePi_surjective).surjective L'
    have hL : P.comap (residuePi R (Fin k)) = L := by
      simpa only [LinearMap.coe_submoduleComapOrderIsoOfSurjective] using congrArg Subtype.val hP
    rw [← hL, Submodule.map_comap_eq_of_surjective residuePi_surjective] at hdim
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp ((hcodim P).mpr hdim)
    exact ⟨g, by rw [hg, hL]⟩

/-- The left cosets of the two-block parahoric classify all submodules containing `𝔪 R^k`
whose image over the residue field has codimension `r`. -/
noncomputable def parahoricQuotientEquivNeighborLattices (R : Type*) [CommRing R] [IsLocalRing R]
    {k r : ℕ} (hr : r ≤ k) :
    GL (Fin k) R ⧸ parahoricSubgroup (twoBlockLabel r) (maximalIdeal R) ≃
      {L : Submodule R (Fin k → R) // maximalIdeal R • ⊤ ≤ L ∧
        finrank (ResidueField R) ((Fin k → ResidueField R) ⧸ L.map (residuePi R (Fin k))) = r} :=
  (Subgroup.quotientEquivOfEq parahoricSubgroup_twoBlockLabel_maximalIdeal_eq_stabilizer).trans <|
    (orbitEquivQuotientStabilizer (GL (Fin k) R) (standardParahoricLattice R k r)).symm.trans
      (Equiv.subtypeEquivRight (mem_orbit_standardParahoricLattice_iff hr))

/-- On a left coset represented by `g`, the lattice is the image of the standard neighbor
under the column action of `g`. -/
@[simp]
theorem coe_parahoricQuotientEquivNeighborLattices_mk (hr : r ≤ k) (g : GL (Fin k) R) :
    (parahoricQuotientEquivNeighborLattices R hr (QuotientGroup.mk g)).val =
      (standardParahoricLattice R k r).map g.val.mulVecLin := by
  simp only [parahoricQuotientEquivNeighborLattices, Equiv.trans_apply,
    Subgroup.quotientEquivOfEq_mk, Equiv.subtypeEquivRight_apply,
    orbitEquivQuotientStabilizer_symm_apply]
  ext v
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_map, Units.smul_def,
    Matrix.smul_eq_mulVec, Matrix.mulVecLin_apply]

end TauCeti.GeneralLinear

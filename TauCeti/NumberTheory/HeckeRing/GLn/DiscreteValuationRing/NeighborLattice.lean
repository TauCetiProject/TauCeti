/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.TwoBlockLabel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.RingTheory.LocalRing.ResidueField.Pi
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Two-block parahoric cosets as neighbouring lattices

Let `R` be a commutative local ring with residue field `κ` and maximal ideal `𝔪`. The
standard neighbour of type `r` is the submodule of `R^k` with its first `r` coordinates in `𝔪`.
The two-block parahoric cosets index its translates, namely the submodules between `𝔪 R^k`
and `R^k` whose reduced image has codimension `r`. The comparison sends a coset of `g` to the
image under multiplication by `g` on column vectors. This is the lattice interpretation of
parahoric edge labels in the minuscule Hecke correspondence.

The edge labels use the two-block convention of `New.ParahoricCosets` in
[lsernau/grh-lean, `New/UpperBound/ElementaryDivisors/Edges.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/Edges.lean
-/

public section

open HeckeRing.GLn IsLocalRing Matrix Module MulAction
open scoped Pointwise

namespace TauCeti.GeneralLinear

variable {R : Type*} [CommRing R] [IsLocalRing R] {k r : ℕ}

/-- The standard neighbour, with its first `r` coordinates in the maximal ideal. -/
noncomputable def standardParahoricLattice (R : Type*) [CommRing R] [IsLocalRing R] (k r : ℕ) :
    Submodule R (Fin k → R) :=
  (zeroPrefixSubspace (ResidueField R) k r).comap (residuePi R (Fin k))

/-- Membership in the standard neighbour tests only coordinates below the block boundary. -/
@[simp]
theorem mem_standardParahoricLattice {v : Fin k → R} :
    v ∈ standardParahoricLattice R k r ↔ ∀ i : Fin k, (i : ℕ) < r → v i ∈ maximalIdeal R := by
  simp [standardParahoricLattice, residue_eq_zero_iff]

/-- The standard neighbour contains the maximal ideal multiple of the ambient module. -/
theorem maximalIdeal_smul_top_le_standardParahoricLattice :
    maximalIdeal R • (⊤ : Submodule R (Fin k → R)) ≤ standardParahoricLattice R k r :=
  maximalIdeal_smul_top_le_comap_residuePi _

/-- When `π` generates the maximal ideal, the standard neighbour is the column image of the
minuscule diagonal matrix with `π` on the first `r` diagonal entries. -/
theorem range_minusculeDiagLift_mulVecLin (π : R) (hπ : Ideal.span {π} = maximalIdeal R) :
    (minusculeDiagLift π k r).mulVecLin.range = standardParahoricLattice R k r := by
  let d (i : Fin k) := if (i : ℕ) < r then π else 1
  have hd : (minusculeDiagLift π k r).mulVecLin = LinearMap.piMap
      (fun i ↦ d i • (LinearMap.id : R →ₗ[R] R)) := by
    rw [minusculeDiagLift_def, Matrix.mulVecLin_diagonal]
    ext v i
    rfl
  rw [hd, LinearMap.range_piMap]
  ext v
  simp only [Submodule.mem_pi, Set.mem_univ, true_implies, LinearMap.mem_range,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mem_standardParahoricLattice,
    ← hπ, Ideal.mem_span_singleton]
  constructor
  · intro h i hi
    obtain ⟨y, hy⟩ := h i
    exact ⟨y, by simpa [d, hi] using hy.symm⟩
  · intro h i
    by_cases hi : (i : ℕ) < r
    · obtain ⟨y, hy⟩ := h i hi
      exact ⟨y, by simpa [d, hi] using hy.symm⟩
    · exact ⟨v i, by simp [d, hi]⟩

/-- The action through reduction, used only to apply orbit–stabilizer. -/
noncomputable local instance residueSubmoduleAction : MulAction (GL (Fin k) R)
    (Submodule (ResidueField R) (Fin k → ResidueField R)) :=
  MulAction.compHom _ (Matrix.GeneralLinearGroup.map (residue R))

private theorem mem_stabilizer_zeroPrefixSubspace_residue_iff (g : GL (Fin k) R) :
    g ∈ stabilizer (GL (Fin k) R) (zeroPrefixSubspace (ResidueField R) k r) ↔
      g ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal R) := by
  rw [mem_stabilizer_iff, MulAction.compHom_smul_def, ← mem_stabilizer_iff,
    mem_stabilizer_zeroPrefixSubspace_iff, mem_parahoricSubgroup]
  simp only [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, residue_eq_zero_iff,
    twoBlockLabel_lt_iff, and_imp]

private theorem mem_orbit_zeroPrefixSubspace_residue_iff (hr : r ≤ k)
    (P : Submodule (ResidueField R) (Fin k → ResidueField R)) :
    P ∈ orbit (GL (Fin k) R) (zeroPrefixSubspace (ResidueField R) k r) ↔
      finrank (ResidueField R) ((Fin k → ResidueField R) ⧸ P) = r := by
  let Q := zeroPrefixSubspace (ResidueField R) k r
  have hred := Matrix.GeneralLinearGroup.map_surjective (n := Fin k) (residue R) residue_surjective
  have horbit : orbit (GL (Fin k) R) Q = orbit (GL (Fin k) (ResidueField R)) Q := by
    ext
    simp only [mem_orbit_iff, MulAction.compHom_smul_def, hred.exists]
  change P ∈ orbit (GL (Fin k) R) Q ↔ _
  rw [horbit, Matrix.GeneralLinearGroup.orbit_submodule_eq]
  have hP := Submodule.finrank_quotient_add_finrank P
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at hP
  change finrank (ResidueField R) P = finrank (ResidueField R) (zeroPrefixSubspace _ k r) ↔ _
  rw [finrank_zeroPrefixSubspace]
  omega

private theorem comap_residue_smul (g : GL (Fin k) R)
    (P : Submodule (ResidueField R) (Fin k → ResidueField R)) :
    (g • P).comap (residuePi R (Fin k)) =
      (P.comap (residuePi R (Fin k))).map g.val.mulVecLin := by
  rw [MulAction.compHom_smul_def]
  -- The pointwise action of an invertible matrix is definitionally `Submodule.map` by `mulVecLin`.
  change (P.map ((Matrix.GeneralLinearGroup.map (residue R) g).val.mulVecLin)).comap
    (residuePi R (Fin k)) = _
  rw [Matrix.GeneralLinearGroup.val_map_apply]
  have hinv : g⁻¹.val.map (residue R) * g.val.map (residue R) = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul]
    exact Matrix.map_one (residue R) (map_zero _) (map_one _)
  refine le_antisymm ?_ ?_
  · intro v hv
    obtain ⟨y, hy, h⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hv)
    refine Submodule.mem_map.mpr ⟨g⁻¹.val *ᵥ v, ?_, ?_⟩
    · simpa only [Submodule.mem_comap, residuePi_mulVec, ← h, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
          using hy
    · simp [Matrix.mulVec_mulVec]
  · rintro _ ⟨v, hv, rfl⟩
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, residuePi_mulVec]
    exact Submodule.mem_map_of_mem hv

private noncomputable def residueOrbitEquivNeighborLattices (hr : r ≤ k) :
    orbit (GL (Fin k) R) (zeroPrefixSubspace (ResidueField R) k r) ≃
      {L : Submodule R (Fin k → R) // maximalIdeal R • ⊤ ≤ L ∧
        finrank (ResidueField R) ((Fin k → ResidueField R) ⧸ L.map (residuePi R (Fin k))) = r} where
  toFun P := ⟨P.val.comap (residuePi R (Fin k)), maximalIdeal_smul_top_le_comap_residuePi _, by
    rw [Submodule.map_comap_eq_of_surjective residuePi_surjective]
    exact (mem_orbit_zeroPrefixSubspace_residue_iff hr _).mp P.property⟩
  invFun L := ⟨L.val.map (residuePi R (Fin k)),
    (mem_orbit_zeroPrefixSubspace_residue_iff hr _).mpr L.property.2⟩
  left_inv P := Subtype.ext (Submodule.map_comap_eq_of_surjective residuePi_surjective _)
  right_inv L := Subtype.ext (Submodule.comap_map_eq_self (by
    simpa only [ker_residuePi] using L.property.1))

/-- The left cosets of the two-block parahoric classify all submodules containing `𝔪 R^k`
whose image over the residue field has codimension `r`. -/
noncomputable def parahoricQuotientEquivNeighborLattices (R : Type*) [CommRing R] [IsLocalRing R]
    {k r : ℕ} (hr : r ≤ k) :
    GL (Fin k) R ⧸ parahoricSubgroup (twoBlockLabel r) (maximalIdeal R) ≃
      {L : Submodule R (Fin k → R) // maximalIdeal R • ⊤ ≤ L ∧
        finrank (ResidueField R) ((Fin k → ResidueField R) ⧸ L.map (residuePi R (Fin k))) = r} :=
  let Q := zeroPrefixSubspace (ResidueField R) k r
  (Subgroup.quotientEquivOfEq (SetLike.ext fun g ↦
    (mem_stabilizer_zeroPrefixSubspace_residue_iff (r := r) g).symm)).trans <|
    (orbitEquivQuotientStabilizer (GL (Fin k) R) Q).symm.trans
      (residueOrbitEquivNeighborLattices hr)

/-- On a left coset represented by `g`, the lattice is the image of the standard neighbour
under the column action of `g`. -/
@[simp]
theorem coe_parahoricQuotientEquivNeighborLattices_mk (hr : r ≤ k) (g : GL (Fin k) R) :
    (parahoricQuotientEquivNeighborLattices R hr (QuotientGroup.mk g)).val =
      (standardParahoricLattice R k r).map g.val.mulVecLin := by
  rw [parahoricQuotientEquivNeighborLattices, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    Equiv.trans_apply]
  let Q := zeroPrefixSubspace (ResidueField R) k r
  change ((orbitEquivQuotientStabilizer (GL (Fin k) R) Q).symm g).val.comap
    (residuePi R (Fin k)) = _
  rw [orbitEquivQuotientStabilizer_symm_apply]
  exact comap_residue_smul g Q

end TauCeti.GeneralLinear

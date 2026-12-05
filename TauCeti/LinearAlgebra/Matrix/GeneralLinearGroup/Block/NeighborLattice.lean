/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.TwoBlockLabel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.RingTheory.LocalRing.ResidueField.Pi
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift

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

open IsLocalRing Matrix Module MulAction
open scoped Pointwise

namespace TauCeti.GeneralLinear

variable {R : Type*} [CommRing R] [IsLocalRing R] {k r : ℕ}

/-- The subspace modulo the maximal ideal which cuts out the standard parahoric lattice. -/
private noncomputable def standardResidueSubspace (r : ℕ) :
    Submodule (ResidueField R) (Fin k → ResidueField R) :=
  Submodule.pi {i : Fin k | (i : ℕ) < r} fun _ ↦ ⊥

private theorem mem_standardResidueSubspace {v : Fin k → ResidueField R} :
    v ∈ standardResidueSubspace r ↔ ∀ i : Fin k, (i : ℕ) < r → v i = 0 := by
  simp [standardResidueSubspace]

/-- The standard neighbour, with its first `r` coordinates in the maximal ideal. -/
noncomputable def standardParahoricLattice (R : Type*) [CommRing R] [IsLocalRing R] (k r : ℕ) :
    Submodule R (Fin k → R) :=
  (standardResidueSubspace r).comap (residuePi R (Fin k))

/-- Membership in the standard neighbour tests only coordinates below the block boundary. -/
@[simp]
theorem mem_standardParahoricLattice {v : Fin k → R} :
    v ∈ standardParahoricLattice R k r ↔ ∀ i : Fin k, (i : ℕ) < r → v i ∈ maximalIdeal R := by
  simp [standardParahoricLattice, mem_standardResidueSubspace, residue_eq_zero_iff]

/-- The standard neighbour contains the maximal ideal multiple of the ambient module. -/
theorem maximalIdeal_smul_top_le_standardParahoricLattice :
    maximalIdeal R • (⊤ : Submodule R (Fin k → R)) ≤ standardParahoricLattice R k r := by
  rw [← ker_residuePi]
  exact Submodule.comap_mono bot_le

/-- When `π` generates the maximal ideal, the standard neighbour is the column image of the
minuscule diagonal matrix with `π` on the first `r` diagonal entries. -/
theorem range_diagonal_mulVecLin_eq_standardParahoricLattice (π : R)
    (hπ : Ideal.span {π} = maximalIdeal R) :
    (diagonal (fun i : Fin k ↦ if (i : ℕ) < r then π else 1)).mulVecLin.range =
      standardParahoricLattice R k r := by
  refine Submodule.ext fun v ↦ ?_
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, mem_standardParahoricLattice, ← hπ,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨x, rfl⟩ i hi
    exact ⟨x i, by simp only [Matrix.mulVec_diagonal, ite_eq_left hi]⟩
  · intro hv
    have H (i : Fin k) : ∃ t : R, (if (i : ℕ) < r then π else 1) * t = v i := by
      by_cases hi : (i : ℕ) < r
      · obtain ⟨t, ht⟩ := hv i hi
        exact ⟨t, by simpa [hi] using ht.symm⟩
      · exact ⟨v i, by simp [hi]⟩
    choose x hx using H
    exact ⟨x, funext fun i ↦ (Matrix.mulVec_diagonal _ _ i).trans (hx i)⟩

private theorem finrank_quotient_standardResidueSubspace (hr : r ≤ k) :
    finrank (ResidueField R) ((Fin k → ResidueField R) ⧸ standardResidueSubspace r) = r := by
  let F := ResidueField R
  let p := LinearMap.funLeft F F (Fin.castLE hr)
  have hp : LinearMap.ker p = standardResidueSubspace r := by
    refine Submodule.ext fun v ↦ ?_
    rw [mem_standardResidueSubspace]
    simp only [LinearMap.mem_ker, funext_iff, p, LinearMap.funLeft_apply, Pi.zero_apply]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h (Fin.castLE hr i) i.isLt⟩
  rw [← hp, (p.quotKerEquivOfSurjective
    (LinearMap.funLeft_surjective_of_injective F F _ (Fin.castLE_injective hr))).finrank_eq]
  simp [F]

/-- The action through reduction, used only to apply orbit–stabilizer. -/
noncomputable local instance residueSubmoduleAction : MulAction (GL (Fin k) R)
    (Submodule (ResidueField R) (Fin k → ResidueField R)) :=
  MulAction.compHom _ (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp
    (Matrix.GeneralLinearGroup.map (residue R)))

private theorem residue_smul_eq_map (g : GL (Fin k) R)
    (P : Submodule (ResidueField R) (Fin k → ResidueField R)) :
    g • P = P.map ((g.val.map (residue R)).mulVecLin) := by
  exact congrArg (P.map ·) (Matrix.GeneralLinearGroup.coe_toLin
    (Matrix.GeneralLinearGroup.map (residue R) g))

private theorem mem_stabilizer_standardResidueSubspace_iff (g : GL (Fin k) R) :
    g ∈ stabilizer (GL (Fin k) R) (standardResidueSubspace (R := R) (k := k) r) ↔
      g ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal R) := by
  rw [mem_stabilizer_iff, residue_smul_eq_map, mem_parahoricSubgroup]
  simp only [twoBlockLabel_lt_iff, ← residue_eq_zero_iff, and_imp]
  constructor
  · intro hg i j hi hj
    have hv : Pi.single j (1 : ResidueField R) ∈ standardResidueSubspace r :=
      mem_standardResidueSubspace.mpr fun t ht ↦ Pi.single_eq_of_ne (by
        intro h
        exact (not_lt_of_ge hj) (h ▸ ht)) _
    have hmem := Submodule.mem_map_of_mem (f := (g.val.map (residue R)).mulVecLin) hv
    rw [hg] at hmem
    simpa [Matrix.mulVec_single_one] using (mem_standardResidueSubspace.mp hmem) i hi
  · intro hg
    let a := Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map (residue R) g)
    rw [← Matrix.GeneralLinearGroup.val_map_apply, ← Matrix.GeneralLinearGroup.coe_toLin]
    apply Submodule.units_smul_eq_of_forall_mem a _ rfl
    intro v hv
    refine mem_standardResidueSubspace.mpr fun i hi ↦ ?_
    rw [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : (j : ℕ) < r
    · rw [mem_standardResidueSubspace.mp hv j hj, mul_zero]
    · simp only [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, hg i j hi
        (Nat.le_of_not_gt hj), zero_mul]

private theorem mem_orbit_standardResidueSubspace_iff (hr : r ≤ k)
    (P : Submodule (ResidueField R) (Fin k → ResidueField R)) :
    P ∈ orbit (GL (Fin k) R) (standardResidueSubspace r) ↔
      finrank (ResidueField R) ((Fin k → ResidueField R) ⧸ P) = r := by
  let F := ResidueField R
  let Q : Submodule F (Fin k → F) := standardResidueSubspace r
  let f := Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp
    (Matrix.GeneralLinearGroup.map (n := Fin k) (residue R))
  have hf : Function.Surjective f := Matrix.GeneralLinearGroup.toLin.surjective.comp
    (Matrix.GeneralLinearGroup.map_surjective _ residue_surjective)
  have ho : P ∈ orbit (GL (Fin k) R) Q ↔ P ∈ orbit (Module.End F (Fin k → F))ˣ Q := by
    simp only [mem_orbit_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨f g, hg⟩, fun ⟨u, hu⟩ ↦ by
      obtain ⟨g, rfl⟩ := hf u
      exact ⟨g, hu⟩⟩
  rw [ho, Submodule.mem_orbit_units_iff]
  have hP := Submodule.finrank_quotient_add_finrank P
  have hQ := Submodule.finrank_quotient_add_finrank Q
  have hQr : finrank F ((Fin k → F) ⧸ Q) = r := finrank_quotient_standardResidueSubspace hr
  dsimp only [F] at hQ hQr ⊢
  omega

private theorem comap_residue_smul (g : GL (Fin k) R)
    (P : Submodule (ResidueField R) (Fin k → ResidueField R)) :
    (g • P).comap (residuePi R (Fin k)) =
      (P.comap (residuePi R (Fin k))).map g.val.mulVecLin := by
  let ρ := residuePi R (Fin k)
  have hcomm (a : GL (Fin k) R) (v : Fin k → R) :
      ρ (a.val *ᵥ v) = (a.val.map (residue R)) *ᵥ ρ v := by
    have hv : ρ v = residue R ∘ v := congrFun coe_residuePi v
    ext i
    rw [hv]
    simpa only [ρ, residuePi_apply] using RingHom.map_mulVec (residue R) a.val v i
  rw [residue_smul_eq_map]
  refine le_antisymm ?_ ?_
  · intro v hv
    obtain ⟨y, hy, h⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hv)
    refine Submodule.mem_map.mpr ⟨g⁻¹.val *ᵥ v, ?_, ?_⟩
    · rw [Submodule.mem_comap, hcomm, ← h, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, Units.inv_mul,
        map_one, Matrix.one_mulVec]
      exact hy
    · simp [Matrix.mulVec_mulVec]
  · rintro _ ⟨v, hv, rfl⟩
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, hcomm]
    exact Submodule.mem_map_of_mem hv

/-- The left cosets of the two-block parahoric classify all submodules containing `𝔪 R^k`
whose image over the residue field has codimension `r`. -/
noncomputable def parahoricQuotientEquivNeighborLattices (R : Type*) [CommRing R] [IsLocalRing R]
    {k r : ℕ} (hr : r ≤ k) :
    GL (Fin k) R ⧸ parahoricSubgroup (twoBlockLabel r) (maximalIdeal R) ≃
      {L : Submodule R (Fin k → R) // maximalIdeal R • ⊤ ≤ L ∧
        finrank (ResidueField R) ((Fin k → ResidueField R) ⧸ L.map (residuePi R (Fin k))) = r} :=
  let Q : Submodule (ResidueField R) (Fin k → ResidueField R) := standardResidueSubspace r
  (Subgroup.quotientEquivOfEq (SetLike.ext fun g ↦
    (mem_stabilizer_standardResidueSubspace_iff (r := r) g).symm)).trans <|
    (orbitEquivQuotientStabilizer (GL (Fin k) R) Q).symm.trans <| {
      toFun := fun P ↦ ⟨P.val.comap (residuePi R (Fin k)), by
        rw [← ker_residuePi]
        exact Submodule.comap_mono bot_le, by
        rw [Submodule.map_comap_eq_of_surjective residuePi_surjective]
        exact (mem_orbit_standardResidueSubspace_iff hr _).mp P.property⟩
      invFun := fun L ↦ ⟨L.val.map (residuePi R (Fin k)),
        (mem_orbit_standardResidueSubspace_iff hr _).mpr L.property.2⟩
      left_inv := fun P ↦ Subtype.ext (Submodule.map_comap_eq_of_surjective residuePi_surjective _)
      right_inv := fun L ↦ Subtype.ext (Submodule.comap_map_eq_self (by
        simpa only [ker_residuePi] using L.property.1)) }

/-- On a left coset represented by `g`, the lattice is the image of the standard neighbour
under the column action of `g`. -/
@[simp]
theorem coe_parahoricQuotientEquivNeighborLattices_mk (hr : r ≤ k) (g : GL (Fin k) R) :
    (parahoricQuotientEquivNeighborLattices R hr (QuotientGroup.mk g)).val =
      (standardParahoricLattice R k r).map g.val.mulVecLin := by
  simpa only [parahoricQuotientEquivNeighborLattices, Equiv.trans_apply,
    Subgroup.quotientEquivOfEq_mk, orbitEquivQuotientStabilizer_symm_apply, Equiv.coe_fn_mk,
    standardParahoricLattice] using comap_residue_smul g (standardResidueSubspace r)

end TauCeti.GeneralLinear

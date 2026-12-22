/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.OfLattice
public import TauCeti.NumberTheory.Height.LatticeOverPairs.SpanningCompletion
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Analysis.SpecialFunctions.Log.ProdPowDvd

/-!
# Index and the lower bound on the twisted lattice of an integral lattice

Let `L ⊂ ℚ^C` be a `ℤ`-submodule on which a positive definite rational matrix `G` is integral,
and consider its twisted lattice `TauCeti.TwistedLattice.ofLattice`. Let `y` be a family whose
coordinates are rational vectors `r`, independent over `ℚ`, and let
`A = ℤ·r ∩ L` have finite index `[ℤ·r : A]` in `ℤ·r`. Then `y` has index at most
`log [ℤ·r : A]`: at every pair, the matrix expressing a `ℤ`-basis of `A` in `r` (from the Smith
normal form) makes `y` integral, and its determinant is `±[ℤ·r : A]`, whose norm at a pair over
`ℓ` is `ℓ ^ (-v_ℓ [ℤ·r : A])` (`TauCeti.PrimePadicIso.norm_intCast_eq`).

When `y` is a basis of the ambient space, the lower bound for covolume and index
(`TauCeti.TwistedLattice.CovolumeLE.add_two_mul_index_nonneg_of_span_union_eq_top`) applies with
no auxiliary vectors and the trivial twist at every pair, and gives `0 ≤ c + 2 δ` whenever `y`
has covolume at most `c` and index at most `δ`. For `y` with rational coordinates `r`, the
covolume of `y` is the Gram determinant `disc(ℤ·r) = det (rᵀ G r)`
(`TauCeti.TwistedLattice.covolumeLE_iff_det_le`), so with the index bound above this lower
bound gives `disc(ℤ·r) [ℤ·r : A] ^ 2 ≥ 1`, that is `disc(A) ≥ 1`.

## Main results

* `TauCeti.TwistedLattice.indexLe_ofLattice_log_relIndex`: a family with rational coordinates
  `r` has index at most `log [ℤ·r : ℤ·r ∩ L]`.
* `TauCeti.TwistedLattice.ofLattice_add_two_mul_index_nonneg`: for a basis `y`, covolume at most
  `c` and index at most `δ` give `0 ≤ c + 2 δ`.
-/

public section

open Matrix Module

open scoped ComplexOrder InnerProductSpace

namespace TauCeti

namespace TwistedLattice

open PrimePadicIso

section Index

variable {C V S n : Type*} [Fintype C] [AddCommMonoid V] [Module ℂ V] [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] [Fintype n] [DecidableEq n]
  (lift : V →ₗ[ℂ] S) (coord : S →ₗ[ℂ] (C → ℂ)) (G : Matrix C C ℚ)
  (hpos : (G.map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ x y : S, ⟪x, y⟫_ℂ = star (coord x) ⬝ᵥ (G.map (algebraMap ℚ ℂ) *ᵥ coord y))
  (L : Submodule ℤ (C → ℚ)) (hL : ∀ v ∈ L, ∀ w ∈ L, ∃ n : ℤ, v ⬝ᵥ (G *ᵥ w) = n)

/-- **Index of a rational family.** For the twisted lattice of `L`, a family `y` whose
coordinates are rational vectors `r`, independent over `ℚ`, such that `ℤ·r ∩ L` has finite index
in `ℤ·r`, has index at most `log [ℤ·r : ℤ·r ∩ L]`. -/
theorem indexLe_ofLattice_log_relIndex {y : n → V} {r : n → C → ℚ}
    (hyr : ∀ i, coord (lift (y i)) = fun c ↦ (r i c : ℂ)) (hr : LinearIndependent ℚ r)
    (hfin : L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup ≠ 0) :
    IndexLe (ofLattice lift coord G hpos hinner L hL).integralVectors y
      (Real.log (L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup)) := by
  set M := Submodule.span ℤ (Set.range r)
  set D := L.toAddSubgroup.relIndex M.toAddSubgroup
  let bM : Basis n ℤ M := Basis.span (hr.restrict_scalars' ℤ)
  have : Module.Free ℤ M := Module.Free.of_basis bM
  have : Module.Finite ℤ M := Module.Finite.of_basis bM
  let N : Submodule ℤ M := L.comap M.subtype
  -- `relIndex` is the index of `L.toAddSubgroup.addSubgroupOf M.toAddSubgroup`, which is
  -- `L.toAddSubgroup.comap M.toAddSubgroup.subtype`, that is `N.toAddSubgroup`, by definition.
  have hND : N.toAddSubgroup.index = D := rfl
  obtain ⟨k, snf⟩ := N.smithNormalForm bM
  have hk : k = Fintype.card n := snf.toAddSubgroup_index_ne_zero_iff.mp (hND ▸ hfin)
  let bN : Basis n ℤ N := snf.bN.reindex (Fintype.equivFinOfCardEq hk.symm).symm
  have hdet : (bM.det ((↑) ∘ bN)).natAbs = D := by
    -- The index of `N.toAddSubgroup` is `Nat.card (M ⧸ N)` by definition.
    rw [Submodule.natAbs_det_basis_change bM N bN, ← hND]
    rfl
  -- The matrix of `bN` in the basis `r` of `M`: its rows have coordinates in `L`.
  let U : Matrix n n ℤ := (bM.toMatrix ((↑) ∘ bN))ᵀ
  have hU : U.det = bM.det ((↑) ∘ bN) := by
    rw [Matrix.det_transpose, Basis.det_apply]
  have hrow (i : n) : ∑ j, U i j • r j = ((bN i : M) : C → ℚ) := by
    have h := bM.sum_repr (bN i : M)
    have h' := congrArg (fun x : M ↦ (x : C → ℚ)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    rw [← h']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [U, bM, Matrix.transpose_apply, Basis.toMatrix_apply, Function.comp_apply]
    congr 1
    rw [Basis.span_apply (hr.restrict_scalars' ℤ) j]
  refine indexLe_iff.mpr ⟨fun p ↦ (D.factorization p : ℝ), fun p _ ↦ Nat.cast_nonneg _,
    fun S _ ↦ Nat.sum_factorization_mul_log_le_log D S, fun ι ↦ ?_⟩
  refine ⟨U.map (Int.castRingHom ι.integers), ?_, fun i ↦ ?_⟩
  · have hU0 : U.det ≠ 0 := by
      rw [hU]
      exact Int.natAbs_ne_zero.mp (hdet ▸ hfin)
    have hdetC : ((U.map (Int.castRingHom ι.integers)).det : ℂ) = (U.det : ℂ) := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simp
    rw [hdetC, ι.norm_intCast_eq hU0, hU, hdet]
  · rw [mem_integralVectors_ofLattice_iff]
    refine Submodule.subset_span ⟨(bN i : M), (bN i).property, ?_⟩
    rw [← hrow i, map_sum, map_sum]
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.map_apply, Subring.smul_def,
      map_smul, hyr, smul_eq_mul, zsmul_eq_mul]
    push_cast
    simp

end Index

section Basis

variable {C V S n : Type*} [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Fintype n]
  [DecidableEq n]
  (lift : V →ₗ[ℂ] S) (coord : S →ₗ[ℂ] (C → ℂ)) (G : Matrix C C ℚ)
  (hpos : (G.map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ x y : S, ⟪x, y⟫_ℂ = star (coord x) ⬝ᵥ (G.map (algebraMap ℚ ℂ) *ᵥ coord y))
  (L : Submodule ℤ (C → ℚ)) (hL : ∀ v ∈ L, ∀ w ∈ L, ∃ n : ℤ, v ⬝ᵥ (G *ᵥ w) = n)

/-- **The lower bound for a basis.** For the twisted lattice of `L` with injective `lift`, a
basis `y` of `V` with covolume at most `c` and index at most `δ` has `0 ≤ c + 2 δ`: the lower
bound for covolume and index with no auxiliary vectors and the trivial twist at every pair. -/
theorem ofLattice_add_two_mul_index_nonneg (hlift : Function.Injective lift) {y : n → V}
    (hy : LinearIndependent ℂ y) (hspan : Submodule.span ℂ (Set.range y) = ⊤) {c δ : ℝ}
    (hc : (ofLattice lift coord G hpos hinner L hL).CovolumeLE y c)
    (hδ : IndexLe (ofLattice lift coord G hpos hinner L hL).integralVectors y δ) :
    0 ≤ c + 2 * δ := by
  have hl : Function.Injective ((ofLattice lift coord G hpos hinner L hL).lift 1) := by
    rwa [ofLattice_lift]
  have hvol : HeightLe (fun _ ↦ ((((ofLattice lift coord G hpos hinner L hL).lift 1).normDet ^ 2 /
      ((ofLattice lift coord G hpos hinner L hL).lift 1).normDet ^ 2 : ℝ) : ℂ)) 0 := by
    rcases eq_or_ne lift.normDet 0 with h0 | h0
    · convert heightLe_zero 0 using 1
      funext
      simp [h0]
    · convert heightLe_one using 1
      funext
      simp [h0]
  have h := hc.add_two_mul_index_nonneg_of_span_union_eq_top hδ hy (A := ∅) (by simpa using hspan)
    (fun _ ↦ 1) (fun _ ↦ ofLattice_allowed ..) (fun _ ↦ 1) hl (fun _ ↦ hl) (by simp)
    (short := 0) (by simp) (denom := 0) (by convert heightLe_one using 1; funext; simp) hvol
  have hcard : (Fintype.card n : ℝ) = finrank ℂ V := by
    rw [← finrank_span_eq_card hy, hspan, finrank_top]
  rw [hcard, sub_self, zero_mul, add_zero, add_zero] at h
  exact h

end Basis

end TwistedLattice

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.IndexOverPairs
public import TauCeti.NumberTheory.Height.LatticeOverPairs.Covolume
import TauCeti.LinearAlgebra.Basis.MappedFamilies
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Covolume

/-!
# Remainder bounds from twisted lattices

To compare covolume bounds, choose a basis of the span of the selected translates from
images of the short generators themselves. Its vectors inherit the upper squared-norm
bound, while the number of translates controls the index of the whole family. The
lower bound applies to this same family because it spans almost all of the target.

The comparison follows `New.star_inequality` in `grh/src/New/Reduction/MainInequality.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open Module Real

namespace TauCeti.TwistedLattice

/-- Bound the weighted remainder `r` when the selected translates of `short` span almost all
of the target. The squared-norm and index bounds on these translates are compared with the
lower bound for covolume plus twice the index of each sufficiently large independent family.
Here `H` is the common main amount and `A` is the number of places times the large jet order.
If `short` spans the source `U`, the span condition is just a dimension bound on the sum of the
ranges of the selected maps. -/
theorem weightedRemainder_le_of_twisted_lattice
    {T C U V Θ : Type*} [One T] [Fintype C] [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid V] [Module ℂ V] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) (P : Θ → U →ₗ[ℂ] V) (t : Finset Θ) (short : Set U)
    {b A H r : ℝ} (hb : 64 ≤ log b) (hd : 0 < finrank ℂ V) (hA : 0 ≤ A)
    (hH : 0 ≤ H + A * log b ^ 4)
    (hspan : (1 - 4 / b ^ 2) * finrank ℂ V ≤
      (finrank ℂ ↥(⨆ s ∈ t, (Submodule.span ℂ short).map (P s)) : ℝ))
    (hcost : (t.card : ℝ) * finrank ℂ U ≤ 5 * log (1 + 2 * b ^ 2) * finrank ℂ V)
    (hshort : ∀ s ∈ t, ∀ v ∈ short, ∀ σ,
      L.normSqAt σ (P s v) ≤ exp (H - r + A * log b ^ 4))
    (hindex : ∀ {n : ℕ} (y : Fin n → V), (∀ j, y j ∈ ⋃ s ∈ t, P s '' short) →
      PrimePadicIso.IndexLe L.integralVectors y (t.card * finrank ℂ U * (2 * (A * log b ^ 3))))
    (hlower : ∀ {n : ℕ} (y : Fin n → V) {c i : ℝ}, LinearIndependent ℂ y →
      (1 - 4 / b ^ 2) * finrank ℂ V ≤ (n : ℝ) → L.CovolumeLE y c →
      PrimePadicIso.IndexLe L.integralVectors y i →
      (finrank ℂ V : ℝ) * (H - 3 * A * log b ^ 4) ≤ c + 2 * i) :
    r ≤ A * log b ^ 5 := by
  classical
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let := Module.finite_of_finrank_pos hd
  let W : Submodule ℂ V := ⨆ s : t, (Submodule.span ℂ short).map (P s)
  have hW : W = ⨆ s ∈ t, (Submodule.span ℂ short).map (P s) := by
    simp only [W, iSup_subtype']
  obtain ⟨k, basis, v, hv⟩ := exists_basis_iSup_map (fun s : t ↦ P s) (fun _ ↦ short)
  let n := finrank ℂ W
  have hn : Fintype.card (Σ s : t, Fin (k s)) = n := (finrank_eq_card_basis basis).symm
  -- Number the basis by `Fin n` so both arithmetic bounds can use it directly.
  let e := (Fintype.equivFin (Σ s : t, Fin (k s))).trans (finCongr hn)
  let y : Fin n → V := fun j ↦ (basis (e.symm j) : V)
  have hy (j : Fin n) : ∃ s ∈ t, ∃ u ∈ short, P s u = y j := by
    let p := e.symm j
    exact ⟨p.1, p.1.property, v p.1 p.2, (v p.1 p.2).property, (hv p.1 p.2).symm⟩
  have hindep : LinearIndependent ℂ y :=
    (basis.linearIndependent.comp _ e.symm.injective).map' W.subtype W.ker_subtype
  have hlarge : (1 - 4 / b ^ 2) * (finrank ℂ V : ℝ) ≤ n := by
    exact hspan.trans_eq (congrArg (fun M : Submodule ℂ V ↦ (finrank ℂ M : ℝ)) hW).symm
  have hcov : L.CovolumeLE y (n * (H - r + A * log b ^ 4)) := by
    have hc := L.covolumeLE_sum_of_normSqAt_le (y := y) (h := fun _ ↦ H - r + A * log b ^ 4)
      (fun σ j ↦ by
        obtain ⟨s, hs, u, hu, h⟩ := hy j
        rw [← h]
        exact hshort s hs u hu σ)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
    exact hc
  have hidx := hindex y fun j ↦ by
    obtain ⟨s, hs, u, hu, h⟩ := hy j
    exact Set.mem_iUnion₂.mpr ⟨s, hs, h ▸ Set.mem_image_of_mem (P s) hu⟩
  have hbudget : (t.card : ℝ) * finrank ℂ U * (2 * (A * log b ^ 3)) ≤
      (finrank ℂ V : ℝ) * (10 * log (1 + 2 * b ^ 2) * (A * log b ^ 3)) := by
    calc
      _ ≤ (5 * log (1 + 2 * b ^ 2) * finrank ℂ V) * (2 * (A * log b ^ 3)) :=
        mul_le_mul_of_nonneg_right hcost (by positivity)
      _ = _ := by ring
  exact OneSidedBound.weightedRemainder_le_of_covolume_bounds hb hd W.finrank_le hlarge hA hH
    le_rfl hbudget (hlower y hindep hlarge hcov hidx)

end TauCeti.TwistedLattice

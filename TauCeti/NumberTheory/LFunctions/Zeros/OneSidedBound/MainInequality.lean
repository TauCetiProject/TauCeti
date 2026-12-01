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
# The main inequality from short spanning images

The short generators of the source need not be a basis, and their images under different
translates can have relations. Choose an independent family from the actual images, so the
pointwise size estimate and the index bound for a single translate both apply. The lower
covolume-plus-index bound then controls the weighted prime remainder.

The comparison is that of `New.star_inequality` in `New/Reduction/MainInequality.lean` of
[lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean
-/

public section

open Module Real

namespace TauCeti.OneSidedBound

/-- Suppose that a finite choice of translates of short vectors spans all but a fraction
`4 / b²` of a target with a twisted lattice. Given the bound on the number of translates,
the squared-norm bound on their short images, the index bound per translate, and the lower
bound on covolume plus twice the index for near-full-rank families, the weighted remainder
`r` satisfies `r ≤ A * (log b)^5`. Here `A` is the scale factor in the error terms and `H` is
the common main amount in the upper and lower bounds. -/
theorem weightedRemainder_le_of_short_spanning_images
    {T C U V ι : Type*} [One T] [Fintype C] [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid V] [Module ℂ V] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) (f : ι → U →ₗ[ℂ] V) (t : Finset ι) (short : Set U)
    {b A H r : ℝ} (hb : 64 ≤ log b) (hd : 0 < finrank ℂ V) (hA : 0 ≤ A)
    (hH : 0 ≤ H + A * log b ^ 4)
    (hcount : (t.card : ℝ) * finrank ℂ U ≤ 5 * log (1 + 2 * b ^ 2) * finrank ℂ V)
    (hspan : (1 - 4 / b ^ 2) * finrank ℂ V ≤
      (finrank ℂ ↥(⨆ s ∈ t, (Submodule.span ℂ short).map (f s)) : ℝ))
    (hnorm : ∀ s ∈ t, ∀ u ∈ short, ∀ σ : ℂ ≃+* ℂ,
      L.normSqAt σ (f s u) ≤ exp (H - r + A * log b ^ 4))
    (hindex : ∀ s ∈ t, ∀ {J : Type} [Fintype J] [DecidableEq J] (y : J → V),
      (∀ j, y j ∈ f s '' short) →
      PrimePadicIso.IndexLe L.integralVectors y (finrank ℂ U * (2 * A * log b ^ 3)))
    (hlower : ∀ {n : ℕ} {y : Fin n → V} {c δ : ℝ}, LinearIndependent ℂ y →
      (1 - 4 / b ^ 2) * finrank ℂ V ≤ (n : ℝ) →
      L.CovolumeLE y c → PrimePadicIso.IndexLe L.integralVectors y δ →
      finrank ℂ V * (H - 3 * A * log b ^ 4) ≤ c + 2 * δ) :
    r ≤ A * log b ^ 5 := by
  classical
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let : Module.Finite ℂ V := Module.finite_of_finrank_pos hd
  -- Keep the translate label of each selected vector when reindexing the basis by `Fin n`.
  obtain ⟨k, basis, v, hv⟩ := exists_basis_iSup_map (fun s : t ↦ f s) (fun _ ↦ short)
  let W : Submodule ℂ V := ⨆ s : t, (Submodule.span ℂ short).map (f s)
  have hW : W = ⨆ s ∈ t, (Submodule.span ℂ short).map (f s) := by
    simp only [W, iSup_subtype']
  let n := Fintype.card (Σ s : t, Fin (k s))
  let e : Fin n ≃ (Σ s : t, Fin (k s)) := (Fintype.equivFin _).symm
  let y : Fin n → V := fun j ↦ (basis (e j) : V)
  have hindep : LinearIndependent ℂ y :=
    (basis.linearIndependent.map' W.subtype (Submodule.ker_subtype _)).comp _ e.injective
  have hdim : n = finrank ℂ W := (Module.finrank_eq_card_basis basis).symm
  have hrank : (1 - 4 / b ^ 2) * finrank ℂ V ≤ (n : ℝ) := by
    rw [hdim, hW]
    exact hspan
  have himage (j : Fin n) : y j ∈ f (e j).1 '' short :=
    ⟨v (e j).1 (e j).2, (v (e j).1 (e j).2).property, (hv (e j).1 (e j).2).symm⟩
  have hnorm' (σ : ℂ ≃+* ℂ) (j : Fin n) : L.normSqAt σ (y j) ≤ exp (H - r + A * log b ^ 4) := by
    obtain ⟨u, hu, he⟩ := himage j
    rw [← he]
    exact hnorm _ (e j).1.property u hu σ
  have hcov := L.covolumeLE_sum_of_normSqAt_le hnorm'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcov
  -- The index is charged once per translate, not once per vector of the basis.
  have hidx := PrimePadicIso.indexLe_of_mem_biUnion (y := y) (L := L.integralVectors)
    (A := fun s ↦ f s '' short) t hindex fun j ↦
      Set.mem_iUnion₂.mpr ⟨(e j).1, (e j).1.property, himage j⟩
  have hδ : (∑ _ ∈ t, (finrank ℂ U : ℝ) * (2 * A * log b ^ 3)) ≤
      (finrank ℂ V : ℝ) * (10 * log (1 + 2 * b ^ 2) * (A * log b ^ 3)) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc
      _ = ((t.card : ℝ) * finrank ℂ U) * (2 * A * log b ^ 3) := by ring
      _ ≤ (5 * log (1 + 2 * b ^ 2) * finrank ℂ V) * (2 * A * log b ^ 3) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by ring
  exact weightedRemainder_le_of_covolume_bounds hb hd (hdim.trans_le W.finrank_le) hrank hA hH
    le_rfl hδ (hlower hindep hrank hcov hidx)

end TauCeti.OneSidedBound

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.NumberTheory.Height.IndexOverPairs
public import TauCeti.NumberTheory.Height.LatticeOverPairs.Covolume

import TauCeti.NumberTheory.Height.FamilyOverPairs.IndexGram
import TauCeti.NumberTheory.Height.FamilyOverPairs.TwistedCovolume

/-!
# A lower bound on covolume and index in a twisted lattice

Complete a family to a basis using vectors with controlled squared norms. At each prime-adic
embedding choose an allowed lift under which the auxiliary vectors are integral after scaling,
at both that embedding and its conjugate. The product formula bounds the covolume plus twice
the index of the original family from below, with costs for the completion, the scaling, and
the ratio of the squared norm determinants of the lifts.

This is the comparison of `New.TwistedLattice.covolume_add_index_nonneg` in
`grh/src/New/Reduction/Lattices/TwistedLattice.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

namespace TauCeti.TwistedLattice

open PrimePadicIso
open scoped ComplexOrder

/-- The covolume budget of the first block of a basis, plus twice its index budget, is bounded
below by the negative sum of the completion costs. These are the individual squared-length
budgets of the auxiliary vectors, the height budget of the inverse squared scaling factor per
auxiliary vector, and the height budget of the ratio of the distinguished and chosen squared
norm determinants. The scaled auxiliary vectors must be integral for the chosen lift at both
conjugate embeddings, but need not be integral for any other lift. -/
theorem CovolumeLE.add_two_mul_index_nonneg {T C V n p : Type*} [One T] [Fintype C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    [Fintype n] [DecidableEq n] [Fintype p]
    {L : TwistedLattice S C V} {b : Module.Basis (n ⊕ p) ℂ V} {c δ : ℝ}
    (hc : L.CovolumeLE (b ∘ Sum.inl) c)
    (hindex : IndexLe L.integralVectors (b ∘ Sum.inl) δ)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex)
    (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hconj : ∀ ι j,
      L.lift (t ι) ((γ ι : ℂ) • b (Sum.inr j)) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ ι j,
      L.lift (t ι) ((γ ι : ℂ) • b (Sum.inr j)) ∈ L.integral (t ι) ι (ht ι))
    {short : p → ℝ} {denom volume : ℝ}
    (hshort : ∀ (σ : ℂ ≃+* ℂ) j, L.normSqAt σ (b (Sum.inr j)) ≤ Real.exp (short j))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : HeightLe (fun ι ↦
      (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ)) volume) :
    0 ≤ c + 2 * δ + (∑ j, short j) + Fintype.card p * denom + volume := by
  classical
  -- The two local changes of basis use the same index budget at conjugate embeddings.
  have hscaled := hindex.heightLe_scaled_det_gram (b ∘ Sum.inr) (fun ι ↦ L.lift (t ι))
    (fun ι ↦ (γ ι : ℂ))
    (L₁ := fun ι ↦ {x | L.lift (t ι) x ∈ L.integral (t ι) ι.conj (by simpa using ht ι)})
    (L₂ := fun ι ↦ {x | L.lift (t ι) x ∈ L.integral (t ι) ι (ht ι)})
    (fun ι x hx ↦ (L.mem_integralVectors_iff ι.conj).mp (by rwa [conj_def])
      (t ι) (by simpa using ht ι))
    (fun ι x hx ↦ (L.mem_integralVectors_iff ι).mp hx (t ι) (ht ι))
    hconj hint (fun ι _ _ hu hv ↦ L.norm_iso_inner_le_one (t ι) ι (ht ι) hu hv)
  have hfamily (ι : PrimePadicIso) :
      Sum.elim (fun i ↦ L.lift (t ι) (b (Sum.inl i)))
        (fun j ↦ L.lift (t ι) (b (Sum.inr j))) = L.lift (t ι) ∘ b :=
    Sum.elim_comp_inl_inr (L.lift (t ι) ∘ b)
  have hcoord := L.gram_lift_eq (Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr))
  rw [liftCoordMatrix_sumElim, Sum.elim_comp_inl_inr] at hcoord
  have hG := L.posDef_gram.posSemidef
  have hcompleted := (L.covolumeLE_iff.mp hc).fromCols
    (Matrix.covolumeLE_sum_of_forall_norm_diag_le (A := L.liftCoordMatrix (b ∘ Sum.inr)) hG
      (by simpa only [norm_diag_liftCoordMatrix, Function.comp_apply] using hshort)) hG
  have h := (L.lift 1).covolumeBudget_add_nonneg_of_heightLe_scaled_det_gram b
    (fun ι ↦ L.lift (t ι)) γ href hinj hG hcoord hcompleted (k := Fintype.card p)
    (by simpa only [Function.comp_apply, hfamily] using hscaled) hdenom hvolume
  linarith only [h]

end TauCeti.TwistedLattice

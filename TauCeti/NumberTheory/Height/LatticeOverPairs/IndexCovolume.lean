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
# Index and covolume of a twisted lattice

Given a completed basis and a chosen twist at each prime-adic embedding, the index bound
and the local integral pairings control the height of the scaled Gram determinants. The
product formula then gives a lower bound on the distinguished-lift covolume budget in
terms of the index, the auxiliary squared lengths, and the two twist height costs.

The comparison follows `New.TwistedLattice.covolume_add_index_nonneg` in
`New/Reduction/Lattices/TwistedLattice.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open TauCeti.PrimePadicIso
open scoped ComplexOrder

namespace TauCeti.TwistedLattice

/-- The squared covolume budget `c` of the first block of `b`, twice its index budget `δ`,
the auxiliary squared-length budgets, and the two twist height costs sum to a nonnegative
number. The covolume and squared-length bounds are uniform after applying any complex
field automorphism to the distinguished-lift coordinates before evaluating the metric.

At each embedding `ι`, the chosen lift need only carry the scaled auxiliary vectors and the
index submodules `M ι.conj` and `M ι` into the corresponding integral submodules. In particular,
`M` can be `L.integralVectors`, but need not test twists other than the chosen lifts. The
height costs bound the inverse squared scale and the reference-to-twist squared norm
determinant ratio. -/
theorem covolumeBudget_add_two_mul_indexBudget_add_nonneg {T C V I J : Type*}
    [One T] [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype I] [DecidableEq I] [Fintype J]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) (b : Module.Basis (I ⊕ J) ℂ V) (ξ : PrimePadicIso → T)
    (γ : PrimePadicIso → ℂˣ) (hξ : ∀ ι, L.allowed (ξ ι) ι.primeIndex)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (ξ ι)))
    {M : (ι : PrimePadicIso) → Submodule ι.integers V}
    {c δ denom volume : ℝ} {short : J → ℝ}
    (hc : L.CovolumeLE (b ∘ Sum.inl) c) (hindex : IndexLe M (b ∘ Sum.inl) δ)
    (hconj : ∀ ι ⦃u⦄, u ∈ M ι.conj →
      L.lift (ξ ι) u ∈ L.integral (ξ ι) ι.conj (by simpa using hξ ι))
    (hlocal : ∀ ι ⦃u⦄, u ∈ M ι → L.lift (ξ ι) u ∈ L.integral (ξ ι) ι (hξ ι))
    (hshort : ∀ (σ : ℂ ≃+* ℂ) j, L.normSqAt σ (b (Sum.inr j)) ≤ Real.exp (short j))
    (haux : ∀ ι j,
      (γ ι : ℂ) • L.lift (ξ ι) (b (Sum.inr j)) ∈ L.integral (ξ ι) ι.conj (by simpa using hξ ι) ∧
      (γ ι : ℂ) • L.lift (ξ ι) (b (Sum.inr j)) ∈ L.integral (ξ ι) ι (hξ ι))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : let := b.finiteDimensional_of_finite
      HeightLe (fun ι ↦ (↑((L.lift 1).normDet ^ 2 / (L.lift (ξ ι)).normDet ^ 2 : ℝ) : ℂ)) volume) :
    0 ≤ c + 2 * δ + (∑ j, short j) + Fintype.card J * denom + volume := by
  let := b.finiteDimensional_of_finite
  classical
  have hscaled := hindex.heightLe_scaled_det_gram (b ∘ Sum.inr) (fun ι ↦ L.lift (ξ ι))
    (fun ι ↦ (γ ι : ℂ))
    (L₁ := fun ι ↦ L.lift (ξ ι) ⁻¹' ↑(L.integral (ξ ι) ι.conj (by simpa using hξ ι)))
    (L₂ := fun ι ↦ L.lift (ξ ι) ⁻¹' ↑(L.integral (ξ ι) ι (hξ ι)))
    (fun ι u hu ↦ by
      simpa only [Set.mem_preimage, SetLike.mem_coe] using
        hconj ι (u := u) (by rwa [PrimePadicIso.conj_def]))
    (fun ι u hu ↦ by simpa only [Set.mem_preimage, SetLike.mem_coe] using hlocal ι (u := u) hu)
    (fun ι j ↦ by
      simpa only [Set.mem_preimage, SetLike.mem_coe, map_smul, Function.comp_apply]
        using (haux ι j).1)
    (fun ι j ↦ by
      simpa only [Set.mem_preimage, SetLike.mem_coe, map_smul, Function.comp_apply]
        using (haux ι j).2)
    (fun ι _ _ hu hv ↦ by
      simp only [Set.mem_preimage, SetLike.mem_coe] at hu hv
      exact L.norm_iso_inner_le_one (ξ ι) ι (hξ ι) hu hv)
  have hcomp (ι : PrimePadicIso) :
      Sum.elim (L.lift (ξ ι) ∘ b ∘ Sum.inl) (L.lift (ξ ι) ∘ b ∘ Sum.inr) =
        L.lift (ξ ι) ∘ b := by
    rw [← Sum.comp_elim, Sum.elim_comp_inl_inr]
  have hcoord := L.gram_lift_eq (Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr))
  rw [liftCoordMatrix_sumElim, Sum.elim_comp_inl_inr] at hcoord
  exact (L.lift 1).covolumeBudget_add_nonneg_of_heightLe_scaled_det_gram b
    (fun ι ↦ L.lift (ξ ι)) γ href hinj L.posDef_gram.posSemidef hcoord (L.covolumeLE_iff.mp hc)
    (by simpa only [norm_diag_liftCoordMatrix, Function.comp_apply] using hshort)
    (by
      simp only [Function.comp_def] at hcomp ⊢ hscaled
      simpa only [hcomp] using hscaled) hdenom hvolume

end TauCeti.TwistedLattice

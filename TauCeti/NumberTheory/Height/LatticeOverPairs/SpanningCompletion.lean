/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.CompletionBound
import TauCeti.LinearAlgebra.Basis.Completion

/-!
# Lower covolume bounds from short spanning vectors

The product-formula comparison for a twisted lattice can be applied to an independent family
without first exhibiting a basis. If short vectors with integral scaled lifts span the source
along with the independent family, the extra vectors can be chosen from that set. The per-vector
cost is charged only for the codimension of the family.

This is the completion step of `New.Data.integral_forms_long` in
[grh-lean, `New/Determinant/Twist/LongForms.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

open Module

namespace TauCeti.TwistedLattice

open PrimePadicIso

/-- Short vectors whose scaled lifts are integral at both conjugate embeddings supply a
completion of an independent family if together they span the space. The lower bound on
covolume plus twice index charges the shortness and denominator budgets only for the added
vectors, and the determinant ratio budget once. -/
theorem CovolumeLE.neg_completion_cost_le_add_two_mul_index
    {T C V n : Type*} [One T] [Fintype C] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    {L : TwistedLattice S C V} {y : n → V} {c δ : ℝ}
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ) (hy : LinearIndependent ℂ y)
    {s : Set V} (hs : Submodule.span ℂ (Set.range y ∪ s) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex)
    (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hconj : ∀ ι x, x ∈ s →
      L.lift (t ι) ((γ ι : ℂ) • x) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ ι x, x ∈ s → L.lift (t ι) ((γ ι : ℂ) • x) ∈ L.integral (t ι) ι (ht ι))
    {short denom volume : ℝ}
    (hshort : ∀ (σ : ℂ ≃+* ℂ) x, x ∈ s → L.normSqAt σ x ≤ Real.exp short)
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : HeightLe (fun ι ↦
      (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ)) volume) :
    -((↑(finrank ℂ V - Fintype.card n) : ℝ) * (short + denom) + volume) ≤ c + 2 * δ := by
  obtain ⟨b, hb, hmem⟩ := hy.exists_sum_basis_of_span_union_eq_top hs
  have hleft : b ∘ Sum.inl = y := funext hb
  have h := CovolumeLE.add_two_mul_index_nonneg (hleft.symm ▸ hc) (hleft.symm ▸ hindex)
    t ht γ href hinj (fun ι j ↦ hconj ι _ (hmem j)) (fun ι j ↦ hint ι _ (hmem j))
    (fun σ j ↦ hshort σ _ (hmem j)) hdenom hvolume
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.card_eq_fintype_card] at h
  linarith [mul_add (↑(finrank ℂ V - Fintype.card n) : ℝ) short denom]

end TauCeti.TwistedLattice

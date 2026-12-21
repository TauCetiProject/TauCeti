/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.CompletionBound
import TauCeti.LinearAlgebra.Basis.SumExtend

/-!
# Covolume bounds from a spanning set of auxiliary vectors

A spanning set of short vectors with uniformly cleared denominators gives a lower bound for
covolume plus twice the index of any independent family. The auxiliary cost is paid only for
the missing dimensions. When only a bound on the missing fraction is known, this cost can be
bounded by a budget per ambient dimension.

This is the basis completion step of `New.Data.integral_forms_long` in
`grh/src/New/Determinant/Twist/LongForms.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

namespace TauCeti.TwistedLattice

open Module PrimePadicIso

/-- If an independent family with covolume bound `c` and index bound `δ` spans together with
short auxiliary vectors whose scaled lifts are integral at both conjugate embeddings, then
`c + 2 * δ` is bounded below by the negative of the dimension deficit times `short + denom`,
minus `volume`. Only the missing dimensions incur the squared-length and denominator costs. -/
theorem CovolumeLE.add_two_mul_index_nonneg_of_span_union_eq_top
    {T C V n : Type*} [One T] [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {S : T → Type*} [∀ t, NormedAddCommGroup (S t)]
    [∀ t, InnerProductSpace ℂ (S t)] [Fintype n] [DecidableEq n]
    {L : TwistedLattice S C V} {y : n → V} {c δ : ℝ} (hc : L.CovolumeLE y c)
    (hindex : IndexLe L.integralVectors y δ) (hy : LinearIndependent ℂ y)
    {A : Set V} (hA : Submodule.span ℂ (Set.range y ∪ A) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex)
    (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hint : ∀ ι x, x ∈ A →
      L.lift (t ι) ((γ ι : ℂ) • x) ∈ L.integral (t ι) ι (ht ι) ∧
      L.lift (t ι) ((γ ι : ℂ) • x) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    {short denom volume : ℝ}
    (hshort : ∀ (σ : ℂ ≃+* ℂ) x, x ∈ A → L.normSqAt σ x ≤ Real.exp short)
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : HeightLe (fun ι ↦
      (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ)) volume) :
    0 ≤ c + 2 * δ + (finrank ℂ V - (Fintype.card n : ℝ)) * (short + denom) + volume := by
  obtain ⟨b, hb, hnew⟩ := hy.exists_basis_sum_fin_of_span_union_eq_top hA
  have hleft : b ∘ Sum.inl = y := funext hb
  have h := (hleft.symm ▸ hc).add_two_mul_index_nonneg (hleft.symm ▸ hindex)
    t ht γ href hinj (fun ι j ↦ (hint ι _ (hnew j)).2) (fun ι j ↦ (hint ι _ (hnew j)).1)
    (fun σ j ↦ hshort σ _ (hnew j)) hdenom hvolume
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [Nat.card_eq_fintype_card, Nat.cast_sub hy.fintype_card_le_finrank] at h
  linarith

/-- If the codimension is at most a fraction `ε` of the ambient dimension, the auxiliary cost
is at most `budget` per ambient dimension provided `ε * (short + denom) ≤ budget` and the
combined logarithmic squared-length and denominator cost `short + denom` is nonnegative.
Thus the covolume plus twice the index is bounded below by the negative of that total budget
and the height allowance `volume` for the squared reference-to-chosen determinant ratio. -/
theorem CovolumeLE.add_two_mul_index_ge_of_near_spanning
    {T C V n : Type*} [One T] [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {S : T → Type*} [∀ t, NormedAddCommGroup (S t)]
    [∀ t, InnerProductSpace ℂ (S t)] [Fintype n] [DecidableEq n]
    {L : TwistedLattice S C V} {y : n → V} {c δ : ℝ} (hc : L.CovolumeLE y c)
    (hindex : IndexLe L.integralVectors y δ) (hy : LinearIndependent ℂ y)
    {A : Set V} (hA : Submodule.span ℂ (Set.range y ∪ A) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex)
    (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hint : ∀ ι x, x ∈ A →
      L.lift (t ι) ((γ ι : ℂ) • x) ∈ L.integral (t ι) ι (ht ι) ∧
      L.lift (t ι) ((γ ι : ℂ) • x) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    {short denom volume ε budget : ℝ}
    (hshort : ∀ (σ : ℂ ≃+* ℂ) x, x ∈ A → L.normSqAt σ x ≤ Real.exp short)
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : HeightLe (fun ι ↦
      (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ)) volume)
    (hnear : (1 - ε) * (finrank ℂ V : ℝ) ≤ Fintype.card n)
    (hnonneg : 0 ≤ short + denom) (hcost : ε * (short + denom) ≤ budget) :
    -(finrank ℂ V * budget) - volume ≤ c + 2 * δ := by
  have hprod := hc.add_two_mul_index_nonneg_of_span_union_eq_top hindex hy hA t ht γ href hinj
    hint hshort hdenom hvolume
  have hmissing : (finrank ℂ V : ℝ) - Fintype.card n ≤ ε * finrank ℂ V := by
    linarith only [hnear]
  have hbudget : ((finrank ℂ V : ℝ) - Fintype.card n) * (short + denom) ≤
      finrank ℂ V * budget := calc
    _ ≤ (ε * finrank ℂ V) * (short + denom) := mul_le_mul_of_nonneg_right hmissing hnonneg
    _ = finrank ℂ V * (ε * (short + denom)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
  linarith only [hprod, hbudget]

end TauCeti.TwistedLattice

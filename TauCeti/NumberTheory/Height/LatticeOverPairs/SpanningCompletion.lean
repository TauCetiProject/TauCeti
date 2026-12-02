/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.CompletionBound
import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Completion

/-!
# The covolume and index bound from a spanning set of auxiliary vectors

The product formula for a completed basis gives a bound for an independent family
without having to prescribe its completion. Only the missing dimensions are charged,
and the auxiliary vectors need to be integral after scaling for the selected twists.

The completion step follows `New.Data.integral_forms_long` in
[lsernau/grh-lean, `New/Determinant/Twist/LongForms.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

namespace TauCeti.TwistedLattice

open Module PrimePadicIso
open scoped ComplexOrder

/-- In a twisted lattice, let a set of auxiliary vectors span modulo an independent family
`y`. Assume that their squared lengths at the distinguished lift are bounded by `exp short`
after every field automorphism, and that they are integral after scaling at both embeddings
used in each local Gram pairing. Then the product-formula lower bound for the covolume plus
twice the index of `y` pays `short + denom` per missing dimension, where `denom` bounds the
height of the inverse squared scale. The height bound `volume` for the determinant ratio is
charged just once. -/
theorem CovolumeLE.add_two_mul_index_nonneg_of_span {T C V n : Type*} [One T] [Fintype C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    [Fintype n] [DecidableEq n] {L : TwistedLattice S C V} {y : n → V} {c δ : ℝ}
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ)
    (hy : LinearIndependent ℂ y) {A : Set V} (hspan : Submodule.span ℂ (Set.range y ∪ A) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex) (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hconj : ∀ ι v, v ∈ A →
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ ι v, v ∈ A → L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι (ht ι))
    {short denom volume : ℝ} (hshort : ∀ v ∈ A, ∀ σ, L.normSqAt σ v ≤ Real.exp short)
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : HeightLe (fun ι ↦
      (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ)) volume) :
    0 ≤ c + 2 * δ + (finrank ℂ V - (Fintype.card n : ℝ)) * (short + denom) + volume := by
  have hcoord : L.liftCoordMatrix y = Matrix.of (fun a i ↦ L.coord (L.lift 1 (y i)) a) := by
    ext i j
    simp
  obtain ⟨b, hb, hA, _⟩ := hy.exists_basis_completion_of_covolumeLE hspan
    (fun v ↦ L.coord (L.lift 1 v)) L.posDef_gram.posSemidef (hcoord ▸ L.covolumeLE_iff.mp hc)
    (fun v hv σ ↦ by
      let w := σ ∘ L.coord (L.lift 1 v)
      rw [← Complex.re_eq_norm.mpr (L.posDef_gram.posSemidef.dotProduct_mulVec_nonneg w)]
      exact (L.normSqAt_def σ v) ▸ hshort v hv σ)
  have hby : b ∘ Sum.inl = y := funext hb
  have h := CovolumeLE.add_two_mul_index_nonneg (b := b) (by rwa [hby]) (by rwa [hby]) t ht γ
    href hinj (fun ι j ↦ hconj ι _ (hA j)) (fun ι j ↦ hint ι _ (hA j))
    (fun σ j ↦ hshort _ (hA j) σ) hdenom hvolume
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hy.fintype_card_le_finrank, mul_add, add_assoc] using h

end TauCeti.TwistedLattice

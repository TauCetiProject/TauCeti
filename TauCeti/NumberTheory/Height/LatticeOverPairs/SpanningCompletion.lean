/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.CompletionBound

import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Completion

/-!
# Completing a twisted-lattice family from a spanning set

To bound the covolume plus twice the index from below, one need not supply a basis in advance.
A set of short vectors with controlled denominators for the chosen lifts suffices if it spans
modulo the original family. Only the codimension of that family is charged for the completion.

This is the completion step of `New.Data.integral_forms_long` in
[lsernau/grh-lean, `New/Determinant/Twist/LongForms.lean`][long-forms].

[long-forms]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

open Module
open scoped ComplexOrder

namespace TauCeti.TwistedLattice

open PrimePadicIso

/-- Bound the covolume plus twice the index of a linearly independent family using auxiliary
vectors that span modulo the family. Each added vector costs at most `short + denom`. At a
pair `ι`, its scaled lift must be integral both at `ι` and at `ι.conj` for the *same* twist
`t ι`. The twists at `ι` and `ι.conj` need not themselves agree. -/
theorem CovolumeLE.add_two_mul_index_nonneg_of_span {T C V n : Type*} [One T] [Fintype C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    [Fintype n] [DecidableEq n] {L : TwistedLattice S C V} {y : n → V} {c δ : ℝ}
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ)
    (hy : LinearIndependent ℂ y) {A : Set V} (hspan : Submodule.span ℂ (Set.range y ∪ A) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex)
    (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hconj : ∀ ι v, v ∈ A →
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ ι v, v ∈ A →
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι (ht ι))
    {short denom volume : ℝ}
    (hshort : ∀ v ∈ A, ∀ σ : ℂ ≃+* ℂ, L.normSqAt σ v ≤ Real.exp short)
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : HeightLe (fun ι ↦
      (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ)) volume) :
    0 ≤ c + 2 * δ + (finrank ℂ V - Fintype.card n : ℕ) * (short + denom) + volume := by
  have hcoord : (Matrix.of fun i j ↦ (L.coord ∘ L.lift 1) (y j) i) = L.liftCoordMatrix y := by
    ext i j
    simp
  obtain ⟨b, hleft, hright, _⟩ := hy.exists_basis_completion_of_covolumeLE hspan
    (L.coord ∘ L.lift 1) L.posDef_gram.posSemidef (hcoord.symm ▸ L.covolumeLE_iff.mp hc)
    (h := short) (by
      intro v hv σ
      have h := Complex.re_eq_norm.mpr (L.posDef_gram.posSemidef.dotProduct_mulVec_nonneg
        (σ ∘ L.coord (L.lift 1 v)))
      simp only [Function.comp_apply]
      rw [← h]
      simpa only [L.normSqAt_def, Function.comp_def] using hshort v hv σ)
  have heq : b ∘ Sum.inl = y := funext hleft
  have h := (heq ▸ hc : L.CovolumeLE (b ∘ Sum.inl) c).add_two_mul_index_nonneg
    (heq ▸ hindex) t ht γ href hinj
    (fun ι j ↦ hconj ι _ (hright j)) (fun ι j ↦ hint ι _ (hright j))
    (fun σ j ↦ hshort _ (hright j) σ) hdenom hvolume
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_add,
    add_assoc] using h

end TauCeti.TwistedLattice

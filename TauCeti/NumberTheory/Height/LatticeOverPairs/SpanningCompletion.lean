/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.CompletionBound

import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Completion

/-!
# Completing independent families in twisted lattices

If a set spans modulo an independent family, one can extend the family to a basis using only
vectors from that set. When these vectors have bounded conjugate norms and their chosen lifts
are integral after scaling, the product formula charges the completion at its codimension.

The completion argument is that of `New.Data.integral_forms_long` in
[lsernau/grh-lean, `New/Determinant/Twist/LongForms.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

namespace TauCeti.TwistedLattice

open PrimePadicIso
open scoped ComplexOrder

/-- An independent family can be completed using a prescribed set that spans modulo the
family. If the added vectors are short and their scaled lifts are integral at the two
conjugate embeddings, the product formula charges the shortness and denominator budgets
once per missing dimension, plus the height of the lift determinant ratio. -/
theorem CovolumeLE.add_two_mul_index_nonneg_of_span {T C V n : Type*} [One T] [Fintype C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    [Fintype n] [DecidableEq n] {L : TwistedLattice S C V} {y : n → V} {c δ : ℝ}
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ) (hy : LinearIndependent ℂ y)
    {U : Set V} (hspan : Submodule.span ℂ (Set.range y ∪ U) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex) (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hconj : ∀ v ∈ U, ∀ ι,
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ v ∈ U, ∀ ι, L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι (ht ι))
    {short denom volume : ℝ} (hshort : ∀ v ∈ U, ∀ σ, L.normSqAt σ v ≤ Real.exp short)
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : HeightLe (fun ι ↦
      (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ)) volume) :
    0 ≤ c + 2 * δ + (↑(Module.finrank ℂ V - Fintype.card n) : ℝ) * (short + denom) + volume := by
  classical
  have hmatrix : L.liftCoordMatrix y = Matrix.of (fun i j ↦ (L.coord ∘ L.lift 1) (y j) i) := by
    ext i j
    simp
  obtain ⟨b, hy', hU, _⟩ := hy.exists_basis_completion_of_covolumeLE hspan
    (L.coord ∘ L.lift 1) L.posDef_gram.posSemidef (hmatrix ▸ L.covolumeLE_iff.mp hc) (h := short)
    (fun v hv σ ↦ by
      rw [← Complex.re_eq_norm.mpr (L.posDef_gram.posSemidef.dotProduct_mulVec_nonneg _)]
      simpa only [L.normSqAt_def, Function.comp_def] using hshort v hv σ)
  have heq : b ∘ Sum.inl = y := funext hy'
  have h := (heq ▸ hc : L.CovolumeLE (b ∘ Sum.inl) c).add_two_mul_index_nonneg
    (heq ▸ hindex) t ht γ href hinj (fun ι j ↦ hconj _ (hU j) ι)
    (fun ι j ↦ hint _ (hU j) ι) (short := fun _ ↦ short)
    (fun σ j ↦ hshort _ (hU j) σ) hdenom hvolume
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add,
    add_assoc] using h

end TauCeti.TwistedLattice

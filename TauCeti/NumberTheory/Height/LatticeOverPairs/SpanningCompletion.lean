/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.CompletionBound
import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Completion

/-!
# The cost of completing an independent family in a twisted lattice

The product-formula bound for a completed basis can be applied without choosing a completion
in advance. If vectors satisfying both the length and integrality bounds span modulo the given
family, only the missing dimension is charged for those bounds.

This is the basis-completion argument in `New.Data.integral_forms_long`,
`grh/src/New/Determinant/Twist/LongForms.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1).
-/

public section

namespace TauCeti.TwistedLattice

open Module PrimePadicIso
open scoped ComplexOrder

/-- Bound logarithmic squared covolume plus twice the index by completing an independent
family with auxiliary vectors. It suffices that the auxiliary vectors span modulo the
family. The common length and denominator costs are paid once per missing dimension.
Only the chosen lift at each pair and its conjugate have to take the scaled auxiliary
vectors to integral vectors. -/
theorem CovolumeLE.add_two_mul_index_nonneg_of_span_eq_top
    {T C V n : Type*} [One T] [Fintype C] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    {L : TwistedLattice S C V} {y : n → V} {c δ : ℝ} (hc : L.CovolumeLE y c)
    (hindex : IndexLe L.integralVectors y δ) (hy : LinearIndependent ℂ y)
    {A : Set V} (hspan : Submodule.span ℂ (Set.range y ∪ A) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex)
    (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hconj : ∀ v ∈ A, ∀ ι,
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ v ∈ A, ∀ ι, L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι (ht ι))
    {short denom volume : ℝ}
    (hshort : ∀ v ∈ A, ∀ σ : ℂ ≃+* ℂ, L.normSqAt σ v ≤ Real.exp short)
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : HeightLe (fun ι ↦
      (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ)) volume) :
    0 ≤ c + 2 * δ + ((finrank ℂ V : ℝ) - Fintype.card n) * (short + denom) + volume := by
  let coord : V → C → ℂ := L.coord ∘ L.lift 1
  have hnorm (v : V) (σ : ℂ ≃+* ℂ) :
      ‖dotProduct (star (σ ∘ coord v)) ((L.gram.map (algebraMap ℚ ℂ)).mulVec (σ ∘ coord v))‖ =
        L.normSqAt σ v := by
    rw [L.normSqAt_def]
    exact (Complex.re_eq_norm.mpr (L.posDef_gram.posSemidef.dotProduct_mulVec_nonneg _)).symm
  have hcoord : Matrix.of (fun i j ↦ coord (y j) i) = L.liftCoordMatrix y := by
    ext i j
    simp [coord]
  obtain ⟨b, hb, hA, _⟩ := hy.exists_basis_completion_of_covolumeLE hspan coord
    L.posDef_gram.posSemidef (hcoord.symm ▸ L.covolumeLE_iff.mp hc)
    (fun v hv σ ↦ (hnorm v σ).trans_le (hshort v hv σ))
  have heq : b ∘ Sum.inl = y := funext hb
  have hc' : L.CovolumeLE (b ∘ Sum.inl) c := heq ▸ hc
  have h := hc'.add_two_mul_index_nonneg (heq ▸ hindex) t ht γ href hinj
    (fun ι j ↦ hconj _ (hA j) ι) (fun ι j ↦ hint _ (hA j) ι)
    (fun σ j ↦ hshort _ (hA j) σ) hdenom hvolume
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin,
    Nat.cast_sub hy.fintype_card_le_finrank] at h
  simpa only [mul_add, add_assoc] using h

end TauCeti.TwistedLattice

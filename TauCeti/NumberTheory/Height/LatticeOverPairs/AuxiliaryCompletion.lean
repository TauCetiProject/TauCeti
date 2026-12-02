/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.CompletionBound
import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Completion

/-!
# Completing independent families in a twisted lattice

An auxiliary set that spans modulo an independent family suffices for the twisted-lattice
product-formula bound. Choose the added basis vectors from that set so that both their length
bounds and their integrality after scaling survive the choice. The completion cost is charged
only on the missing dimensions.

This is the basis-selection step of `New.Data.integral_forms_long` in
`New/Determinant/Twist/LongForms.lean` of [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead1/grh
-/

public section

namespace TauCeti.TwistedLattice

open PrimePadicIso
open scoped ComplexOrder Matrix

/-- The covolume and twice the index of an independent family are bounded below by the
negative of the sum of the determinant-ratio height budget and the completion cost.
The auxiliary vectors need only span together with the original family and be integral,
after the chosen scaling, for the chosen lift at both conjugate embeddings. -/
theorem CovolumeLE.add_two_mul_index_nonneg_of_span_eq_top {T C V n : Type*}
    [One T] [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    [Fintype n] [DecidableEq n] {L : TwistedLattice S C V} {y : n → V} {c δ : ℝ}
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ) (hy : LinearIndependent ℂ y)
    {A : Set V} (hspan : Submodule.span ℂ (Set.range y ∪ A) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex) (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hconj : ∀ ι v, v ∈ A →
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ ι v, v ∈ A → L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι (ht ι))
    {short denom volume : ℝ}
    (hshort : ∀ v ∈ A, ∀ σ : ℂ ≃+* ℂ, L.normSqAt σ v ≤ Real.exp short)
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : HeightLe (fun ι ↦
      (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ)) volume) :
    0 ≤ c + 2 * δ + (↑(Module.finrank ℂ V - Fintype.card n) : ℝ) * (short + denom) + volume := by
  let coord : V → C → ℂ := fun v ↦ L.coord (L.lift 1 v)
  have hcoord (v : V) (σ : ℂ ≃+* ℂ) :
      ‖dotProduct (star (σ ∘ coord v)) (L.gram.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ coord v))‖ =
        L.normSqAt σ v := by
    rw [L.normSqAt_def]
    exact (Complex.re_eq_norm.mpr
      (L.posDef_gram.posSemidef.dotProduct_mulVec_nonneg (σ ∘ coord v))).symm
  have hcov : (Matrix.of fun a i ↦ coord (y i) a).CovolumeLE L.gram c := by
    convert L.covolumeLE_iff.mp hc using 1
    ext i j
    simp [coord]
  obtain ⟨b, hb, hA, _⟩ := hy.exists_basis_completion_of_covolumeLE hspan coord
    L.posDef_gram.posSemidef hcov (fun v hv σ ↦ (hcoord v σ).trans_le (hshort v hv σ))
  have hb' : (b ∘ Sum.inl) = y := funext hb
  have hc' : L.CovolumeLE (b ∘ Sum.inl) c := hb' ▸ hc
  have hi' : IndexLe L.integralVectors (b ∘ Sum.inl) δ := hb' ▸ hindex
  have h := hc'.add_two_mul_index_nonneg hi' t ht γ href hinj
    (fun ι j ↦ hconj ι _ (hA j)) (fun ι j ↦ hint ι _ (hA j))
    (short := fun _ ↦ short) (fun σ j ↦ hshort _ (hA j) σ) hdenom hvolume
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

end TauCeti.TwistedLattice

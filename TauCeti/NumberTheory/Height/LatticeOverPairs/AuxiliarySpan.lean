/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.CompletionBound
import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Completion

/-!
# Covolume and index from a spanning set of short auxiliary vectors

The product-formula bound for a twisted lattice can be applied before any auxiliary basis
has been chosen. If short vectors with a common local clearing scalar span modulo the given
family, extend the family using those vectors. Only the codimension is charged for their
archimedean sizes and clearing scalars.

This is the basis selection in `New.Data.integral_forms_long` in
[lsernau/grh-lean, `New/Determinant/Twist/LongForms.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

namespace TauCeti.TwistedLattice

open Matrix PrimePadicIso
open scoped ComplexOrder

/-- Lower-bound the covolume plus twice the index of an independent family using short vectors
that span modulo it. Each added vector costs `short + denom`; `volume` is the height budget
for the determinant ratio. For each `ι`, the scalar `γ ι` must clear all auxiliary vectors
for the selected twist at both `ι` and `ι.conj`. -/
theorem CovolumeLE.neg_completionCost_le_add_two_mul_index {T C V n : Type*} [One T] [Fintype C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    [Fintype n] [DecidableEq n] {L : TwistedLattice S C V} {y : n → V} {c δ : ℝ}
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ) (hy : LinearIndependent ℂ y)
    {aux : Set V} (hspan : Submodule.span ℂ (Set.range y ∪ aux) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex) (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hint : ∀ ι v, v ∈ aux →
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι (ht ι) ∧
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    {short denom volume : ℝ}
    (hshort : ∀ v ∈ aux, ∀ σ : ℂ ≃+* ℂ, L.normSqAt σ v ≤ Real.exp short)
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : HeightLe (fun ι ↦
      (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ)) volume) :
    -((↑(Module.finrank ℂ V - Fintype.card n) : ℝ) * (short + denom) + volume) ≤ c + 2 * δ := by
  let coord : V → C → ℂ := fun v ↦ L.coord (L.lift 1 v)
  have hnorm (v : V) (hv : v ∈ aux) (σ : ℂ ≃+* ℂ) :
      ‖dotProduct (star (σ ∘ coord v))
        ((L.gram.map (algebraMap ℚ ℂ)) *ᵥ (σ ∘ coord v))‖ ≤ Real.exp short := by
    rw [← Complex.re_eq_norm.mpr (L.posDef_gram.posSemidef.dotProduct_mulVec_nonneg _)]
    simpa only [L.normSqAt_def, coord, Function.comp_def] using hshort v hv σ
  have hcoord : (Matrix.of fun a i ↦ coord (y i) a) = L.liftCoordMatrix y := by
    ext a i
    simp [coord]
  obtain ⟨b, hb, hbaux, _⟩ := hy.exists_basis_completion_of_covolumeLE hspan coord
    L.posDef_gram.posSemidef (hcoord ▸ L.covolumeLE_iff.mp hc) hnorm
  have heq : (b ∘ Sum.inl) = y := funext hb
  have hc' : L.CovolumeLE (b ∘ Sum.inl) c := by simpa only [heq] using hc
  have hindex' : IndexLe L.integralVectors (b ∘ Sum.inl) δ := by simpa only [heq] using hindex
  have h := hc'.add_two_mul_index_nonneg hindex' t ht γ href hinj
    (fun ι j ↦ (hint ι _ (hbaux j)).2) (fun ι j ↦ (hint ι _ (hbaux j)).1)
    (short := fun _ ↦ short) (fun σ j ↦ hshort _ (hbaux j) σ) hdenom hvolume
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h]

end TauCeti.TwistedLattice

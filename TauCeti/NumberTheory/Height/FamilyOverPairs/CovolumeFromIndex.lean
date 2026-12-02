/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Basic
public import TauCeti.NumberTheory.Height.IndexOverPairs
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Completion
import TauCeti.NumberTheory.Height.FamilyOverPairs.GramDeterminant
import TauCeti.NumberTheory.Height.FamilyOverPairs.IndexGram
import TauCeti.NumberTheory.Height.FamilyOverPairs.TwistedCovolume

/-!
# The covolume-index inequality for twisted lifts

At each prime-adic embedding one may use a different lift to estimate the height of a
Gram determinant. A basis completed by short vectors with controlled denominators lets
one combine the prime-adic estimate with the covolume of the original independent family.
This bounds the sum of the covolume budget and twice the index budget from below by the
negative of the basis-completion and determinant-ratio height costs.

The comparison follows `New.TwistedLattice.covolume_add_index_nonneg` and the use of auxiliary
vectors in `New.Data.integral_forms_long` in [lsernau/grh-lean][short-proof] (Apache 2.0),
in `New/Reduction/Lattices/TwistedLattice.lean` and `New/Determinant/Twist/LongForms.lean`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open Matrix TauCeti TauCeti.PrimePadicIso
open scoped ComplexOrder InnerProductSpace

namespace LinearIndependent

/-- The sum of a covolume budget and twice an index budget is bounded below by minus the
cost of basis completion and the height of the determinant ratio. The vectors of `S` span
modulo `y`; the reference Gram identity is needed only on the union of `S` and the range of `y`.
Each added vector costs `short` at infinity and `denom` for the inverse squared scale.
At each embedding `ι`, `L₁ ι` and `L₂ ι` contain the index submodules at the conjugate and
original embedding respectively, and both sets contain all scaled auxiliary vectors.
Every pairing across the two sets, including mixed pairings, must be integral at `ι` under
the **same** selected lift `g ι` on both sides. -/
theorem covolumeBudget_add_index_nonneg
    {V E m I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype m] [Fintype I] [DecidableEq I]
    {y : I → V} (hy : LinearIndependent ℂ y) {S : Set V}
    (hS : Submodule.span ℂ (Set.range y ∪ S) = ⊤)
    (f : V →ₗ[ℂ] E) (hf : Function.Injective f) (coord : V → m → ℂ)
    {G : Matrix m m ℚ} (hG : (G.map (algebraMap ℚ ℂ)).PosSemidef)
    (hcoord : ∀ u ∈ Set.range y ∪ S, ∀ v ∈ Set.range y ∪ S,
      ⟪f u, f v⟫_ℂ = star (coord u) ⬝ᵥ (G.map (algebraMap ℚ ℂ) *ᵥ coord v))
    {W : PrimePadicIso → Type*} [∀ ι, NormedAddCommGroup (W ι)] [∀ ι, InnerProductSpace ℂ (W ι)]
    (g : ∀ ι, V →ₗ[ℂ] W ι) (hg : ∀ ι, Function.Injective (g ι))
    (γ : PrimePadicIso → ℂˣ) {L : (ι : PrimePadicIso) → Submodule ι.integers V}
    {L₁ L₂ : PrimePadicIso → Set V}
    (h₁ : ∀ ι, (L { ι with iso := Complex.conjAe.toRingEquiv.trans ι.iso } : Set V) ⊆ L₁ ι)
    (h₂ : ∀ ι, (L ι : Set V) ⊆ L₂ ι)
    (hpair : ∀ ι ⦃u v⦄, u ∈ L₁ ι → v ∈ L₂ ι → ‖ι.iso ⟪g ι u, g ι v⟫_ℂ‖ ≤ 1)
    {c δ short denom volume : ℝ}
    (hc : (Matrix.of fun a i ↦ coord (y i) a).CovolumeLE G c) (hδ : IndexLe L y δ)
    (hshort : ∀ v ∈ S, ∀ σ : ℂ ≃+* ℂ,
      ‖star (σ ∘ coord v) ⬝ᵥ (G.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ coord v))‖ ≤ Real.exp short)
    (hint₁ : ∀ v ∈ S, ∀ ι, (γ ι : ℂ) • v ∈ L₁ ι)
    (hint₂ : ∀ v ∈ S, ∀ ι, (γ ι : ℂ) • v ∈ L₂ ι)
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : HeightLe (fun ι ↦ ((f.normDet ^ 2 / (g ι).normDet ^ 2 : ℝ) : ℂ)) volume) :
    0 ≤ c + 2 * δ + (Module.finrank ℂ V - Fintype.card I : ℕ) * (short + denom) + volume := by
  -- Keep the original family in the first block and choose the second from the auxiliary set.
  let k := Module.finrank ℂ V - Fintype.card I
  obtain ⟨b, hleft, hright, hcompleted⟩ :=
    hy.exists_basis_completion_of_covolumeLE hS coord hG hc hshort
  let A : Matrix m (I ⊕ Fin k) ℂ := Matrix.of fun a i ↦ coord (b i) a
  have hmem : ∀ i, b i ∈ Set.range y ∪ S
    | .inl i => Or.inl ⟨i, (hleft i).symm⟩
    | .inr j => Or.inr (hright j)
  have hgram : gram ℂ (f ∘ b) = Aᴴ * G.map (algebraMap ℚ ℂ) * A := by
    ext i j
    simp only [gram_apply, Function.comp_apply, hcoord _ (hmem i) _ (hmem j),
      conjTranspose_mul_mul_apply, A, col_of]
  -- The same completed family is used for both the finite-place height and the covolume.
  have hscaled := hδ.heightLe_scaled_det_gram (b ∘ Sum.inr) g (fun ι ↦ (γ ι : ℂ)) h₁ h₂
    (fun ι j ↦ hint₁ _ (hright j) ι) (fun ι j ↦ hint₂ _ (hright j) ι) hpair
  have hfamily (ι : PrimePadicIso) :
      Sum.elim (fun i ↦ g ι (y i)) (fun j ↦ g ι (b (Sum.inr j))) = g ι ∘ b := by
    funext i
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hleft]
  have hheight : HeightLe (fun _ ↦ (gram ℂ (f ∘ b)).det) (2 * δ + k * denom + volume) := by
    refine HeightLe.det_gram_of_twists (b := b) (g := g)
      (c := fun ι ↦ Units.mk0 (↑(‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ) (by simp)) ?_ ?_ ?_ hg
    · simpa only [Units.val_mk0, ← Complex.ofReal_pow, ← pow_mul, Fintype.card_fin,
        Function.comp_apply, hfamily] using hscaled
    · simpa only [Units.val_mk0] using hdenom
    · simpa only [Complex.ofReal_div, Complex.ofReal_pow] using hvolume
  have hdet : (gram ℂ (f ∘ b)).det ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.mpr
      (b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf))
  rw [hgram] at hdet hheight
  have h := hcompleted.add_height_nonneg hG hdet hheight
  linarith

end LinearIndependent

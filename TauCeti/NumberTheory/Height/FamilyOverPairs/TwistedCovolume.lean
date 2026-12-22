/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Basic
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.NormDet
import TauCeti.NumberTheory.Height.FamilyOverPairs.GramDeterminant

/-!
# Height and covolume bounds from twisted Gram determinants

`PrimePadicIso.HeightLe.det_gram_of_twists` transfers height bounds from scaled twisted
Gram determinants to the Gram determinant of the reference lift. It uses
`LinearMap.det_gram_comp_div_det_gram_comp` to compare the determinants.

`LinearMap.covolumeBudget_add_nonneg_of_heightLe_scaled_det_gram` gives a lower bound on
the logarithmic squared covolume budget of a basis in rational metric coordinates. It takes
height budgets for the scaled twisted Gram determinants, the inverse squared scale, and the
reference-to-twist determinant ratio. It applies the product formula to the resulting height
bound via `Matrix.CovolumeLE.add_height_nonneg`.

The comparison is that of `New.TwistedLattice.covolume_add_index_nonneg` in
`grh/src/New/Reduction/Lattices/TwistedLattice.lean` of [lsernau/grh-lean][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC).

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open Matrix TauCeti TauCeti.PrimePadicIso
open scoped ComplexOrder

namespace TauCeti.PrimePadicIso.HeightLe

/-- Transfer a height bound for scaled Gram determinants of twists to the constant Gram
determinant of the untwisted lift. The height of the inverse scale is paid `n` times, and
the height of the ratio of squared norm determinants is paid once. Only the twisted lifts
must be injective, and their codomains need not be finite dimensional. -/
theorem det_gram_of_twists {β V W : Type*} {W' : PrimePadicIso → Type*}
    [Fintype β] [DecidableEq β] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [∀ p, NormedAddCommGroup (W' p)] [∀ p, InnerProductSpace ℂ (W' p)]
    {b : Module.Basis β ℂ V} {f : V →ₗ[ℂ] W} {g : ∀ p, V →ₗ[ℂ] W' p}
    {c : PrimePadicIso → ℂˣ} {n : ℕ} {D B R : ℝ}
    (hGram : HeightLe (fun p ↦ (c p : ℂ) ^ n * (gram ℂ (g p ∘ b)).det) D)
    (hScale : HeightLe (fun p ↦ (c p : ℂ)⁻¹) B)
    (hRatio : letI : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
      HeightLe (fun p ↦ (f.normDet : ℂ) ^ 2 / ((g p).normDet : ℂ) ^ 2) R)
    (hg : ∀ p, Function.Injective (g p)) :
    HeightLe (fun _ ↦ (gram ℂ (f ∘ b)).det) (D + n * B + R) := by
  let : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  refine ((hGram.mul (hScale.pow n)).mul hRatio).mono le_rfl ?_
  intro p
  have hg₀ : (gram ℂ (g p ∘ b)).det ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.mpr
      (b.linearIndependent.map' (g p) (LinearMap.ker_eq_bot.mpr (hg p)))
  have hratio : (gram ℂ (f ∘ b)).det / (gram ℂ (g p ∘ b)).det =
      (f.normDet : ℂ) ^ 2 / ((g p).normDet : ℂ) ^ 2 := by
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using
      f.det_gram_comp_div_det_gram_comp (g p) b
        (Module.finrank_eq_card_basis b) b.linearIndependent
  apply le_of_eq (congrArg (fun z : ℂ ↦ ‖p.iso z‖) ?_)
  simp only [Pi.mul_apply, Pi.pow_apply, ← hratio, inv_pow]
  field_simp [Units.ne_zero (c p), hg₀]

end TauCeti.PrimePadicIso.HeightLe

namespace LinearMap

/-- For a basis whose reference Gram matrix is represented in a rational positive semidefinite
metric, the logarithmic squared covolume budget plus the three height costs is nonnegative.
The costs are for the twisted Gram determinants scaled by `‖γ‖ ^ (2 * k)`, the inverse squared
scale counted `k` times, and the reference-to-twist ratio of squared norm determinants. -/
theorem covolumeBudget_add_nonneg_of_heightLe_scaled_det_gram
    {U V m n : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype m] [Fintype n] [DecidableEq n]
    (f : U →ₗ[ℂ] V) (b : Module.Basis n ℂ U)
    {W : PrimePadicIso → Type*} [∀ ι, NormedAddCommGroup (W ι)] [∀ ι, InnerProductSpace ℂ (W ι)]
    (g : ∀ ι, U →ₗ[ℂ] W ι) (γ : PrimePadicIso → ℂˣ)
    (hf : Function.Injective f) (hg : ∀ ι, Function.Injective (g ι))
    {G : Matrix m m ℚ} (hG : (G.map (algebraMap ℚ ℂ)).PosSemidef)
    {A : Matrix m n ℂ} (hcoord : gram ℂ (f ∘ b) = Aᴴ * G.map (algebraMap ℚ ℂ) * A)
    {c d denom volume : ℝ} {k : ℕ} (hc : A.CovolumeLE G c)
    (hscaled : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ (2 * k) : ℝ) : ℂ) *
      (gram ℂ (g ι ∘ b)).det) d)
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) denom)
    (hvolume : letI : FiniteDimensional ℂ U := b.finiteDimensional_of_finite
      HeightLe (fun ι ↦ ((f.normDet ^ 2 / (g ι).normDet ^ 2 : ℝ) : ℂ)) volume) :
    0 ≤ c + (d + k * denom + volume) := by
  have hheight : HeightLe (fun _ ↦ (gram ℂ (f ∘ b)).det) (d + k * denom + volume) := by
    refine HeightLe.det_gram_of_twists (b := b) (g := g)
      (c := fun ι ↦ Units.mk0 (↑(‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ) (by simp)) ?_ ?_ ?_ hg
    · simpa only [Units.val_mk0, ← Complex.ofReal_pow, ← pow_mul] using hscaled
    · simpa only [Units.val_mk0] using hdenom
    · simpa only [Complex.ofReal_div, Complex.ofReal_pow] using hvolume
  have hdet : (gram ℂ (f ∘ b)).det ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.mpr (b.linearIndependent.map' f (ker_eq_bot.mpr hf))
  rw [hcoord] at hdet hheight
  exact hc.add_height_nonneg hG hdet hheight

end LinearMap

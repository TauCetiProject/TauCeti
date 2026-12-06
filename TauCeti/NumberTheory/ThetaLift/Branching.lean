/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PosSemidef.Kronecker
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.MulVec

/-!
# Archimedean bounds for normalized branching

Restriction along a definite theta-lift chain acts on its Weyl coefficients by a tensor product
of integral branching matrices, with a complex normalizing scalar. The individual Gram bounds
multiply on the full tensor of coefficients. Applying a field endomorphism to the output only
changes the scalar and the input vector, not the integral branching matrices. Thus the bound
uses the absolute value of the *conjugated* scalar, without requiring the endomorphism to
preserve absolute values or commute with complex conjugation.

This tensor step occurs in `New.Data.weylNormSq_restrictToY_le` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainValuation.lean).
-/

public section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace TauCeti.DualWeylModule

/-- The squared Gram length after applying a scalar times a tensor of integral matrices,
then applying `σ` to the entries, is at most the squared Gram length of the conjugate
input times `‖σ c‖² · exp (∑ s, e s)`. The hypotheses are one-place pullback bounds, in the
Löwner order, for the standard Weyl Gram matrices. The matrices may be arbitrary integral
matrices, in particular branching matrices. -/
theorem re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_le {S : Type*} [Fintype S] [DecidableEq S]
    (n m : S → ℕ) (μ ν : S → YoungDiagram)
    (A : ∀ s, Matrix (BoundedSSYT (m s) (ν s)) (BoundedSSYT (n s) (μ s)) ℤ)
    (e : S → ℝ)
    (h : ∀ s, ((A s).map (Int.castRingHom ℂ))ᴴ * gramMatrix ℂ (m s) (ν s) *
      (A s).map (Int.castRingHom ℂ) ≤ Real.exp (e s) • gramMatrix ℂ (n s) (μ s))
    (σ : ℂ →+* ℂ) (c : ℂ) (x : (∀ s, BoundedSSYT (n s) (μ s)) → ℂ) :
    (star (σ ∘ (c • ((kroneckerPi A).map (Int.castRingHom ℂ) *ᵥ x))) ⬝ᵥ
      (kroneckerPi (fun s ↦ gramMatrix ℂ (m s) (ν s)) *ᵥ
        (σ ∘ (c • ((kroneckerPi A).map (Int.castRingHom ℂ) *ᵥ x))))).re ≤
      ‖σ c‖ ^ 2 * Real.exp (∑ s, e s) *
        (star (σ ∘ x) ⬝ᵥ
          (kroneckerPi (fun s ↦ gramMatrix ℂ (n s) (μ s)) *ᵥ (σ ∘ x))).re := by
  let B := fun s ↦ (A s).map (Int.castRingHom ℂ)
  let H := kroneckerPi fun s ↦ gramMatrix ℂ (m s) (ν s)
  let G := kroneckerPi fun s ↦ gramMatrix ℂ (n s) (μ s)
  let z := kroneckerPi B *ᵥ (σ ∘ x)
  have hσ : σ ∘ (c • ((kroneckerPi A).map (Int.castRingHom ℂ) *ᵥ x)) = σ c • z := by
    have hcast : σ.comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := RingHom.ext_int _ _
    have hmap := σ.map_mulVec ((kroneckerPi A).map (Int.castRingHom ℂ)) x
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    congr 1
    simpa only [Matrix.map_map, ← RingHom.coe_comp, hcast, map_kroneckerPi, B, z] using hmap i
  have hH (s : S) : 0 ≤ gramMatrix ℂ (m s) (ν s) :=
    (posDef_gramMatrix (N := m s) (μ := ν s)
      (fun _ hx ↦ star_mul_self_pos_iff.mpr hx)).posSemidef.nonneg
  have hbound : (star z ⬝ᵥ (H *ᵥ z)).re ≤ Real.exp (∑ s, e s) * (star (σ ∘ x) ⬝ᵥ
      (G *ᵥ (σ ∘ x))).re := by
    have hb := star_dotProduct_kroneckerPi_mulVec_le B _ hH (fun s ↦ Real.exp (e s)) h (σ ∘ x)
    simpa only [Real.exp_sum, Complex.smul_re, smul_eq_mul, H, G, z] using (Complex.le_def.mp hb).1
  have hscale := H.comp_smul_dotProduct_mulVec_smul (starRingEnd ℂ) (σ c) z
  simp only [TauCeti.starRingEnd_comp_eq_star, starRingEnd_apply] at hscale
  have hnorm : star (σ c) * σ c = (↑(‖σ c‖ ^ 2) : ℂ) := by
    rw [← starRingEnd_apply, Complex.conj_mul', Complex.ofReal_pow]
  rw [hnorm] at hscale
  rw [hσ, hscale, Complex.re_ofReal_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)

end TauCeti.DualWeylModule

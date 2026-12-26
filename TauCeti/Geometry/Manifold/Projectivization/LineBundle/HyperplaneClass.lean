/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Section.EulerNumber.Complex.LineSum
import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Linearization

/-!
# The hyperplane class of complex projective space

The hyperplane class `x ∈ H²(ℙⁿ; ℤ)` of complex projective space `ℙⁿ = ℙ ℂ (Fin (n + 1) → ℂ)` is the
first Chern class of the hyperplane bundle `𝒪(1)`
(`Projectivization.hyperplaneClass`). For `n ≥ 1` its top power is normalized by the complex
orientation: `⟨xⁿ, [ℙⁿ]⟩ = 1`
(`Projectivization.evalFundamentalClass_degreeTwoCupMultilinear_hyperplaneClass`). Geometrically,
the `n` coordinate hyperplanes other than one of the `n + 1` meet in one point, transversely, and
transverse intersections of complex submanifolds count `+1`.

## Main definitions

* `Projectivization.hyperplaneClass n`: the hyperplane class of `ℙⁿ`.

## Main results

* `Projectivization.evalFundamentalClass_degreeTwoCupMultilinear_hyperplaneClass`: the top power of
  the hyperplane class takes the value `1` on the fundamental class.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0, §4
  (intersection of cycles) and Chapter 1, §1 (the hyperplane bundle).
-/

public section

noncomputable section

open Bundle Module MvPolynomial TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization TauCeti.ComplexManifold

namespace Projectivization

variable (n : ℕ)

/-- **The hyperplane class** `x = c₁(𝒪(1)) ∈ H²(ℙⁿ; ℤ)` of complex projective space. -/
def hyperplaneClass : (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).singularCohomology
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) 1).Fiber

/-- The hyperplane class is the first Chern class of `𝒪(1)`. -/
theorem hyperplaneClass_def :
    hyperplaneClass n = firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) 1).Fiber :=
  (rfl)

/-- The hyperplane class is the first Chern class of `𝒪(d)` for `d = 1 : ℕ`, the form in which
`𝒪(1)` carries the sections `Projectivization.homogeneousSection 1 P` of linear forms. The cast
`((1 : ℕ) : ℤ) = 1` holds by definition. -/
theorem hyperplaneClass_eq_firstChernClass_natCast :
    hyperplaneClass n = firstChernClass ℂ (twistCore (𝕜 := ℂ) (n := n) ((1 : ℕ) : ℤ)).Fiber :=
  (rfl)

/-- **The top power of the hyperplane class is `1` on the fundamental class**: for the complex
orientation of `ℙⁿ⁺¹`, `⟨xⁿ⁺¹, [ℙⁿ⁺¹]⟩ = 1`. -/
theorem evalFundamentalClass_degreeTwoCupMultilinear_hyperplaneClass :
    ((((complexManifoldOrientation (Fin (n + 1) → ℂ) (ℙ ℂ (Fin (n + 1 + 1) → ℂ))).reindex
        (finCongr (by rw [finrank_fin_fun]; ring))).toHomologicalOrientation (n := 2 * n + 1)
          (by rw [finrank_real_of_complex, finrank_fin_fun]; ring)).evalFundamentalClass
        (by rw [finrank_real_of_complex, finrank_fin_fun]; ring) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id _) ((TopCat.of (ℙ ℂ (Fin (n + 1 + 1) → ℂ))).degreeTwoCupMultilinear n
          fun _ ↦ hyperplaneClass (n + 1))).down = 1 := by
  -- The sections of `𝒪(1)` defined by the coordinates other than the coordinate `0`.
  have hs (i : Fin (n + 1)) := contMDiff_homogeneousSection (𝕜 := ℂ) (n := n + 1) (d := 1)
    (isHomogeneous_X ℂ ((0 : Fin (n + 2)).succAbove i)) 1
  have hZ : {x : ℙ ℂ (Fin (n + 1 + 1) → ℂ) | ∀ i : Fin (n + 1),
      homogeneousSection 1 (X ((0 : Fin (n + 2)).succAbove i)) x = 0} =
      {mk ℂ (Pi.single 0 1) (by simp)} :=
    Set.ext fun _ ↦ forall_homogeneousSection_X_eq_zero_iff
  have h := evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_ncard
    (L := fun _ : Fin (n + 1) ↦ (twistCore (𝕜 := ℂ) (n := n + 1) ((1 : ℕ) : ℤ)).Fiber)
    (σ := fun i ↦ homogeneousSection (𝕜 := ℂ) 1 (X ((0 : Fin (n + 2)).succAbove i)))
    (finrank_fin_fun ℂ) (fun _ ↦ finrank_self ℂ) (fun i ↦ (hs i).continuous)
    (fun x _ i ↦ (hs i x).mdifferentiableAt one_ne_zero)
    (fun x hx ξ hξ ↦ eq_zero_of_forall_sectionLinearization_homogeneousSection_X (𝕜 := ℂ)
      (j := (0 : Fin (n + 2))) hx hξ)
    (hZ ▸ Set.finite_singleton _)
  have hncard := h.trans (congrArg (fun Z : Set (ℙ ℂ (Fin (n + 1 + 1) → ℂ)) ↦ (Z.ncard : ℤ)) hZ)
  rw [Set.ncard_singleton, ← hyperplaneClass_eq_firstChernClass_natCast, Nat.cast_one] at hncard
  exact hncard

end Projectivization

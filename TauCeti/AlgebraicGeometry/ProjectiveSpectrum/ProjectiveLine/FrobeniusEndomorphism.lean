/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.Polynomial.Nilpotent

/-!
# Endomorphisms of the projective line over the relative Frobenius

Let `R` be a reduced commutative ring of exponential characteristic `p`. An endomorphism `g` of
`ℙ¹_R` with `g ≫ F = F`, for `F` the coordinate power of exponent `p` (the relative
Frobenius `[x₀ : x₁] ↦ [x₀ ^ p : x₁ ^ p]`), is the identity
(`TauCeti.AlgebraicGeometry.projectiveLine.eq_id_of_comp_coordinatePower_eq`).

Since `F` pulls each standard chart back to itself, `g` maps the chart `D₊(X₁) = Spec R[t]` into
itself, by an `R`-algebra endomorphism `φ` of `R[t]` with `φ(t) ^ p = t ^ p`. Then
`(φ(t) - t) ^ p = 0`, so `φ(t) = t` because `R[t]` is reduced, and `φ` is the identity. The chart is
schematically dense, so `g` is the identity.

Reducedness cannot be dropped: over the dual numbers `R[ε]` of a ring of characteristic `p`, the
translation `t ↦ t + ε` commutes with `F` and is not the identity.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry Polynomial

universe u

variable (R : Type u) [CommRing R]

/-- **An endomorphism of `ℙ¹_R` over the relative Frobenius is the identity**, over a reduced ring
of exponential characteristic `p`: if `g ≫ F = F` for the coordinate power `F` of exponent `p`,
then `g = 𝟙`. -/
theorem eq_id_of_comp_coordinatePower_eq [IsReduced R] (p : ℕ) [ExpChar R p]
    (g : projectiveLine R ⟶ projectiveLine R)
    (hF : g ≫ coordinatePower R p = coordinatePower R p) : g = 𝟙 _ := by
  have hp : 0 < p := (expChar_pos R p)
  -- `g` lies over `Spec R`, since `F` does.
  have hg : g ≫ (projectiveLine R ↘ Spec (.of R)) = projectiveLine R ↘ Spec (.of R) := by
    rw [← comp_over (coordinatePower R p) (Spec (.of R)), ← Category.assoc, hF]
  -- `g` maps the chart `D₊(X₁)` into itself, since `F` pulls the chart back to itself.
  have hpre : g ⁻¹ᵁ (polynomialChartι R 1).opensRange = (polynomialChartι R 1).opensRange := by
    rw [← coordinatePower_preimage_opensRange_polynomialChartι R 1 hp, ← Scheme.Hom.comp_preimage,
      hF]
  have hrange : Set.range (polynomialChartι R 1 ≫ g) ⊆ Set.range (polynomialChartι R 1) := by
    rintro _ ⟨x, rfl⟩
    have hx : polynomialChartι R 1 x ∈ g ⁻¹ᵁ (polynomialChartι R 1).opensRange := by
      rw [hpre]
      exact ⟨x, rfl⟩
    rwa [Scheme.Hom.mem_preimage, Scheme.Hom.mem_opensRange, ← Scheme.Hom.comp_apply] at hx
  let h := IsOpenImmersion.lift (polynomialChartι R 1) (polynomialChartι R 1 ≫ g) hrange
  have hh : h ≫ polynomialChartι R 1 = polynomialChartι R 1 ≫ g :=
    IsOpenImmersion.lift_fac _ _ _
  -- On the chart, `g` is `Spec` of a ring endomorphism `φ` of `R[t]`.
  let φ : CommRingCat.of R[X] ⟶ CommRingCat.of R[X] := Spec.preimage h
  have hφ : Spec.map φ = h := Spec.map_preimage h
  -- `φ` fixes the constants, since `g` lies over `Spec R`.
  have hC : φ.hom.comp C = C := by
    have := congr(h ≫ $(polynomialChartι_over R 1))
    rw [← Category.assoc, hh, Category.assoc, hg, polynomialChartι_over, ← hφ,
      ← Spec.map_comp] at this
    refine RingHom.ext fun r ↦ ?_
    simpa using congr(($(Spec.map_injective this)).hom r).symm
  -- `φ` commutes with `t ↦ t ^ p`, since `g ≫ F = F`.
  have hexp : φ.hom (X ^ p) = X ^ p := by
    have := congr(h ≫ $(polynomialChartι_comp_coordinatePower R 1 p))
    rw [← Category.assoc, hh, Category.assoc, hF, polynomialChartι_comp_coordinatePower,
      ← Category.assoc, cancel_mono, ← hφ, ← Spec.map_comp] at this
    have h' := congr(($(Spec.map_injective this)).hom X)
    simpa using h'.symm
  -- Then `(φ t - t) ^ p = 0`, so `φ t = t` in the reduced ring `R[t]`.
  have hX : φ.hom X = X := by
    have hnil : IsNilpotent (φ.hom X - X : R[X]) :=
      ⟨p, by rw [sub_pow_expChar, ← map_pow, hexp, sub_self]⟩
    -- `R[t]` is reduced: the coefficients of a nilpotent polynomial are nilpotent.
    refine sub_eq_zero.mp ?_
    ext i
    simpa using (Polynomial.isNilpotent_iff.mp hnil i).eq_zero
  have hid : φ = 𝟙 _ := by
    ext1
    exact Polynomial.ringHom_ext (fun r ↦ congr($hC r)) hX
  have hchart : polynomialChartι R 1 ≫ g = polynomialChartι R 1 := by
    rw [← hh, ← hφ, hid, Spec.map_id, Category.id_comp]
  exact ext_of_isSchemeTheoreticallyDominant (polynomialChartι R 1)
    (projectiveLine R ↘ Spec (.of R)) (by rw [hg, Category.id_comp])
    (hchart.trans (Category.comp_id _).symm)

end TauCeti.AlgebraicGeometry.projectiveLine

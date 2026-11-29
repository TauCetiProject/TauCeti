/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.Analysis.Sobolev.Trace.Green
import Mathlib.MeasureTheory.Function.Holder

/-!
# Sobolev Green pairing for the half-plane Cauchy–Riemann operator

On the upper half-plane, the real Green pairing between the weak Cauchy–Riemann operator and
its formal adjoint vanishes when both sections have real boundary traces. This also holds
coordinatewise for an arbitrary finite complex rank with its standard real boundary condition.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Gradient

namespace TauCeti.W1p

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

local notation "𝓧" => WithLp 2 (ℝ × ℝ)
local notation "𝓗" => normalHalfSpace (E := ℝ)
local notation "𝓦[" a "]" => W1p (volume : Measure 𝓧) (𝓗 a)

/-- The unnormalized Cauchy–Riemann operator `∂ₛ + i∂ₜ` in weak Sobolev coordinates.
The first coordinate of the half-plane is the inward normal `t`, and the second is `s`. -/
def halfPlaneCauchyRiemann (a : ℝ) (u v : 𝓦[a] p) (x : 𝓧) : ℂ :=
  let s : 𝓧 := WithLp.toLp 2 (0, 1)
  let t : 𝓧 := WithLp.toLp 2 (1, 0)
  ⟨⟪s, W1p.gradient u x⟫_ℝ - ⟪t, W1p.gradient v x⟫_ℝ,
    ⟪s, W1p.gradient v x⟫_ℝ + ⟪t, W1p.gradient u x⟫_ℝ⟩

theorem halfPlaneCauchyRiemann_apply (a : ℝ) (u v : 𝓦[a] p) (x : 𝓧) :
    let s : 𝓧 := WithLp.toLp 2 (0, 1)
    let t : 𝓧 := WithLp.toLp 2 (1, 0)
    halfPlaneCauchyRiemann a u v x =
      ⟨⟪s, W1p.gradient u x⟫_ℝ - ⟪t, W1p.gradient v x⟫_ℝ,
        ⟪s, W1p.gradient v x⟫_ℝ + ⟪t, W1p.gradient u x⟫_ℝ⟩ :=
  (rfl)

/-- The weak coordinate realization of the formal adjoint `-∂ₛ + i∂ₜ`. -/
def halfPlaneCauchyRiemannAdjoint (a : ℝ) (u v : 𝓦[a] q) (x : 𝓧) : ℂ :=
  let s : 𝓧 := WithLp.toLp 2 (0, 1)
  let t : 𝓧 := WithLp.toLp 2 (1, 0)
  ⟨-⟪s, W1p.gradient u x⟫_ℝ - ⟪t, W1p.gradient v x⟫_ℝ,
    -⟪s, W1p.gradient v x⟫_ℝ + ⟪t, W1p.gradient u x⟫_ℝ⟩

theorem halfPlaneCauchyRiemannAdjoint_apply (a : ℝ) (u v : 𝓦[a] q) (x : 𝓧) :
    let s : 𝓧 := WithLp.toLp 2 (0, 1)
    let t : 𝓧 := WithLp.toLp 2 (1, 0)
    halfPlaneCauchyRiemannAdjoint a u v x =
      ⟨-⟪s, W1p.gradient u x⟫_ℝ - ⟪t, W1p.gradient v x⟫_ℝ,
        -⟪s, W1p.gradient v x⟫_ℝ + ⟪t, W1p.gradient u x⟫_ℝ⟩ :=
  (rfl)

/-- The pairing of the weak Cauchy–Riemann derivative with the test section minus the pairing
of the section with the weak formal adjoint derivative. -/
def halfPlaneCauchyRiemannGreenIntegrand (a : ℝ)
    (ur ui : 𝓦[a] p)
    (wr wi : 𝓦[a] q)
    (x : 𝓧) : ℝ :=
  ((halfPlaneCauchyRiemann a ur ui x).re * W1p.value wr x +
    (halfPlaneCauchyRiemann a ur ui x).im * W1p.value wi x) -
    (W1p.value ur x * (halfPlaneCauchyRiemannAdjoint a wr wi x).re +
      W1p.value ui x * (halfPlaneCauchyRiemannAdjoint a wr wi x).im)

theorem halfPlaneCauchyRiemannGreenIntegrand_apply (a : ℝ)
    (ur ui : 𝓦[a] p) (wr wi : 𝓦[a] q) (x : 𝓧) :
    halfPlaneCauchyRiemannGreenIntegrand a ur ui wr wi x =
      ((halfPlaneCauchyRiemann a ur ui x).re * W1p.value wr x +
        (halfPlaneCauchyRiemann a ur ui x).im * W1p.value wi x) -
      (W1p.value ur x * (halfPlaneCauchyRiemannAdjoint a wr wi x).re +
        W1p.value ui x * (halfPlaneCauchyRiemannAdjoint a wr wi x).im) :=
  (rfl)

private theorem halfPlaneCauchyRiemannGreenIntegrand_eq (a : ℝ)
    (ur ui : 𝓦[a] p)
    (wr wi : 𝓦[a] q)
    (x : 𝓧) :
    let s : 𝓧 := WithLp.toLp 2 (0, 1)
    let t : 𝓧 := WithLp.toLp 2 (1, 0)
    halfPlaneCauchyRiemannGreenIntegrand a ur ui wr wi x =
      halfSpaceGreenIntegrand a s ur wr x + halfSpaceGreenIntegrand a s ui wi x -
        halfSpaceGreenIntegrand a t ui wr x + halfSpaceGreenIntegrand a t ur wi x := by
  dsimp only
  simp only [halfPlaneCauchyRiemannGreenIntegrand_apply, halfPlaneCauchyRiemann_apply,
    halfPlaneCauchyRiemannAdjoint_apply, halfSpaceGreenIntegrand_apply]
  ring

/-- The Green pairing is integrable at Hölder-conjugate exponents. -/
theorem integrable_halfPlaneCauchyRiemannGreenIntegrand (a : ℝ) [p.HolderConjugate q]
    (ur ui : 𝓦[a] p)
    (wr wi : 𝓦[a] q) :
    IntegrableOn (halfPlaneCauchyRiemannGreenIntegrand a ur ui wr wi) (𝓗 a) := by
  let s : 𝓧 := WithLp.toLp 2 (0, 1)
  let t : 𝓧 := WithLp.toLp 2 (1, 0)
  have hrs := integrable_halfSpaceGreenIntegrand a s ur wr
  have his := integrable_halfSpaceGreenIntegrand a s ui wi
  have hil := integrable_halfSpaceGreenIntegrand a t ui wr
  have hir := integrable_halfSpaceGreenIntegrand a t ur wi
  exact (((hrs.add his).sub hil).add hir).congr
    (.of_forall fun x ↦ (halfPlaneCauchyRiemannGreenIntegrand_eq a ur ui wr wi x).symm)

/-- The real Green pairing of the weak Cauchy–Riemann operator and its formal adjoint equals the
normal flux of their traces. In the order `t,s` of the coordinates, the outward normal is
`-∂ₜ`, so this is minus the real pairing of `i Tr(u)` with `Tr(w)`. -/
theorem setIntegral_halfPlaneCauchyRiemannGreenIntegrand (a : ℝ) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    [p.HolderConjugate q] (ur ui : 𝓦[a] p) (wr wi : 𝓦[a] q) :
    (∫ x in 𝓗 a, halfPlaneCauchyRiemannGreenIntegrand a ur ui wr wi x) =
      (∫ y : ℝ, W1p.halfSpaceTrace hp a ui y * W1p.halfSpaceTrace hq a wr y) -
        ∫ y : ℝ, W1p.halfSpaceTrace hp a ur y * W1p.halfSpaceTrace hq a wi y := by
  let s : 𝓧 := WithLp.toLp 2 (0, 1)
  let t : 𝓧 := WithLp.toLp 2 (1, 0)
  have hrs : ∫ x in 𝓗 a, halfSpaceGreenIntegrand a s ur wr x = 0 := by
    simpa [s] using setIntegral_halfSpaceGreenIntegrand a hp hq ur wr s
  have his : ∫ x in 𝓗 a, halfSpaceGreenIntegrand a s ui wi x = 0 := by
    simpa [s] using setIntegral_halfSpaceGreenIntegrand a hp hq ui wi s
  have hil := setIntegral_halfSpaceGreenIntegrand a hp hq ui wr t
  have hir := setIntegral_halfSpaceGreenIntegrand a hp hq ur wi t
  have hrs' := integrable_halfSpaceGreenIntegrand a s ur wr
  have his' := integrable_halfSpaceGreenIntegrand a s ui wi
  have hil' := integrable_halfSpaceGreenIntegrand a t ui wr
  have hir' := integrable_halfSpaceGreenIntegrand a t ur wi
  calc
    _ = ∫ x in 𝓗 a, (halfSpaceGreenIntegrand a s ur wr + halfSpaceGreenIntegrand a s ui wi -
        halfSpaceGreenIntegrand a t ui wr + halfSpaceGreenIntegrand a t ur wi) x :=
      integral_congr_ae (.of_forall (halfPlaneCauchyRiemannGreenIntegrand_eq a ur ui wr wi))
    _ = _ := by
      rw [integral_add' ((hrs'.add his').sub hil') hir', integral_sub' (hrs'.add his') hil',
        integral_add' hrs' his', hrs, his, hil, hir]
      simp [t, sub_eq_add_neg]

/-- The real Green pairing has zero flux when both imaginary traces vanish. -/
theorem setIntegral_halfPlaneCauchyRiemannGreenIntegrand_eq_zero (a : ℝ) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    [p.HolderConjugate q] (ur ui : 𝓦[a] p) (wr wi : 𝓦[a] q)
    (hu : W1p.halfSpaceTrace hp a ui = 0) (hw : W1p.halfSpaceTrace hq a wi = 0) :
    ∫ x in 𝓗 a, halfPlaneCauchyRiemannGreenIntegrand a ur ui wr wi x = 0 := by
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure ℝ) p q
  rw [setIntegral_halfPlaneCauchyRiemannGreenIntegrand a hp hq]
  have hpair (f : Lp ℝ p (volume : Measure ℝ)) (g : Lp ℝ q (volume : Measure ℝ)) :
      (∫ y : ℝ, f y * g y) = P f g := by
    dsimp only [P]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    rfl
  rw [hpair, hpair, hu, hw]
  simp

/-- The finite-dimensional vector-valued Green identity for the orthogonal real boundary
condition in the standard complex basis. -/
theorem setIntegral_sum_halfPlaneCauchyRiemannGreenIntegrand_eq_zero (a : ℝ)
    (hp : p ≠ ⊤) (hq : q ≠ ⊤) [p.HolderConjugate q]
    {ι : Type*} [Fintype ι]
    (ur ui : ι → 𝓦[a] p)
    (wr wi : ι → 𝓦[a] q)
    (hu : ∀ j, W1p.halfSpaceTrace hp a (ui j) = 0)
    (hw : ∀ j, W1p.halfSpaceTrace hq a (wi j) = 0) :
    ∫ x in 𝓗 a,
      ∑ j, halfPlaneCauchyRiemannGreenIntegrand a (ur j) (ui j) (wr j) (wi j) x = 0 := by
  classical
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun j _ ↦
      setIntegral_halfPlaneCauchyRiemannGreenIntegrand_eq_zero a hp hq _ _ _ _ (hu j) (hw j)
  · exact fun j _ ↦ integrable_halfPlaneCauchyRiemannGreenIntegrand a _ _ _ _

end TauCeti.W1p

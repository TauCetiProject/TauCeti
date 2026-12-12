/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.Analysis.Sobolev.Trace.Green
import TauCeti.MeasureTheory.Function.Holder

/-!
# Sobolev Green pairing for the half-plane Cauchy–Riemann operator

On the upper half-plane, the real Green pairing between the weak Cauchy–Riemann operator and
its formal adjoint vanishes when both sections have real boundary traces. This also holds
coordinatewise for an arbitrary finite complex rank with its standard real boundary condition.

This is the Sobolev (trace) version of McDuff–Salamon, Lemma C.1.9. The smooth counterpart, whose
coordinate and sign conventions are followed here, is
`TauCeti.setIntegral_im_pos_re_inner_cauchyRiemann` in
`TauCeti.Analysis.Complex.Wirtinger.HalfPlaneAdjoint.Basic`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Lemma C.1.9.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Gradient

namespace TauCeti.W1p

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

local notation "𝓧" => WithLp 2 (ℝ × ℝ)
local notation "𝓗" => normalHalfSpace (E := ℝ)
local notation "𝓦[" a "]" => W1p (volume : Measure 𝓧) (𝓗 a)

/-- The unnormalized Cauchy–Riemann operator `∂ₛ + i∂ₜ` on the section `u + i v`, with real
Sobolev components `u` and `v`. The first coordinate is the inward normal `t`, and the second is
the tangential coordinate `s`. -/
def halfPlaneCauchyRiemann (a : ℝ) (u v : 𝓦[a] p) (x : 𝓧) : ℂ :=
  let s : 𝓧 := WithLp.toLp 2 (0, 1)
  let t : 𝓧 := WithLp.toLp 2 (1, 0)
  ⟨⟪s, W1p.gradient u x⟫_ℝ - ⟪t, W1p.gradient v x⟫_ℝ,
    ⟪s, W1p.gradient v x⟫_ℝ + ⟪t, W1p.gradient u x⟫_ℝ⟩

@[simp]
theorem halfPlaneCauchyRiemann_re (a : ℝ) (u v : 𝓦[a] p) (x : 𝓧) :
    (halfPlaneCauchyRiemann a u v x).re =
      ⟪WithLp.toLp 2 (0, 1), W1p.gradient u x⟫_ℝ - ⟪WithLp.toLp 2 (1, 0), W1p.gradient v x⟫_ℝ :=
  (rfl)

@[simp]
theorem halfPlaneCauchyRiemann_im (a : ℝ) (u v : 𝓦[a] p) (x : 𝓧) :
    (halfPlaneCauchyRiemann a u v x).im =
      ⟪WithLp.toLp 2 (0, 1), W1p.gradient v x⟫_ℝ + ⟪WithLp.toLp 2 (1, 0), W1p.gradient u x⟫_ℝ :=
  (rfl)

/-- The formal adjoint `-∂ₛ + i∂ₜ` in weak coordinates on the section `u + i v`, with real
Sobolev components `u` and `v`. -/
def halfPlaneCauchyRiemannFormalAdjoint (a : ℝ) (u v : 𝓦[a] q) (x : 𝓧) : ℂ :=
  let s : 𝓧 := WithLp.toLp 2 (0, 1)
  let t : 𝓧 := WithLp.toLp 2 (1, 0)
  ⟨-⟪s, W1p.gradient u x⟫_ℝ - ⟪t, W1p.gradient v x⟫_ℝ,
    -⟪s, W1p.gradient v x⟫_ℝ + ⟪t, W1p.gradient u x⟫_ℝ⟩

@[simp]
theorem halfPlaneCauchyRiemannFormalAdjoint_re (a : ℝ) (u v : 𝓦[a] q) (x : 𝓧) :
    (halfPlaneCauchyRiemannFormalAdjoint a u v x).re =
      -⟪WithLp.toLp 2 (0, 1), W1p.gradient u x⟫_ℝ - ⟪WithLp.toLp 2 (1, 0), W1p.gradient v x⟫_ℝ :=
  (rfl)

@[simp]
theorem halfPlaneCauchyRiemannFormalAdjoint_im (a : ℝ) (u v : 𝓦[a] q) (x : 𝓧) :
    (halfPlaneCauchyRiemannFormalAdjoint a u v x).im =
      -⟪WithLp.toLp 2 (0, 1), W1p.gradient v x⟫_ℝ + ⟪WithLp.toLp 2 (1, 0), W1p.gradient u x⟫_ℝ :=
  (rfl)

/-- The real Green pairing `Re ⟪D u, w⟫ − Re ⟪u, D* w⟫` of the Sobolev sections
`u = ur + i ui` and `w = wr + i wi`, with `D = ∂ₛ + i∂ₜ` and `D* = -∂ₛ + i∂ₜ`. -/
def halfPlaneCauchyRiemannGreenIntegrand (a : ℝ)
    (ur ui : 𝓦[a] p)
    (wr wi : 𝓦[a] q)
    (x : 𝓧) : ℝ :=
  ((halfPlaneCauchyRiemann a ur ui x).re * W1p.value wr x +
    (halfPlaneCauchyRiemann a ur ui x).im * W1p.value wi x) -
    (W1p.value ur x * (halfPlaneCauchyRiemannFormalAdjoint a wr wi x).re +
      W1p.value ui x * (halfPlaneCauchyRiemannFormalAdjoint a wr wi x).im)

theorem halfPlaneCauchyRiemannGreenIntegrand_apply (a : ℝ)
    (ur ui : 𝓦[a] p) (wr wi : 𝓦[a] q) (x : 𝓧) :
    halfPlaneCauchyRiemannGreenIntegrand a ur ui wr wi x =
      ((halfPlaneCauchyRiemann a ur ui x).re * W1p.value wr x +
        (halfPlaneCauchyRiemann a ur ui x).im * W1p.value wi x) -
      (W1p.value ur x * (halfPlaneCauchyRiemannFormalAdjoint a wr wi x).re +
        W1p.value ui x * (halfPlaneCauchyRiemannFormalAdjoint a wr wi x).im) :=
  (rfl)

private theorem halfPlaneCauchyRiemannGreenIntegrand_eq (a : ℝ)
    (ur ui : 𝓦[a] p)
    (wr wi : 𝓦[a] q)
    (x : 𝓧) :
    let s : 𝓧 := WithLp.toLp 2 (0, 1)
    let t : 𝓧 := WithLp.toLp 2 (1, 0)
    halfPlaneCauchyRiemannGreenIntegrand a ur ui wr wi x =
      directionalProductIntegrand s ur wr x + directionalProductIntegrand s ui wi x -
        directionalProductIntegrand t ui wr x + directionalProductIntegrand t ur wi x := by
  dsimp only
  simp only [halfPlaneCauchyRiemannGreenIntegrand_apply, halfPlaneCauchyRiemann_re,
    halfPlaneCauchyRiemann_im, halfPlaneCauchyRiemannFormalAdjoint_re,
    halfPlaneCauchyRiemannFormalAdjoint_im, directionalProductIntegrand_apply]
  ring

/-- The Green pairing is integrable at Hölder-conjugate exponents. -/
theorem integrableOn_halfPlaneCauchyRiemannGreenIntegrand (a : ℝ) [p.HolderConjugate q]
    (ur ui : 𝓦[a] p)
    (wr wi : 𝓦[a] q) :
    IntegrableOn (halfPlaneCauchyRiemannGreenIntegrand a ur ui wr wi) (𝓗 a) := by
  let s : 𝓧 := WithLp.toLp 2 (0, 1)
  let t : 𝓧 := WithLp.toLp 2 (1, 0)
  have hrs := integrable_directionalProductIntegrand s ur wr
  have his := integrable_directionalProductIntegrand s ui wi
  have hil := integrable_directionalProductIntegrand t ui wr
  have hir := integrable_directionalProductIntegrand t ur wi
  exact (((hrs.add his).sub hil).add hir).congr
    (.of_forall fun x ↦ (halfPlaneCauchyRiemannGreenIntegrand_eq a ur ui wr wi x).symm)

/-- The real Green pairing for the Sobolev sections `u = ur + i ui` and `w = wr + i wi`
equals the boundary flux. In coordinates `(t, s)` the outward normal is `-∂ₜ`, so the flux is
`-Re ⟪i Tr(u), Tr(w)⟫` integrated along the boundary, with each trace taken componentwise. -/
theorem setIntegral_halfPlaneCauchyRiemannGreenIntegrand (a : ℝ) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    [p.HolderConjugate q] (ur ui : 𝓦[a] p) (wr wi : 𝓦[a] q) :
    (∫ x in 𝓗 a, halfPlaneCauchyRiemannGreenIntegrand a ur ui wr wi x) =
      (∫ y : ℝ, W1p.halfSpaceTrace hp a ui y * W1p.halfSpaceTrace hq a wr y) -
        ∫ y : ℝ, W1p.halfSpaceTrace hp a ur y * W1p.halfSpaceTrace hq a wi y := by
  let s : 𝓧 := WithLp.toLp 2 (0, 1)
  let t : 𝓧 := WithLp.toLp 2 (1, 0)
  have hrs : ∫ x in 𝓗 a, directionalProductIntegrand s ur wr x = 0 := by
    simpa [s] using setIntegral_directionalProductIntegrand_normalHalfSpace a hp hq ur wr s
  have his : ∫ x in 𝓗 a, directionalProductIntegrand s ui wi x = 0 := by
    simpa [s] using setIntegral_directionalProductIntegrand_normalHalfSpace a hp hq ui wi s
  have hil := setIntegral_directionalProductIntegrand_normalHalfSpace a hp hq ui wr t
  have hir := setIntegral_directionalProductIntegrand_normalHalfSpace a hp hq ur wi t
  have hrs' := integrable_directionalProductIntegrand s ur wr
  have his' := integrable_directionalProductIntegrand s ui wi
  have hil' := integrable_directionalProductIntegrand t ui wr
  have hir' := integrable_directionalProductIntegrand t ur wi
  calc
    _ = ∫ x in 𝓗 a, (directionalProductIntegrand s ur wr + directionalProductIntegrand s ui wi -
        directionalProductIntegrand t ui wr + directionalProductIntegrand t ur wi) x :=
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
    exact (ContinuousLinearMap.lpPairing_mul_eq_integral (𝕜 := ℝ) f g).symm
  rw [hpair, hpair, hu, hw]
  simp

/-- The summed real Green pairing over a finite family of components vanishes when every
imaginary trace `Tr(ui j)` and `Tr(wi j)` is zero. This is the boundary condition that both
traces take values in `ℝ^ι ⊆ ℂ^ι`. -/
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
  · exact fun j _ ↦ integrableOn_halfPlaneCauchyRiemannGreenIntegrand a _ _ _ _

end TauCeti.W1p

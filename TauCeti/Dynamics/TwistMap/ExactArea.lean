/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.Exact
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exact maps of the strip preserve area

Let `F` be a map of the open strip `ℝ × J` which is exact for the primitive `λ = g dx`
(`TauCeti.IsExactForPrimitive`): `F*λ − λ = dS` for a function `S` on the strip. Then `F`
preserves the area form `ω = −dλ = ρ dx ∧ dy`, `ρ = ∂_y g`, since
`F*ω − ω = −d(F*λ − λ) = −d dS = 0`. In coordinates, at every point `p` of the strip,

`ρ(F p) · det DF(p) = ρ(p)`

(`TauCeti.IsExactForPrimitive.fderiv_snd_mul_det`), provided `F` is of class `C²` near the strip
and maps it into itself, and `g` is differentiable on the strip. The proof is the symmetry of the
second derivative of `S` (`second_derivative_symmetric_of_eventually`): with
`α(y) = g(F y) (dF_y)₁ − g(y) dx` the derivative of `S`, `Dα(p)(e₁)(e₂) = Dα(p)(e₂)(e₁)`
expands, by the symmetry of `D²F(p)`, to `∂_y g(F p) · det DF(p) = ∂_y g(p)`.

For `g = y` (`ρ = 1`) this says that an exact map has Jacobian determinant `1`.

## References

* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau, Vol. 1*,
  Astérisque 103–104, 1983, Chapitre I, §4.3.
-/

public section

open Set Filter Topology

namespace TauCeti

/-- The determinant of a linear endomorphism `L` of `ℝ × ℝ` is
`(L e₁)₁ (L e₂)₂ − (L e₁)₂ (L e₂)₁`. -/
theorem _root_.ContinuousLinearMap.det_prod_real (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  ring

/-- A linear form `L` on `ℝ × ℝ` is `u ↦ u₁ L(e₁) + u₂ L(e₂)`. -/
theorem _root_.ContinuousLinearMap.apply_prod_real (L : ℝ × ℝ →L[ℝ] ℝ) (u : ℝ × ℝ) :
    L u = u.1 * L (1, 0) + u.2 * L (0, 1) := by
  conv_lhs => rw [show u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **Exact maps preserve area.** Let `F` be exact for the primitive `λ = g dx` on the open strip
`ℝ × J`, of class `C²` at every point of the strip, mapping the strip into itself, with `g`
differentiable on the strip. Then at every point `p` of the strip,
`∂_y g(F p) · det DF(p) = ∂_y g(p)`: `F` preserves the area form `∂_y g dx ∧ dy`. -/
theorem IsExactForPrimitive.fderiv_snd_mul_det {ℓ : ℝ} {J : Set ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    {g : ℝ × ℝ → ℝ} (hF : IsExactForPrimitive ℓ J F g) (hJ : IsOpen J)
    (hF₂ : ∀ p ∈ univ ×ˢ J, ContDiffAt ℝ 2 F p) (hmaps : MapsTo F (univ ×ˢ J) (univ ×ˢ J))
    (hg : ∀ p ∈ univ ×ˢ J, DifferentiableAt ℝ g p) {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ J) :
    fderiv ℝ g (F p) (0, 1) * (fderiv ℝ F p).det = fderiv ℝ g p (0, 1) := by
  obtain ⟨S, -, -, hS⟩ := isExactForPrimitive_iff.1 hF
  have hopen : IsOpen (univ ×ˢ J : Set (ℝ × ℝ)) := isOpen_univ.prod hJ
  set fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  -- The derivative of `S` and its derivative at `p`.
  have hFd : DifferentiableAt ℝ F p := (hF₂ p hp).differentiableAt (by norm_num)
  have hD2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p :=
    (((hF₂ p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have h₁ : HasFDerivAt (fun y => g (F y)) ((fderiv ℝ g (F p)).comp (fderiv ℝ F p)) p :=
    (hg (F p) (hmaps hp)).hasFDerivAt.comp p hFd.hasFDerivAt
  have h₂ : HasFDerivAt (fun y => fst.comp (fderiv ℝ F y))
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ fst).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ fst).hasFDerivAt.comp p hD2
  have hα := (h₁.smul h₂).sub ((hg p hp).hasFDerivAt.smul (hasFDerivAt_const fst p))
  have hev : ∀ᶠ y in 𝓝 p, HasFDerivAt S
      ((fun y => g (F y) • fst.comp (fderiv ℝ F y)) y - (fun y => g y • fst) y) y := by
    filter_upwards [hopen.mem_nhds hp] with y hy using hS y hy
  have hsymm := second_derivative_symmetric_of_eventually hev hα (1, 0) (0, 1)
  have hF2sym := (hF₂ p hp).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.compL_apply,
    smul_eq_mul, fst, ContinuousLinearMap.coe_fst', zero_apply, mul_zero, zero_add, add_zero,
    mul_one] at hsymm
  rw [hF2sym, ContinuousLinearMap.apply_prod_real (fderiv ℝ g (F p)) (fderiv ℝ F p (1, 0)),
    ContinuousLinearMap.apply_prod_real (fderiv ℝ g (F p)) (fderiv ℝ F p (0, 1))] at hsymm
  rw [ContinuousLinearMap.det_prod_real]
  linear_combination -hsymm

end TauCeti

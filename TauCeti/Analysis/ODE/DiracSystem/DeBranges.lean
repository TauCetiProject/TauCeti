/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.DeBranges.PaleyWiener
public import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Multiplier
import TauCeti.Analysis.ODE.DiracSystem.ChristoffelDarboux
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Bounds
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Reflection
import TauCeti.Analysis.ODE.DiracSystem.Symmetry
import TauCeti.Analysis.ODE.DiracSystem.ZeroFree
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# The de Branges spaces of a Dirac system

Let `q` be integrable on `[0, t]` with `t ≥ 0`, let `M_q(t, z) = [[A, B], [C, D]]` be the
fundamental matrix of the Dirac system, with Neumann column `Θ = (A, C)` and Dirichlet column
`Φ = (B, D)`, and let `E = A - iC` and `E~ = B - iD` be its Hermite–Biehler functions
(`TauCeti.diracHermiteBiehler`, `TauCeti.diracHermiteBiehlerDirichlet`).

The de Branges spaces of `E(t, ·)` and of `E~(t, ·)` are both the Paley–Wiener space `PW_t`, as
sets (`TauCeti.deBrangesSubmodule_diracHermiteBiehler`,
`TauCeti.deBrangesSubmodule_diracHermiteBiehlerDirichlet`), and their norms are equivalent to the
norm of `L²(ℝ)`: for `F ∈ PW_t`,
`e^{-∫₀ᵗ|q|} ‖F‖_{L²} ≤ ‖F‖_{B(E(t,·))} ≤ e^{∫₀ᵗ|q|} ‖F‖_{L²}`, and the same for `E~`. Both
follow from the bounds `e^{-∫₀ᵗ|q|} ≤ |E(t, z) / e^{-itz}| ≤ e^{∫₀ᵗ|q|}` on the closed upper
half-plane (`TauCeti.norm_diracHermiteBiehler_div_exp_bounds`) and the same bounds for `E~`
(`TauCeti.norm_diracHermiteBiehlerDirichlet_div_exp_bounds`), which make `E(t, ·)` and
`E~(t, ·)` comparable to the denominator `e^{-itz}` of `PW_t`. Changing the sign of the potential
exchanges the two norms: `‖F‖_{B(E_{-q}(t,·))} = ‖F‖_{B(E~_q(t,·))}`
(`TauCeti.deBrangesNorm_diracHermiteBiehler_neg_potential`).

The reproducing kernels are the integrals of the solutions,
`K_t(w, z) = (1/π) ∫₀ᵗ Θ(s, w)* Θ(s, z) ds` and `K~_t(w, z) = (1/π) ∫₀ᵗ Φ(s, w)* Φ(s, z) ds`
(`TauCeti.deBrangesKernel_diracHermiteBiehler`,
`TauCeti.deBrangesKernel_diracHermiteBiehlerDirichlet`): for `z ≠ conj w` this is the
Christoffel–Darboux identity of the Dirac system
(`TauCeti.diracFundamentalMatrix_mul_conj_sub_mul_conj`) divided by `π (conj w - z)`, and it
extends to `z = conj w` by continuity.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286,
  Lemma 18.
* R. Romanov, *Canonical systems and de Branges spaces*, arXiv:1408.6022, Theorem 5.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate Real
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {F : ℂ → ℂ}

section Comparable

/-! ### Denominators within `e^{±m}` of `e^{-itz}` -/

variable {H : ℂ → ℂ} {m : ℝ}
  (hb : ∀ z : ℂ, 0 < z.im → Real.exp (-m) ≤ ‖H z / cexp (-I * (t * z))‖ ∧
    ‖H z / cexp (-I * (t * z))‖ ≤ Real.exp m)
include hb

/-- The upper bound `|H(z) / e^{-itz}| ≤ e^m` on the upper half-plane. -/
private theorem norm_div_cexp_le_of_bounds :
    ∀ z ∈ upperHalfPlaneSet, ‖H z / cexp (-I * t * z)‖ ≤ Real.exp m := fun z hz ↦ by
  simpa only [mul_assoc] using (hb z hz).2

/-- The lower bound `e^{-m} ≤ |H(z) / e^{-itz}|` is the upper bound `|e^{-itz} / H(z)| ≤ e^m`. -/
private theorem norm_cexp_div_le_of_bounds :
    ∀ z ∈ upperHalfPlaneSet, ‖cexp (-I * t * z) / H z‖ ≤ Real.exp m := fun z hz ↦ by
  rw [mul_assoc, ← inv_div, norm_inv]
  exact inv_le_of_inv_le₀ (Real.exp_pos _) (by rw [← Real.exp_neg]; exact (hb z hz).1)

variable (hH : DifferentiableOn ℂ H upperHalfPlaneSet) (hH0 : ∀ z : ℂ, 0 < z.im → H z ≠ 0)
  (ht : 0 ≤ t)
include hH hH0

/-- A denominator within `e^{±m}` of `e^{-itz}` has `PW_t` as its de Branges space. -/
private theorem memDeBranges_iff_of_bounds : MemDeBranges H F ↔ F ∈ paleyWienerSpace t ht :=
  memDeBranges_iff_mem_paleyWienerSpace_of_norm_div_le ht hH hH0
    (norm_div_cexp_le_of_bounds hb) (norm_cexp_div_le_of_bounds hb)

/-- The lower norm bound `e^{-m} ‖F‖_{L²(ℝ)} ≤ ‖F‖_H` for `F ∈ PW_t`. -/
private theorem exp_neg_mul_le_deBrangesNorm_of_bounds (hF : F ∈ paleyWienerSpace t ht) :
    Real.exp (-m) * (eLpNorm (fun x : ℝ ↦ F x) 2 volume).toReal ≤ deBrangesNorm H F := by
  have h := ((memDeBranges_iff_of_bounds hb hH hH0 ht).2 hF).toReal_eLpNorm_le_mul_deBrangesNorm hH
    hH0 (norm_div_cexp_le_of_bounds hb)
  rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]

end Comparable

section Neumann

variable (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
include hq ht

/-- **The de Branges space of `E(t, ·)` is `PW_t`.** -/
theorem memDeBranges_diracHermiteBiehler_iff :
    MemDeBranges (diracHermiteBiehler q t) F ↔ F ∈ paleyWienerSpace t ht :=
  memDeBranges_iff_of_bounds
    (fun _ hz ↦ norm_diracHermiteBiehler_div_exp_bounds hq ht hz.le)
    (differentiable_diracHermiteBiehler (uIcc_of_le ht ▸ hq)).differentiableOn
    (fun _ hz ↦ diracHermiteBiehler_ne_zero hq ht hz.le) ht

/-- The de Branges submodule of `E(t, ·)` is the Paley–Wiener space `PW_t`. -/
theorem deBrangesSubmodule_diracHermiteBiehler :
    deBrangesSubmodule (diracHermiteBiehler q t) = paleyWienerSpace t ht :=
  Submodule.ext fun _ ↦ mem_deBrangesSubmodule.trans (memDeBranges_diracHermiteBiehler_iff hq ht)

/-- The lower norm bound `e^{-∫₀ᵗ|q|} ‖F‖_{L²(ℝ)} ≤ ‖F‖_{B(E(t,·))}` for `F ∈ PW_t`. -/
theorem exp_neg_mul_toReal_eLpNorm_le_deBrangesNorm_diracHermiteBiehler
    (hF : F ∈ paleyWienerSpace t ht) :
    Real.exp (-∫ s in (0 : ℝ)..t, ‖q s‖) * (eLpNorm (fun x : ℝ ↦ F x) 2 volume).toReal ≤
      deBrangesNorm (diracHermiteBiehler q t) F :=
  exp_neg_mul_le_deBrangesNorm_of_bounds
    (fun _ hz ↦ norm_diracHermiteBiehler_div_exp_bounds hq ht hz.le)
    (differentiable_diracHermiteBiehler (uIcc_of_le ht ▸ hq)).differentiableOn
    (fun _ hz ↦ diracHermiteBiehler_ne_zero hq ht hz.le) ht hF

/-- The upper norm bound `‖F‖_{B(E(t,·))} ≤ e^{∫₀ᵗ|q|} ‖F‖_{L²(ℝ)}` for `F ∈ PW_t`. -/
theorem deBrangesNorm_diracHermiteBiehler_le_exp_mul_toReal_eLpNorm
    (hF : F ∈ paleyWienerSpace t ht) :
    deBrangesNorm (diracHermiteBiehler q t) F ≤
      Real.exp (∫ s in (0 : ℝ)..t, ‖q s‖) * (eLpNorm (fun x : ℝ ↦ F x) 2 volume).toReal :=
  deBrangesNorm_le_mul_toReal_eLpNorm ht hF
    (norm_cexp_div_le_of_bounds
      fun _ hz ↦ norm_diracHermiteBiehler_div_exp_bounds hq ht hz.le)

end Neumann

section Dirichlet

variable (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
include hq ht

/-- **The de Branges space of `E~(t, ·)` is `PW_t`.** -/
theorem memDeBranges_diracHermiteBiehlerDirichlet_iff :
    MemDeBranges (diracHermiteBiehlerDirichlet q t) F ↔ F ∈ paleyWienerSpace t ht :=
  memDeBranges_iff_of_bounds
    (fun _ hz ↦ norm_diracHermiteBiehlerDirichlet_div_exp_bounds hq ht hz.le)
    (differentiable_diracHermiteBiehlerDirichlet (uIcc_of_le ht ▸ hq)).differentiableOn
    (fun _ hz ↦ diracHermiteBiehlerDirichlet_ne_zero hq ht hz.le) ht

/-- The de Branges submodule of `E~(t, ·)` is the Paley–Wiener space `PW_t`. -/
theorem deBrangesSubmodule_diracHermiteBiehlerDirichlet :
    deBrangesSubmodule (diracHermiteBiehlerDirichlet q t) = paleyWienerSpace t ht :=
  Submodule.ext fun _ ↦
    mem_deBrangesSubmodule.trans (memDeBranges_diracHermiteBiehlerDirichlet_iff hq ht)

/-- The lower norm bound `e^{-∫₀ᵗ|q|} ‖F‖_{L²(ℝ)} ≤ ‖F‖_{B(E~(t,·))}` for `F ∈ PW_t`. -/
theorem exp_neg_mul_toReal_eLpNorm_le_deBrangesNorm_diracHermiteBiehlerDirichlet
    (hF : F ∈ paleyWienerSpace t ht) :
    Real.exp (-∫ s in (0 : ℝ)..t, ‖q s‖) * (eLpNorm (fun x : ℝ ↦ F x) 2 volume).toReal ≤
      deBrangesNorm (diracHermiteBiehlerDirichlet q t) F :=
  exp_neg_mul_le_deBrangesNorm_of_bounds
    (fun _ hz ↦ norm_diracHermiteBiehlerDirichlet_div_exp_bounds hq ht hz.le)
    (differentiable_diracHermiteBiehlerDirichlet (uIcc_of_le ht ▸ hq)).differentiableOn
    (fun _ hz ↦ diracHermiteBiehlerDirichlet_ne_zero hq ht hz.le) ht hF

/-- The upper norm bound `‖F‖_{B(E~(t,·))} ≤ e^{∫₀ᵗ|q|} ‖F‖_{L²(ℝ)}` for `F ∈ PW_t`. -/
theorem deBrangesNorm_diracHermiteBiehlerDirichlet_le_exp_mul_toReal_eLpNorm
    (hF : F ∈ paleyWienerSpace t ht) :
    deBrangesNorm (diracHermiteBiehlerDirichlet q t) F ≤
      Real.exp (∫ s in (0 : ℝ)..t, ‖q s‖) * (eLpNorm (fun x : ℝ ↦ F x) 2 volume).toReal :=
  deBrangesNorm_le_mul_toReal_eLpNorm ht hF
    (norm_cexp_div_le_of_bounds
      fun _ hz ↦ norm_diracHermiteBiehlerDirichlet_div_exp_bounds hq ht hz.le)

/-- **The sign of the potential.** `‖F‖_{B(E_{-q}(t,·))} = ‖F‖_{B(E~_q(t,·))}` for every `F`,
because `E_{-q}(t, ·) = i E~_q(t, ·)`. -/
theorem deBrangesNorm_diracHermiteBiehler_neg_potential (F : ℂ → ℂ) :
    deBrangesNorm (diracHermiteBiehler (-q) t) F =
      deBrangesNorm (diracHermiteBiehlerDirichlet q t) F := by
  have hE (z : ℂ) : diracHermiteBiehler (-q) t z = I * diracHermiteBiehlerDirichlet q t z := by
    -- Cutting `q` off outside `[0, t]` changes neither side.
    rw [← diracHermiteBiehler_indicator ht, indicator_neg', diracHermiteBiehler_neg_potential
      (hq.locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet) ht,
      diracHermiteBiehlerDirichlet_indicator ht]
  have h : (fun z ↦ F z / diracHermiteBiehler (-q) t z) =
      (-I) • fun z ↦ F z / diracHermiteBiehlerDirichlet q t z := by
    ext z
    rw [hE, Pi.smul_apply, smul_eq_mul, mul_comm I, ← div_div, div_I]
    ring
  rw [deBrangesNorm_def, deBrangesNorm_def, h, upperHalfPlaneHardyNorm_const_smul]
  simp

end Dirichlet

section Kernel

/-- The kernel of the Hermite–Biehler function `X₀ - iX₁` of the `j`-th column `X` of the
fundamental matrix is `(1/π) ∫₀ᵗ X(s, w)* X(s, z) ds`. -/
private theorem deBrangesKernel_diracFundamentalMatrix_sub_I_mul (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) (j : Fin 2) (w z : ℂ) :
    deBrangesKernel
        (fun z ↦ diracFundamentalMatrix q t z 0 j - I * diracFundamentalMatrix q t z 1 j) w z =
      (π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t,
        (conj (diracFundamentalMatrix q s w 0 j) * diracFundamentalMatrix q s z 0 j +
          conj (diracFundamentalMatrix q s w 1 j) * diracFundamentalMatrix q s z 1 j) := by
  have hq' : IntegrableOn q (uIcc 0 t) := uIcc_of_le ht ▸ hq
  -- Off `z = conj w`, the kernel is the Christoffel–Darboux identity divided by `π (conj w - z)`.
  have h (u : ℂ) (hu : u ≠ conj w) :
      deBrangesKernel
          (fun z ↦ diracFundamentalMatrix q t z 0 j - I * diracFundamentalMatrix q t z 1 j) w u =
        (π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t,
          (conj (diracFundamentalMatrix q s w 0 j) * diracFundamentalMatrix q s u 0 j +
            conj (diracFundamentalMatrix q s w 1 j) * diracFundamentalMatrix q s u 1 j) := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have h2 : conj w - u ≠ 0 := sub_ne_zero.2 hu.symm
    rw [deBrangesKernel_eq_of_eq_sub_I_mul (fun z ↦ conj_diracFundamentalMatrix_conj hq ht z 0 j)
      (fun z ↦ conj_diracFundamentalMatrix_conj hq ht z 1 j) (fun _ ↦ rfl) hu,
      diracFundamentalMatrix_mul_conj_sub_mul_conj hq' w u j]
    field_simp
  -- Both sides are continuous in `z`: the integrand is jointly continuous for times in `[0, t]`.
  have hc (g : ℂ × ℝ → ℂ) (hg : Continuous g) (i : Fin 2) :
      ContinuousOn (fun p : ℂ × ℝ ↦ diracFundamentalMatrix q p.2 (g p) i j)
        (univ ×ˢ uIcc 0 t) :=
    (continuousOn_diracFundamentalMatrix_apply_prod hq i j).comp
      (continuous_snd.prodMk hg).continuousOn fun p hp ↦ ⟨uIcc_of_le ht ▸ hp.2, mem_univ _⟩
  have hR : Continuous fun z ↦ (π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t,
      (conj (diracFundamentalMatrix q s w 0 j) * diracFundamentalMatrix q s z 0 j +
        conj (diracFundamentalMatrix q s w 1 j) * diracFundamentalMatrix q s z 1 j) :=
    continuous_const.mul <| continuousOn_univ.1 <|
      continuousOn_parametric_intervalIntegral_of_continuousOn <|
        (((hc _ continuous_const 0).star).mul (hc _ continuous_fst 0)).add
          (((hc _ continuous_const 1).star).mul (hc _ continuous_fst 1))
  have hE : Differentiable ℂ
      fun z ↦ diracFundamentalMatrix q t z 0 j - I * diracFundamentalMatrix q t z 1 j :=
    (differentiable_diracFundamentalMatrix_apply hq' 0 j).sub
      ((differentiable_diracFundamentalMatrix_apply hq' 1 j).const_mul I)
  exact congrFun ((differentiable_deBrangesKernel hE w).continuous.ext_on
    (dense_compl_singleton (conj w)) hR h) z

variable (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
include hq ht

/-- **The reproducing kernel of `B(E(t, ·))`.** For the Neumann solution `Θ = (A, C)`,
`K_t(w, z) = (1/π) ∫₀ᵗ Θ(s, w)* Θ(s, z) ds`. -/
theorem deBrangesKernel_diracHermiteBiehler (w z : ℂ) :
    deBrangesKernel (diracHermiteBiehler q t) w z =
      (π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t,
        (conj (diracFundamentalMatrix q s w 0 0) * diracFundamentalMatrix q s z 0 0 +
          conj (diracFundamentalMatrix q s w 1 0) * diracFundamentalMatrix q s z 1 0) :=
  funext (diracHermiteBiehler_def q t) ▸
    deBrangesKernel_diracFundamentalMatrix_sub_I_mul hq ht 0 w z

/-- **The reproducing kernel of `B(E~(t, ·))`.** For the Dirichlet solution `Φ = (B, D)`,
`K~_t(w, z) = (1/π) ∫₀ᵗ Φ(s, w)* Φ(s, z) ds`. -/
theorem deBrangesKernel_diracHermiteBiehlerDirichlet (w z : ℂ) :
    deBrangesKernel (diracHermiteBiehlerDirichlet q t) w z =
      (π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t,
        (conj (diracFundamentalMatrix q s w 0 1) * diracFundamentalMatrix q s z 0 1 +
          conj (diracFundamentalMatrix q s w 1 1) * diracFundamentalMatrix q s z 1 1) :=
  funext (diracHermiteBiehlerDirichlet_def q t) ▸
    deBrangesKernel_diracFundamentalMatrix_sub_I_mul hq ht 1 w z

end Kernel

end TauCeti

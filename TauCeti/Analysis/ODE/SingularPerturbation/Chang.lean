/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Linear singularly perturbed systems: the Riccati and Chang transformations

For the constant coefficient system `x' = A x + B y`, `ε y' = C x + D y` with `D` invertible, the
change of variables `v = y + L x`, `u = x + ε H v` decouples the fast variable from the slow one,
`u' = (A - B L) u`, `ε v' = (D + ε L B) v`, when `L = L(ε)` solves the algebraic Riccati equation

`D L - ε L A + ε L B L - C = 0`

and `H = H(ε)` solves the linear equation

`-H (D + ε L B) + ε (A - B L) H - B = 0`

(Chang's transformation). Both are regular perturbations of invertible linear equations, `D L = C`
and `-H D = B`, so the implicit function theorem solves them for small `ε`, with
`L(0) = D⁻¹ C`, `L'(0) = D⁻¹ L₀ (A - B L₀)`, `H(0) = -B D⁻¹` and
`H'(0) = (-H₀ L₀ B + (A - B L₀) H₀) D⁻¹`.

The sources treat time-dependent coefficients with `D` stable; for constant coefficients the
algebra needs only `D` invertible, the slow and fast spaces may be any Banach spaces, and the
equations are solved for `ε` of both signs near `0`.

## Main results

* `TauCeti.hasDerivAt_add_apply_of_riccati`: if `L` solves the Riccati equation, `v = y + L x`
  satisfies `ε v' = (D + ε L B) v`.
* `TauCeti.hasDerivAt_add_smul_apply_of_chang`: if moreover `H` solves Chang's equation,
  `u = x + ε H v` satisfies `u' = (A - B L) u`.
* `TauCeti.exists_hasStrictDerivAt_riccati`, `TauCeti.exists_hasStrictDerivAt_chang`: the
  solutions `L(ε)` and `H(ε)` near `ε = 0`, strictly differentiable at `0`, for an invertible
  `D : F ≃L[ℝ] F`.
* `TauCeti.exists_riccati_solution`, `TauCeti.chang_decoupling`: the same on an interval
  `(-ε₀, ε₀)`, for `IsUnit D`, together with the decoupled equations for `0 < ε < ε₀`.

## References

* R. E. O'Malley, Jr., *Singular Perturbation Methods for Ordinary Differential Equations*,
  Applied Mathematical Sciences 89, Springer, 1991, §2B, pp. 30–31 and 35–36.
* K. W. Chang, *Singular perturbations of a general boundary value problem*, SIAM J. Math.
  Anal. 3 (1972), 520–526.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The decoupled equations -/

/-- **The fast variable of the Riccati transformation.** If `D L - ε L A + ε L B L - C = 0` and
`x' = A x + B y`, `ε y' = C x + D y` at `t`, then `v = y + L x` satisfies
`ε v' = (D + ε L B) v` at `t`. -/
theorem hasDerivAt_add_apply_of_riccati {A : E →L[ℝ] E} {B : F →L[ℝ] E} {C : E →L[ℝ] F}
    {D : F →L[ℝ] F} {ε : ℝ} (hε : ε ≠ 0) {L : E →L[ℝ] F}
    (hL : D ∘L L - ε • (L ∘L A) + ε • (L ∘L B ∘L L) - C = 0) {x : ℝ → E} {y : ℝ → F} {t : ℝ}
    (hx : HasDerivAt x (A (x t) + B (y t)) t)
    (hy : HasDerivAt y (ε⁻¹ • (C (x t) + D (y t))) t) :
    HasDerivAt (fun s ↦ y s + L (x s)) (ε⁻¹ • (D + ε • (L ∘L B)) (y t + L (x t))) t := by
  refine (hy.add (L.hasFDerivAt.comp_hasDerivAt t hx)).congr_deriv ?_
  have h := DFunLike.congr_fun hL (x t)
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply] at h
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, smul_add, smul_smul,
    inv_mul_cancel₀ hε, one_smul]
  linear_combination (norm := skip) (-ε⁻¹) • h
  match_scalars <;> field_simp <;> ring

/-- **The slow variable of Chang's transformation.** If `L` solves the Riccati equation, `H`
solves `-H (D + ε L B) + ε (A - B L) H - B = 0`, and `x' = A x + B y`, `ε y' = C x + D y` at `t`,
then `u = x + ε H (y + L x)` satisfies `u' = (A - B L) u` at `t`. -/
theorem hasDerivAt_add_smul_apply_of_chang {A : E →L[ℝ] E} {B : F →L[ℝ] E} {C : E →L[ℝ] F}
    {D : F →L[ℝ] F} {ε : ℝ} (hε : ε ≠ 0) {L : E →L[ℝ] F} {H : F →L[ℝ] E}
    (hL : D ∘L L - ε • (L ∘L A) + ε • (L ∘L B ∘L L) - C = 0)
    (hH : -(H ∘L (D + ε • (L ∘L B))) + ε • ((A - B ∘L L) ∘L H) - B = 0)
    {x : ℝ → E} {y : ℝ → F} {t : ℝ} (hx : HasDerivAt x (A (x t) + B (y t)) t)
    (hy : HasDerivAt y (ε⁻¹ • (C (x t) + D (y t))) t) :
    HasDerivAt (fun s ↦ x s + ε • H (y s + L (x s)))
      ((A - B ∘L L) (x t + ε • H (y t + L (x t)))) t := by
  have hv := hasDerivAt_add_apply_of_riccati hε hL hx hy
  refine (hx.add ((H.hasFDerivAt.comp_hasDerivAt t hv).const_smul ε)).congr_deriv ?_
  have h := DFunLike.congr_fun hH (y t + L (x t))
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    zero_apply, map_add, map_smul] at h
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul,
    smul_add, smul_smul, mul_inv_cancel₀ hε, one_smul]
  linear_combination (norm := skip) -h
  match_scalars <;> field_simp <;> ring

/-! ### Solving the two equations -/

/-- A regular perturbation of an invertible linear equation: if `T : X ≃L[ℝ] Y` and `R` is
strictly differentiable at `(0, x₀)`, the equation `T x + ε R(ε, x) = T x₀` has a solution
`x = φ ε` for `ε` near `0`, with `φ 0 = x₀` and `φ' 0 = -T⁻¹ (R (0, x₀))`. -/
private theorem exists_hasStrictDerivAt_apply_add_smul_eq {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (T : X ≃L[ℝ] Y) {R : ℝ × X → Y} {R' : ℝ × X →L[ℝ] Y} {x₀ : X}
    (hR : HasStrictFDerivAt R R' (0, x₀)) :
    ∃ φ : ℝ → X, φ 0 = x₀ ∧ HasStrictDerivAt φ (-T.symm (R (0, x₀))) 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), T (φ ε) + ε • R (ε, φ ε) = T x₀ := by
  have hG : HasStrictFDerivAt (fun p : ℝ × X ↦ T p.2 + p.1 • R p)
      ((T : X →L[ℝ] Y) ∘L ContinuousLinearMap.snd ℝ ℝ X +
        ((0 : ℝ) • R' + (ContinuousLinearMap.fst ℝ ℝ X).smulRight (R (0, x₀)))) (0, x₀) :=
    (T.hasStrictFDerivAt.comp _ hasStrictFDerivAt_snd).add (hasStrictFDerivAt_fst.smul hR)
  have hinr : ((T : X →L[ℝ] Y) ∘L ContinuousLinearMap.snd ℝ ℝ X +
      ((0 : ℝ) • R' + (ContinuousLinearMap.fst ℝ ℝ X).smulRight (R (0, x₀)))) ∘L
        ContinuousLinearMap.inr ℝ ℝ X = T := by
    ext x
    simp
  have hinv := ContinuousLinearMap.isInvertible_equiv (f := T)
  rw [← hinr] at hinv
  refine ⟨hG.implicitFunctionOfProdDomain hinv, ?_, ?_, ?_⟩
  · exact (hG.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  · have h := (hG.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasStrictDerivAt
    rw [hinr, ContinuousLinearMap.inverse_equiv] at h
    convert h using 1
    simp
  · filter_upwards [hG.eventually_apply_implicitFunctionOfProdDomain hinv] with ε hε
    simpa using hε

/-- **The Riccati equation.** For `D : F ≃L[ℝ] F`, the equation
`D L - ε L A + ε L B L - C = 0` has a solution `L ε` for `ε` near `0`, with `L 0 = D⁻¹ C` and
`L' 0 = D⁻¹ L₀ (A - B L₀)`. -/
theorem exists_hasStrictDerivAt_riccati [CompleteSpace F] (A : E →L[ℝ] E) (B : F →L[ℝ] E)
    (C : E →L[ℝ] F) (D : F ≃L[ℝ] F) :
    ∃ L : ℝ → E →L[ℝ] F, L 0 = (D.symm : F →L[ℝ] F) ∘L C ∧
      HasStrictDerivAt L ((D.symm : F →L[ℝ] F) ∘L L 0 ∘L (A - B ∘L L 0)) 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ),
        (D : F →L[ℝ] F) ∘L L ε - ε • (L ε ∘L A) + ε • (L ε ∘L B ∘L L ε) - C = 0 := by
  have hsnd : HasStrictFDerivAt (𝕜 := ℝ) (fun p : ℝ × (E →L[ℝ] F) ↦ p.2) _
      (0, (D.symm : F →L[ℝ] F) ∘L C) := hasStrictFDerivAt_snd
  have hR := (hsnd.clm_comp ((hasStrictFDerivAt_const (𝕜 := ℝ) A _).sub
    ((hasStrictFDerivAt_const (𝕜 := ℝ) B _).clm_comp hsnd))).neg
  obtain ⟨L, hL0, hL', hL⟩ := exists_hasStrictDerivAt_apply_add_smul_eq
    ((ContinuousLinearEquiv.refl ℝ E).arrowCongr D) hR
  have hC : (D : F →L[ℝ] F) ∘L ((D.symm : F →L[ℝ] F) ∘L C) = C := by
    ext v
    simp
  refine ⟨L, hL0, ?_, hL.mono fun ε hε ↦ ?_⟩
  · convert hL' using 1
    rw [hL0, ← map_neg]
    exact congrArg _ (neg_neg _).symm
  · change (D : F →L[ℝ] F) ∘L L ε + ε • -(L ε ∘L (A - B ∘L L ε)) =
      (D : F →L[ℝ] F) ∘L ((D.symm : F →L[ℝ] F) ∘L C) at hε
    rw [hC, ContinuousLinearMap.comp_sub] at hε
    rw [sub_eq_zero, ← hε]
    module

/-- **Chang's equations.** For `D : F ≃L[ℝ] F` there are `L ε` and `H ε`, for `ε` near `0`,
solving the Riccati equation and `-H (D + ε L B) + ε (A - B L) H - B = 0`, with `L 0 = D⁻¹ C`,
`H 0 = -B D⁻¹`, `L' 0 = D⁻¹ L₀ (A - B L₀)` and `H' 0 = (-H₀ L₀ B + (A - B L₀) H₀) D⁻¹`. -/
theorem exists_hasStrictDerivAt_chang [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] E)
    (B : F →L[ℝ] E) (C : E →L[ℝ] F) (D : F ≃L[ℝ] F) :
    ∃ (L : ℝ → E →L[ℝ] F) (H : ℝ → F →L[ℝ] E),
      L 0 = (D.symm : F →L[ℝ] F) ∘L C ∧ H 0 = -(B ∘L (D.symm : F →L[ℝ] F)) ∧
      HasStrictDerivAt L ((D.symm : F →L[ℝ] F) ∘L L 0 ∘L (A - B ∘L L 0)) 0 ∧
      HasStrictDerivAt H
        ((-(H 0 ∘L L 0 ∘L B) + (A - B ∘L L 0) ∘L H 0) ∘L (D.symm : F →L[ℝ] F)) 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ),
        (D : F →L[ℝ] F) ∘L L ε - ε • (L ε ∘L A) + ε • (L ε ∘L B ∘L L ε) - C = 0 ∧
        -(H ε ∘L ((D : F →L[ℝ] F) + ε • (L ε ∘L B))) + ε • ((A - B ∘L L ε) ∘L H ε) - B = 0 := by
  obtain ⟨L, hL0, hL', hL⟩ := exists_hasStrictDerivAt_riccati A B C D
  have hLp : HasStrictFDerivAt (𝕜 := ℝ) (fun p : ℝ × (F →L[ℝ] E) ↦ L p.1) _
      (0, -(B ∘L (D.symm : F →L[ℝ] F))) :=
    hL'.hasStrictFDerivAt.comp (0, -(B ∘L (D.symm : F →L[ℝ] F)))
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := F →L[ℝ] E))
  have hsnd : HasStrictFDerivAt (𝕜 := ℝ) (fun p : ℝ × (F →L[ℝ] E) ↦ p.2) _
      (0, -(B ∘L (D.symm : F →L[ℝ] F))) := hasStrictFDerivAt_snd
  have hR := (hsnd.clm_comp (hLp.clm_comp (hasStrictFDerivAt_const (𝕜 := ℝ) B _))).neg.add
    (((hasStrictFDerivAt_const (𝕜 := ℝ) A _).sub
      ((hasStrictFDerivAt_const (𝕜 := ℝ) B _).clm_comp hLp)).clm_comp hsnd)
  obtain ⟨H, hH0, hH', hH⟩ := exists_hasStrictDerivAt_apply_add_smul_eq
    ((D.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ E)).trans (ContinuousLinearEquiv.neg ℝ)) hR
  have hB : -(-(B ∘L (D.symm : F →L[ℝ] F)) ∘L (D : F →L[ℝ] F)) = B := by
    ext v
    simp
  refine ⟨L, H, hL0, hH0, hL', ?_, ?_⟩
  · have hT (M : F →L[ℝ] E) : ((D.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ E)).trans
        (ContinuousLinearEquiv.neg ℝ)).symm M = -(M ∘L (D.symm : F →L[ℝ] F)) := by
      ext v
      simp
    convert hH' using 1
    rw [hT, neg_neg, hH0]
    rfl
  · filter_upwards [hL, hH] with ε hLε hHε
    refine ⟨hLε, ?_⟩
    change -(H ε ∘L (D : F →L[ℝ] F)) + ε • (-(H ε ∘L L ε ∘L B) + (A - B ∘L L ε) ∘L H ε) =
      -(-(B ∘L (D.symm : F →L[ℝ] F)) ∘L (D : F →L[ℝ] F)) at hHε
    rw [hB] at hHε
    rw [sub_eq_zero, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]
    refine Eq.trans ?_ hHε
    module

/-! ### The headline forms -/

/-- **The Riccati equation** of the linear singularly perturbed system `x' = A x + B y`,
`ε y' = C x + D y` with `D` invertible: `D L - ε L A + ε L B L - C = 0` has a solution `L ε` on an
interval `(-ε₀, ε₀)`, with `L 0 = D⁻¹ C` and `L' 0 = D⁻¹ L₀ (A - B L₀)`. -/
theorem exists_riccati_solution [CompleteSpace F] {A : E →L[ℝ] E} {B : F →L[ℝ] E}
    {C : E →L[ℝ] F} {D : F →L[ℝ] F} (hD : IsUnit D) :
    ∃ ε₀ > (0 : ℝ), ∃ L : ℝ → E →L[ℝ] F, L 0 = D.inverse ∘L C ∧
      HasDerivAt L (D.inverse ∘L L 0 ∘L (A - B ∘L L 0)) 0 ∧
      ∀ ε ∈ Ioo (-ε₀) ε₀, D ∘L L ε - ε • (L ε ∘L A) + ε • (L ε ∘L B ∘L L ε) - C = 0 := by
  obtain ⟨u, rfl⟩ := hD
  obtain ⟨L, hL0, hL', hL⟩ := exists_hasStrictDerivAt_riccati A B C
    (ContinuousLinearEquiv.ofUnit u)
  obtain ⟨ε₀, hε₀, h⟩ := Metric.eventually_nhds_iff.mp hL
  have hinv : (u : F →L[ℝ] F).inverse = ((ContinuousLinearEquiv.ofUnit u).symm : F →L[ℝ] F) :=
    ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.ofUnit u)
  refine ⟨ε₀, hε₀, L, hinv ▸ hL0, hinv ▸ hL'.hasDerivAt, fun ε hε ↦ h ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact hε

/-- **Chang's transformation** for `x' = A x + B y`, `ε y' = C x + D y` with `D` invertible: on
an interval `(-ε₀, ε₀)` there are `L ε` solving the Riccati equation and `H ε` solving
`-H (D + ε L B) + ε (A - B L) H - B = 0`, both differentiable at `0` with `L 0 = D⁻¹ C`,
`H 0 = -B D⁻¹`, and for `0 < ε < ε₀` the variables `v = y + L x`, `u = x + ε H v` of every
solution satisfy the decoupled equations `u' = (A - B L) u`, `ε v' = (D + ε L B) v`. -/
theorem chang_decoupling [CompleteSpace E] [CompleteSpace F] {A : E →L[ℝ] E} {B : F →L[ℝ] E}
    {C : E →L[ℝ] F} {D : F →L[ℝ] F} (hD : IsUnit D) :
    ∃ ε₀ > (0 : ℝ), ∃ (L : ℝ → E →L[ℝ] F) (H : ℝ → F →L[ℝ] E),
      L 0 = D.inverse ∘L C ∧ H 0 = -(B ∘L D.inverse) ∧
      HasDerivAt L (D.inverse ∘L L 0 ∘L (A - B ∘L L 0)) 0 ∧
      HasDerivAt H ((-(H 0 ∘L L 0 ∘L B) + (A - B ∘L L 0) ∘L H 0) ∘L D.inverse) 0 ∧
      (∀ ε ∈ Ioo (-ε₀) ε₀, D ∘L L ε - ε • (L ε ∘L A) + ε • (L ε ∘L B ∘L L ε) - C = 0 ∧
        -(H ε ∘L (D + ε • (L ε ∘L B))) + ε • ((A - B ∘L L ε) ∘L H ε) - B = 0) ∧
      ∀ ε ∈ Ioo 0 ε₀, ∀ (x : ℝ → E) (y : ℝ → F),
        (∀ t, HasDerivAt x (A (x t) + B (y t)) t) →
        (∀ t, HasDerivAt y (ε⁻¹ • (C (x t) + D (y t))) t) → ∀ t,
          HasDerivAt (fun s => x s + ε • H ε (y s + L ε (x s)))
              ((A - B ∘L L ε) (x t + ε • H ε (y t + L ε (x t)))) t ∧
            HasDerivAt (fun s => y s + L ε (x s))
              (ε⁻¹ • (D + ε • (L ε ∘L B)) (y t + L ε (x t))) t := by
  obtain ⟨u, rfl⟩ := hD
  obtain ⟨L, H, hL0, hH0, hL', hH', hLH⟩ := exists_hasStrictDerivAt_chang A B C
    (ContinuousLinearEquiv.ofUnit u)
  obtain ⟨ε₀, hε₀, h⟩ := Metric.eventually_nhds_iff.mp hLH
  have hinv : (u : F →L[ℝ] F).inverse = ((ContinuousLinearEquiv.ofUnit u).symm : F →L[ℝ] F) :=
    ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.ofUnit u)
  have hmem {ε : ℝ} (hε : ε ∈ Ioo (-ε₀) ε₀) : dist ε 0 < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact hε
  refine ⟨ε₀, hε₀, L, H, hinv ▸ hL0, hinv ▸ hH0, hinv ▸ hL'.hasDerivAt, hinv ▸ hH'.hasDerivAt,
    fun ε hε ↦ h (hmem hε), fun ε hε x y hx hy t ↦ ?_⟩
  obtain ⟨hLε, hHε⟩ := h (hmem ⟨by linarith [hε.1], hε.2⟩)
  exact ⟨hasDerivAt_add_smul_apply_of_chang hε.1.ne' hLε hHε (hx t) (hy t),
    hasDerivAt_add_apply_of_riccati hε.1.ne' hLε (hx t) (hy t)⟩

end TauCeti

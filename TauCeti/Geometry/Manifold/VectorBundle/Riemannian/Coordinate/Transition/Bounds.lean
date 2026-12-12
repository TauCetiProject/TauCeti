/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.UniformJets
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Quantitative bounds for metric-preserving coordinate maps

Quadratic metric bounds control the first derivative of a metric-preserving
map. The connection transformation equation then controls higher derivatives
when the connection coefficients have uniform derivative bounds.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 5.6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Filter Set Metric
open scoped ContDiff Topology

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace TauCeti

private theorem contDiffAt_nat_of_smoothOn
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set X} {g : X → Y} {x : X}
    (h : ContDiffOn ℝ ∞ g s) (hs : IsOpen s) (hx : x ∈ s) (n : ℕ) : ContDiffAt ℝ n g x :=
  (h.contDiffAt (hs.mem_nhds hx)).of_le (by simp)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

-- The transformation formula is polynomial in both connection coefficients and the first jet.
/-- The Hessian expression for a connection-preserving transition is a continuous bilinear map
on the source model space. -/
private def transitionHessian
    (z : (E →L[ℝ] E →L[ℝ] E) × ((F →L[ℝ] F →L[ℝ] F) × (E →L[ℝ] F))) :
    E →L[ℝ] E →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ E E F z.2.2).comp z.1 - z.2.1.bilinearComp z.2.2 z.2.2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem transitionHessian_apply
    (z : (E →L[ℝ] E →L[ℝ] E) × ((F →L[ℝ] F →L[ℝ] F) × (E →L[ℝ] F))) (u v : E) :
    transitionHessian z u v = z.2.2 (z.1 u v) - z.2.1 (z.2.2 u) (z.2.2 v) := by
  rfl

omit [FiniteDimensional ℝ F] in
private theorem contDiff_transitionHessian :
    ContDiff ℝ ∞ (transitionHessian (E := E) (F := F)) := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  simp only [transitionHessian_apply]
  fun_prop

/-- The connection transformation equation propagates uniform value and first derivative
bounds to all derivative orders, provided the source and target connection fields have
uniformly bounded derivatives. -/
theorem hasUniformJetBoundsOn_of_connection_hessian
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {f : ι → E → F} {A : ι → E → E →L[ℝ] E →L[ℝ] E}
    {B : ι → F → F →L[ℝ] F →L[ℝ] F}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) V)
    (hmap : ∀ i, MapsTo (f i) U V)
    (hAj : ∀ n, HasUniformJetBoundsOn ℝ n U A) (hBj : ∀ n, HasUniformJetBoundsOn ℝ n V B)
    (hzero : ∃ C : ℝ, ∀ i x, x ∈ U → ‖f i x‖ ≤ C)
    (hfirst : ∃ C : ℝ, ∀ i x, x ∈ U → ‖fderiv ℝ (f i) x‖ ≤ C)
    (hEq : ∀ i x, x ∈ U → ∀ u v,
      fderiv ℝ (fderiv ℝ (f i)) x u v =
        fderiv ℝ (f i) x (A i x u v) -
          B i (f i x) (fderiv ℝ (f i) x u) (fderiv ℝ (f i) x v)) :
    ∀ n, HasUniformJetBoundsOn ℝ n U f := by
  let D := fun i ↦ fderiv ℝ (f i)
  have hD : ∀ i, ContDiffOn ℝ ∞ (D i) U := fun i ↦ (hf i).fderiv_of_isOpen hU (by simp)
  have hBf : ∀ i, ContDiffOn ℝ ∞ (B i ∘ f i) U := fun i ↦ (hB i).comp (hf i) (hmap i)
  have hDj : ∀ n, HasUniformJetBoundsOn ℝ n U D := by
    intro n
    induction n with
    | zero => exact hasUniformJetBoundsOn_zero_iff.mpr hfirst
    | succ n ih =>
      -- Bound the input jet and compose it with the Hessian expression on a compact ball.
      have hfj := (HasUniformJetBoundsOn.succ_of_fderiv hzero ih).mono_order (Nat.le_succ n)
      have hfa i x (hx : x ∈ U) : ContDiffAt ℝ n (f i) x :=
        contDiffAt_nat_of_smoothOn (hf i) hU hx n
      have hba i y (hy : y ∈ V) : ContDiffAt ℝ n (B i) y :=
        contDiffAt_nat_of_smoothOn (hB i) hV hy n
      have hAa i x (hx : x ∈ U) : ContDiffAt ℝ n (A i) x :=
        contDiffAt_nat_of_smoothOn (hA i) hU hx n
      have hDa i x (hx : x ∈ U) : ContDiffAt ℝ n (D i) x :=
        contDiffAt_nat_of_smoothOn (hD i) hU hx n
      have hBfa i x (hx : x ∈ U) : ContDiffAt ℝ n (B i ∘ f i) x :=
        contDiffAt_nat_of_smoothOn (hBf i) hU hx n
      have hBfj := hfj.comp (hBj n) hfa hba hmap
      let input := fun i x ↦ (A i x, (B i (f i x), D i x))
      have hi : HasUniformJetBoundsOn ℝ n U input :=
        (hAj n).prodMk (hBfj.prodMk ih hBfa hDa) hAa
          (fun i x hx ↦ (hBfa i x hx).prodMk (hDa i x hx))
      have hic i x (hx : x ∈ U) : ContDiffAt ℝ n (input i) x :=
        (hAa i x hx).prodMk ((hBfa i x hx).prodMk (hDa i x hx))
      obtain ⟨R, hR⟩ := hasUniformJetBoundsOn_iff.mp hi 0 (Nat.zero_le n)
      have himap i : MapsTo (input i) U (closedBall 0 R) := fun x hx ↦
        mem_closedBall_zero_iff.mpr (by simpa only [norm_iteratedFDeriv_zero] using hR i x hx)
      let X := (E →L[ℝ] E →L[ℝ] E) × ((F →L[ℝ] F →L[ℝ] F) × (E →L[ℝ] F))
      have hcompact : IsCompact (closedBall (0 : X) R) := by
        have : ProperSpace X := FiniteDimensional.proper ℝ X
        exact isCompact_closedBall 0 R
      have hp := hcompact.hasUniformJetBoundsOn (n := n)
        (fun z _ ↦ (contDiff_transitionHessian.contDiffAt (x := z)).of_le (by simp))
      have hpc := hi.comp (hp.comp_index (fun _ : ι ↦ ())) hic
        (fun _ _ _ ↦ contDiff_transitionHessian.contDiffAt.of_le (by simp)) himap
      -- The transformation equation identifies this Hessian with the derivative of D.
      have heq i x (hx : x ∈ U) : (transitionHessian ∘ input i) =ᶠ[𝓝 x] fderiv ℝ (D i) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        ext u v
        exact (transitionHessian_apply (input i y) u v).trans (hEq i y hy u v).symm
      exact HasUniformJetBoundsOn.succ_of_fderiv hfirst ((hasUniformJetBoundsOn_congr heq).mp hpc)
  intro n
  exact (HasUniformJetBoundsOn.succ_of_fderiv hzero (hDj n)).mono_order (Nat.le_succ n)

end TauCeti

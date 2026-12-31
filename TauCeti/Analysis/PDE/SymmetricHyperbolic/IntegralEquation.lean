/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Slab
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Instances.Matrix

/-!
# Classical solutions from the integrated equation

For a linear system with `A⁰ = 1`, a function `u` satisfying the integrated equation
`u(t, x) = u(0, x) + ∫₀ᵗ (F − ∑ᵢ Aⁱ wᵢ − B u)(s, x) ds` with spatial partial derivatives
`∂ᵢ u = wᵢ`, all continuous on a closed slab, is a classical solution
(`TauCeti.SymmetricHyperbolic.LinearSystem.isClassicalSolution_of_eq_add_integral`). This is how a
limit of a difference scheme, which a priori satisfies only the integrated equation, is identified
as a classical solution. The criterion does not depend on the scheme.

The function `u` is `C¹` on the closed slab by `TauCeti.contDiffOn_uncurry_Icc_of_eq_add_integral`,
and the equation holds because the fundamental theorem of calculus gives
`∂ₜ u = F − ∑ᵢ Aⁱ wᵢ − B u`.

## References

* F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Filter Function Matrix Set

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ}

/-- **A classical solution from the integrated equation.** Let `A⁰ = 1` on `(0, T) × ℝⁿ` and let
`u(t, x) = u(0, x) + ∫₀ᵗ (F − ∑ᵢ Aⁱ wᵢ − B u)(s, x) ds` with `∂ᵢ u = wᵢ` for `t ∈ [0, T']`, where
the coefficients, `F`, `u` and the `wᵢ` are continuous on `[0, T'] × ℝⁿ`. Then `u` is a classical
solution of `L u = F` on `[0, T]` for every `T < T'`. -/
theorem LinearSystem.isClassicalSolution_of_eq_add_integral {S : LinearSystem n N}
    {F u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {w : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {T T' : ℝ}
    (hA0 : ∀ t ∈ Ioo 0 T, ∀ x, S.A0 t x = 1) (hTT : T < T')
    (hA : ∀ i, ContinuousOn (uncurry (S.A i)) (Icc 0 T' ×ˢ univ))
    (hB : ContinuousOn (uncurry S.B) (Icc 0 T' ×ˢ univ))
    (hF : ContinuousOn (uncurry F) (Icc 0 T' ×ˢ univ))
    (hu : ContinuousOn (uncurry u) (Icc 0 T' ×ˢ univ))
    (hw : ∀ i, ContinuousOn (uncurry (w i)) (Icc 0 T' ×ˢ univ))
    (hint : ∀ t ∈ Icc 0 T', ∀ x, u t x = u 0 x +
      ∫ s in 0..t, (F s x - ∑ i, S.A i s x *ᵥ w i s x - S.B s x *ᵥ u s x))
    (hder : ∀ t ∈ Icc 0 T', ∀ x i,
      HasDerivAt (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single i 1)) (w i t x) 0) :
    S.IsClassicalSolution F T u := by
  set G : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ :=
    fun s x ↦ F s x - ∑ i, S.A i s x *ᵥ w i s x - S.B s x *ᵥ u s x with hG
  have hGc : ContinuousOn (uncurry G) (Icc 0 T' ×ˢ univ) :=
    (hF.sub (continuousOn_finsetSum _ fun i _ ↦ (hA i).matrix_mulVec (hw i))).sub
      (hB.matrix_mulVec hu)
  have hsub : Icc 0 T ⊆ Icc 0 T' := Icc_subset_Icc_right hTT.le
  have hC1 := contDiffOn_uncurry_Icc_of_eq_add_integral (fun t ht ↦ hint t (hsub ht))
    (fun t ht ↦ hder t (hsub ht)) (hGc.mono (prod_mono hsub subset_rfl))
    fun i ↦ (hw i).mono (prod_mono hsub subset_rfl)
  refine (S.isClassicalSolution_iff F T u).2 ⟨hC1, fun t ht x ↦ ?_⟩
  have htT' : t ∈ Ioo 0 T' := ⟨ht.1, ht.2.trans hTT⟩
  have hc : ContinuousOn (fun s ↦ G s x) (Icc 0 T') :=
    hGc.comp (Continuous.continuousOn (by fun_prop :
      Continuous fun s : ℝ ↦ ((s, x) : ℝ × EuclideanSpace ℝ (Fin n)))) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hdt : HasDerivAt (fun s ↦ u s x) (G t x) t :=
    hc.hasDerivAt_of_eq_add_integral htT' fun s hs ↦ hint s (Ioo_subset_Icc_self hs) x
  have hd : DifferentiableAt ℝ (uncurry u) (t, x) :=
    (hC1.differentiableOn one_ne_zero (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ _⟩).differentiableAt
      (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)
  have hdx : DifferentiableAt ℝ (u t) x :=
    hd.comp (f := fun y ↦ (t, y)) x ((differentiableAt_const _).prodMk differentiableAt_id)
  have hfd (i : Fin n) : fderiv ℝ (u t) x (EuclideanSpace.single i 1) = w i t x := by
    have hl : HasLineDerivAt ℝ (u t) (w i t x) x (EuclideanSpace.single i 1) := by
      unfold HasLineDerivAt
      exact hder t (Ioo_subset_Icc_self htT') x i
    rw [← DifferentiableAt.lineDeriv_eq_fderiv hdx, hl.lineDeriv]
  rw [LinearSystem.apply_def, hA0 t ht x, one_mulVec, hdt.deriv]
  simp only [hfd, hG]
  abel

end TauCeti.SymmetricHyperbolic

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Sobolev regularity of a weak Fréchet derivative

For a function `u` on an open set in a finite-dimensional real space and a weak Fréchet
derivative `D`, membership of `u` in `W^{k+1,p}` is equivalent to membership of `u` in
`Lᵖ` and of `D` in `W^{k,p}`. This connects the description by individual iterated weak
directional derivatives with recursive descriptions by weak Fréchet derivatives.

The target may be any real Banach space, and the exponent may be infinity. The measure is
arbitrary. To lower the order, peel the first direction off each iterated derivative of `u`
and assemble the resulting derivatives of `D` from its values on a finite basis.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.5 (weak derivatives and Sobolev spaces).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {u : E → X}
  {D : E → E →L[ℝ] X}

/-- A weak Fréchet derivative in `W^{k,p}` gives membership of its primitive in `W^{k+1,p}`,
provided the primitive lies in `Lᵖ`. -/
theorem HasWeakFDerivOn.memWkp_succ [OpensMeasurableSpace E] (hD : HasWeakFDerivOn μ Ω u D)
    (hu : MemLp u p (μ.restrict Ω)) (hDp : MemWkp k p Ω D μ) :
    MemWkp (k + 1) p Ω u μ := by
  have := hD.completeSpace
  refine memWkp_iff.2 ⟨hu, fun n hn v => ?_⟩
  cases n with
  | zero => exact ⟨u, hu, hasWeakIteratedLineDerivOn_self hD.locallyIntegrableOn v⟩
  | succ n =>
    obtain ⟨G, hGp, hG⟩ := hDp.exists_hasWeakIteratedLineDerivOn (by omega) (Fin.tail v)
    let L := ContinuousLinearMap.apply ℝ X (v 0)
    refine ⟨fun x => G x (v 0), hGp.continuousLinearMap_comp L, ?_⟩
    simpa only [L, Fin.cons_self_tail, ContinuousLinearMap.apply_apply] using
      (hG.clm_comp L).cons (hasWeakFDerivOn_iff.1 hD (v 0))

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- If `u ∈ W^{k+1,p}`, then its weak Fréchet derivative `D` belongs to `W^{k,p}`.
The derivatives of `D` are assembled from the iterated derivatives of `u` whose first
direction is a basis vector. -/
theorem MemWkp.memWkp_of_hasWeakFDerivOn (hu : MemWkp (k + 1) p Ω u μ)
    (hD : HasWeakFDerivOn μ Ω u D) :
    MemWkp k p Ω D μ := by
  classical
  have := hD.completeSpace
  let b := Module.finBasis ℝ E
  let T : (Fin (Module.finrank ℝ E) → X) →L[ℝ] E →L[ℝ] X :=
    ∑ i, (StrongDual.smulRightL ℝ E X (b.coord i).toContinuousLinearMap).comp
      (ContinuousLinearMap.proj i)
  have hTD : (fun x => T (fun i => D x (b i))) = D := by
    ext x w
    simp only [T, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply]
    simp only [← map_smul, ← map_sum, b.sum_repr]
  have hDi (i) : MemLp (fun x => D x (b i)) p (μ.restrict Ω) := by
    obtain ⟨g, hgp, hg⟩ := hu.exists_hasWeakIteratedLineDerivOn (n := 1) (by omega)
      (fun _ => b i)
    exact hgp.ae_eq (((hasWeakIteratedLineDerivOn_one_iff _).1 hg).ae_eq
      (hasWeakFDerivOn_iff.1 hD (b i)))
  have hDp : MemLp D p (μ.restrict Ω) := by
    rw [← hTD]
    exact (memLp_pi_iff.2 hDi).continuousLinearMap_comp T
  refine memWkp_iff.2 ⟨hDp, fun n hn v => ?_⟩
  choose g hgp hg using fun i =>
    hu.exists_hasWeakIteratedLineDerivOn (Nat.succ_le_succ hn) (Fin.cons (b i) v)
  have hi (i) := (hg i).of_cons (hasWeakFDerivOn_iff.1 hD (b i))
  have hT : HasWeakIteratedLineDerivOn μ Ω (fun x => T (fun i => D x (b i)))
      (fun x => T (fun i => g i x)) v := by
    have h := HasWeakIteratedLineDerivOn.sum Finset.univ fun i _ =>
      (hi i).clm_comp (StrongDual.smulRightL ℝ E X (b.coord i).toContinuousLinearMap)
    simpa only [T, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] using h
  exact ⟨_, (memLp_pi_iff.2 hgp).continuousLinearMap_comp T, hTD ▸ hT⟩

/-- For a fixed weak Fréchet derivative `D`, the global Sobolev condition of order `k+1`
is exactly the `Lᵖ` condition on the function and the Sobolev condition of order `k` on `D`. -/
theorem HasWeakFDerivOn.memWkp_succ_iff (hD : HasWeakFDerivOn μ Ω u D) :
    MemWkp (k + 1) p Ω u μ ↔ MemLp u p (μ.restrict Ω) ∧ MemWkp k p Ω D μ :=
  ⟨fun hu => ⟨hu.memLp, hu.memWkp_of_hasWeakFDerivOn hD⟩,
    fun ⟨hu, hDk⟩ => hD.memWkp_succ hu hDk⟩

end TauCeti

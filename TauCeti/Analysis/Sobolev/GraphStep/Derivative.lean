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
directional derivatives with recursive descriptions by weak Fréchet derivatives. Likewise `u` is in
`W^{k+1,p}` exactly when it is in `Lᵖ` and has in every direction a weak derivative in `W^{k,p}`
(`TauCeti.memWkp_succ_iff_forall_hasWeakLineDerivOn`).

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

/-- **`W^{k+1,p}` through directional derivatives.** A function is in `W^{k+1,p}(Ω; X)` exactly when
it is in `Lᵖ` and has in every direction `e` a weak derivative in `W^{k,p}(Ω; X)`. -/
theorem memWkp_succ_iff_forall_hasWeakLineDerivOn :
    MemWkp (k + 1) p Ω u μ ↔ MemLp u p (μ.restrict Ω) ∧
      ∀ e : E, ∃ D : E → X, HasWeakLineDerivOn μ Ω u D e ∧ MemWkp k p Ω D μ := by
  refine ⟨fun h => ⟨h.memLp, fun e => ?_⟩, fun ⟨hf, h⟩ => memWkp_iff.2 ⟨hf, fun n hn v => ?_⟩⟩
  · obtain ⟨D, hDp, hD⟩ := h.exists_hasWeakIteratedLineDerivOn (n := 1) (by omega) fun _ => e
    rw [hasWeakIteratedLineDerivOn_one_iff] at hD
    refine ⟨D, hD, memWkp_iff.2 ⟨hDp, fun n hn v => ?_⟩⟩
    obtain ⟨g, hgp, hg⟩ := h.exists_hasWeakIteratedLineDerivOn (Nat.succ_le_succ hn) (Fin.cons e v)
    exact ⟨g, hgp, hg.of_cons hD⟩
  · cases n with
    | zero =>
      obtain ⟨D, hD, -⟩ := h 0
      have := hD.completeSpace
      exact ⟨u, hf, hasWeakIteratedLineDerivOn_self hD.locallyIntegrableOn v⟩
    | succ n =>
      obtain ⟨D, hD, hDk⟩ := h (v 0)
      obtain ⟨g, hgp, hg⟩ := hDk.exists_hasWeakIteratedLineDerivOn (by omega) (Fin.tail v)
      exact ⟨g, hgp, by simpa only [Fin.cons_self_tail] using hg.cons hD⟩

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

/-- If `u ∈ W^{k+1,p}`, then its weak Fréchet derivative `D` belongs to `W^{k,p}`. -/
theorem MemWkp.memWkp_of_hasWeakFDerivOn (hu : MemWkp (k + 1) p Ω u μ)
    (hD : HasWeakFDerivOn μ Ω u D) :
    MemWkp k p Ω D μ := by
  classical
  have := hD.completeSpace
  let b := Module.finBasis ℝ E
  let Φ : (E →L[ℝ] X) ≃L[ℝ] (Fin (Module.finrank ℝ E) → X) :=
    (b.equivFunL.arrowCongr (.refl ℝ X)).trans (ContinuousLinearEquiv.piRing _)
  have hΦ (A : E →L[ℝ] X) : Φ A = fun i => A (b i) := by
    funext i
    simp only [Φ, ContinuousLinearEquiv.trans_apply]
    exact congrArg A (Basis.equivFun_symm_single b i)
  have hΦ_symm (f : Fin (Module.finrank ℝ E) → X) :
      Φ.symm f = ∑ i, StrongDual.smulRightL ℝ E X (b.coord i).toContinuousLinearMap (f i) := by
    refine Φ.symm_apply_eq.2 ?_
    funext i
    simp [hΦ, sum_apply, Finsupp.single_apply]
  have hΦ_symm_D (x) : Φ.symm (fun i => D x (b i)) = D x := by
    rw [← hΦ, Φ.symm_apply_apply]
  have hD_iter (n) (hn : n ≤ k) (v : Fin n → E) :
      ∃ G : E → E →L[ℝ] X, MemLp G p (μ.restrict Ω) ∧ HasWeakIteratedLineDerivOn μ Ω D G v := by
    choose g hgp hg using fun i =>
      hu.exists_hasWeakIteratedLineDerivOn (Nat.succ_le_succ hn) (Fin.cons (b i) v)
    have h := HasWeakIteratedLineDerivOn.sum Finset.univ fun i _ =>
      ((hg i).of_cons (hasWeakFDerivOn_iff.1 hD (b i))).clm_comp
        (StrongDual.smulRightL ℝ E X (b.coord i).toContinuousLinearMap)
    let T : (Fin (Module.finrank ℝ E) → X) →L[ℝ] E →L[ℝ] X := Φ.symm
    refine ⟨fun x => T fun i => g i x, (memLp_pi_iff.2 hgp).continuousLinearMap_comp T, ?_⟩
    simpa only [T, ContinuousLinearEquiv.coe_coe, ← hΦ_symm, hΦ_symm_D] using h
  obtain ⟨G, hGp, hG⟩ := hD_iter 0 k.zero_le Fin.elim0
  exact memWkp_iff.2
    ⟨hGp.ae_eq ((hasWeakIteratedLineDerivOn_fin_zero_iff _).1 hG).2.2, hD_iter⟩

/-- For a fixed weak Fréchet derivative `D`, the global Sobolev condition of order `k+1`
is exactly the `Lᵖ` condition on the function and the Sobolev condition of order `k` on `D`. -/
theorem HasWeakFDerivOn.memWkp_succ_iff (hD : HasWeakFDerivOn μ Ω u D) :
    MemWkp (k + 1) p Ω u μ ↔ MemLp u p (μ.restrict Ω) ∧ MemWkp k p Ω D μ :=
  ⟨fun hu => ⟨hu.memLp, hu.memWkp_of_hasWeakFDerivOn hD⟩,
    fun ⟨hu, hDk⟩ => hD.memWkp_succ hu hDk⟩

end TauCeti

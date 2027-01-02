/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.Pointwise

/-!
# Testing Schatten UMD bounds on square matrices

At any testing exponent, the supremum of the UMD constants of the square matrix classes
bounds the constant of every rectangular Schatten class of the same Schatten exponent.
There is equality when both Hilbert spaces are infinite-dimensional. In particular a
single infinite-dimensional square class suffices for bounds uniform in both spaces.

As in `TauCeti.TypeCotype.maskConst_schattenClass_le_of_forall_euclideanSpace`, use
`SchattenClass.dense_setOf_exists_schattenClassMap` to approximate the amplitudes in a common
matrix corner. Each test reads only finitely many of them. Compressing them together preserves
the dependence of each increment on the preceding signs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 5.4.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A common UMD cube bound on all square matrix classes holds on every rectangular
Schatten class. The testing exponent `q` is independent of the Schatten exponent `p`. -/
theorem cubeBound_schattenClass_of_forall_euclideanSpace {C : ℝ≥0}
    (h : ∀ n : ℕ, CubeBound 𝕜
      (SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n))) q C) :
    CubeBound 𝕜 (SchattenClass 𝕜 p E F) q C := by
  refine cubeBound_iff.mpr fun n v c hc ↦ ?_
  let I := Σ k : ℕ, Fin k → Bool
  let X := SchattenClass 𝕜 p E F
  let N (a : ℕ → 𝕜) (x : I → X) :=
    eLpNorm (paleyWalshCube 0 (fun k e ↦ a k • x ⟨k, e⟩) n) q (uniformOn Set.univ)
  have hcont (a : ℕ → 𝕜) : Continuous (N a) := by
    refine continuous_eLpNorm_of_finite.comp (continuous_pi fun e ↦ ?_)
    simp only [paleyWalshCube_apply, zero_add]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    split_ifs <;> fun_prop
  have hclosed : IsClosed {x | N c x ≤ C * N 1 x} :=
    isClosed_le (hcont c) ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp (hcont 1))
  let x : I → X := fun i ↦ v i.1 i.2
  suffices N c x ≤ C * N 1 x by simpa only [N, x, Pi.one_apply, one_smul] using this
  refine hclosed.closure_subset_iff.2 ?_ (SchattenClass.dense_setOf_exists_schattenClassMap p x)
  rintro _ ⟨r, s, V, W, Y, rfl⟩
  have hY := (h (max r s)).of_linearIsometry
    ((LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb (le_max_right r s))).schattenClassMap
      (p := p) (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb (le_max_left r s))))
  let w (k : ℕ) (e : Fin k → Bool) := Y ⟨k, e⟩
  have heq (a : ℕ → 𝕜) : N a (fun i ↦ V.schattenClassMap W (Y i)) =
      eLpNorm (paleyWalshCube 0 (fun k e ↦ a k • w k e) n) q (uniformOn Set.univ) := by
    rw [← (V.schattenClassMap (p := p) W).eLpNorm_comp]
    simp only [N, map_paleyWalshCube, map_zero, map_smul, w]
  simp only [Set.mem_ofPred_eq, heq, Pi.one_apply, one_smul]
  exact cubeBound_iff.mp hY n w c hc

/-- The optimal UMD constant for operators between infinite-dimensional Hilbert spaces is
the supremum over all finite square matrix sizes, including when that supremum is infinite. -/
theorem beta_schattenClass_eq_iSup (hE : ¬FiniteDimensional 𝕜 E)
    (hF : ¬FiniteDimensional 𝕜 F) :
    beta 𝕜 (SchattenClass 𝕜 p E F) q =
      ⨆ n : ℕ, beta 𝕜
        (SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n))) q := by
  apply le_antisymm
  · refine ENNReal.le_of_forall_nnreal_gt fun C hC ↦ ?_
    exact (cubeBound_schattenClass_of_forall_euclideanSpace fun n ↦
      cubeBound_iff_beta_le.mpr ((le_iSup _ n).trans hC.le)).beta_le
  · refine iSup_le fun n ↦ ?_
    obtain ⟨W⟩ := nonempty_linearIsometry_of_not_finiteDimensional
      (E := EuclideanSpace 𝕜 (Fin n)) hE
    obtain ⟨V⟩ := nonempty_linearIsometry_of_not_finiteDimensional
      (E := EuclideanSpace 𝕜 (Fin n)) hF
    exact (V.schattenClassMap W).beta_le q

end TauCeti.UMD

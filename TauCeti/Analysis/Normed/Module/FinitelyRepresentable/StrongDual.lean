/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.FinitePi
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.Lp.Linfty.DisjointIndicator

/-!
# Finite representability in the dual of ℓ¹

The integration pairing embeds bounded sequences isometrically into the dual of `ℓ¹`.
In particular this dual contains every finite scalar supremum space isometrically, so
every normed space over the same field is finitely representable in it
(`TauCeti.finitelyRepresentable_strongDual_Lp_one`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 96–98.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]

/-- Every normed space is finitely representable in the dual of `ℓ¹`, which contains all finite
scalar supremum spaces isometrically. Here `ℓ¹` is `L¹` of the counting measure on `ℕ`. -/
theorem finitelyRepresentable_strongDual_Lp_one [NormedSpace 𝕜 E] :
    FinitelyRepresentable 𝕜 E (StrongDual 𝕜 (Lp 𝕜 1 (count : Measure ℕ))) := by
  refine finitelyRepresentable_of_forall_fin_pi fun n D hD ↦ ?_
  -- Place the coordinates on disjoint points, and let `L^∞` act on `L¹` by integration.
  let J := linftyDisjointIndicatorₗᵢ (μ := (count : Measure ℕ)) (E := 𝕜) 𝕜
    (s := fun i : Fin n ↦ {(i : ℕ)}) (fun _ ↦ measurableSet_singleton _) (fun _ ↦ by simp)
    fun _ _ hij ↦ Set.disjoint_singleton.2 (Fin.val_injective.ne hij)
  let T : (Fin n → 𝕜) →ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 1 (count : Measure ℕ)) :=
    (Lp.toDual 𝕜 count ∞ 1).comp <| J.comp <|
      ((PiLp.equivₗᵢ (𝕜 := 𝕜) fun _ : Fin n ↦ 𝕜).symm.trans
        (lpPiLpₗᵢ (p := ∞) (fun _ : Fin n ↦ 𝕜) 𝕜).symm).toLinearIsometry
  refine ⟨T.toContinuousLinearMap, 1, one_pos, fun x ↦ ?_⟩
  simp only [LinearIsometry.coe_toContinuousLinearMap, T.norm_map, one_mul, mul_one]
  exact ⟨le_rfl, le_mul_of_one_le_left (norm_nonneg x) hD.le⟩

end TauCeti

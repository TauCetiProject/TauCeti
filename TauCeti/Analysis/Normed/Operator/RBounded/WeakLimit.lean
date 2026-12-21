/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Probability.RandomSums.Norm.Semicontinuity

/-!
# Family bounds under weak operator limits

A bound `TauCeti.RBounded.familyBound ν p q` on operator families passes to weak operator
limits whenever the output moment satisfies `1 ≤ p`. The coefficient law `ν` and the input
moment `q` are arbitrary, and neither completeness nor a finite moment of `ν` is needed.

* `TauCeti.RBounded.familyBound_range_le_of_tendsto`: if `F i j → G j` in the weak operator
  topology along a common nontrivial filter, for each index `j`, and eventually the whole family
  `F i` has bound at most `C`, then the family `G` has bound at most `C`. No bound on the union of
  the stages is needed.
* `TauCeti.RBounded.familyBound_weakOperatorClosure`: closing a family in the weak operator
  topology does not change its bound.
* `TauCeti.RBounded.familyBound_insert_of_tendsto`: adjoining a weak operator limit of a net
  eventually in the family does not change its bound.

For a fixed finite test, the tuple of outputs converges weakly in a finite product of copies of
the target space. The random norm is weakly lower semicontinuous there
(`MeasureTheory.Measure.lawNorm_le_liminf_of_tendsto_dual`), since its sublevel sets are closed
and convex.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b, pp. 180–183.
-/

public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} {p q : ℝ≥0∞} {S : Set (X →L[𝕜] Y)}

/-- A common bound for indexed operator families passes to their pointwise weak operator limit:
if `F i j → G j` in the weak operator topology for every `j` along a common nontrivial filter,
and eventually the whole family `F i` has bound at most `C`, then the family `G` has bound at
most `C`. The output moment must satisfy `1 ≤ p`; the law and the input moment are arbitrary. -/
theorem familyBound_range_le_of_tendsto {ι J : Type*} {l : Filter ι} [l.NeBot] (hp : 1 ≤ p)
    {F : ι → J → X →L[𝕜] Y} {G : J → X →L[𝕜] Y} {C : ℝ≥0∞}
    (hF : ∀ᶠ i in l, familyBound ν p q (range (F i)) ≤ C)
    (hw : ∀ j x (y : StrongDual 𝕜 Y), Tendsto (fun i ↦ y (F i j x)) l (𝓝 (y (G j x)))) :
    familyBound ν p q (range G) ≤ C := by
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  -- Each operator of the test is the limit `G (j m)` of the operators `F i (j m)`.
  choose j hj using hT
  obtain rfl : T = G ∘ j := (funext hj).symm
  rcases eq_or_ne (lawNorm ν q x) ∞ with hx | hx
  · rw [hx, ENNReal.div_top]
    exact zero_le
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  rw [ENNReal.div_le_iff_le_mul (.inr hC) (.inl hx)]
  calc lawNorm ν p (fun m ↦ (G ∘ j) m (x m))
      ≤ l.liminf fun i ↦ lawNorm ν p (fun m ↦ F i (j m) (x m)) :=
        lawNorm_le_liminf_of_tendsto_dual hp fun m y ↦ hw (j m) (x m) y
    _ ≤ C * lawNorm ν q x := by
        refine liminf_le_of_frequently_le' (hF.mono fun i hi ↦ ?_).frequently
        rw [← ENNReal.div_le_iff_le_mul (.inr hC) (.inl hx)]
        exact (div_le_familyBound (S := range (F i)) (fun m ↦ ⟨j m, rfl⟩) x).trans hi

/-- Closing a family of operators in the weak operator topology does not change its bound,
whenever the output moment satisfies `1 ≤ p`. -/
theorem familyBound_weakOperatorClosure (hp : 1 ≤ p) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q
        (ContinuousLinearMapWOT.ofCLM ⁻¹' closure (ContinuousLinearMapWOT.ofCLM '' S)) =
      familyBound ν p q S := by
  refine le_antisymm ?_ (familyBound_mono fun T hT ↦ subset_closure (mem_image_of_mem _ hT))
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  -- Approximate all operators of the test at once, along the product of the filters of
  -- approximations from `S` to each of them.
  let L : Fin k → Filter (X →WOT[𝕜] Y) := fun m ↦
    𝓝[ContinuousLinearMapWOT.ofCLM '' S] ContinuousLinearMapWOT.ofCLM (T m)
  have : ∀ m, (L m).NeBot := fun m ↦ mem_closure_iff_nhdsWithin_neBot.1 (hT m)
  have hS : ∀ᶠ A in Filter.pi L, ∀ m, (A m).toCLM ∈ S := by
    refine eventually_all.2 fun m ↦ (tendsto_eval_pi L m).eventually (p := (·.toCLM ∈ S)) ?_
    filter_upwards [self_mem_nhdsWithin]
    rintro _ ⟨B, hB, rfl⟩
    rwa [ContinuousLinearMapWOT.toCLM_ofCLM]
  refine (div_le_familyBound (S := range T) (fun m ↦ ⟨m, rfl⟩) x).trans ?_
  refine familyBound_range_le_of_tendsto (l := Filter.pi L)
    (F := fun A m ↦ (A m).toCLM) hp
    (hS.mono fun A hA ↦ familyBound_mono (range_subset_iff.2 hA)) fun m v y ↦ ?_
  exact ((ContinuousLinearMapWOT.continuous_dual_apply v y).tendsto _).comp
    ((tendsto_eval_pi L m).mono_right nhdsWithin_le_nhds)

/-- Adjoining a weak operator limit of a net eventually in a family does not change the bound of
the family, whenever the output moment satisfies `1 ≤ p`. -/
theorem familyBound_insert_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] (hp : 1 ≤ p)
    {F : ι → X →L[𝕜] Y} (hF : ∀ᶠ i in l, F i ∈ S) {G : X →L[𝕜] Y}
    (hw : ∀ x (y : StrongDual 𝕜 Y), Tendsto (fun i ↦ y (F i x)) l (𝓝 (y (G x)))) :
    familyBound ν p q (insert G S) = familyBound ν p q S := by
  refine le_antisymm ?_ (familyBound_mono (subset_insert G S))
  rw [← familyBound_weakOperatorClosure hp S]
  refine familyBound_mono (insert_subset ?_ fun T hT ↦ subset_closure (mem_image_of_mem _ hT))
  refine mem_closure_of_tendsto (f := fun i ↦ ContinuousLinearMapWOT.ofCLM (F i))
    (ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto.2 hw) ?_
  exact hF.mono fun i hi ↦ mem_image_of_mem _ hi

end TauCeti.RBounded

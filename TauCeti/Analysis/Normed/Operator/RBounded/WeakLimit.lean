/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Probability.RandomSums.Norm.Dual

/-!
# Family bounds under weak and weak-star operator limits

A bound `TauCeti.RBounded.familyBound ν p q` on operator families passes to weak operator
limits. The coefficient law `ν` and the moments `p` and `q` are arbitrary, and neither completeness
nor a finite moment of `ν` is needed.

* `TauCeti.RBounded.familyBound_range_le_of_tendsto`: if `F i j → G j` in the weak operator
  topology along a common nontrivial filter, for each index `j`, and eventually the whole family
  `F i` has bound at most `C`, then the family `G` has bound at most `C`. No bound on the union of
  the stages is needed.
* `TauCeti.RBounded.familyBound_weakOperatorClosure`: closing a family in the weak operator
  topology does not change its bound.
* `TauCeti.RBounded.familyBound_insert_of_tendsto`: adjoining a weak operator limit of a net
  eventually in the family does not change its bound.

For operators into a dual space `Y⋆` it is enough that the limits are weak-star operator limits,
tested only against the vectors of `Y`. More generally, operators into `Y →L[𝕜] Z` may converge
pointwise on `X × Y`. The coefficient law and both moments are arbitrary here as well.

* `TauCeti.RBounded.familyBound_range_le_of_tendsto_apply`: a common bound of indexed families
  passes to their weak-star operator limit.
* `TauCeti.RBounded.familyBound_weakStarOperatorClosure`: closing a family in the weak-star
  operator topology does not change its bound.
* `TauCeti.RBounded.familyBound_insert_of_tendsto_apply`: adjoining a weak-star operator limit of a
  net eventually in the family does not change its bound.

Both cases reduce to lower semicontinuity of the random norm of the outputs of a fixed finite test.
For a weak-star operator limit, each output converges pointwise on `Y`, but in general not weakly.
The random norm is lower semicontinuous under this pointwise convergence
(`MeasureTheory.Measure.lawNorm_le_liminf_of_tendsto_apply`), since finitely many vectors of `Y`
almost norm a finite-dimensional space of operators on `Y`. For a weak operator limit, each output
converges weakly in `Y`, that is, its image in the bidual converges pointwise on `Y⋆`. So the random
norm is lower semicontinuous in this case too
(`MeasureTheory.Measure.lawNorm_le_liminf_of_tendsto_dual`).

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

omit [OpensMeasurableSpace 𝕜] in
/-- A common bound passes to a limit along which the random norms of all finite tests are lower
semicontinuous. -/
private theorem familyBound_range_le_of_lawNorm_le_liminf {ι J : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → J → X →L[𝕜] Y} {G : J → X →L[𝕜] Y} {C : ℝ≥0∞}
    (hF : ∀ᶠ i in l, familyBound ν p q (range (F i)) ≤ C)
    (hG : ∀ (k : ℕ) (j : Fin k → J) (x : Fin k → X), lawNorm ν p (fun m ↦ G (j m) (x m)) ≤
      l.liminf fun i ↦ lawNorm ν p (fun m ↦ F i (j m) (x m))) :
    familyBound ν p q (range G) ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  refine familyBound_le_of_forall_of_ne_top fun k T hT x hx ↦ ?_
  -- Each operator of the test is the limit `G (j m)` of the operators `F i (j m)`.
  choose j hj using hT
  obtain rfl : T = G ∘ j := (funext hj).symm
  refine (hG k j x).trans (liminf_le_of_frequently_le' (hF.mono fun i hi ↦ ?_).frequently)
  rw [← ENNReal.div_le_iff_le_mul (.inr hC) (.inl hx)]
  exact (div_le_familyBound (S := range (F i)) (fun m ↦ ⟨j m, rfl⟩) x).trans hi

omit [OpensMeasurableSpace 𝕜] in
/-- Closing a family of operators in the topology induced by a map `Φ` does not change its bound
if the random norms of all finite tests are lower semicontinuous along `Φ`. -/
private theorem familyBound_preimage_closure {τ : Type*} [TopologicalSpace τ]
    (Φ : (X →L[𝕜] Y) → τ)
    (hΦ : ∀ (k : ℕ) (T : Fin k → X →L[𝕜] Y) (x : Fin k → X) (l : Filter (Fin k → X →L[𝕜] Y)),
      (∀ m, Tendsto (fun A ↦ Φ (A m)) l (𝓝 (Φ (T m)))) →
        lawNorm ν p (fun m ↦ T m (x m)) ≤ l.liminf fun A ↦ lawNorm ν p (fun m ↦ A m (x m)))
    (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (Φ ⁻¹' closure (Φ '' S)) = familyBound ν p q S := by
  refine le_antisymm ?_ (familyBound_mono fun T hT ↦ subset_closure (mem_image_of_mem _ hT))
  rcases eq_or_ne (familyBound ν p q S) ∞ with hS | hS
  · exact hS ▸ le_top
  refine familyBound_le_of_forall_of_ne_top fun k T hT x hx ↦ ?_
  -- Approximate all operators of the test at once, along the product of the filters of
  -- approximations from `S` to each of them.
  let L : Fin k → Filter (X →L[𝕜] Y) := fun m ↦ comap Φ (𝓝 (Φ (T m))) ⊓ 𝓟 S
  have : ∀ m, (L m).NeBot := fun m ↦ by
    simp only [L]
    rw [neBot_inf_comap_iff_map', map_principal]
    exact mem_closure_iff_nhdsWithin_neBot.1 (hT m)
  have hL : ∀ᶠ A in Filter.pi L, ∀ m, A m ∈ S :=
    Filter.eventually_pi (p := fun _ A ↦ A ∈ S) fun _ ↦ mem_inf_of_right (mem_principal_self S)
  refine (hΦ k T x (Filter.pi L) fun m ↦ ?_).trans
    (liminf_le_of_frequently_le' (hL.mono fun A hA ↦ ?_).frequently)
  · exact tendsto_comap.comp ((tendsto_eval_pi L m).mono_right inf_le_left)
  · exact lawNorm_le_familyBound_mul hS hA hx

/-! ### Weak operator limits -/

/-- A common bound for indexed operator families passes to their pointwise weak operator limit:
if `F i j → G j` in the weak operator topology for every `j` along a common nontrivial filter,
and eventually the whole family `F i` has bound at most `C`, then the family `G` has bound at
most `C`. The coefficient law and both moments are arbitrary. -/
theorem familyBound_range_le_of_tendsto {ι J : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → J → X →L[𝕜] Y} {G : J → X →L[𝕜] Y} {C : ℝ≥0∞}
    (hF : ∀ᶠ i in l, familyBound ν p q (range (F i)) ≤ C)
    (hw : ∀ j x (y : StrongDual 𝕜 Y), Tendsto (fun i ↦ y (F i j x)) l (𝓝 (y (G j x)))) :
    familyBound ν p q (range G) ≤ C :=
  familyBound_range_le_of_lawNorm_le_liminf hF fun _ j x ↦
    lawNorm_le_liminf_of_tendsto_dual ν p fun m y ↦ hw (j m) (x m) y

/-- Closing a family of operators in the weak operator topology does not change its bound. The
coefficient law and both moments are arbitrary. -/
@[simp↓]
theorem familyBound_weakOperatorClosure (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q
        (ContinuousLinearMapWOT.ofCLM ⁻¹' closure (ContinuousLinearMapWOT.ofCLM '' S)) =
      familyBound ν p q S := by
  refine familyBound_preimage_closure _ (fun _ _ x _ h ↦ ?_) S
  refine lawNorm_le_liminf_of_tendsto_dual ν p fun m y ↦ ?_
  simpa only [ContinuousLinearMapWOT.ofCLM_apply] using
    ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto.1 (h m) (x m) y

/-- Adjoining a weak operator limit of a net eventually in a family does not change the bound of
the family. The coefficient law and both moments are arbitrary. -/
theorem familyBound_insert_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → X →L[𝕜] Y} (hF : ∀ᶠ i in l, F i ∈ S) {G : X →L[𝕜] Y}
    (hw : ∀ x (y : StrongDual 𝕜 Y), Tendsto (fun i ↦ y (F i x)) l (𝓝 (y (G x)))) :
    familyBound ν p q (insert G S) = familyBound ν p q S := by
  refine le_antisymm ?_ (familyBound_mono (subset_insert G S))
  rw [← familyBound_weakOperatorClosure S]
  refine familyBound_mono (insert_subset ?_ fun T hT ↦ subset_closure (mem_image_of_mem _ hT))
  have hG : Tendsto (fun i ↦ ContinuousLinearMapWOT.ofCLM (F i)) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM G)) := by
    rw [ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto]
    simpa only [ContinuousLinearMapWOT.ofCLM_apply] using hw
  exact mem_closure_of_tendsto hG (hF.mono fun i hi ↦ mem_image_of_mem _ hi)

/-! ### Weak-star operator limits -/

section WeakStar

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {S : Set (X →L[𝕜] Y →L[𝕜] Z)}

/-- A common bound for indexed families of operators into `Y →L[𝕜] Z` passes to their pointwise
limit: if `F i j x y → G j x y` for all `j`, `x` and `y` along a common nontrivial filter, and
eventually the whole family `F i` has bound at most `C`, then the family `G` has bound at most
`C`. For scalar `Z` these are weak-star operator limits of operators into the dual of `Y`, tested
only against `Y`. The coefficient law and both moments are arbitrary. -/
theorem familyBound_range_le_of_tendsto_apply {ι J : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → J → X →L[𝕜] Y →L[𝕜] Z} {G : J → X →L[𝕜] Y →L[𝕜] Z} {C : ℝ≥0∞}
    (hF : ∀ᶠ i in l, familyBound ν p q (range (F i)) ≤ C)
    (hw : ∀ j x y, Tendsto (fun i ↦ F i j x y) l (𝓝 (G j x y))) :
    familyBound ν p q (range G) ≤ C :=
  familyBound_range_le_of_lawNorm_le_liminf hF fun _ j x ↦
    lawNorm_le_liminf_of_tendsto_apply ν p fun m y ↦ hw (j m) (x m) y

/-- Closing a family of operators into `Y →L[𝕜] Z` in the topology of pointwise convergence of
`(x, y) ↦ T x y` does not change its bound. For scalar `Z` this is the weak-star operator topology
on the operators into the dual of `Y`. The coefficient law and both moments are arbitrary. -/
@[simp↓]
theorem familyBound_weakStarOperatorClosure (S : Set (X →L[𝕜] Y →L[𝕜] Z)) :
    familyBound ν p q ((fun (T : X →L[𝕜] Y →L[𝕜] Z) x y ↦ T x y) ⁻¹'
        closure ((fun (T : X →L[𝕜] Y →L[𝕜] Z) x y ↦ T x y) '' S)) = familyBound ν p q S :=
  familyBound_preimage_closure _ (fun _ _ x _ h ↦ lawNorm_le_liminf_of_tendsto_apply ν p fun m y ↦
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (h m) (x m)) y) S

/-- Adjoining to a family of operators into `Y →L[𝕜] Z` a pointwise limit `G x y = lim F i x y` of
a net eventually in the family does not change its bound. For scalar `Z` these are weak-star
operator limits of operators into the dual of `Y`, tested only against `Y`. The coefficient law and
both moments are arbitrary. -/
theorem familyBound_insert_of_tendsto_apply {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → X →L[𝕜] Y →L[𝕜] Z} (hF : ∀ᶠ i in l, F i ∈ S) {G : X →L[𝕜] Y →L[𝕜] Z}
    (hw : ∀ x y, Tendsto (fun i ↦ F i x y) l (𝓝 (G x y))) :
    familyBound ν p q (insert G S) = familyBound ν p q S := by
  refine le_antisymm ?_ (familyBound_mono (subset_insert G S))
  rw [← familyBound_weakStarOperatorClosure S]
  refine familyBound_mono (insert_subset ?_ fun T hT ↦ subset_closure (mem_image_of_mem _ hT))
  exact mem_closure_of_tendsto (tendsto_pi_nhds.2 fun x ↦ tendsto_pi_nhds.2 (hw x))
    (hF.mono fun i hi ↦ mem_image_of_mem _ hi)

end WeakStar

end TauCeti.RBounded

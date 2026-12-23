/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.FDeriv
public import TauCeti.Analysis.Holder.OpenSet.Comp.HolderField.Moving
public import TauCeti.Analysis.Holder.OpenSet.FDeriv
public import TauCeti.Analysis.Holder.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Differentiability of restriction to a moving graph

Fix a bounded Hölder base field `p : X → E` and a linear map `j : V →L[ℝ] E`, and let the convex
open coordinate domain `Ω` contain the tube `{p x + j t | ‖t‖ < r}`. Restricting a coefficient
`a ∈ C^{k+1,β}(Ω, F)` to the displaced field `p + j ∘ u` gives a map
`(a, u) ↦ a ∘ (p + j ∘ u)` into bounded Hölder functions `C^{0,α}(X, F)`
(`TauCeti.CkHolderSpaceOn.compDisplacedFieldL`). For `k ≥ 2` this map is `C¹` jointly in the
coefficient and in the displacement `u`, on the Hölder ball `‖u‖ < r`, with derivative in the
directions `(b, v)` the chain rule `b ∘ (p + j ∘ u) + (Da ∘ (p + j ∘ u)) (j ∘ v)`.

## Main results

* `TauCeti.CkHolderSpaceOn.compDisplacedFieldFDeriv`: the candidate derivative, and
  `compDisplacedFieldFDeriv_apply`, its pointwise formula.
* `TauCeti.CkHolderSpaceOn.hasFDerivAt_compDisplacedField`: the restriction map has this Fréchet
  derivative.
* `TauCeti.CkHolderSpaceOn.contDiffAt_one_compDisplacedField`: the restriction map is `C¹`.
-/

public noncomputable section

open Filter Metric Set TopologicalSpace
open scoped NNReal Topology

namespace TauCeti.CkHolderSpaceOn

variable {X E V F : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {α β : ℝ≥0} {Ω : Opens E} (hΩ : Convex ℝ (Ω : Set E))
  (p : HolderSpace α X E) (j : V →L[ℝ] E)

private def heightDerivative (hk : 1 ≤ k) (a : CkHolderSpaceOn (k + 1) β Ω F)
    (u : HolderSpace α X V) : HolderSpace α X V →L[ℝ] HolderSpace α X F :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).compHolder₂
    (compDisplacedFieldL hΩ p j hk u (fderivL k β Ω F a))).comp (HolderSpace.compLeftL j)

private theorem heightDerivative_apply (hk : 1 ≤ k) (a : CkHolderSpaceOn (k + 1) β Ω F)
    (u v : HolderSpace α X V) (hu : ∀ x, p x + j (u x) ∈ Ω) (x : X) :
    heightDerivative hΩ p j hk a u v x = fderiv ℝ a.extend (p x + j (u x)) (j (v x)) := by
  simp [heightDerivative, compDisplacedFieldL_apply hΩ p j hk u hu,
    extend_apply_of_mem _ (hu x)]

variable {r : ℝ} (htube : ∀ (x : X) (t : V), ‖t‖ < r → p x + j t ∈ Ω)

include htube

private theorem continuousAt_heightDerivative (hk : 2 ≤ k) (a : CkHolderSpaceOn (k + 1) β Ω F)
    (u : HolderSpace α X V) (hu : ‖u‖ < r) :
    ContinuousAt (fun z : CkHolderSpaceOn (k + 1) β Ω F × HolderSpace α X V ↦
      heightDerivative hΩ p j (by omega : 1 ≤ k) z.1 z.2) (a, u) := by
  have hR := (continuousAt_compDisplacedFieldL (β := β) (F := E →L[ℝ] F) hΩ p j hk htube hu).comp
    (continuous_snd.continuousAt (x := (a, u)))
  have ha := ((fderivL k β Ω F).continuous.comp continuous_fst).continuousAt (x := (a, u))
  have hQ := hR.clm_apply ha
  have hB := (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).compHolder₂.continuous.continuousAt.comp hQ
  exact hB.clm_comp continuousAt_const

private theorem hasFDerivAt_compDisplacedFieldL_apply (hk : 2 ≤ k)
    (a : CkHolderSpaceOn (k + 1) β Ω F)
    (u : HolderSpace α X V) (hu : ‖u‖ < r) :
    HasFDerivAt (fun v ↦ compDisplacedFieldL hΩ p j (by omega : 1 ≤ k + 1) v a)
      (heightDerivative hΩ p j (by omega : 1 ≤ k) a u) u := by
  have hopen : IsOpen {v : HolderSpace α X V | ‖v‖ < r} :=
    isOpen_lt continuous_norm continuous_const
  have hD := (continuousAt_heightDerivative hΩ p j htube hk a u hu).comp
    ((continuous_const.prodMk continuous_id).continuousAt (x := u))
  apply HolderSpace.hasFDerivAt_of_apply _ hD
  filter_upwards [hopen.mem_nhds hu] with w hw x
  have hmem {v : HolderSpace α X V} (hv : ‖v‖ < r) (s : X) : p s + j (v s) ∈ Ω :=
    htube s _ ((v.norm_apply_le s).trans_lt hv)
  let L : HolderSpace α X V →L[ℝ] E := j.comp (HolderSpace.evalCLM x)
  have he : HasFDerivAt (fun v : HolderSpace α X V ↦ p x + j (v x)) L w := by
    simpa [L, Function.comp_def] using
      (L.hasFDerivAt (x := w)).const_add (p x)
  have h := (a.differentiableAt_extend (hmem hw x)).hasFDerivAt.comp w he
  apply h.congr_fderiv _ |>.congr_of_eventuallyEq
  · filter_upwards [hopen.mem_nhds hw] with v hv
    exact compDisplacedFieldL_apply hΩ p j _ v (hmem hv) a x
  · ext1 v
    simp [L, heightDerivative_apply hΩ p j _ a w v (hmem hw)]

omit htube in
/-- Candidate derivative of restriction in the coefficient and the displacement. It restricts the
coefficient increment and applies the ambient derivative to the displacement increment.
See `hasFDerivAt_compDisplacedField` for the domain on which it is the Fréchet derivative. -/
def compDisplacedFieldFDeriv (hk : 1 ≤ k)
    (z : CkHolderSpaceOn (k + 1) β Ω F × HolderSpace α X V) :
    CkHolderSpaceOn (k + 1) β Ω F × HolderSpace α X V →L[ℝ] HolderSpace α X F :=
  (compDisplacedFieldL hΩ p j (by omega : 1 ≤ k + 1) z.2).coprod
    (heightDerivative hΩ p j hk z.1 z.2)

omit htube in
/-- On a graph contained in the coordinate domain, the derivative acts pointwise by the chain rule
on the coefficient and height increments. -/
theorem compDisplacedFieldFDeriv_apply (hk : 1 ≤ k)
    (a b : CkHolderSpaceOn (k + 1) β Ω F) (u v : HolderSpace α X V)
    (hu : ∀ x, p x + j (u x) ∈ Ω) (x : X) :
    compDisplacedFieldFDeriv hΩ p j hk (a, u) (b, v) x =
      b.extend (p x + j (u x)) + fderiv ℝ a.extend (p x + j (u x)) (j (v x)) := by
  simp [compDisplacedFieldFDeriv, compDisplacedFieldL_apply hΩ p j _ u hu,
    heightDerivative_apply hΩ p j hk a u v hu]

private theorem continuousAt_compDisplacedFieldFDeriv (hk : 2 ≤ k)
    (z : CkHolderSpaceOn (k + 1) β Ω F × HolderSpace α X V) (hu : ‖z.2‖ < r) :
    ContinuousAt (compDisplacedFieldFDeriv hΩ p j (by omega : 1 ≤ k)) z := by
  have hA := (continuousAt_compDisplacedFieldL (k := k + 1) (β := β) (F := F)
    hΩ p j (by omega) htube hu).comp (continuous_snd.continuousAt (x := z))
  have hB := continuousAt_heightDerivative hΩ p j htube hk z.1 z.2 hu
  unfold compDisplacedFieldFDeriv
  simp only [← ContinuousLinearMap.comp_fst_add_comp_snd]
  exact (hA.clm_comp continuousAt_const).add (hB.clm_comp continuousAt_const)

/-- For `k ≥ 2`, restricting a `C^{k+1,β}` coefficient to `p + j ∘ u` is jointly Fréchet
differentiable in the coefficient and displacement at each pair with `‖u‖ < r`. The convex open
set `Ω` must contain every `p x + j t` with `‖t‖ < r`. The derivative restricts the coefficient
increment and applies the ambient derivative along the graph to the displaced increment. -/
theorem hasFDerivAt_compDisplacedField (hk : 2 ≤ k)
    (z : CkHolderSpaceOn (k + 1) β Ω F × HolderSpace α X V) (hu : ‖z.2‖ < r) :
    HasFDerivAt (fun w : CkHolderSpaceOn (k + 1) β Ω F × HolderSpace α X V ↦
      compDisplacedFieldL hΩ p j (by omega : 1 ≤ k + 1) w.2 w.1)
      (compDisplacedFieldFDeriv hΩ p j (by omega : 1 ≤ k) z) z := by
  let R := compDisplacedFieldL (β := β) (F := F) hΩ p j (by omega : 1 ≤ k + 1)
  have hcont : ContinuousAt R z.2 := continuousAt_compDisplacedFieldL hΩ p j (by omega) htube hu
  have hopen : IsOpen {w : CkHolderSpaceOn (k + 1) β Ω F × HolderSpace α X V | ‖w.2‖ < r} :=
    isOpen_lt continuous_snd.norm continuous_const
  have df₂ : ∀ᶠ w in 𝓝 z,
      HasFDerivAt (fun u ↦ R u w.1) (heightDerivative hΩ p j (by omega) w.1 w.2) w.2 := by
    filter_upwards [hopen.mem_nhds hu] with w hw
    exact hasFDerivAt_compDisplacedFieldL_apply hΩ p j htube hk w.1 w.2 hw
  exact (hasStrictFDerivAt_uncurry_coprod (f := fun a u ↦ R u a)
    (f₁ := fun _ u ↦ R u) (f₂ := fun a u ↦ heightDerivative hΩ p j (by omega) a u)
    (.of_forall fun w ↦ (R w.2).hasFDerivAt) df₂
    (hcont.comp continuousAt_snd)
    (continuousAt_heightDerivative hΩ p j htube hk z.1 z.2 hu)).hasFDerivAt

/-- For `k ≥ 2`, restricting a `C^{k+1,β}` coefficient to `p + j ∘ u` is jointly `C¹` in
the coefficient and displacement at each pair with `‖u‖ < r`. The convex open set `Ω` must
contain every `p x + j t` with `‖t‖ < r`. The map takes values in bounded `α`-Hölder functions
on `X`. -/
theorem contDiffAt_one_compDisplacedField (hk : 2 ≤ k)
    (z : CkHolderSpaceOn (k + 1) β Ω F × HolderSpace α X V) (hu : ‖z.2‖ < r) :
    ContDiffAt ℝ 1 (fun w : CkHolderSpaceOn (k + 1) β Ω F × HolderSpace α X V ↦
      compDisplacedFieldL hΩ p j (by omega : 1 ≤ k + 1) w.2 w.1) z := by
  have hopen : IsOpen {w : CkHolderSpaceOn (k + 1) β Ω F × HolderSpace α X V | ‖w.2‖ < r} :=
    isOpen_lt continuous_snd.norm continuous_const
  exact contDiffAt_one_iff.mpr ⟨_, _, hopen.mem_nhds hu,
    fun w hw ↦ (continuousAt_compDisplacedFieldFDeriv hΩ p j htube hk w hw).continuousWithinAt,
    fun w hw ↦ hasFDerivAt_compDisplacedField hΩ p j htube hk w hw⟩

end TauCeti.CkHolderSpaceOn

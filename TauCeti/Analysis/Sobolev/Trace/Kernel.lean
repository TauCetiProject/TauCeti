/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Translation
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# The kernel of the half-space trace

Let `H = TauCeti.normalHalfSpace a = {x | a < x.fst}` in the Euclidean product `ℝ × E`. This file
identifies the functions of zero trace on `H` with the closure of the test functions:

`ker (Tr : W^{1,p}(H) → Lᵖ(E)) = W^{1,p}_0(H)` for every `1 ≤ p < ∞`.

The inclusion `W^{1,p}_0(H) ⊆ ker Tr` is `TauCeti.W1p.halfSpaceTrace_eq_zero_of_w1p0`, and
`TauCeti.W1p.extendByZeroₗᵢ_mem_w1pSubmodule_iff_halfSpaceTrace_eq_zero` says that `Tr u = 0`
exactly when the extension of `u` by zero is a Sobolev function on `ℝ × E`. The remaining step,
proved here for every `1 ≤ p < ∞`, is that a function on `H` whose extension by zero lies in
`W^{1,p}(ℝ × E)` belongs to `W^{1,p}_0(H)`.

## The argument

Let `w ∈ W^{1,p}(ℝ × E)` vanish off `H`. For `s > 0`, translating `w` by `s` in the normal
direction gives a function vanishing on the layer `{x.fst < a + s}`. There it is unchanged by the
smooth cutoff `TauCeti.normalCutoff a (2 / s)` of the normal coordinate, which vanishes for
`x.fst ≤ a + s / 2` and is one for `x.fst ≥ a + s`. So the translate is a whole-space Sobolev
function times a bounded cutoff supported in `H`, and such functions lie in `W^{1,p}_0(H)`
(`TauCeti.W1p.restrictL_contDiffSMul_mem_w1p0Submodule`). As `s → 0` the translates converge to
`w` in `W^{1,p}(ℝ × E)` (`TauCeti.Wkp.continuous_translate`), so the restriction of `w` to `H`
lies in the closed subspace `W^{1,p}_0(H)`.

## Main declarations

* `TauCeti.W1p.restrictL_mem_w1p0Submodule_normalHalfSpace`: a function in `W^{1,p}(ℝ × E)`
  vanishing off `H` restricts to a function in `W^{1,p}_0(H)`.
* `TauCeti.W1p.normalReflectionOddPart`: the odd part of a whole-space Sobolev function
  with respect to reflection at the boundary hyperplane.
* `TauCeti.W1p.restrictL_mem_w1p0Submodule_normalHalfSpace_of_odd`: a function in
  `W^{1,p}(ℝ × E)` that is odd with respect to the reflection in the boundary hyperplane restricts
  to a function in `W^{1,p}_0(H)`.
* `TauCeti.W1p.mem_w1p0Submodule_normalHalfSpace_iff`: `u ∈ W^{1,p}_0(H)` if and only if its
  extension by zero lies in `W^{1,p}(ℝ × E)`.
* `TauCeti.W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero` and
  `TauCeti.W1p.ker_halfSpaceTrace`: the kernel of the half-space trace is `W^{1,p}_0(H)`.

## References

* L. C. Evans, *Partial Differential Equations*, §5.5, Theorem 2 (functions of zero trace).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.18 and its proof.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ContDiff ENNReal Gradient

namespace TauCeti

/-! ### Functions vanishing off the half-space -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ENNReal} [Fact (1 ≤ p)]

/-- The translate `x ↦ w (x - (s, 0))` of a whole-space Sobolev function by `s` in the normal
direction. -/
private def normalTranslate (s : ℝ) (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p) :
    W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p :=
  W1p.translate (Omega := ⊤) (V := ⊤) (h := WithLp.toLp 2 (-s, (0 : E))) (fun _ _ => by simp) w

private theorem value_normalTranslate_ae (s : ℝ)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p) :
    W1p.value (normalTranslate s w) =ᵐ[volume]
      fun x => W1p.value w (x + WithLp.toLp 2 (-s, (0 : E))) := by
  rw [normalTranslate]
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    W1p.value_translate_ae (Omega := ⊤) (V := ⊤) (h := WithLp.toLp 2 (-s, (0 : E)))
      (fun _ _ => by simp) w

/-- Translating a function that vanishes off the half-space by `s > 0` into it makes it vanish on
the layer `{x.fst < a + s}`. The boundary-layer cutoff of slope `2 / s` is one on
`{a + s ≤ x.fst}`, so multiplying the translate by it leaves the translate unchanged. -/
private theorem contDiffSMul_normalCutoff_normalTranslate {a s : ℝ} (hs : 0 < s) {M : ℝ}
    (hM : 0 ≤ M) (hθM : ∀ x ∈ (⊤ : Opens (WithLp 2 (ℝ × E))), |normalCutoff a (2 / s) x| ≤ M)
    (hθgradM : ∀ x ∈ (⊤ : Opens (WithLp 2 (ℝ × E))), ‖∇ (normalCutoff a (2 / s)) x‖ ≤ M)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p)
    (hw : ∀ᵐ x ∂volume, x ∉ normalHalfSpace (E := E) a → W1p.value w x = 0) :
    W1p.contDiffSMul (normalCutoff a (2 / s)) (contDiff_normalCutoff a (2 / s)) hM hθM hθgradM
      (normalTranslate s w) = normalTranslate s w := by
  refine W1p.ext_value (Lp.ext ?_)
  have h1 := W1p.value_contDiffSMul_ae (contDiff_normalCutoff a (2 / s)) hM hθM hθgradM
    (normalTranslate s w)
  have h3 := (measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E)))
    (WithLp.toLp 2 (-s, (0 : E)))).quasiMeasurePreserving.ae hw
  filter_upwards [h1, ae_restrict_of_ae (value_normalTranslate_ae s w), ae_restrict_of_ae h3]
    with x hx1 hx2 hx3
  rw [hx1, hx2, smul_eq_mul]
  by_cases hx : a + s ≤ x.fst
  · rw [normalCutoff_eq_one (by rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith), one_mul]
  · have hnot : x + WithLp.toLp 2 (-s, (0 : E)) ∉ normalHalfSpace (E := E) a := by
      rw [mem_normalHalfSpace]
      simp only [WithLp.add_fst, WithLp.toLp_fst, lt_add_neg_iff_add_lt, not_lt]
      linarith
    rw [hx3 hnot, mul_zero]

/-- The translate by `s > 0` into the half-space of a function vanishing off it has zero boundary
values: it is its own product with the boundary-layer cutoff, which is supported in `H`. -/
private theorem restrictL_normalTranslate_mem_w1p0Submodule (hp : p ≠ (∞ : ℝ≥0∞)) {a s : ℝ}
    (hs : 0 < s) (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p)
    (hw : ∀ᵐ x ∂volume, x ∉ normalHalfSpace (E := E) a → W1p.value w x = 0) :
    W1p.restrictL le_top (normalTranslate s w) ∈
      w1p0Submodule volume (normalHalfSpace (E := E) a) p := by
  obtain ⟨M, hM, hθM, hθgradM⟩ := exists_normalCutoff_bound (E := E) a (2 / s)
  have h := W1p.restrictL_contDiffSMul_mem_w1p0Submodule hp (contDiff_normalCutoff a (2 / s)) hM
    (fun x _ => hθM x) (fun x _ => hθgradM x) (tsupport_normalCutoff_subset a (by positivity))
    (normalTranslate s w)
  rwa [contDiffSMul_normalCutoff_normalTranslate hs hM _ _ w hw] at h

/-- **A whole-space Sobolev function vanishing off a half-space has zero boundary values there.**
If `w ∈ W^{1,p}(ℝ × E)`, `1 ≤ p < ∞`, vanishes almost everywhere outside `H = {x | a < x.fst}`,
then its restriction to `H` lies in `W^{1,p}_0(H)`. -/
theorem W1p.restrictL_mem_w1p0Submodule_normalHalfSpace (hp : p ≠ (∞ : ℝ≥0∞)) (a : ℝ)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p)
    (hw : ∀ᵐ x ∂volume, x ∉ normalHalfSpace (E := E) a → W1p.value w x = 0) :
    W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤) w ∈
      w1p0Submodule volume (normalHalfSpace (E := E) a) p := by
  -- The translates of `w` by `s` in the normal direction tend to `w` as `s → 0`.
  have hg : Tendsto (fun s : ℝ => WithLp.toLp 2 (-s, (0 : E))) (𝓝[>] 0) (𝓝 0) := by
    refine Continuous.tendsto' ?_ 0 0 (by simp) |>.mono_left nhdsWithin_le_nhds
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_neg.prodMk continuous_const)
  have htend : Tendsto (fun s => W1p.restrictL (U := normalHalfSpace a) le_top
      (normalTranslate s w)) (𝓝[>] 0) (𝓝 (W1p.restrictL le_top w)) :=
    ((W1p.restrictL le_top).continuous.tendsto w).comp (W1p.tendsto_translate hp hg w)
  -- For `s > 0` the translates lie in the closed subspace `W^{1,p}_0(H)`, hence so does the limit.
  exact (w1p0Submodule volume (normalHalfSpace (E := E) a) p).isClosed.mem_of_tendsto htend
    (eventually_nhdsWithin_of_forall fun s hs =>
      restrictL_normalTranslate_mem_w1p0Submodule hp hs w hw)

/-- The odd part of a whole-space Sobolev function under reflection in `{a} × E`. -/
def W1p.normalReflectionOddPart (a : ℝ) (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p) :
    W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p :=
  (2⁻¹ : ℝ) • (u - W1p.compAffineIsometryEquivL (normalReflection E a) (by simp) u)

/-- The odd part has the expected almost-everywhere values. -/
theorem W1p.value_normalReflectionOddPart_ae (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p) :
    W1p.value (W1p.normalReflectionOddPart a u) =ᵐ[volume]
      fun x => (W1p.value u x - W1p.value u (normalReflection E a x)) / 2 := by
  let v : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p :=
    W1p.compAffineIsometryEquivL (normalReflection E a) (by simp) u
  have hv : W1p.value v =ᵐ[volume] fun x => W1p.value u (normalReflection E a x) := by
    simpa only [v, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_compAffineIsometryEquivL_ae (normalReflection E a) (U := ⊤) (by simp) u
  have hs := W1p.value_smul_ae (2⁻¹ : ℝ) (u - v)
  have hd := W1p.value_sub_ae u v
  rw [Measure.ae_restrict_coe_opens_top] at hs hd
  unfold W1p.normalReflectionOddPart
  filter_upwards [hs, hd, hv] with x hsmul hsub hval
  rw [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, hval, smul_eq_mul]
  ring

/-- The value of the odd part changes sign under normal reflection almost everywhere. -/
theorem W1p.value_normalReflectionOddPart_normalReflection_ae (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p) :
    ∀ᵐ x ∂volume, W1p.value (W1p.normalReflectionOddPart a u) (normalReflection E a x) =
      -W1p.value (W1p.normalReflectionOddPart a u) x := by
  have hv := W1p.value_normalReflectionOddPart_ae a u
  have hcomp := (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hv
  filter_upwards [hv, hcomp] with x hx hρx
  simp only [Function.comp_apply, normalReflection_normalReflection] at hρx
  rw [hx, hρx]
  ring

/-- **An odd whole-space Sobolev function has zero boundary values on the half-space.** Let
`ρ` be the reflection in the boundary hyperplane `{a} × E` of `H = {x | a < x.fst}`. If
`w ∈ W^{1,p}(ℝ × E)`, `1 ≤ p < ∞`, is odd with respect to `ρ`, that is `w (ρ x) = -w x` almost
everywhere, then its restriction to `H` lies in `W^{1,p}_0(H)`. -/
theorem W1p.restrictL_mem_w1p0Submodule_normalHalfSpace_of_odd (hp : p ≠ (∞ : ℝ≥0∞)) (a : ℝ)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p)
    (hw : ∀ᵐ x ∂volume, W1p.value w (normalReflection E a x) = -W1p.value w x) :
    W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤) w ∈
      w1p0Submodule volume (normalHalfSpace (E := E) a) p := by
  set H := (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  set u := W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤) w
  -- Adding the even reflection of `u` to `w` doubles `w` on `H` and cancels it off `H`.
  set z := w + W1p.extendByReflectionL a u
  have hH : MeasurableSet H := (normalHalfSpace (E := E) a).isOpen.measurableSet
  have hI := (ae_eq_restrict_iff_indicator_ae_eq hH).1 (W1p.value_restrictL_ae le_top w)
  have hadd := W1p.value_add_ae w (W1p.extendByReflectionL a u)
  rw [Measure.ae_restrict_coe_opens_top] at hadd
  have hz : ∀ᵐ x ∂volume, x ∉ normalHalfSpace (E := E) a → W1p.value z x = 0 := by
    filter_upwards [hadd, W1p.value_extendByReflectionL_ae a u, hw,
      (measurePreserving_normalReflection (E := E) a).quasiMeasurePreserving.ae_eq_comp hI]
      with x h₁ h₂ h₃ h₄ hx
    simp only [Function.comp_apply] at h₄
    rw [h₁, Pi.add_apply, h₂, indicator_of_notMem hx, h₄]
    by_cases hρx : normalReflection E a x ∈ H
    · rw [indicator_of_mem hρx, h₃]
      ring
    · -- Off both `H` and its reflection, `x` lies on the hyperplane, where `ρ` fixes it.
      have hxa : x.fst = a := by
        rw [mem_normalHalfSpace, not_lt] at hx
        rw [SetLike.mem_coe, normalReflection_mem_normalHalfSpace_iff, not_lt] at hρx
        exact le_antisymm hx hρx
      rw [(normalReflection_eq_self_iff a x).2 hxa] at h₃
      rw [indicator_of_notMem hρx]
      linarith
  have hmem := W1p.restrictL_mem_w1p0Submodule_normalHalfSpace hp a z hz
  rw [map_add, W1p.restrictL_extendByReflectionL, ← two_smul ℝ u] at hmem
  simpa using (w1p0Submodule volume (normalHalfSpace (E := E) a) p).smul_mem (2⁻¹ : ℝ) hmem

/-- **`W^{1,p}_0` of a half-space consists of the functions that extend by zero.** For
`1 ≤ p < ∞`, a function `u ∈ W^{1,p}(H)` on `H = {x | a < x.fst}` lies in `W^{1,p}_0(H)` if and only
if its extension by zero, in value and weak gradient, is a Sobolev function on `ℝ × E`. -/
theorem W1p.mem_w1p0Submodule_normalHalfSpace_iff (hp : p ≠ (∞ : ℝ≥0∞)) (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p) :
    u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p ↔
      Sobolev1JetLp.extendByZeroₗᵢ (le_top : normalHalfSpace (E := E) a ≤ ⊤)
        (u : Sobolev1JetLp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p) ∈
          w1pSubmodule volume ⊤ p := by
  refine ⟨fun hu => Sobolev1JetLp.extendByZeroₗᵢ_mem_w1pSubmodule le_top hu, fun hJ => ?_⟩
  have hH : MeasurableSet (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace (E := E) a).isOpen.measurableSet
  -- The extension `w` of `u` by zero, a whole-space Sobolev function vanishing off `H`.
  let w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p := ⟨_, hJ⟩
  have hw : ∀ᵐ x ∂volume, W1p.value w x =
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator (W1p.value u) x := by
    have h := coeFn_extendByZeroLpₗᵢ ℝ hH.nullMeasurableSet (SetLike.coe_subset_coe.mpr le_top)
      (W1p.value u)
    filter_upwards [h.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))]
      with x hx
    rw [W1p.value_coe, Sobolev1JetLp.value_extendByZeroₗᵢ, ← W1p.value_coe, hx]
  have hwu : W1p.restrictL le_top w = u := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_restrictL_ae le_top w, ae_restrict_of_ae hw, ae_restrict_mem hH]
      with x h1 h2 hx
    rw [h1, h2, indicator_of_mem hx]
  rw [← hwu]
  exact W1p.restrictL_mem_w1p0Submodule_normalHalfSpace hp a w
    (hw.mono fun x hx hxH => by rw [hx, indicator_of_notMem hxH])

/-- **The functions of zero trace on a half-space are those of `W^{1,p}_0`.** For
`1 ≤ p < ∞`, a function `u ∈ W^{1,p}(H)` on `H = {x | a < x.fst}` lies in `W^{1,p}_0(H)` if and
only if its trace on the boundary hyperplane `{a} × E` vanishes. -/
@[simp]
theorem W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero (hp : p ≠ (∞ : ℝ≥0∞)) (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p) :
    u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p ↔ W1p.halfSpaceTrace hp a u = 0 := by
  rw [W1p.mem_w1p0Submodule_normalHalfSpace_iff hp a u,
    W1p.extendByZeroₗᵢ_mem_w1pSubmodule_iff_halfSpaceTrace_eq_zero]

/-- **The kernel of the half-space trace is `W^{1,p}_0`.** On `H = {x | a < x.fst}` and for
`1 ≤ p < ∞`, the trace `W^{1,p}(H) → Lᵖ(E)` on the boundary hyperplane `{a} × E` has kernel
exactly `W^{1,p}_0(H)`, the closure of the test functions on `H`. -/
theorem W1p.ker_halfSpaceTrace (hp : p ≠ (∞ : ℝ≥0∞)) (a : ℝ) :
    LinearMap.ker (W1p.halfSpaceTrace (E := E) hp a).toLinearMap =
      (w1p0Submodule volume (normalHalfSpace (E := E) a) p).toSubmodule := by
  ext u
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ClosedSubmodule.mem_toSubmodule_iff,
    W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero]

end TauCeti

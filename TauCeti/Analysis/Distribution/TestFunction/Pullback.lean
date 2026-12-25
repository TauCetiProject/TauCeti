/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Basic
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Pullback of test forms and pushforward of currents

Let `Ω ⊆ E` and `Ω' ⊆ E'` be open subsets of real normed spaces, and let `Φ : E → E'` be smooth
on `Ω` and *proper from `Ω` to `Ω'`*: the set `Ω ∩ Φ ⁻¹' K` is compact for every compact
`K ⊆ Ω'`. The pullback of a test `k`-form `ω` on `Ω'` is the test `k`-form on `Ω`
`(Φ^* ω) x = ω (Φ x) ∘ (DΦ x, …, DΦ x)` for `x ∈ Ω`, extended by zero off `Ω`. Nothing is
assumed about `Φ` off `Ω`, so `Φ` may be a chart transition or a smooth map defined only on `Ω`.

The pullback `TestFunction.pullbackCLM` is continuous for the LF topology of test functions. So
the pushforward of a current `T` on `Ω` (a continuous linear functional on test forms) is the
current `Φ_# T = T ∘ Φ^*` on `Ω'`. Pullback commutes with the exterior derivative, hence
pushforward commutes with the boundary `∂T = T ∘ d`. A bound `‖DΦ‖ ≤ L` on `Ω` gives
`M(Φ_# T) ≤ L ^ k M(T)`.

Multiplying by a test function `χ` on `Ω` removes the need for properness: the pullback with a
cutoff `χ Φ^* ω` is a test form supported in `tsupport χ` for every map `Φ` smooth on `Ω`. It is
used to push forward currents whose support is compact, see
`TauCeti.Analysis.Distribution.CutoffPushforward`.

## Main declarations

* `TestFunction.pullbackCLM`: the pullback of test forms along a smooth map proper from `Ω` to
  `Ω'`, as a continuous linear map.
* `TestFunction.pullbackCLM_apply_of_mem`, `TestFunction.pullbackCLM_apply_of_notMem`: its values.
* `TestFunction.tsupport_pullbackCLM_subset`: `supp Φ^* ω ⊆ Ω ∩ Φ ⁻¹' supp ω`.
* `TestFunction.pullbackCLM_id`, `TestFunction.pullbackCLM_comp`: functoriality; the identity
  map pulls back by extension by zero.
* `TestFunction.extDerivCLM_pullbackCLM`: `d (Φ^* ω) = Φ^* (d ω)`.
* `ContinuousLinearMap.comp_pullbackCLM_comp_extDerivCLM`: `∂ (Φ_# T) = Φ_# (∂ T)`.
* `Distribution.comp_pullbackCLM_apply_eq_integral`: if `T` integrates test forms over a map `f`,
  then `Φ_# T` integrates them over `Φ ∘ f`.
* `Distribution.mass_comp_pullbackCLM_le`: `M(Φ_# T) ≤ L ^ k M(T)` when `‖DΦ‖ ≤ L` on `Ω`.
* `Distribution.HasLocallyFiniteMass.comp_pullbackCLM`: pushforward preserves locally finite
  mass.
* `TestFunction.cutoffPullbackCLM`: the pullback with a cutoff `ω ↦ χ Φ^* ω`, as a continuous
  linear map, with its values `TestFunction.cutoffPullbackCLM_apply`.
* `TestFunction.cutoffPullbackCLM_apply_eq_zero_of_finrank_range_lt`: it vanishes where `DΦ` has
  rank less than the degree.
* `TestFunction.extDerivCLM_cutoffPullbackCLM_apply`: `d (χ Φ^* ω) = χ Φ^* (d ω)` at every point
  near which `χ = 1`.
* `TestFunction.cutoffPullbackCLM_cutoffPullbackCLM`: composition of pullbacks with cutoffs.
* `TestFunction.cutoffCompCLM`: the composition with a cutoff `f ↦ χ (f ∘ Φ)` of test functions,
  the pullback with a cutoff of `0`-forms, with its values `TestFunction.cutoffCompCLM_apply`,
  its composition laws `TestFunction.cutoffCompCLM_cutoffCompCLM` and
  `TestFunction.cutoffCompCLM_cutoffCompCLM_of_eqOn`, and its commutation
  `TestFunction.postcompCLM_cutoffCompCLM` with postcomposition, and
  `TestFunction.cutoffCompCLM_eventuallyEq`: it agrees with `f ∘ Φ` where `χ` is one. It is used
  to push forward distributions.

## Implementation notes

Continuity is checked on each space of tests supported in a fixed compact `K ⊆ Ω'`, whose
pullbacks are supported in the compact set `Ω ∩ Φ ⁻¹' K`. There the derivatives of `Φ^* ω` are
bounded by those of `ω`, through the Leibniz bound `norm_iteratedFDerivWithin_clm_apply` and the
Faà di Bruno bound `norm_iteratedFDerivWithin_comp_le`. The pointwise naturality of the exterior
derivative is Mathlib's `extDeriv_pullback`.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (the pushforward of a current).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2.
-/

public section

noncomputable section

open Set Filter TopologicalSpace ContinuousAlternatingMap
open scoped Distributions Topology Nat NNReal ENNReal BoundedContinuousFunction

namespace TestFunction

variable {E E' E'' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {Ω' : Opens E'} {Ω'' : Opens E''} {Φ : E → E'} {k : ℕ}

section Pointwise

/-- The pointwise pullback of a `k`-form `ω` on `E'` along `Φ`, extended by zero off `Ω`. -/
private def pullbackFun (Ω : Opens E) (Φ : E → E') (ω : E' → E' [⋀^Fin k]→L[ℝ] F) :
    E → E [⋀^Fin k]→L[ℝ] F :=
  (Ω : Set E).indicator fun x ↦ compContinuousLinearMapCLM (fderiv ℝ Φ x) (ω (Φ x))

/-- On `Ω`, the pullback is given by the formula without extension by zero. -/
private theorem pullbackFun_eventuallyEq {ω : E' → E' [⋀^Fin k]→L[ℝ] F} {x : E} (hx : x ∈ Ω) :
    pullbackFun Ω Φ ω =ᶠ[𝓝 x] fun y ↦ compContinuousLinearMapCLM (fderiv ℝ Φ y) (ω (Φ y)) := by
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

private theorem pullbackFun_add (ω η : E' → E' [⋀^Fin k]→L[ℝ] F) :
    pullbackFun Ω Φ (ω + η) = pullbackFun Ω Φ ω + pullbackFun Ω Φ η := by
  ext x : 1
  by_cases hx : x ∈ Ω <;> simp [pullbackFun, hx, -compContinuousLinearMapCLM_apply]

private theorem pullbackFun_smul (c : ℝ) (ω : E' → E' [⋀^Fin k]→L[ℝ] F) :
    pullbackFun Ω Φ (c • ω) = c • pullbackFun Ω Φ ω := by
  ext x : 1
  by_cases hx : x ∈ Ω <;> simp [pullbackFun, hx, -compContinuousLinearMapCLM_apply]

private theorem support_pullbackFun_subset (ω : E' → E' [⋀^Fin k]→L[ℝ] F) :
    Function.support (pullbackFun Ω Φ ω) ⊆ Ω ∩ Φ ⁻¹' Function.support ω := by
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · refine ⟨hxΩ, fun h ↦ hx ?_⟩
    simp [pullbackFun, hxΩ, h, -compContinuousLinearMapCLM_apply]
  · exact absurd (indicator_of_notMem hxΩ _) hx

/-- The pointwise pullback of a smooth form is smooth at each point of `Ω`. -/
private theorem contDiffAt_pullbackFun (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    {ω : E' → E' [⋀^Fin k]→L[ℝ] F} (hω : ContDiff ℝ (⊤ : ℕ∞) ω) {x : E} (hx : x ∈ Ω) :
    ContDiffAt ℝ (⊤ : ℕ∞) (pullbackFun Ω Φ ω) x :=
  ((hΦ.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by simp)).differentialForm_pullback
    hω.contDiffAt |>.congr_of_eventuallyEq (pullbackFun_eventuallyEq hx)

/-- The pointwise pullback of a smooth form is smooth, provided that its support near `Ω` lies in
a compact subset of `Ω`. -/
private theorem contDiff_pullbackFun (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    {ω : E' → E' [⋀^Fin k]→L[ℝ] F} (hω : ContDiff ℝ (⊤ : ℕ∞) ω) {C : Set E} (hC : IsCompact C)
    (hCΩ : C ⊆ Ω) (hsupp : (Ω : Set E) ∩ Φ ⁻¹' Function.support ω ⊆ C) :
    ContDiff ℝ (⊤ : ℕ∞) (pullbackFun Ω Φ ω) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · exact contDiffAt_pullbackFun hΦ hω hx
  · -- Off `Ω`, the point lies outside the closed set `C`, near which the pullback vanishes.
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h ↦ hx (hCΩ h)] with y hy
    exact Function.notMem_support.1 fun h ↦ hy (hsupp (support_pullbackFun_subset ω h))

/-- On a compact subset of `Ω`, the `i`-th derivative of a pullback is bounded by a constant
times a bound for the first `i` derivatives of the form. -/
private theorem exists_norm_iteratedFDeriv_pullbackFun_le (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    {C : Set E} (hC : IsCompact C) (hCΩ : C ⊆ Ω) (i : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ω : E' → E' [⋀^Fin k]→L[ℝ] F), ContDiff ℝ (⊤ : ℕ∞) ω → ∀ B : ℝ,
      (∀ j ≤ i, ∀ y, ‖iteratedFDeriv ℝ j ω y‖ ≤ B) →
      ∀ x ∈ C, ‖iteratedFDeriv ℝ i (pullbackFun Ω Φ ω) x‖ ≤ A * B := by
  have hM : ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ (compContinuousLinearMapCLM (fderiv ℝ Φ y) :
      (E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin k]→L[ℝ] F)) Ω :=
    (contDiff_compContinuousLinearMapCLM _).comp_contDiffOn
      (hΦ.fderiv_of_isOpen Ω.isOpen (by simp))
  -- Bounds on `C` for the derivatives of `y ↦ (DΦ y)^*` and of `Φ`; the latter are made uniform
  -- in the order `l ≤ i`, as the Faà di Bruno bound requires.
  choose R₁ hR₁ using fun j ↦ hC.exists_bound_of_continuousOn
    ((hM.continuousOn_iteratedFDerivWithin (m := j) (by simp) Ω.isOpen.uniqueDiffOn).mono hCΩ)
  choose R₂ hR₂ using fun l ↦ hC.exists_bound_of_continuousOn
    ((hΦ.continuousOn_iteratedFDerivWithin (m := l) (by simp) Ω.isOpen.uniqueDiffOn).mono hCΩ)
  set D := 1 + ∑ l ∈ Finset.range (i + 1), |R₂ l|
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hD {l : ℕ} (hl : l ≤ i) {x : E} (hx : x ∈ C) :
      ‖iteratedFDerivWithin ℝ l Φ Ω x‖ ≤ D :=
    (hR₂ l x hx).trans <| (le_abs_self _).trans <|
      (Finset.single_le_sum (f := fun l ↦ |R₂ l|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * |R₁ j| * ((i - j)! * D ^ (i - j)),
    Finset.sum_nonneg fun j _ ↦ by positivity, fun ω hω B hB x hx ↦ ?_⟩
  have hxΩ : x ∈ Ω := hCΩ hx
  rw [((pullbackFun_eventuallyEq hxΩ).iteratedFDeriv ℝ i).eq_of_nhds,
    ← iteratedFDerivWithin_of_isOpen i Ω.isOpen hxΩ, Finset.sum_mul]
  refine (norm_iteratedFDerivWithin_clm_apply hM (hω.comp_contDiffOn hΦ)
    Ω.isOpen.uniqueDiffOn hxΩ (by simp)).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  -- Faà di Bruno: the derivatives of `ω ∘ Φ` are controlled by those of `ω` and of `Φ`.
  have hcomp : ‖iteratedFDerivWithin ℝ (i - j) (ω ∘ Φ) Ω x‖ ≤ (i - j)! * B * D ^ (i - j) :=
    norm_iteratedFDerivWithin_comp_le hω.contDiffOn hΦ (by simp) uniqueDiffOn_univ
      Ω.isOpen.uniqueDiffOn (mapsTo_univ _ _) hxΩ
      (fun l hl ↦ by rw [iteratedFDerivWithin_univ]; exact hB l (by omega) _)
      (fun l hl _ ↦ (hD (by omega) hx).trans (le_self_pow₀ hD1 (by omega)))
  calc (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j _ Ω x‖ *
        ‖iteratedFDerivWithin ℝ (i - j) (fun y ↦ ω (Φ y)) Ω x‖
      ≤ (i.choose j : ℝ) * |R₁ j| * ((i - j)! * B * D ^ (i - j)) := by
        gcongr
        exacts [(hR₁ j x hx).trans (le_abs_self _), hcomp]
    _ = (i.choose j : ℝ) * |R₁ j| * ((i - j)! * D ^ (i - j)) * B := by ring

end Pointwise

section SupportedIn

/-- The pullback of tests supported in a compact `K ⊆ Ω'`, which are supported in the compact
set `Ω ∩ Φ ⁻¹' K`. -/
private def pullbackSupportedInCLM (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    (hΦp : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K))
    (K : Compacts E') (hK : (K : Set E') ⊆ Ω') :
    𝓓_{K}(E', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ]
      𝓓_{⟨(Ω : Set E) ∩ Φ ⁻¹' K, hΦp K K.isCompact hK⟩}(E, E [⋀^Fin k]→L[ℝ] F) :=
  letI P : 𝓓_{K}(E', E' [⋀^Fin k]→L[ℝ] F) →ₗ[ℝ]
      𝓓_{⟨(Ω : Set E) ∩ Φ ⁻¹' K, hΦp K K.isCompact hK⟩}(E, E [⋀^Fin k]→L[ℝ] F) :=
    { toFun ω := ⟨pullbackFun Ω Φ ω,
        contDiff_pullbackFun hΦ ω.contDiff (hΦp K K.isCompact hK) inter_subset_left
          (inter_subset_inter_right _ (preimage_mono ω.support_subset)),
        fun x hx ↦ Function.notMem_support.1 fun h ↦ hx <| inter_subset_inter_right _
          (preimage_mono ω.support_subset) (support_pullbackFun_subset _ h)⟩
      map_add' ω η := ContDiffMapSupportedIn.ext fun x ↦ congrFun (pullbackFun_add ω η) x
      map_smul' c ω := ContDiffMapSupportedIn.ext fun x ↦ congrFun (pullbackFun_smul c ω) x }
  { toLinearMap := P
    cont := by
      -- As in `ContDiffMapSupportedIn.mkCLM`: bound each seminorm of the image by finitely many
      -- seminorms of the source.
      refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
        (ContDiffMapSupportedIn.withSeminorms ..) _ (.of_real fun i ↦ ?_)
      obtain ⟨A, hA, h⟩ := exists_norm_iteratedFDeriv_pullbackFun_le (k := k) (F := F) hΦ
        (hΦp K K.isCompact hK) inter_subset_left i
      refine ⟨Finset.range (i + 1), A, fun ω ↦ ((P ω).seminorm_le_iff ℝ
        (mul_nonneg hA (apply_nonneg _ _)) i).2 fun _ x hx ↦
          h ω ω.contDiff _ (fun j hj y ↦ ?_) x hx⟩
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (Seminorm.le_finset_sup_apply (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) }

end SupportedIn

/-- The **pullback** of test `k`-forms along a map `Φ` that is smooth on `Ω` and proper from `Ω`
to `Ω'` (the set `Ω ∩ Φ ⁻¹' K` is compact for every compact `K ⊆ Ω'`), as a continuous linear
map. On `Ω` it is `(Φ^* ω) x = ω (Φ x) ∘ (DΦ x, …, DΦ x)`, see
`TestFunction.pullbackCLM_apply_of_mem`, and it vanishes off `Ω`. Precomposing a current on `Ω`
with it gives the pushforward current on `Ω'`. -/
def pullbackCLM (Φ : E → E') (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    (hΦp : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K)) :
    𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) :=
  letI T (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) :=
    haveI hC := hΦp _ ω.hasCompactSupport ω.tsupport_subset
    haveI hsupp : Function.support (pullbackFun Ω Φ ω) ⊆ (Ω : Set E) ∩ Φ ⁻¹' tsupport ω :=
      (support_pullbackFun_subset _).trans
        (inter_subset_inter_right _ (preimage_mono (subset_tsupport _)))
    ⟨pullbackFun Ω Φ ω,
      contDiff_pullbackFun hΦ ω.contDiff hC inter_subset_left
        (inter_subset_inter_right _ (preimage_mono (subset_tsupport _))),
      hC.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsupp hC.isClosed),
      (closure_minimal hsupp hC.isClosed).trans inter_subset_left⟩
  TestFunction.limitCLM ℝ T
    (fun K hK ↦ ofSupportedInCLM ℝ inter_subset_left ∘L pullbackSupportedInCLM hΦ hΦp K hK)
    (fun _ _ _ ↦ rfl)

variable {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}
  {hΦp : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K)}

/-- The pullback of a test form is the pointwise pullback, extended by zero off `Ω`. -/
theorem coe_pullbackCLM (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) :
    ⇑(pullbackCLM Φ hΦ hΦp ω) =
      (Ω : Set E).indicator fun x ↦ (ω (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) :=
  (rfl)

/-- On `Ω`, the pullback is `(Φ^* ω) x = ω (Φ x) ∘ (DΦ x, …, DΦ x)`. -/
@[simp]
theorem pullbackCLM_apply_of_mem (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) {x : E} (hx : x ∈ Ω) :
    pullbackCLM Φ hΦ hΦp ω x = (ω (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) := by
  rw [coe_pullbackCLM, indicator_of_mem hx]

/-- Off `Ω`, the pullback vanishes. -/
@[simp]
theorem pullbackCLM_apply_of_notMem (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) {x : E} (hx : x ∉ Ω) :
    pullbackCLM Φ hΦ hΦp ω x = 0 := by
  rw [coe_pullbackCLM, indicator_of_notMem hx]

/-- The support of a pullback lies over the support of the form. -/
theorem tsupport_pullbackCLM_subset (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) :
    tsupport (pullbackCLM Φ hΦ hΦp ω) ⊆ (Ω : Set E) ∩ Φ ⁻¹' tsupport ω :=
  closure_minimal ((support_pullbackFun_subset _).trans
      (inter_subset_inter_right _ (preimage_mono (subset_tsupport _))))
    (hΦp _ ω.hasCompactSupport ω.tsupport_subset).isClosed

/-- The pointwise norm of a pullback of a `k`-form is at most `‖ω (Φ x)‖ ‖DΦ x‖ ^ k`. -/
theorem norm_pullbackCLM_apply_le (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) (x : E) :
    ‖pullbackCLM Φ hΦ hΦp ω x‖ ≤ ‖ω (Φ x)‖ * ‖fderiv ℝ Φ x‖ ^ k := by
  by_cases hx : x ∈ Ω
  · simpa [hx] using norm_compContinuousLinearMap_le (ω (Φ x)) (fderiv ℝ Φ x)
  · rw [pullbackCLM_apply_of_notMem ω hx, norm_zero]
    positivity

/-- Pulling back along the identity of `E` from `Ω' ⊆ Ω` is extension by zero. -/
theorem pullbackCLM_id {Ω' : Opens E} (h : Ω' ≤ Ω)
    (hp : ∀ K : Set E, IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ id ⁻¹' K)) :
    (pullbackCLM id contDiffOn_id hp : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] F) →L[ℝ] _) = monoCLM ℝ := by
  ext ω x : 2
  by_cases hx : x ∈ Ω
  · ext v
    simp [hx, h]
  · simp [hx, h, image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (h (ω.tsupport_subset hx'))]

/-- **Functoriality of pullback**: `(Ψ ∘ Φ)^* = Φ^* ∘ Ψ^*` when `Φ` maps `Ω` into `Ω'`. -/
theorem pullbackCLM_comp {Ψ : E' → E''} (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ Ω')
    (hΨp : ∀ K : Set E'', IsCompact K → K ⊆ Ω'' → IsCompact ((Ω' : Set E') ∩ Ψ ⁻¹' K))
    (hΨΦ : ContDiffOn ℝ (⊤ : ℕ∞) (Ψ ∘ Φ) Ω)
    (hΨΦp : ∀ K : Set E'', IsCompact K → K ⊆ Ω'' → IsCompact ((Ω : Set E) ∩ (Ψ ∘ Φ) ⁻¹' K))
    (hmaps : MapsTo Φ Ω Ω') :
    (pullbackCLM (Ψ ∘ Φ) hΨΦ hΨΦp : 𝓓(Ω'', E'' [⋀^Fin k]→L[ℝ] F) →L[ℝ] _) =
      pullbackCLM Φ hΦ hΦp ∘L pullbackCLM Ψ hΨ hΨp := by
  ext ω x : 2
  by_cases hx : x ∈ Ω
  · have hΦx : DifferentiableAt ℝ Φ x :=
      (hΦ.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hΨx : DifferentiableAt ℝ Ψ (Φ x) :=
      (hΨ.contDiffAt (Ω'.isOpen.mem_nhds (hmaps hx))).differentiableAt (by simp)
    have hx' : Φ x ∈ Ω' := hmaps hx
    rw [ContinuousLinearMap.comp_apply, pullbackCLM_apply_of_mem _ hx,
      pullbackCLM_apply_of_mem _ hx, pullbackCLM_apply_of_mem _ hx', fderiv_comp x hΨx hΦx]
    ext v
    simp [Function.comp_def]
  · simp [hx]

/-- **Naturality of the exterior derivative**: `d (Φ^* ω) = Φ^* (d ω)`. -/
theorem extDerivCLM_pullbackCLM (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) :
    extDerivCLM (pullbackCLM Φ hΦ hΦp ω) = pullbackCLM Φ hΦ hΦp (extDerivCLM ω) := by
  ext x : 1
  by_cases hx : x ∈ Ω
  · have heq : ⇑(pullbackCLM Φ hΦ hΦp ω) =ᶠ[𝓝 x]
        fun y ↦ (ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) := by
      filter_upwards [Ω.isOpen.mem_nhds hx] with y hy using pullbackCLM_apply_of_mem ω hy
    rw [extDerivCLM_apply, pullbackCLM_apply_of_mem _ hx, extDerivCLM_apply, heq.extDeriv_eq]
    exact extDeriv_pullback (ω.contDiff.differentiable (by simp) _)
      (hΦ.contDiffAt (Ω.isOpen.mem_nhds hx)) (by simp)
  · rw [pullbackCLM_apply_of_notMem _ hx, image_eq_zero_of_notMem_tsupport fun hx' ↦
      hx (inter_subset_left (tsupport_pullbackCLM_subset ω (tsupport_extDerivCLM_subset _ hx')))]

/-- **Naturality of the exterior derivative**, as an identity of continuous linear maps. -/
theorem pullbackCLM_comp_extDerivCLM :
    (pullbackCLM Φ hΦ hΦp ∘L extDerivCLM : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] _) =
      extDerivCLM ∘L pullbackCLM Φ hΦ hΦp := by
  ext ω : 1
  exact (extDerivCLM_pullbackCLM ω).symm

section CutoffPullback

/-! ### Pullback with a cutoff

A test function `χ` on `Ω` localizes the pullback: `χ Φ^* ω` is supported in the compact set
`tsupport χ` whatever `Φ` does, so no properness of `Φ` is needed. Precomposing a current on `Ω`
with this map gives its pushforward along `Φ` when `χ = 1` on a neighborhood of the current's
support. -/

/-- A cutoff pullback of a smooth form is smooth. -/
private theorem contDiff_smul_pullbackFun (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω) (χ : 𝓓(Ω, ℝ))
    {ω : E' → E' [⋀^Fin k]→L[ℝ] F} (hω : ContDiff ℝ (⊤ : ℕ∞) ω) :
    ContDiff ℝ (⊤ : ℕ∞) (⇑χ • pullbackFun Ω Φ ω) :=
  ContDiffOn.contDiff_smul_of_tsupport_subset
    (fun _ hx ↦ (contDiffAt_pullbackFun hΦ hω hx).contDiffWithinAt) Ω.isOpen
    χ.contDiff.contDiffOn χ.tsupport_subset

/-- The `i`-th derivative of a cutoff pullback is bounded by a constant times a bound for the
first `i` derivatives of the form. -/
private theorem exists_norm_iteratedFDeriv_smul_pullbackFun_le (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    (χ : 𝓓(Ω, ℝ)) (i : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ω : E' → E' [⋀^Fin k]→L[ℝ] F), ContDiff ℝ (⊤ : ℕ∞) ω → ∀ B : ℝ,
      (∀ j ≤ i, ∀ y, ‖iteratedFDeriv ℝ j ω y‖ ≤ B) →
      ∀ x, ‖iteratedFDeriv ℝ i (⇑χ • pullbackFun Ω Φ ω) x‖ ≤ A * B := by
  have hC : IsCompact (tsupport χ) := χ.hasCompactSupport
  choose A hA h using fun j ↦
    exists_norm_iteratedFDeriv_pullbackFun_le (k := k) (F := F) hΦ hC χ.tsupport_subset j
  choose R hR using fun j ↦ hC.exists_bound_of_continuousOn
    (χ.contDiff.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  refine ⟨∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * |R j| * A (i - j),
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hA _), fun ω hω B hB x ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  by_cases hx : x ∈ tsupport χ
  · have hxΩ : x ∈ Ω := χ.tsupport_subset hx
    -- The Leibniz rule on the open set `Ω`, where the pullback is smooth.
    rw [← iteratedFDerivWithin_of_isOpen i Ω.isOpen hxΩ, Finset.sum_mul]
    refine (norm_iteratedFDerivWithin_smul_le χ.contDiff.contDiffOn
      (fun y hy ↦ (contDiffAt_pullbackFun hΦ hω hy).contDiffWithinAt) Ω.isOpen.uniqueDiffOn hxΩ
      (by simp)).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [iteratedFDerivWithin_of_isOpen _ Ω.isOpen hxΩ,
      iteratedFDerivWithin_of_isOpen _ Ω.isOpen hxΩ]
    calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j χ x‖ *
          ‖iteratedFDeriv ℝ (i - j) (pullbackFun Ω Φ ω) x‖
        ≤ (i.choose j : ℝ) * |R j| * (A (i - j) * B) := by
          gcongr
          exacts [(hR j x hx).trans (le_abs_self _),
            h (i - j) ω hω B (fun l hl y ↦ hB l (by omega) y) x hx]
      _ = (i.choose j : ℝ) * |R j| * A (i - j) * B := by ring
  · -- Off `tsupport χ` the cutoff pullback vanishes near `x`.
    have hev : ⇑χ • pullbackFun Ω Φ ω =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hA _)) hB0

/-- The cutoff pullback of tests supported in a compact `K ⊆ E'`, which are supported in the
compact set `tsupport χ`. -/
private def cutoffPullbackSupportedInCLM (χ : 𝓓(Ω, ℝ)) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    (K : Compacts E') :
    𝓓_{K}(E', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ]
      𝓓_{⟨tsupport χ, χ.hasCompactSupport⟩}(E, E [⋀^Fin k]→L[ℝ] F) :=
  letI P : 𝓓_{K}(E', E' [⋀^Fin k]→L[ℝ] F) →ₗ[ℝ]
      𝓓_{⟨tsupport χ, χ.hasCompactSupport⟩}(E, E [⋀^Fin k]→L[ℝ] F) :=
    { toFun ω := ⟨⇑χ • pullbackFun Ω Φ ω, contDiff_smul_pullbackFun hΦ χ ω.contDiff,
        fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]⟩
      map_add' ω η := ContDiffMapSupportedIn.ext fun x ↦
        congrFun ((congrArg (⇑χ • ·) (pullbackFun_add ω η)).trans (smul_add _ _ _)) x
      map_smul' c ω := ContDiffMapSupportedIn.ext fun x ↦
        congrFun ((congrArg (⇑χ • ·) (pullbackFun_smul c ω)).trans (smul_comm _ _ _)) x }
  { toLinearMap := P
    cont := by
      refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
        (ContDiffMapSupportedIn.withSeminorms ..) _ (.of_real fun i ↦ ?_)
      obtain ⟨A, hA, h⟩ := exists_norm_iteratedFDeriv_smul_pullbackFun_le (k := k) (F := F) hΦ χ i
      refine ⟨Finset.range (i + 1), A, fun ω ↦ ((P ω).seminorm_le_iff ℝ
        (mul_nonneg hA (apply_nonneg _ _)) i).2 fun _ x _ ↦
          h ω ω.contDiff _ (fun j hj y ↦ ?_) x⟩
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (Seminorm.le_finset_sup_apply (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) }

/-- The **pullback with a cutoff** `ω ↦ χ Φ^* ω` of test `k`-forms on `Ω'` along a map `Φ` smooth
on `Ω`, where `χ` is a test function on `Ω`: its value at `x` is
`χ x • ω (Φ x) ∘ (DΦ x, …, DΦ x)` (`TestFunction.cutoffPullbackCLM_apply`). It is supported in
`tsupport χ`, so `Φ` need not be proper, and nothing is assumed about where `Φ` maps `Ω`. For a
current `T` on `Ω` whose support lies in the interior of `{χ = 1}`, `T ∘ (χ Φ^*)` is the
pushforward of `T` along `Φ`; it does not depend on such `χ` and agrees with `T ∘ Φ^*` when `Φ` is
proper (see `TauCeti.Analysis.Distribution.CutoffPushforward`). -/
def cutoffPullbackCLM (χ : 𝓓(Ω, ℝ)) (Φ : E → E') (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω) :
    𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) :=
  letI T (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) :=
    ⟨⇑χ • pullbackFun Ω Φ ω, contDiff_smul_pullbackFun hΦ χ ω.contDiff,
      χ.hasCompactSupport.smul_right, (tsupport_smul_subset_left _ _).trans χ.tsupport_subset⟩
  TestFunction.limitCLM ℝ T
    (fun K _ ↦ ofSupportedInCLM ℝ χ.tsupport_subset ∘L cutoffPullbackSupportedInCLM χ hΦ K)
    (fun _ _ _ ↦ rfl)

variable {χ : 𝓓(Ω, ℝ)} {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}

/-- The pullback with a cutoff is `x ↦ χ x • ω (Φ x) ∘ (DΦ x, …, DΦ x)`. -/
@[simp]
theorem cutoffPullbackCLM_apply (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) (x : E) :
    cutoffPullbackCLM χ Φ hΦ ω x = χ x • (ω (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) := by
  -- By construction, the value is the pointwise product of `χ` with the pointwise pullback.
  change χ x • pullbackFun Ω Φ ω x = _
  by_cases hx : x ∈ Ω
  · simp [pullbackFun, hx]
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (χ.tsupport_subset h)]

/-- The pullback with a cutoff of a test `k`-form vanishes at every point where the derivative of
`Φ` has rank less than `k`. -/
theorem cutoffPullbackCLM_apply_eq_zero_of_finrank_range_lt [FiniteDimensional ℝ E]
    (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) {x : E}
    (hx : Module.finrank ℝ (LinearMap.range (fderiv ℝ Φ x : E →ₗ[ℝ] E')) < k) :
    cutoffPullbackCLM χ Φ hΦ ω x = 0 := by
  rw [cutoffPullbackCLM_apply, (ω (Φ x)).compContinuousLinearMap_eq_zero_of_finrank_range_lt _
    (by simpa using hx), smul_zero]

/-- The support of a pullback with a cutoff lies in the support of the cutoff, over the support of
the form. -/
theorem tsupport_cutoffPullbackCLM_subset (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) :
    tsupport (cutoffPullbackCLM χ Φ hΦ ω) ⊆ tsupport χ ∩ Φ ⁻¹' tsupport ω := by
  refine closure_minimal (fun x hx ↦ ⟨subset_tsupport _ fun h ↦ hx ?_,
    subset_tsupport _ fun h ↦ hx ?_⟩) <|
      (hΦ.continuousOn.mono χ.tsupport_subset).preimage_isClosed_of_isClosed
        (isClosed_tsupport χ) (isClosed_tsupport ω)
  · simp [h]
  · ext v
    simp [h]

/-- The pointwise norm of a pullback of a `k`-form with a cutoff is at most
`|χ x| ‖ω (Φ x)‖ ‖DΦ x‖ ^ k`. -/
theorem norm_cutoffPullbackCLM_apply_le (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) (x : E) :
    ‖cutoffPullbackCLM χ Φ hΦ ω x‖ ≤ |χ x| * (‖ω (Φ x)‖ * ‖fderiv ℝ Φ x‖ ^ k) := by
  rw [cutoffPullbackCLM_apply, norm_smul, Real.norm_eq_abs]
  gcongr
  simpa using norm_compContinuousLinearMap_le (ω (Φ x)) (fderiv ℝ Φ x)

/-- **Naturality of the exterior derivative** where the cutoff is one:
`d (χ Φ^* ω) = χ Φ^* (d ω)` near every point at which `χ` is eventually equal to one. -/
theorem extDerivCLM_cutoffPullbackCLM_apply (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) {x : E}
    (hx : ∀ᶠ y in 𝓝 x, χ y = 1) :
    extDerivCLM (cutoffPullbackCLM χ Φ hΦ ω) x = cutoffPullbackCLM χ Φ hΦ (extDerivCLM ω) x := by
  have hxΩ : x ∈ Ω := χ.tsupport_subset <| subset_tsupport _ <| by
    simp [Function.mem_support, hx.self_of_nhds]
  have heq : ⇑(cutoffPullbackCLM χ Φ hΦ ω) =ᶠ[𝓝 x]
      fun y ↦ (ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) :=
    hx.mono fun y hy ↦ by simp [hy]
  rw [extDerivCLM_apply, heq.extDeriv_eq, cutoffPullbackCLM_apply, hx.self_of_nhds, one_smul,
    extDerivCLM_apply]
  exact extDeriv_pullback (ω.contDiff.differentiable (by simp) _)
    (hΦ.contDiffAt (Ω.isOpen.mem_nhds hxΩ)) (by simp)

/-- **Composition of pullbacks with cutoffs**: `χ Φ^* (χ' Ψ^* ω) = (χ' ∘ Φ) χ (Ψ ∘ Φ)^* ω`. Where
`Φ x ∉ Ω'` both sides vanish, since `χ'` is supported in `Ω'`. -/
theorem cutoffPullbackCLM_cutoffPullbackCLM {Ψ : E' → E''} {χ' : 𝓓(Ω', ℝ)}
    {hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ Ω'} {hΨΦ : ContDiffOn ℝ (⊤ : ℕ∞) (Ψ ∘ Φ) Ω}
    (ω : 𝓓(Ω'', E'' [⋀^Fin k]→L[ℝ] F)) (x : E) :
    cutoffPullbackCLM χ Φ hΦ (cutoffPullbackCLM χ' Ψ hΨ ω) x =
      χ' (Φ x) • cutoffPullbackCLM χ (Ψ ∘ Φ) hΨΦ ω x := by
  by_cases hx : x ∈ tsupport χ
  · by_cases hΦΩ : Φ x ∈ Ω'
    swap
    · have h0 : χ' (Φ x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hΦΩ (χ'.tsupport_subset h)
      simp only [cutoffPullbackCLM_apply, h0, zero_smul]
      ext v
      simp
    have hxΩ : x ∈ Ω := χ.tsupport_subset hx
    have hΦx : DifferentiableAt ℝ Φ x :=
      (hΦ.contDiffAt (Ω.isOpen.mem_nhds hxΩ)).differentiableAt (by simp)
    have hΨx : DifferentiableAt ℝ Ψ (Φ x) :=
      (hΨ.contDiffAt (Ω'.isOpen.mem_nhds hΦΩ)).differentiableAt (by simp)
    simp only [cutoffPullbackCLM_apply, Function.comp_apply, fderiv_comp x hΨx hΦx]
    ext v
    simp [smul_smul, mul_comm, ContinuousLinearMap.coe_comp, Function.comp_assoc]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The **composition with a cutoff** `f ↦ χ (f ∘ Φ)` of test functions on `Ω'` with a map `Φ`
smooth on `Ω`, where `χ` is a test function on `Ω`: its value at `x` is `χ x • f (Φ x)`
(`TestFunction.cutoffCompCLM_apply`). It is the pullback with a cutoff of test `0`-forms, read
through the identification of `0`-forms with their values. -/
def cutoffCompCLM (χ : 𝓓(Ω, ℝ)) (Φ : E → E') (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω) :
    𝓓(Ω', F) →L[ℝ] 𝓓(Ω, F) :=
  (postcompCLE (Ω := Ω) (n := ⊤)
      (constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv.symm).toContinuousLinearMap ∘L
    cutoffPullbackCLM χ Φ hΦ ∘L
    (postcompCLE (Ω := Ω') (n := ⊤)
      (constOfIsEmptyLIE ℝ E' F (Fin 0)).toContinuousLinearEquiv).toContinuousLinearMap

/-- The composition with a cutoff is `x ↦ χ x • f (Φ x)`. -/
@[simp]
theorem cutoffCompCLM_apply (f : 𝓓(Ω', F)) (x : E) :
    cutoffCompCLM χ Φ hΦ f x = χ x • f (Φ x) := by
  simp [cutoffCompCLM]

/-- The support of a composition with a cutoff lies in the support of the cutoff, over the support
of the test function. -/
theorem tsupport_cutoffCompCLM_subset (f : 𝓓(Ω', F)) :
    tsupport (cutoffCompCLM χ Φ hΦ f) ⊆ tsupport χ ∩ Φ ⁻¹' tsupport f := by
  simpa only [cutoffCompCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    tsupport_postcompCLE] using tsupport_cutoffPullbackCLM_subset (χ := χ) (hΦ := hΦ)
      (postcompCLE (constOfIsEmptyLIE ℝ E' F (Fin 0)).toContinuousLinearEquiv f)

/-- The composition with a cutoff commutes with postcomposition by a continuous linear map. -/
theorem postcompCLM_cutoffCompCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (f : 𝓓(Ω', F)) :
    postcompCLM L (cutoffCompCLM χ Φ hΦ f) = cutoffCompCLM χ Φ hΦ (postcompCLM L f) := by
  ext x
  simp

/-- **Composition of compositions with cutoffs, up to agreement on the cutoffs**: composing with
the cutoff `χ'` along `Ψ` and then with the cutoff `χ` along `Φ` only sees `Ψ ∘ Φ` on the part of
`supp χ` that `Φ` maps into `supp χ'`, so it is composing with the cutoff `χ (χ' ∘ Φ)` along any map
`B` smooth on `Ω` that agrees with `Ψ ∘ Φ` there. -/
theorem cutoffCompCLM_cutoffCompCLM_of_eqOn {Ψ : E' → E''} {χ' : 𝓓(Ω', ℝ)}
    {hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ Ω'} {B : E → E''} {hB : ContDiffOn ℝ (⊤ : ℕ∞) B Ω}
    (h : EqOn (Ψ ∘ Φ) B (tsupport χ ∩ Φ ⁻¹' tsupport χ')) (f : 𝓓(Ω'', F)) :
    cutoffCompCLM χ Φ hΦ (cutoffCompCLM χ' Ψ hΨ f) =
      cutoffCompCLM (cutoffCompCLM χ Φ hΦ χ') B hB f := by
  ext x
  by_cases hx : x ∈ tsupport χ ∩ Φ ⁻¹' tsupport χ'
  · simp [smul_smul, ← h hx]
  · -- One of the two cutoffs vanishes at `x`.
    have h0 : χ x * χ' (Φ x) = 0 := by
      rcases not_and_or.1 hx with hx | hx
      · simp [image_eq_zero_of_notMem_tsupport hx]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp [smul_smul, h0]

/-- **Composition of compositions with cutoffs**: composing with the cutoff `χ'` along `Ψ` and then
with the cutoff `χ` along `Φ` is composing with the cutoff `χ (χ' ∘ Φ)` along `Ψ ∘ Φ`. -/
theorem cutoffCompCLM_cutoffCompCLM {Ψ : E' → E''} {χ' : 𝓓(Ω', ℝ)}
    {hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ Ω'} {hΨΦ : ContDiffOn ℝ (⊤ : ℕ∞) (Ψ ∘ Φ) Ω} (f : 𝓓(Ω'', F)) :
    cutoffCompCLM χ Φ hΦ (cutoffCompCLM χ' Ψ hΨ f) =
      cutoffCompCLM (cutoffCompCLM χ Φ hΦ χ') (Ψ ∘ Φ) hΨΦ f :=
  cutoffCompCLM_cutoffCompCLM_of_eqOn (fun _ _ ↦ rfl) f

/-- The composition with a cutoff along the constant map at `y₀` is the multiple `f y₀ • χ` of the
cutoff. -/
theorem cutoffCompCLM_const {y₀ : E'} {hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : E ↦ y₀) Ω}
    (f : 𝓓(Ω', ℝ)) : cutoffCompCLM χ (fun _ : E ↦ y₀) hc f = f y₀ • χ := by
  ext x
  simp [mul_comm]

/-- A cutoff `χ` equal to one near `s ∩ Φ⁻¹(supp f)` makes `χ (f ∘ Φ)` agree with `f ∘ Φ` near
every point of `s ∩ Ω`. -/
theorem cutoffCompCLM_eventuallyEq {s : Set E} {f : 𝓓(Ω', F)}
    (hχ : ∀ᶠ x in 𝓝ˢ (s ∩ Φ ⁻¹' tsupport f), χ x = 1) {x : E} (hxΩ : x ∈ Ω) (hxs : x ∈ s) :
    (cutoffCompCLM χ Φ hΦ f : E → F) =ᶠ[𝓝 x] fun y ↦ f (Φ y) := by
  by_cases hfx : Φ x ∈ tsupport f
  · have hx : x ∈ s ∩ Φ ⁻¹' tsupport f := ⟨hxs, hfx⟩
    filter_upwards [hχ.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hy]
  · -- Away from `Φ⁻¹(supp f)`, both sides vanish near `x`.
    have hcont : ContinuousAt Φ x := hΦ.continuousOn.continuousAt (Ω.isOpen.mem_nhds hxΩ)
    filter_upwards [hcont.preimage_mem_nhds ((isClosed_tsupport f).isOpen_compl.mem_nhds hfx)]
      with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

end CutoffPullback

end TestFunction

namespace ContinuousLinearMap

open TestFunction

variable {E E' F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  {Ω : Opens E} {Ω' : Opens E'} {Φ : E → E'} {k : ℕ} {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}
  {hΦp : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K)}

/-- **Pushforward commutes with the boundary**: for a current `T` on `Ω`, the pushforward
`Φ_# T = T ∘ Φ^*` satisfies `∂ (Φ_# T) = Φ_# (∂ T)`, where `∂ T = T ∘ d`. -/
theorem comp_pullbackCLM_comp_extDerivCLM (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] G) :
    (T ∘L pullbackCLM Φ hΦ hΦp) ∘L extDerivCLM = (T ∘L extDerivCLM) ∘L pullbackCLM Φ hΦ hΦp := by
  rw [comp_assoc, pullbackCLM_comp_extDerivCLM, comp_assoc]

end ContinuousLinearMap

namespace Distribution

open TestFunction

variable {E E' F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : Opens E} {Ω' : Opens E'} {Φ : E → E'} {k : ℕ} {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}
  {hΦp : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K)}
  {𝓕 : Type*} [FunLike 𝓕 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) V]
  [LinearMapClass 𝓕 ℝ 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) V]

/-- **The mass of a pushforward**: if `‖DΦ‖ ≤ L` on `Ω`, then the pushforward `T ∘ Φ^*` of a
`k`-current `T` has mass at most `L ^ k` times the mass of `T`. -/
theorem mass_comp_pullbackCLM_le (T : 𝓕) {L : ℝ≥0} (hL : ∀ x ∈ Ω, ‖fderiv ℝ Φ x‖ ≤ L) :
    mass (T ∘ pullbackCLM Φ hΦ hΦp) ≤ (L : ℝ≥0∞) ^ k * mass T := by
  refine (mass_comp_le_of_norm_apply_le T (c := L ^ k) (by positivity) fun ω hω x ↦ ?_).trans_eq
    (by simp [ENNReal.ofReal_pow, ENNReal.ofReal_coe_nnreal])
  by_cases hx : x ∈ Ω
  · refine (norm_pullbackCLM_apply_le ω x).trans ?_
    calc ‖ω (Φ x)‖ * ‖fderiv ℝ Φ x‖ ^ k ≤ 1 * (L : ℝ) ^ k := by
          gcongr
          exacts [hω _, hL x hx]
      _ = L ^ k := one_mul _
  · simp [hx]

open MeasureTheory in
/-- **The pushforward of a current given by integration.** If `T` integrates test forms over a map
`f` from a measure space `X`, against the images by `Df` of a field `e` of `k`-tuples of vectors
(for example the oriented current of a sheet), then its pushforward by `Φ` integrates them in the
same way over `Φ ∘ f`. The map `f` has to be differentiable and to take values in `Ω` almost
everywhere. -/
theorem comp_pullbackCLM_apply_eq_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] {μ : Measure X} {e : X → Fin k → X} {f : X → E}
    (hf : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x) (hfΩ : ∀ᵐ x ∂μ, f x ∈ Ω)
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] F}
    (hT : ∀ ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F), T ω = ∫ x, ω (f x) (fderiv ℝ f x ∘ e x) ∂μ)
    (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) :
    (T ∘L pullbackCLM Φ hΦ hΦp) ω = ∫ x, ω ((Φ ∘ f) x) (fderiv ℝ (Φ ∘ f) x ∘ e x) ∂μ := by
  rw [ContinuousLinearMap.comp_apply, hT]
  refine integral_congr_ae ?_
  filter_upwards [hf, hfΩ] with x hx hxΩ
  rw [pullbackCLM_apply_of_mem _ hxΩ, fderiv_comp x
    ((hΦ.contDiffAt (Ω.isOpen.mem_nhds hxΩ)).differentiableAt (by simp)) hx]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.coe_comp, Function.comp_assoc, Function.comp_apply]

omit [NormedSpace ℝ V] in
/-- **Pushforward preserves locally finite mass.** If a map `T` on test `k`-forms on `Ω` has
locally finite mass, so does its pushforward `T ∘ Φ^*` on `Ω'`. On a compact `K ⊆ Ω'` its
order-zero bound is that of `T` on the compact set `Ω ∩ Φ ⁻¹' K`, times a bound for `‖DΦ‖ ^ k`
there. -/
theorem HasLocallyFiniteMass.comp_pullbackCLM {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) → V}
    (hT : HasLocallyFiniteMass T) : HasLocallyFiniteMass (T ∘ pullbackCLM Φ hΦ hΦp) := by
  rw [hasLocallyFiniteMass_def] at hT ⊢
  intro K hK hKΩ'
  have hK' := hΦp K hK hKΩ'
  obtain ⟨C, hC, hTC⟩ := hT _ hK' inter_subset_left
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn
    ((hΦ.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)).mono inter_subset_left)
  refine ⟨C * max M 0 ^ k, by positivity, fun ω hω ↦ ?_⟩
  have hsupp : tsupport (pullbackCLM Φ hΦ hΦp ω) ⊆ (Ω : Set E) ∩ Φ ⁻¹' K :=
    (tsupport_pullbackCLM_subset ω).trans (inter_subset_inter_right _ (preimage_mono hω))
  -- On `Ω ∩ Φ ⁻¹' K` the derivative is bounded by `max M 0`; off it the pullback vanishes.
  have hb : ‖(pullbackCLM Φ hΦ hΦp ω).toBoundedContinuousFunction‖ ≤
      max M 0 ^ k * ‖ω.toBoundedContinuousFunction‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
    rw [coe_toBoundedContinuousFunction]
    by_cases hx : x ∈ (Ω : Set E) ∩ Φ ⁻¹' K
    · refine (norm_pullbackCLM_apply_le ω x).trans ?_
      rw [mul_comm]
      gcongr
      · exact (hM x hx).trans (le_max_left _ _)
      · exact BoundedContinuousFunction.norm_coe_le_norm ω.toBoundedContinuousFunction (Φ x)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h), norm_zero]
      positivity
  calc ‖(T ∘ pullbackCLM Φ hΦ hΦp) ω‖
      ≤ C * ‖(pullbackCLM Φ hΦ hΦp ω).toBoundedContinuousFunction‖ := hTC _ hsupp
    _ ≤ C * (max M 0 ^ k * ‖ω.toBoundedContinuousFunction‖) := by gcongr
    _ = C * max M 0 ^ k * ‖ω.toBoundedContinuousFunction‖ := (mul_assoc _ _ _).symm

end Distribution

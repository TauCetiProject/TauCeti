/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.Metrizable

/-!
# Relative primitives

Let `η` be a smooth `(k + 1)`-form on a manifold `W` which is exact on an open subset `U`, say
`η = dθ` on `U`, and let `K ⊆ U` be closed in `W`. Cutting `θ` off by a smooth function equal to
one near `K` and vanishing near the points outside `U`, and extending by zero, gives a smooth
`k`-form `μ` on `W` with `dμ = η` near `K` (`TauCeti.exists_eventuallyEq_mextDerivₗ`). The form
`η - dμ` then has the same exterior derivative and the same de Rham class as `η` when `η` is
closed, and it vanishes near `K`. Multiplying `η` itself by the cut-off function would not do: it
changes the exterior derivative by the wedge product of the differential of the cut-off function
with `η`.

Exactness on `U` is automatic for a `(k + 1)`-form that is closed on `U` once `U` has no de Rham
cohomology in degree `k + 1`
(`TauCeti.exists_eventuallyEq_mextDerivₗ_of_subsingleton_deRhamCohomology`), for instance in degree
one when `U` is simply connected. This is the form in which a primitive of a difference of two
symplectic forms that agree near a set is made to vanish near a smaller set, before a relative
Moser argument.

As elsewhere in the de Rham theory of open subsets, `W` is an open subset of an ambient manifold
`M`, and `U ≤ W`; the case of `M` itself is `W = ⊤`, which is transported to `M` along the
diffeomorphism `Diffeomorph.ofTop`.

## Main results

* `TauCeti.exists_eventuallyEq_mextDerivₗ`: a form exact on `U` is exact near a closed subset of
  `U`, with a primitive vanishing near the points outside `U`.
* `TauCeti.exists_eventuallyEq_mextDerivₗ_of_subsingleton_deRhamCohomology`: a `(k + 1)`-form
  closed on an open subset `U` without cohomology in degree `k + 1` is exact near a closed subset
  of `U`.
* `TauCeti.exists_eventuallyEq_mextDerivₗ_of_mpullback_subtypeVal_mem_exactForms`: a form on `M`
  itself whose restriction to `U` is exact is exact near a closed subset of `U`.
* `TauCeti.exists_eventuallyEq_mextDerivₗ_of_forall_mem_mextDeriv_eq_zero`: the same for a form on
  `M` whose exterior derivative vanishes at the points of `U`, when `U` has no cohomology in its
  degree.
* `TauCeti.deRhamCohomology.exists_mk_eq_and_eventually_eq_zero`: a de Rham class which restricts to
  zero on `U` has a representative vanishing near a given closed subset of `U`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  proof of Theorem 9.4.7 (a primitive vanishing near the two cap spheres, before the relative
  Moser argument).
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {U W : Opens M} (h : U ≤ W)

/-- **Relative primitives.** Let `η` be a smooth `(k + 1)`-form on `W` which is exact on an open
subset `U ≤ W`, and let `K ⊆ U` be closed in `W`. Then there is a smooth `k`-form `μ` on `W`,
vanishing near every point of `W` outside `U`, with `dμ = η` near `K`. So `η - dμ` vanishes near
`K` and differs from `η` by an exact form. -/
theorem exists_eventuallyEq_mextDerivₗ {K : Set W} (hK : IsClosed K)
    (hKU : ∀ x ∈ K, (x : M) ∈ U) {k : ℕ} {η : SmoothForm I W ℝ (k + 1)}
    (hη : SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) η ∈
      exactForms I U (k + 1)) :
    ∃ μ : SmoothForm I W ℝ k, (∀ᶠ x in 𝓝ˢ K, (mextDerivₗ I k μ).val x = η.val x) ∧
      ∀ x : W, (x : M) ∉ U → ∀ᶠ y in 𝓝 x, μ.val y = 0 := by
  rw [exactForms_succ] at hη
  obtain ⟨θ, hθ⟩ := hη
  -- The open subset `W` is again a Hausdorff σ-compact manifold, hence normal.
  have := Manifold.sigmaCompactSpace_opens I W
  have := Manifold.normalSpace_opens I W
  -- A cut-off function vanishing near the points outside `U` and equal to one near `K`.
  have hA : IsClosed {x : W | (x : M) ∉ U} :=
    (U.isOpen.preimage continuous_subtypeVal).isClosed_compl
  have hAK : Disjoint {x : W | (x : M) ∉ U} K :=
    disjoint_left.mpr fun x hxU hxK ↦ hxU (hKU x hxK)
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤) hA hK hAK
  have hρU : ∀ x : W, (x : M) ∉ U → ∀ᶠ y in 𝓝 x, ρ y = 0 :=
    fun x hx ↦ hρ0.filter_mono (nhds_le_nhdsSet hx)
  -- The cut-off primitive `ρ θ`, extended by zero from `U` to `W`.
  refine ⟨⟨RoughForm.extendByZero W fun y : U ↦ ρ (Opens.inclusion h y) • θ.val y,
      (θ.isSmoothForm.extendByZero_smul h ρ.contMDiff hρU).mem_smoothBundleForms⟩, ?_,
    fun x hx ↦ RoughForm.eventually_extendByZero_smul_eq_zero h θ.val (hρU x hx)⟩
  filter_upwards [hρ1.eventually_nhdsSet] with x hx
  rw [mextDerivₗ_apply]
  exact mextDeriv_extendByZero_smul_apply_of_eventuallyEq_one h hρU hθ hx

/-- **Relative primitives of closed forms.** Let `U ≤ W` be an open subset without de Rham
cohomology in degree `k + 1` and `η` a smooth `(k + 1)`-form on `W` which is closed on `U`; in
degree one, `U` may for instance be simply connected. For every `K ⊆ U` closed in `W` there is a
smooth `k`-form `μ` on `W`, vanishing near every point of `W` outside `U`, with `dμ = η` near
`K`. -/
theorem exists_eventuallyEq_mextDerivₗ_of_subsingleton_deRhamCohomology {k : ℕ}
    (hU : Subsingleton (deRhamCohomology I U (k + 1))) {K : Set W} (hK : IsClosed K)
    (hKU : ∀ x ∈ K, (x : M) ∈ U) {η : SmoothForm I W ℝ (k + 1)}
    (hη : SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) η ∈
      closedForms I U (k + 1)) :
    ∃ μ : SmoothForm I W ℝ k, (∀ᶠ x in 𝓝ˢ K, (mextDerivₗ I k μ).val x = η.val x) ∧
      ∀ x : W, (x : M) ∉ U → ∀ᶠ y in 𝓝 x, μ.val y = 0 :=
  exists_eventuallyEq_mextDerivₗ h hK hKU <|
    (deRhamCohomology.mk_eq_zero_iff I (k + 1) ⟨_, hη⟩).mp (hU.elim _ _)

/-- **Relative primitives on the whole manifold.** Let `η` be a smooth `(k + 1)`-form on `M` whose
restriction to an open subset `U` is exact, and let `K ⊆ U` be closed. Then there is a smooth
`k`-form `μ` on `M` with `dμ = η` near `K`. So `η - dμ` vanishes near `K` and differs from `η` by an
exact form. -/
theorem exists_eventuallyEq_mextDerivₗ_of_mpullback_subtypeVal_mem_exactForms {U : Opens M}
    {K : Set M} (hK : IsClosed K) (hKU : K ⊆ U) {k : ℕ} {η : SmoothForm I M ℝ (k + 1)}
    (hη : SmoothForm.mpullback ((↑) : U → M) contMDiff_subtypeVal η ∈ exactForms I U (k + 1)) :
    ∃ μ : SmoothForm I M ℝ k, ∀ᶠ x in 𝓝ˢ K, (mextDerivₗ I k μ).val x = η.val x := by
  -- Work on the open subset `⊤`, identified with `M` by the diffeomorphism `Φ`.
  let Φ : (⊤ : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop ⊤ rfl
  have hΦ (x : (⊤ : Opens M)) : Φ x = x := Diffeomorph.ofTop_apply x
  obtain ⟨μ, hμ, -⟩ := exists_eventuallyEq_mextDerivₗ
    (le_top : U ≤ ⊤) (K := Φ ⁻¹' K) (hK.preimage Φ.continuous)
    (fun x hx ↦ hKU (by rwa [mem_preimage, hΦ] at hx))
    (η := SmoothForm.mpullback Φ Φ.contMDiff η) (by
      have hval : Φ ∘ Opens.inclusion (le_top : U ≤ ⊤) = Subtype.val := funext fun _ ↦ hΦ _
      simpa only [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp, hval] using hη)
  refine ⟨SmoothForm.mpullback Φ.symm Φ.symm.contMDiff μ, ?_⟩
  have hT : Tendsto Φ.symm (𝓝ˢ K) (𝓝ˢ (Φ ⁻¹' K)) :=
    Φ.symm.continuous.tendsto_nhdsSet fun x hx ↦ by simpa using hx
  filter_upwards [hT.eventually hμ] with x hx
  rw [SmoothForm.mextDerivₗ_mpullback, ← SmoothForm.mpullback_symm_mpullback Φ η]
  ext v
  rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply, hx]

/-- **Relative primitives of forms closed on an open subset.** Let `U` be an open subset of `M`
without de Rham cohomology in degree `k + 1` and `η` a smooth `(k + 1)`-form on `M` whose exterior
derivative vanishes at every point of `U`. For every closed `K ⊆ U` there is a smooth `k`-form `μ`
on `M` with `dμ = η` near `K`. So `η - dμ` vanishes near `K` and differs from `η` by an exact
form. -/
theorem exists_eventuallyEq_mextDerivₗ_of_forall_mem_mextDeriv_eq_zero {U : Opens M} {k : ℕ}
    (hU : Subsingleton (deRhamCohomology I U (k + 1))) {K : Set M} (hK : IsClosed K)
    (hKU : K ⊆ U) {η : SmoothForm I M ℝ (k + 1)} (hη : ∀ x ∈ U, mextDeriv η.val x = 0) :
    ∃ μ : SmoothForm I M ℝ k, ∀ᶠ x in 𝓝ˢ K, (mextDerivₗ I k μ).val x = η.val x := by
  have hcl : SmoothForm.mpullback ((↑) : U → M) contMDiff_subtypeVal η ∈
      closedForms I U (k + 1) := by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mpullback]
    refine Subtype.ext (funext fun y ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    rw [SmoothForm.mpullback_apply, mextDerivₗ_apply, hη _ y.property]
    exact zero_apply _
  exact exists_eventuallyEq_mextDerivₗ_of_mpullback_subtypeVal_mem_exactForms hK hKU <|
    (deRhamCohomology.mk_eq_zero_iff I (k + 1) ⟨_, hcl⟩).mp (hU.elim _ _)

/-- **Representatives vanishing near a closed set.** A de Rham class on `M` whose restriction to an
open subset `U` vanishes is represented, for every closed `K ⊆ U`, by a closed form which vanishes
near `K`. -/
theorem deRhamCohomology.exists_mk_eq_and_eventually_eq_zero {U : Opens M} {k : ℕ}
    {c : deRhamCohomology I M k}
    (hc : deRhamCohomology.map ((↑) : U → M) contMDiff_subtypeVal k c = 0) {K : Set M}
    (hK : IsClosed K) (hKU : K ⊆ U) :
    ∃ β : closedForms I M k, mk I k β = c ∧ ∀ᶠ x in 𝓝ˢ K, β.val.val x = 0 := by
  obtain ⟨φ, rfl⟩ := mk_surjective I k c
  rw [map_mk, mk_eq_zero_iff, closedForms.coe_mpullback] at hc
  cases k with
  | zero =>
    -- In degree zero, the restriction of `φ` to `U` itself vanishes.
    rw [exactForms_zero, Submodule.mem_bot] at hc
    refine ⟨φ, rfl, Filter.mem_of_superset (U.isOpen.mem_nhdsSet.2 hKU) fun x hx ↦ ?_⟩
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have h := congrArg (fun ψ : SmoothForm I U ℝ 0 ↦ ψ.val ⟨x, hx⟩ 0) hc
    rw [SmoothForm.mpullback_apply] at h
    exact (congrArg _ (Subsingleton.elim _ _)).trans h
  | succ k =>
    -- Subtract from `φ` a differential which agrees with it near `K`.
    obtain ⟨μ, hμ⟩ :=
      exists_eventuallyEq_mextDerivₗ_of_mpullback_subtypeVal_mem_exactForms hK hKU hc
    have hdμ : mextDerivₗ I k μ ∈ exactForms I M (k + 1) := by
      rw [exactForms_succ]
      exact ⟨μ, rfl⟩
    refine ⟨φ - ⟨_, exactForms_le_closedForms I (k + 1) hdμ⟩, ?_, ?_⟩
    · rw [mk_eq_mk_iff, Submodule.coe_sub, sub_sub_cancel_left]
      exact neg_mem hdμ
    · filter_upwards [hμ] with x hx
      rw [Submodule.coe_sub, Submodule.coe_sub, Pi.sub_apply, hx, sub_self]

end TauCeti

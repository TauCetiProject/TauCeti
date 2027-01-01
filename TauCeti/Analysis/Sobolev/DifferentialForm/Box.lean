/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Box
public import TauCeti.Analysis.Sobolev.DifferentialForm.Zero
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.InnerProductSpace.Euclidean.Collar
import TauCeti.Analysis.Sobolev.DifferentialForm.Density
import TauCeti.Analysis.Sobolev.DifferentialForm.Pullback
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Zero tangential boundary values on boxes

A classical form on a neighbourhood of a closed box belongs to the minimal domain of
exterior differentiation if its restriction to each face vanishes. This allows nonzero
normal components, as occur for the mixed sine and cosine modes in the Gaffney identity.

Pull back by the maps of `TauCeti.PDE.exists_lipschitzWith_boxDomain_collar`. The pullbacks
vanish near the boundary, since every vector there is mapped into a face direction.
The maps can collapse sets of positive measure, so we use the classical representative
in `ContDiffOn.hasWeakExtDerivOn_pullback`. The same maps approximate the form and its
exterior derivative in every finite `Lᵖ` by `TauCeti.tendsto_eLpNorm_sub_pullbackForm`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

open PDE

variable {ι : Type*} [Fintype ι] {k : ℕ} {a b : ι → ℝ}

variable {ω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι [⋀^Fin k]→L[ℝ] ℝ}

private theorem tsupport_pullbackForm_subset_boxDomain {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : ∀ x i, g x i ∈ Icc (a i) (b i))
    (hc : ∀ x, x ∉ boxDomain a b → ∃ i c, (c = a i ∨ c = b i) ∧
      (fun y ↦ g y i) =ᶠ[𝓝 x] fun _ ↦ c)
    (hω : ∀ x : EuclideanSpace ℝ ι, (∀ j, x j ∈ Icc (a j) (b j)) → ∀ i, x i = a i ∨ x i = b i →
      ∀ v : Fin k → EuclideanSpace ℝ ι, (∀ j, v j i = 0) → ω x v = 0) :
    tsupport (pullbackForm g fun x ↦ Covector.toCovector (ω x)) ⊆ boxDomain a b := by
  intro x
  contrapose
  intro hx
  obtain ⟨i, c, hci, he⟩ := hc x hx
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [he.eventuallyEq_nhds] with y hy
  apply Covector.ext
  rw [ofCovector_pullbackForm, Covector.ofCovector_toCovector, Pi.zero_apply,
    Covector.ofCovector_zero]
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, FunLike.coe_zero, Pi.zero_apply]
  refine hω _ (hg y) i (by rw [hy.eq_of_nhds]; exact hci) _ fun j ↦ ?_
  by_cases hd : DifferentiableAt ℝ g y
  · have h := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (g y) i).comp y hd.hasFDerivAt).fderiv
    have hz : fderiv ℝ ((fun z : EuclideanSpace ℝ ι ↦ z i) ∘ g) y = 0 :=
      hy.fderiv_eq.trans (fderiv_const_apply _)
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      FunLike.coe_zero, Pi.zero_apply] using DFunLike.congr_fun (h.symm.trans hz) (v j)
  · simp [fderiv_zero_of_not_differentiableAt hd]

variable {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A `C¹` form on a neighbourhood of a closed box whose restriction to every face
vanishes represents a zero-boundary Sobolev form for every finite exponent. Its minimal
exterior derivative is the classical exterior derivative on the box. -/
theorem _root_.ContDiffOn.exists_wpForm0_of_tangential_eq_zero_on_box_faces
    {U : Opens (EuclideanSpace ℝ ι)} (hω : ContDiffOn ℝ 1 ω U)
    (hU : ∀ x : EuclideanSpace ℝ ι, (∀ j, x j ∈ Icc (a j) (b j)) → x ∈ U)
    (hface : ∀ x : EuclideanSpace ℝ ι, (∀ j, x j ∈ Icc (a j) (b j)) → ∀ i, x i = a i ∨ x i = b i →
      ∀ v : Fin k → EuclideanSpace ℝ ι, (∀ j, v j i = 0) → ω x v = 0) (hp : p ≠ ∞) :
    ∃ v : WpForm0 μ (boxDomain a b) p k,
      (WpForm.value v.val =ᵐ[μ.restrict (boxDomain a b)] (fun x ↦ Covector.toCovector (ω x))) ∧
      WpForm.extDeriv v.val =ᵐ[μ.restrict (boxDomain a b)]
        fun x ↦ Covector.toCovector (extDeriv ω x) := by
  let Q := boxDomain a b
  rcases (boxDomain a b : Set (EuclideanSpace ℝ ι)).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact ⟨0, by simp [h, EventuallyEq], by simp [h, EventuallyEq]⟩
  obtain ⟨g, hg, hm, hc, he⟩ := exists_lipschitzWith_boxDomain_collar
    (a := a) (b := b) fun i ↦ (mem_boxDomain.mp hx i).1.le.trans (mem_boxDomain.mp hx i).2.le
  let K : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i ∈ Icc (a i) (b i)}
  have hK : IsCompact K := by
    simpa [K, Set.pi, Set.preimage] using
      (EuclideanSpace.equiv ι ℝ).toHomeomorph.isCompact_preimage.mpr
        (isCompact_univ_pi fun i ↦ isCompact_Icc (a := a i) (b := b i))
  have hQ : (Q : Set (EuclideanSpace ℝ ι)) ⊆ K :=
    subset_closure.trans (closure_boxDomain_subset a b)
  have : IsFiniteMeasure (μ.restrict Q) :=
    isFiniteMeasure_restrict.mpr (measure_lt_top_of_subset hQ hK.measure_lt_top.ne).ne
  have ht : ∀ᵐ x ∂μ.restrict Q, ∀ᶠ n in atTop, g n =ᶠ[𝓝 x] id :=
    (ae_restrict_mem Q.isOpen.measurableSet).mono he
  have hlim {j : ℕ} {f : EuclideanSpace ℝ ι → Covector (EuclideanSpace ℝ ι) j}
      (hf : ContinuousOn f K) :
      Tendsto (fun n ↦ eLpNorm (pullbackForm (g n) f - f) p (μ.restrict Q)) atTop (𝓝 0) := by
    simpa only [pullbackForm_id] using tendsto_eLpNorm_sub_pullbackForm (f := id) hp hK hf
      (.of_forall fun n ↦ (hg n).lipschitzOnWith) (.of_forall fun n x _ ↦ hm n x)
      (ht.mono fun _ h ↦ tendsto_const_nhds.congr' (h.mono fun _ hn ↦ hn.eq_of_nhds.symm))
      (ht.mono fun _ h ↦ tendsto_const_nhds.congr' (h.mono fun _ hn ↦ hn.fderiv_eq.symm))
  have hu : ContDiffOn ℝ 1 (fun x ↦ Covector.toCovector (ω x)) U := by
    simpa only [Function.comp_def, Covector.ofCovectorL_symm_apply] using
      (Covector.ofCovectorL (EuclideanSpace ℝ ι) k).symm.contDiff.comp_contDiffOn hω
  have hw := (Covector.ofCovectorL (EuclideanSpace ℝ ι) (k + 1)).symm.continuous.comp_continuousOn
    (contDiffOn_extDeriv (r := 0) hω U.isOpen (by simp)).continuousOn
  simp only [Function.comp_def, Covector.ofCovectorL_symm_apply] at hw
  have hmLp {j : ℕ} {f : EuclideanSpace ℝ ι → Covector (EuclideanSpace ℝ ι) j}
      (hf : ContinuousOn f K) :=
    hf.memLp_restrict_of_subset_isCompact (μ := μ) hK Q.isOpen.measurableSet hQ p
  have hKU : K ⊆ U := fun y hy ↦ hU y hy
  have huK := hu.continuousOn.mono hKU
  have hwK := hw.mono hKU
  have hd (n) := hu.hasWeakExtDerivOn_pullback (μ := μ) (U := Q)
    (hg n).lipschitzOnWith.locallyLipschitzOn (fun y _ ↦ hU _ (hm n y))
  obtain ⟨v, hv, hdv⟩ := mem_graph_weakExtDerivPMap₀_iff.mp
    (mem_graph_weakExtDerivPMap₀_of_tendsto_eLpNorm hp (hmLp huK) (hmLp hwK)
      (.of_forall hd) (.of_forall fun n ↦ tsupport_pullbackForm_subset_boxDomain (hm n)
        (hc n) hface) (hlim huK) (hlim hwK))
  exact ⟨v, by rw [hv]; exact (hmLp huK).coeFn_toLp, by rw [hdv]; exact (hmLp hwK).coeFn_toLp⟩

end TauCeti

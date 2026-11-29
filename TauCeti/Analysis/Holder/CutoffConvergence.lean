/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Localization
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Holder.MeanValue

/-!
# Convergence in the supported Hölder norm after a fixed cutoff

Local uniform convergence through order `k + 1` gives convergence in the native `C^{k,α}`
norm after multiplication by a fixed compactly supported `C^{k+1}` cutoff. Only the jets on
the support of the cutoff enter the estimate. The global Hölder seminorm follows from the
supremum norms of the top jet and its next derivative.

## Main declarations

* `TauCeti.CkHolderSpace.exists_supported_cutoff_of_contDiffOn`: a `C^{k+1}` map multiplied by
  a cutoff supported in its domain of regularity defines an element of the supported submodule.
* `TauCeti.CkHolderSpace.exists_tendsto_supported_cutoff_of_tendstoUniformlyOn_iteratedFDeriv`:
  convergence in that submodule from uniform jet convergence on the support.
* `TauCeti.CkHolderSpace.exists_tendsto_supported_cutoff_rescale`: the same conclusion after
  rescaling by one fixed real factor.
-/

public noncomputable section

open Filter Set
open scoped NNReal Topology

namespace TauCeti.CkHolderSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {α : ℝ≥0} {U s : Set E} {χ : E → ℝ}

/-- Multiplying local `C^{k+1}` data by a compactly supported `C^{k+1}` cutoff gives an element
of the native supported `C^{k,α}` space for `α ≤ 1`. -/
theorem exists_supported_cutoff_of_contDiffOn (hα : α ≤ 1) (hU : IsOpen U)
    (hχ : ContDiff ℝ (k + 1 : ℕ) χ) (hc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hs : tsupport χ ⊆ s) {f : E → F} (hf : ContDiffOn ℝ (k + 1 : ℕ) f U) :
    ∃ g : supportedCkHolderSubmodule (F := F) k α s, ∀ x, g.val x = χ x • f x := by
  have hg := hf.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU
  obtain ⟨C, -, hC⟩ := (hc.smul_right (f' := f)).exists_bound_iteratedFDeriv_of_contDiff hg
  obtain ⟨g, hg⟩ := exists_coe_eq_of_contDiff hα k hg (fun j hj => ⟨C, hC j hj⟩)
  refine ⟨⟨g, mem_supportedCkHolderSubmodule_iff.2 fun x hx => ?_⟩, fun x => congrFun hg x⟩
  rw [congrFun hg x, image_eq_zero_of_notMem_tsupport (fun hx' => hx (hs hx')), zero_smul]

/-- A common global bound on the jets through order `k + 1` controls the native Hölder norm. -/
private theorem norm_le_of_contDiff_succ {g : CkHolderSpace k α E F} (hα : α ≤ 1)
    (hg : ContDiff ℝ (k + 1 : ℕ) g) {M : ℝ≥0}
    (hM : ∀ j ≤ k + 1, ∀ x, ‖_root_.iteratedFDeriv ℝ j g x‖ ≤ M) :
    ‖g‖ ≤ ((k : ℝ) + 4) * M := by
  have hH : HolderWith (M + 2 * M) α (_root_.iteratedFDeriv ℝ k g) :=
    holderWith_of_norm_le_of_norm_fderiv_le hα
      (hg.differentiable_iteratedFDeriv (by exact_mod_cast k.lt_succ_self))
      (hM k k.le_succ) fun x => by
        rw [norm_fderiv_iteratedFDeriv]
        exact hM (k + 1) le_rfl x
  refine (norm_le_of_norm_iteratedFDeriv_le_of_holderWith
    (fun j hj => hM j (hj.trans k.le_succ)) hH).trans_eq ?_
  push_cast
  ring

/-- Suppose the iterated derivatives through order `k + 1` converge uniformly on the support
of a fixed compactly supported cutoff. The localized maps converge in the native supported
`C^{k,α}` space for every `α ≤ 1`. The approximating maps need only be `C^{k+1}` eventually
on one open neighborhood of the support. -/
theorem exists_tendsto_supported_cutoff_of_tendstoUniformlyOn_iteratedFDeriv {ι : Type*}
    {l : Filter ι} {f : ι → E → F} {g : E → F}
    (hα : α ≤ 1) (hU : IsOpen U) (hχ : ContDiff ℝ (k + 1 : ℕ) χ)
    (hc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) (hs : tsupport χ ⊆ s)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ (k + 1 : ℕ) (f i) U) (hg : ContDiffOn ℝ (k + 1 : ℕ) g U)
    (hlim : ∀ j ≤ k + 1, TendstoUniformlyOn (fun i => _root_.iteratedFDeriv ℝ j (f i))
      (_root_.iteratedFDeriv ℝ j g) l (tsupport χ)) :
    ∃ (v : ι → supportedCkHolderSubmodule (F := F) k α s)
      (w : supportedCkHolderSubmodule (F := F) k α s),
      (∀ᶠ i in l, ∀ x, (v i).val x = χ x • f i x) ∧
      (∀ x, w.val x = χ x • g x) ∧ Tendsto v l (𝓝 w) := by
  classical
  obtain ⟨w, hw⟩ := exists_supported_cutoff_of_contDiffOn hα hU hχ hc hχU hs hg
  have hex (i : ι) : ∃ v : supportedCkHolderSubmodule (F := F) k α s,
      ContDiffOn ℝ (k + 1 : ℕ) (f i) U → ∀ x, v.val x = χ x • f i x := by
    by_cases hi : ContDiffOn ℝ (k + 1 : ℕ) (f i) U
    · obtain ⟨v, hv⟩ := exists_supported_cutoff_of_contDiffOn hα hU hχ hc hχU hs hi
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose v hv using hex
  refine ⟨v, w, hf.mono hv, hw, tendsto_subtype_rng.2 ?_⟩
  obtain ⟨N, hN, hNb⟩ := hc.exists_bound_iteratedFDeriv_of_contDiff hχ
  lift N to ℝ≥0 using hN
  let A : ℝ≥0 := 2 ^ (k + 1) * N
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := ((k : ℝ) + 4) * A + 1
  have hC : 0 < C := by positivity
  let δ : ℝ≥0 := ⟨ε / C, (div_pos hε hC).le⟩
  have hδ : 0 < (δ : ℝ) := div_pos hε hC
  have hjets : ∀ᶠ i in l, ∀ j ≤ k + 1, ∀ x ∈ tsupport χ,
      ‖_root_.iteratedFDeriv ℝ j (f i) x - _root_.iteratedFDeriv ℝ j g x‖ ≤ δ := by
    have h := (Finset.range (k + 2)).eventually_all.2 fun j hj =>
      (Metric.tendstoUniformlyOn_iff.1 (hlim j
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) δ hδ).mono fun i hi x hx =>
        (show ‖_root_.iteratedFDeriv ℝ j (f i) x - _root_.iteratedFDeriv ℝ j g x‖ < δ by
          simpa [dist_eq_norm, norm_sub_rev] using hi x hx).le
    exact h.mono fun i hi j hj => hi j (Finset.mem_range.2 (by omega))
  filter_upwards [hf, hjets] with i hi hji
  let d : CkHolderSpace k α E F := (v i).val - w.val
  have hd : ⇑d = fun x => χ x • (f i - g) x := by
    funext x
    change (⇑((v i).val - w.val)) x = _
    simp only [coe_sub, Pi.sub_apply, hv i hi x, hw x, smul_sub]
  have hfg := hi.sub hg
  have hds : ContDiff ℝ (k + 1 : ℕ) d := by
    rw [hd]
    exact hfg.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU
  have hjet (j : ℕ) (hj : j ≤ k + 1) (x : E) :
      ‖_root_.iteratedFDeriv ℝ j d x‖ ≤ (A * δ : ℝ≥0) := by
    rw [hd]
    refine (norm_iteratedFDeriv_cutoff_smul_le_on_tsupport hfg hχ hU hχU hj
      (M := δ) (N := N) (fun m hm x hx => ?_) hNb x).trans ?_
    · have hx' := hU.mem_nhds (hχU hx)
      have hm' : (m : WithTop ℕ∞) ≤ k + 1 := by exact_mod_cast hm
      change ‖_root_.iteratedFDeriv ℝ m (f i - g) x‖ ≤ δ
      rw [iteratedFDeriv_sub_apply ((hi.contDiffAt hx').of_le hm') ((hg.contDiffAt hx').of_le hm')]
      exact hji m hm x hx
    · push_cast
      dsimp [A]
      gcongr
      norm_num
  have hnorm := norm_le_of_contDiff_succ hα hds hjet
  change dist ((v i).val) w.val < ε
  rw [dist_eq_norm]
  refine hnorm.trans_lt ?_
  have hδmul : C * δ = ε := by
    change C * (ε / C) = ε
    field_simp
  push_cast
  calc
    _ = (C - 1) * (δ : ℝ) := by dsimp [C]; ring
    _ < C * δ := by nlinarith [hδ]
    _ = ε := hδmul

/-- Uniform convergence of the jets on the rescaled cutoff support gives convergence of the
localized rescaled maps in the supported Hölder norm. The same fixed rescaling is used for the
limit and all sufficiently late maps. -/
theorem exists_tendsto_supported_cutoff_rescale {ι : Type*} {l : Filter ι} {a : ℝ}
    {f : ι → E → F} {g : E → F}
    (hα : α ≤ 1) (hU : IsOpen U) (hχ : ContDiff ℝ (k + 1 : ℕ) χ)
    (hc : HasCompactSupport χ) (hχU : MapsTo (a • ·) (tsupport χ) U) (hs : tsupport χ ⊆ s)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ (k + 1 : ℕ) (f i) U) (hg : ContDiffOn ℝ (k + 1 : ℕ) g U)
    (hlim : ∀ j ≤ k + 1, TendstoUniformlyOn (fun i => _root_.iteratedFDeriv ℝ j (f i))
      (_root_.iteratedFDeriv ℝ j g) l ((a • ·) '' tsupport χ)) :
    ∃ (v : ι → supportedCkHolderSubmodule (F := F) k α s)
      (w : supportedCkHolderSubmodule (F := F) k α s),
      (∀ᶠ i in l, ∀ x, (v i).val x = χ x • f i (a • x)) ∧
      (∀ x, w.val x = χ x • g (a • x)) ∧ Tendsto v l (𝓝 w) := by
  have ha : ContDiff ℝ (k + 1 : ℕ) (a • · : E → E) := contDiff_const_smul a
  refine exists_tendsto_supported_cutoff_of_tendstoUniformlyOn_iteratedFDeriv hα
    (hU.preimage ha.continuous) hχ hc hχU hs
    (hf.mono fun i hi => hi.comp ha.contDiffOn fun _ hx => hx)
    (hg.comp ha.contDiffOn fun _ hx => hx) fun j hj => ?_
  have h := ((hlim j hj).comp (a • ·)).mono (subset_preimage_image _ _)
  have hmul : UniformContinuous (a ^ j • · : (E [×j]→L[ℝ] F) → E [×j]→L[ℝ] F) :=
    uniformContinuous_const_smul (a ^ j)
  refine ((hmul.comp_tendstoUniformlyOn h).congr ?_).congr_right ?_
  · exact Eventually.of_forall fun i x _ => (iteratedFDeriv_comp_const_smul_apply (f i) a x j).symm
  · exact fun x _ => (iteratedFDeriv_comp_const_smul_apply g a x j).symm

end TauCeti.CkHolderSpace

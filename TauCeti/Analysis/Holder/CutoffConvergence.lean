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

private theorem eventually_norm_iteratedFDeriv_sub_le {ι : Type*} {l : Filter ι}
    {f : ι → E → F} {g : E → F} {t : Set E} {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hlim : ∀ j ≤ n, TendstoUniformlyOn (fun i => _root_.iteratedFDeriv ℝ j (f i))
      (_root_.iteratedFDeriv ℝ j g) l t) :
    ∀ᶠ i in l, ∀ j ≤ n, ∀ x ∈ t,
      ‖_root_.iteratedFDeriv ℝ j (f i) x - _root_.iteratedFDeriv ℝ j g x‖ ≤ δ := by
  have h := (Finset.range (n + 1)).eventually_all.2 fun j hj =>
    (Metric.tendstoUniformlyOn_iff.1 (hlim j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
      δ hδ).mono fun i hi x hx => by
        have hdist := hi x hx
        rw [dist_comm, dist_eq_norm] at hdist
        exact hdist.le
  exact h.mono fun i hi j hj => hi j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

private theorem norm_le_of_cutoff_sub {f g : E → F} {d : CkHolderSpace k α E F}
    (hα : α ≤ 1) (hU : IsOpen U) (hχ : ContDiff ℝ (k + 1 : ℕ) χ) (hχU : tsupport χ ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f U) (hg : ContDiffOn ℝ (k + 1 : ℕ) g U)
    (hd : ⇑d = fun x => χ x • (f x - g x)) {N δ : ℝ≥0}
    (hNb : ∀ j ≤ k + 1, ∀ x, ‖_root_.iteratedFDeriv ℝ j χ x‖ ≤ N)
    (hjets : ∀ j ≤ k + 1, ∀ x ∈ tsupport χ,
      ‖_root_.iteratedFDeriv ℝ j f x - _root_.iteratedFDeriv ℝ j g x‖ ≤ δ) :
    ‖d‖ ≤ ((k : ℝ) + 4) * (2 ^ (k + 1) * N * δ : ℝ≥0) := by
  have hfg := hf.sub hg
  have hds : ContDiff ℝ (k + 1 : ℕ) d := by
    rw [hd]
    exact hfg.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU
  refine norm_le_of_contDiff_of_norm_iteratedFDeriv_le hα hds fun j hj x => ?_
  rw [hd]
  refine (norm_iteratedFDeriv_cutoff_smul_le_of_forall_mem_tsupport hfg hχ hU hχU hj
    (M := δ) (N := N) (fun m hm y hy => ?_) hNb x).trans ?_
  · have hyU := hU.mem_nhds (hχU hy)
    have hm' : (m : WithTop ℕ∞) ≤ k + 1 := by exact_mod_cast hm
    have hsub := iteratedFDeriv_sub_apply ((hf.contDiffAt hyU).of_le hm')
      ((hg.contDiffAt hyU).of_le hm')
    rw [Pi.sub_def] at hsub
    exact (congrArg norm hsub).trans_le (hjets m hm y hy)
  · push_cast
    gcongr
    norm_num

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
  -- Choose exact localized representatives whenever the input has the required regularity.
  obtain ⟨w, hw⟩ := exists_supported_cutoff_of_contDiffOn hα hU hχ hc hχU hs hg
  have hex (i : ι) : ∃ v : supportedCkHolderSubmodule (F := F) k α s,
      ContDiffOn ℝ (k + 1 : ℕ) (f i) U → ∀ x, v.val x = χ x • f i x := by
    by_cases hi : ContDiffOn ℝ (k + 1 : ℕ) (f i) U
    · obtain ⟨v, hv⟩ := exists_supported_cutoff_of_contDiffOn hα hU hχ hc hχU hs hi
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose v hv using hex
  refine ⟨v, w, hf.mono hv, hw, ?_⟩
  -- Convert the uniform jet error to a bound in the supported Hölder norm.
  obtain ⟨N, hN, hNb⟩ := hc.exists_bound_iteratedFDeriv_of_contDiff hχ
  lift N to ℝ≥0 using hN
  let A : ℝ≥0 := 2 ^ (k + 1) * N
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := ((k : ℝ) + 4) * A + 1
  have hC : 0 < C := by positivity
  let δ : ℝ≥0 := (ε / C).toNNReal
  have hδeq : (δ : ℝ) = ε / C := Real.coe_toNNReal _ (div_pos hε hC).le
  have hδ : 0 < (δ : ℝ) := hδeq.symm ▸ div_pos hε hC
  filter_upwards [hf, eventually_norm_iteratedFDeriv_sub_le hδ hlim] with i hi hji
  let d : CkHolderSpace k α E F := (v i).val - w.val
  have hd : ⇑d = fun x => χ x • (f i x - g x) := by
    funext x
    simp only [d, coe_sub, Pi.sub_apply, hv i hi x, hw x, smul_sub]
  have hnorm := norm_le_of_cutoff_sub hα hU hχ hχU hi hg hd hNb hji
  -- Compare the ambient norm estimate with the required subtype distance.
  rw [Subtype.dist_eq, dist_eq_norm]
  refine hnorm.trans_lt ?_
  have hδmul : C * δ = ε := by
    rw [hδeq]
    field_simp
  push_cast
  calc
    _ = (C - 1) * (δ : ℝ) := by dsimp [C, A]; ring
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

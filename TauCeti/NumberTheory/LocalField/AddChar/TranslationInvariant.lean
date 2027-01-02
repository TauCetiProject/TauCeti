/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.SelfDualMeasure
import TauCeti.Analysis.Fourier.Dilation
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.NumberTheory.LocalField.AddChar.Fourier
import TauCeti.NumberTheory.LocalField.AddChar.PontryaginDual
import TauCeti.NumberTheory.LocalField.Lattice
import TauCeti.NumberTheory.LocalField.Topology

/-!
# Translation invariant spaces of test functions on a local field

Let `K` be a nonarchimedean local field. A test function on `K` is a locally constant function with
compact support. This file describes the spaces `M` of test functions that are stable under the
translations `f ↦ f (· + y)`. The Fourier transform turns a translation into a multiplication by a
character, so that the transforms of the elements of `M` form an ideal in the algebra of test
functions. An ideal of this algebra is determined by its zeros.

If `M ≠ 0` is stable under the dilations `f ↦ f (a ·)` for `a ∈ Kˣ` too, the set of common zeros
is stable under `Kˣ` and is not `K`, so it is contained in `{0}`. Since `𝓕 f 0 = ∫ f`, the space `M`
contains all test functions of integral `0`.

## Main results

* `Submodule.mem_of_fourierIntegral_ne_zero_of_translation_invariant`: a test function lies in `M` if the
  Fourier transforms of the elements of `M` have no common zero in the support of its transform.
* `Submodule.mem_of_integral_eq_zero_of_affine_invariant`: a nonzero space of test functions that is stable under
  translations and dilations contains all test functions of integral `0`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for `GL(2)`*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §8. There it is a statement on the
  representations of the mirabolic subgroup of `GL₂(K)`.
-/

public section

open Filter Function MeasureTheory Set Topology ValuativeRel TauCeti

namespace Submodule

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {ψ : AddChar K Circle} {M : Submodule ℂ (K → ℂ)}

open Fourier

/-- Let `M` be a translation invariant space of functions, `f` a test function in `M` and `g` any
test function. Then `g · 𝓕 f` is the Fourier transform of an element of `M`, namely of a linear
combination of translates of `f`. It is the convolution of `f` with the inverse transform of `g`. -/
private theorem exists_mem_fourierIntegral_eq_mul (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (htrans : ∀ f ∈ M, ∀ y, (fun x ↦ f (x + y)) ∈ M) {f g : K → ℂ} (hfM : f ∈ M)
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) (hg : IsLocallyConstant g)
    (hgc : HasCompactSupport g) :
    ∃ h ∈ M, fourierIntegral ψ μ h = g * fourierIntegral ψ μ f := by
  obtain ⟨G, hG, hGc, rfl⟩ := AddChar.exists_fourierIntegral_eq hψ h1 μ hg hgc
  -- A lattice `L` of common periods of `f` and `G`, and `G` as a finite sum over cosets of `L`.
  obtain ⟨L, hL, hper⟩ := Submodule.exists_isFullLattice_forall_periodic (E := K)
    (hf.prodMk hG) (f := fun x ↦ (f x, G x))
    (HasCompactSupport.intro (hfc.isCompact.union hGc.isCompact) fun x hx ↦ by
      rw [mem_union, not_or] at hx
      rw [image_eq_zero_of_notMem_tsupport hx.1, image_eq_zero_of_notMem_tsupport hx.2,
        Prod.mk_zero_zero])
  obtain ⟨s, hs⟩ := Submodule.exists_eq_sum_indicator_sub L
    (fun u hu x ↦ congrArg Prod.snd (hper u hu x)) hGc
  have hmul : Continuous fun p : K × K ↦ LinearMap.mul K K p.1 p.2 := continuous_mul
  have hint (a : K) : Integrable (fun x ↦ f (x + -a)) μ :=
    (hf.comp_continuous (continuous_id.add_const (-a))).continuous.integrable_of_hasCompactSupport
      (hfc.comp_homeomorph (Homeomorph.addRight (-a)))
  refine ⟨∑ a ∈ s, (μ.real L * G a : ℂ) • fun x ↦ f (x + -a),
    M.sum_mem fun a _ ↦ M.smul_mem _ (htrans f hfM (-a)), ?_⟩
  have hLm : MeasurableSet (L.toAddSubgroup : Set K) :=
    (Submodule.IsFullLattice.isCompact L).isClosed.measurableSet
  have hLi (a : K) : Integrable (fun x ↦ (L : Set K).indicator (fun _ ↦ G a) (x - a)) μ :=
    ((integrable_indicator_iff hLm).2 (integrableOn_const
      (Submodule.IsFullLattice.isCompact L).measure_lt_top.ne)).comp_sub_right a
  have hGs : G = ∑ a ∈ s, fun x ↦ (L : Set K).indicator (fun _ ↦ G a) (x - a) :=
    funext fun x ↦ by rw [hs x, Finset.sum_apply]
  conv_rhs => rw [hGs]
  simp only [fourierIntegral_eq_vectorFourierIntegral]
  rw [VectorFourier.fourierIntegral_finsetSum hψ hmul s fun a _ ↦ (hint a).smul _,
    VectorFourier.fourierIntegral_finsetSum hψ hmul s fun a _ ↦ hLi a, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ funext fun ξ ↦ ?_
  have htr := congrFun (VectorFourier.fourierIntegral_comp_add_right ψ μ (LinearMap.mul K K) f
    (-a)) ξ
  have hind := congrFun (VectorFourier.fourierIntegral_indicator_addSubgroup_comp_sub_right ψ μ
    (LinearMap.mul K K) hLm (G a) a) ξ
  rw [VectorFourier.fourierIntegral_const_smul, Pi.smul_apply, Pi.mul_apply]
  refine (congrArg _ htr).trans (Eq.trans ?_ (congrArg (· * _) hind).symm)
  by_cases hξ : ξ ∈ L.toAddSubgroup.characterAnnihilator ψ (LinearMap.mul K K)
  · rw [indicator_of_mem hξ]
    simp [Circle.smul_def]
    ring
  · rw [notMem_support.1 fun h ↦ hξ (VectorFourier.support_fourierIntegral_subset ψ μ _
      (fun u hu x ↦ congrArg Prod.fst (hper u hu x)) h)]
    simp

/-- Haar measures differ by a factor, so whether a Fourier transform vanishes at a point does not
depend on the Haar measure. -/
private theorem fourierIntegral_ne_zero_of_ne_zero (μ ν : Measure K) [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] {f : K → ℂ} {ξ : K} (h : fourierIntegral ψ μ f ξ ≠ 0) :
    fourierIntegral ψ ν f ξ ≠ 0 := by
  rw [Measure.isAddLeftInvariant_eq_smul μ ν] at h
  refine fun h0 ↦ h ?_
  rw [fourierIntegral_def] at h0
  rw [fourierIntegral_def, integral_smul_nnreal_measure, h0, smul_zero]

/-- The Fourier transform is injective on test functions, by Fourier inversion. -/
private theorem eq_of_fourierIntegral_eq (hψ : Continuous ψ) (h1 : ψ ≠ 1) {f g : K → ℂ}
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) (hg : IsLocallyConstant g)
    (hgc : HasCompactSupport g)
    (h : fourierIntegral ψ ψ.selfDualMeasure f = fourierIntegral ψ ψ.selfDualMeasure g) :
    f = g := funext fun x ↦ by
  rw [← neg_neg x, ← AddChar.fourierIntegral_fourierIntegral_selfDualMeasure hψ h1 hf hfc, h,
    AddChar.fourierIntegral_fourierIntegral_selfDualMeasure hψ h1 hg hgc]

/-- The set `W` of frequencies is filled by `M`: every test function supported in `W` is the Fourier
transform of an element of `M`. -/
private def IsFilled (ψ : AddChar K Circle) (M : Submodule ℂ (K → ℂ)) (W : Set K) : Prop :=
  ∀ g : K → ℂ, IsLocallyConstant g → HasCompactSupport g → support g ⊆ W →
    ∃ h ∈ M, fourierIntegral ψ ψ.selfDualMeasure h = g

private theorem IsFilled.union (hψ : Continuous ψ)
    (hM : ∀ f ∈ M, IsLocallyConstant f ∧ HasCompactSupport f) {W W' : Set K}
    (hW : IsFilled ψ M W) (hWc : IsClopen W) (hW' : IsFilled ψ M W') :
    IsFilled ψ M (W ∪ W') := by
  intro g hg hgc hgW
  -- Cut `g` into its restrictions to `W` and to the complement of `W`.
  have hcut {U : Set K} (hU : IsClopen U) : IsLocallyConstant (U.indicator g) ∧
      HasCompactSupport (U.indicator g) :=
    ⟨(LocallyConstant.indicator ⟨g, hg⟩ hU).isLocallyConstant,
      hgc.mono (by rw [support_indicator]; exact inter_subset_right)⟩
  obtain ⟨h, hh, hhg⟩ := hW _ (hcut hWc).1 (hcut hWc).2 support_indicator_subset
  obtain ⟨h', hh', hhg'⟩ := hW' _ (hcut hWc.compl).1 (hcut hWc.compl).2 (by
    rw [support_indicator]
    exact fun x hx ↦ (hgW hx.2).resolve_left hx.1)
  refine ⟨h + h', M.add_mem hh hh', ?_⟩
  have hi {h : K → ℂ} (hh : h ∈ M) : Integrable h ψ.selfDualMeasure :=
    (hM h hh).1.continuous.integrable_of_hasCompactSupport (hM h hh).2
  simp only [fourierIntegral_eq_vectorFourierIntegral] at hhg hhg' ⊢
  rw [VectorFourier.fourierIntegral_add hψ continuous_mul (hi hh) (hi hh'), hhg, hhg',
    indicator_self_add_compl]

/-- If the transform `F` of some `g₀` in `M` does not vanish at `ξ`, then the fibre of `F` through
`ξ` is filled: for `c = F ξ`, a test function `g` supported there is `(c⁻¹ g) F`. -/
private theorem isFilled_fiber (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hM : ∀ f ∈ M, IsLocallyConstant f ∧ HasCompactSupport f)
    (htrans : ∀ f ∈ M, ∀ y, (fun x ↦ f (x + y)) ∈ M) {g₀ : K → ℂ} (hg₀ : g₀ ∈ M) {ξ : K}
    (hc : fourierIntegral ψ ψ.selfDualMeasure g₀ ξ ≠ 0) :
    IsFilled ψ M {x | fourierIntegral ψ ψ.selfDualMeasure g₀ x =
      fourierIntegral ψ ψ.selfDualMeasure g₀ ξ} := by
  intro g hg hgc hgW
  obtain ⟨h, hh, hhg⟩ := exists_mem_fourierIntegral_eq_mul hψ h1 ψ.selfDualMeasure htrans hg₀
    (hM g₀ hg₀).1 (hM g₀ hg₀).2 (g := (fourierIntegral ψ ψ.selfDualMeasure g₀ ξ)⁻¹ • g)
    (hg.comp _) (hgc.smul_left (f := fun _ ↦ _))
  refine ⟨h, hh, hhg.trans (funext fun x ↦ ?_)⟩
  by_cases hx : g x = 0
  · simp [hx]
  · have hxξ : fourierIntegral ψ ψ.selfDualMeasure g₀ x =
      fourierIntegral ψ ψ.selfDualMeasure g₀ ξ := hgW hx
    rw [Pi.mul_apply, Pi.smul_apply, hxξ, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hc, one_mul]

variable (M) in
/-- **Spectral synthesis for test functions.** Let `M` be a translation invariant space of locally
constant functions with compact support on a local field. Such a function `f` lies in `M` if at
every point where the Fourier transform of `f` does not vanish, the transform of some element of `M`
does not vanish. The transforms are taken for any Haar measure. -/
theorem mem_of_fourierIntegral_ne_zero_of_translation_invariant (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hM : ∀ f ∈ M, IsLocallyConstant f ∧ HasCompactSupport f)
    (htrans : ∀ f ∈ M, ∀ y, (fun x ↦ f (x + y)) ∈ M) {f : K → ℂ} (hf : IsLocallyConstant f)
    (hfc : HasCompactSupport f) (μ : Measure K) [μ.IsAddHaarMeasure]
    (h : ∀ ξ, fourierIntegral ψ μ f ξ ≠ 0 → ∃ g ∈ M, fourierIntegral ψ μ g ξ ≠ 0) : f ∈ M := by
  have hlc {g : K → ℂ} (hg : HasCompactSupport g) :=
    AddChar.isLocallyConstant_fourierIntegral hψ ψ.selfDualMeasure hg
  have hcs := AddChar.hasCompactSupport_fourierIntegral h1 ψ.selfDualMeasure hf hfc
  -- By compactness some clopen set that contains the support of the transform of `f` is filled.
  obtain ⟨W, -, hsW, hW⟩ : ∃ W : Set K, IsClopen W ∧
      tsupport (fourierIntegral ψ ψ.selfDualMeasure f) ⊆ W ∧ IsFilled ψ M W := by
    refine hcs.isCompact.induction_on
      (p := fun s ↦ ∃ W : Set K, IsClopen W ∧ s ⊆ W ∧ IsFilled ψ M W)
      ⟨∅, isClopen_empty, subset_rfl, fun g _ _ hg ↦ ⟨0, M.zero_mem, ?_⟩⟩
      (fun s t hst ⟨W, hW, htW, h⟩ ↦ ⟨W, hW, hst.trans htW, h⟩)
      (fun s t ⟨W, hWc, hsW, hW⟩ ⟨W', hWc', htW', hW'⟩ ↦
        ⟨W ∪ W', hWc.union hWc', union_subset_union hsW htW', hW.union hψ hM hWc hW'⟩)
      fun ξ hξ ↦ ?_
    · rw [support_eq_empty_iff.1 (subset_empty_iff.1 hg)]
      ext ξ
      simp [fourierIntegral_def]
    · obtain ⟨g₀, hg₀, hc⟩ := h ξ (fourierIntegral_ne_zero_of_ne_zero ψ.selfDualMeasure μ
        ((LocallyConstant.tsupport_eq_support ⟨_, hlc hfc⟩).subset hξ))
      replace hc := fourierIntegral_ne_zero_of_ne_zero μ ψ.selfDualMeasure hc
      have hg₀c := hlc (hM g₀ hg₀).2
      exact ⟨_, mem_nhdsWithin_of_mem_nhds ((hg₀c.isOpen_fiber _).mem_nhds rfl), _,
        hg₀c.isClopen_fiber _, subset_rfl, isFilled_fiber hψ h1 hM htrans hg₀ hc⟩
  obtain ⟨g, hg, hgf⟩ := hW _ (hlc hfc) hcs ((subset_tsupport _).trans hsW)
  exact eq_of_fourierIntegral_eq hψ h1 (hM g hg).1 (hM g hg).2 hf hfc hgf ▸ hg

variable (M) in
/-- **Functions of integral zero lie in every affine invariant space of test functions.** Let `M` be
a nonzero space of locally constant functions with compact support on a local field `K` that is
stable under translations and under dilations by `Kˣ`. Then `M` contains every such function of
integral `0`. So `M` is either the space of all test functions or that of the test functions of
integral `0`. -/
theorem mem_of_integral_eq_zero_of_affine_invariant (hM : ∀ f ∈ M, IsLocallyConstant f ∧ HasCompactSupport f)
    (htrans : ∀ f ∈ M, ∀ y, (fun x ↦ f (x + y)) ∈ M)
    (hdil : ∀ f ∈ M, ∀ a : Kˣ, (fun x ↦ f (a * x)) ∈ M) (hne : M ≠ ⊥) (μ : Measure K)
    [μ.IsAddHaarMeasure] {f : K → ℂ} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f)
    (h0 : ∫ x, f x ∂μ = 0) : f ∈ M := by
  obtain ⟨ψ, hψ, h1⟩ := AddChar.exists_continuous_ne_one K
  refine M.mem_of_fourierIntegral_ne_zero_of_translation_invariant hψ h1 hM htrans hf hfc μ
    fun ξ hξ ↦ ?_
  -- The transform of `f` vanishes at `0`, so `ξ ≠ 0`.
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp [fourierIntegral_def, h0] at hξ
  -- The transform of a nonzero `g` in `M` does not vanish at some `η ≠ 0`.
  obtain ⟨g, hg, hg0⟩ := M.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hgl, hgc⟩ := hM g hg
  obtain ⟨η, hη0, hη⟩ : ∃ η ≠ 0, fourierIntegral ψ μ g η ≠ 0 := by
    by_contra! hzero
    have hF : fourierIntegral ψ ψ.selfDualMeasure g = 0 :=
      Continuous.ext_on (dense_compl_singleton 0)
        (AddChar.isLocallyConstant_fourierIntegral hψ _ hgc).continuous continuous_zero
          fun η hη ↦ not_not.1 fun h ↦ fourierIntegral_ne_zero_of_ne_zero _ μ h (hzero η hη)
    refine hg0 (eq_of_fourierIntegral_eq hψ h1 hgl hgc .zero .zero (hF.trans (funext fun ξ ↦ ?_)))
    simp [fourierIntegral_def]
  -- A dilation moves `η` to `ξ`.
  refine ⟨_, hdil g hg (Units.mk0 (ξ * η⁻¹) (mul_ne_zero hξ0 (inv_ne_zero hη0))), ?_⟩
  have hdil' := Fourier.fourierIntegral_comp_mul_right ψ μ g
    (Units.mk0 (ξ * η⁻¹) (mul_ne_zero hξ0 (inv_ne_zero hη0))) ξ
  simp only [mul_comm _ (((Units.mk0 _ _ : Kˣ)) : K)] at hdil'
  rw [hdil']
  refine smul_ne_zero (inv_ne_zero (NNReal.coe_ne_zero.2 (distribHaarChar_pos).ne')) ?_
  rwa [Units.val_inv_eq_inv_val, Units.val_mk0, mul_inv, inv_inv, mul_inv_cancel_left₀ hξ0]

end Submodule

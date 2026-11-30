/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Topology.Order.Compact

/-!
# Regular values, critical bands and collars

This file collects helper lemmas about regular values and critical points on bands `f ⁻¹' s` and
`f ⁻¹' [a, b]` building on `TauCeti.Geometry.Manifold.Morse.CriticalPoints.Basic`:

* `TauCeti.isRegularValue_iff_notMem_image_criticalPoints_inter_preimage`,
  `TauCeti.isRegularValue_of_mem_of_ne` and
  `TauCeti.apply_eq_of_mem_criticalPoints_inter_preimage`: regular values and critical values on
  a band or preimage.
* `TauCeti.mfderiv_ne_zero_of_isEmpty`: a band whose critical points lie in the range of a map
  from an empty type has nowhere-vanishing manifold derivative.
* `TauCeti.exists_mem_Ioc_forall_notMem_criticalPoints`,
  `TauCeti.exists_mem_Ioc_isCompact_forall_mfderiv_ne_zero` and
  `TauCeti.exists_mem_Icc_isCompact_forall_mfderiv_ne_zero`: a compact band starting at a regular
  value begins with a compact collar free of critical points, in both strict (`a < b`) and
  possibly degenerate (`a ≤ b`) forms.
* `TauCeti.mfderiv_ne_zero_of_notMem_Icc`,
  `TauCeti.isCompact_and_mfderiv_ne_zero_of_notMem_Icc`,
  `TauCeti.isCompact_and_mfderiv_ne_zero_subBand_collars` and
  `TauCeti.isCompact_and_mfderiv_ne_zero_lowerCollar`: compactness and critical-point freeness of
  sub-bands, two-sided subband collars, and common lower collars around an isolated critical value.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}

/-- A scalar value `d ∈ s` is regular for `f` exactly when it is not a critical value of `f` on
`f ⁻¹' s`. -/
theorem isRegularValue_iff_notMem_image_criticalPoints_inter_preimage {s : Set ℝ} {d : ℝ}
    (hd : d ∈ s) :
    IsRegularValue I 𝓘(ℝ) f d ↔ d ∉ f '' (criticalPoints I f ∩ f ⁻¹' s) := by
  rw [isRegularValue_iff_notMem_image_criticalPoints]
  refine not_congr ⟨fun ⟨x, hx, hxd⟩ ↦ ?_, fun ⟨x, ⟨hx, _⟩, hxd⟩ ↦ ⟨x, hx, hxd⟩⟩
  have hxs : f x ∈ s := by rw [hxd]; exact hd
  exact ⟨x, ⟨hx, hxs⟩, hxd⟩

/-- A scalar value `d ∈ s` other than `c` is regular for `f` whenever every critical point of `f`
in `f ⁻¹' s` lies on the level `c`. -/
theorem isRegularValue_of_mem_of_ne {s : Set ℝ} {c d : ℝ} (hd : d ∈ s) (hdc : d ≠ c)
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ s → f x = c) :
    IsRegularValue I 𝓘(ℝ) f d :=
  (isRegularValue_iff_notMem_image_criticalPoints_inter_preimage hd).2
    fun ⟨x, ⟨hx, hfx⟩, hxd⟩ ↦ hdc (hxd.symm.trans (hcrit x hx hfx))

/-- If `f` takes the constant value `c` on the range of `g` and every critical point of `f` in
`f ⁻¹' s` lies in the range of `g`, then `f x = c` at every critical point `x` with `f x ∈ s`. -/
theorem apply_eq_of_mem_criticalPoints_inter_preimage {S : Type*} {g : S → M} {s : Set ℝ} {c : ℝ}
    (hc : ∀ s, f (g s) = c) (hcrit : criticalPoints I f ∩ f ⁻¹' s ⊆ range g) :
    ∀ x ∈ criticalPoints I f, f x ∈ s → f x = c := fun x hx hfx ↦ by
  obtain ⟨s₀, rfl⟩ := hcrit ⟨hx, hfx⟩
  exact hc s₀

/-- If all critical points of `f` in the band `f⁻¹[a, b]` lie in the image of a map from an empty
type `S`, then `f` has nonzero manifold derivative throughout the band. -/
theorem mfderiv_ne_zero_of_isEmpty {S : Type*} [IsEmpty S] {i : S → M} {a b : ℝ}
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ range i) (x : M) (hax : a ≤ f x)
    (hxb : f x ≤ b) : mfderiv I 𝓘(ℝ) f x ≠ 0 := fun hx ↦
  isEmptyElim (hcrit ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 hx, hax, hxb⟩).choose

/-- **A regular value has a collar without critical points above it.** If `f` is `C¹`, `a < b`,
the band `f⁻¹[a, b]` is compact and `a` is a regular value of `f`, then for some `a' ∈ (a, b]` the
band `f⁻¹[a, a']` contains no critical point of `f`. -/
theorem exists_mem_Ioc_forall_notMem_criticalPoints [IsManifold I 1 M]
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {a b : ℝ} (hab : a < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) :
    ∃ a' ∈ Ioc a b, ∀ x ∈ criticalPoints I f, f x ∉ Icc a a' := by
  rw [isRegularValue_iff_notMem_image_criticalPoints] at ha
  have hS : IsCompact (criticalPoints I f ∩ f ⁻¹' Icc a b) :=
    hcompact.inter_left (isClosed_criticalPoints hf)
  rcases (criticalPoints I f ∩ f ⁻¹' Icc a b).eq_empty_or_nonempty with hS₀ | hSne
  · exact ⟨b, ⟨hab, le_rfl⟩, fun x hx hxab ↦ hS₀.subset ⟨hx, hxab⟩⟩
  -- Stop halfway to the lowest critical value of the band, which lies strictly above `a`.
  obtain ⟨p, ⟨hp, hpab⟩, hpmin⟩ := hS.exists_isMinOn hSne hf.continuous.continuousOn
  have hap : a < f p := hpab.1.lt_of_ne fun h ↦ ha ⟨p, hp, h.symm⟩
  refine ⟨(a + f p) / 2, ⟨by linarith, by linarith [hpab.2]⟩, fun x hx hxa ↦ ?_⟩
  have hpx := isMinOn_iff.1 hpmin x ⟨hx, hxa.1, by linarith [hxa.2, hpab.2]⟩
  linarith [hxa.2]

/-- **A regular value has a compact collar without critical points above it.** If `f` is `C¹`,
`a < b`, the band `f⁻¹[a, b]` is compact and `a` is a regular value of `f`, then for some
`a' ∈ (a, b]` the band `f⁻¹[a, a']` is compact and `f` has nonzero derivative on it. This is the
form of `TauCeti.exists_mem_Ioc_forall_notMem_criticalPoints` consumed by the gradient-like flow. -/
theorem exists_mem_Ioc_isCompact_forall_mfderiv_ne_zero [IsManifold I 1 M]
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {a b : ℝ} (hab : a < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) :
    ∃ a' ∈ Ioc a b, IsCompact (f ⁻¹' Icc a a') ∧
      ∀ x, a ≤ f x → f x ≤ a' → mfderiv I 𝓘(ℝ) f x ≠ 0 := by
  obtain ⟨a', ha', h⟩ := exists_mem_Ioc_forall_notMem_criticalPoints hf hab hcompact ha
  exact ⟨a', ha', hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
    (preimage_mono (Icc_subset_Icc_right ha'.2)), fun x hxa hxb h0 ↦
      h x (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0) ⟨hxa, hxb⟩⟩

/-- **A regular value has a compact collar without critical points above it, allowing a degenerate
band.** If `f` is `C¹`, `a ≤ b`, the band `f⁻¹[a, b]` is compact and `a` is a regular value of `f`,
then for some `a' ∈ [a, b]` (with `a < a'` whenever `a < b`, or `a' = b`) the band `f⁻¹[a, a']` is
compact and `f` has nonzero derivative on it. -/
theorem exists_mem_Icc_isCompact_forall_mfderiv_ne_zero [IsManifold I 1 M]
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) :
    ∃ a' ∈ Icc a b, (a < a' ∨ a' = b) ∧ IsCompact (f ⁻¹' Icc a a') ∧
      ∀ x, a ≤ f x → f x ≤ a' → mfderiv I 𝓘(ℝ) f x ≠ 0 := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, Or.inr rfl, hcompact, fun x h₁ h₂ hx ↦
      isRegularPoint_iff_notMem_criticalPoints.1 (ha.isRegularPoint (le_antisymm h₂ h₁))
        (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx)⟩
  · obtain ⟨a', ha', hc, h⟩ := exists_mem_Ioc_isCompact_forall_mfderiv_ne_zero hf hlt hcompact ha
    exact ⟨a', ⟨ha'.1.le, ha'.2⟩, Or.inl ha'.1, hc, h⟩

/-- If every critical point of `f` in the band `f⁻¹[a, b]` lies on the level `c`, then a sub-band
`f⁻¹[a₁, b₁]` missing the level `c` contains no critical point. -/
theorem mfderiv_ne_zero_of_notMem_Icc {a b c : ℝ}
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) {a₁ b₁ : ℝ} (ha₁ : a ≤ a₁)
    (hb₁ : b₁ ≤ b) (hc : c ∉ Icc a₁ b₁) (x : M) (h₁ : a₁ ≤ f x) (h₂ : f x ≤ b₁) :
    mfderiv I 𝓘(ℝ) f x ≠ 0 := fun h₀ ↦ hc <| by
  rw [← hcrit x (mem_criticalPoints_iff_mfderiv_eq_zero.2 h₀) ⟨ha₁.trans h₁, h₂.trans hb₁⟩]
  exact ⟨h₁, h₂⟩

/-- If `f` is continuous, the band `f⁻¹[a, b]` is compact and every critical point of `f` in
`f⁻¹[a, b]` lies on the level `c`, then any sub-band `f⁻¹[a₁, b₁]` missing `c` is compact and free
of critical points. -/
theorem isCompact_and_mfderiv_ne_zero_of_notMem_Icc (hfc : Continuous f) {a b c : ℝ}
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c)
    {a₁ b₁ : ℝ} (ha₁ : a ≤ a₁) (hb₁ : b₁ ≤ b) (hc : c ∉ Icc a₁ b₁) :
    IsCompact (f ⁻¹' Icc a₁ b₁) ∧ ∀ x, a₁ ≤ f x → f x ≤ b₁ → mfderiv I 𝓘(ℝ) f x ≠ 0 :=
  ⟨isCompact_preimage_Icc_of_subset hfc hcompact ha₁ hb₁,
    mfderiv_ne_zero_of_notMem_Icc hcrit ha₁ hb₁ hc⟩

/-- For a compact band `f⁻¹[s, t]` around an isolated critical value `c`, the lower and upper
collars `f⁻¹[s, u]` and `f⁻¹[v, t]` around a subband `[u, v]` (`u < c < v`) are compact and free
of critical points. -/
lemma isCompact_and_mfderiv_ne_zero_subBand_collars (hfc : Continuous f)
    {c s t u v : ℝ} (hsc : s < c) (hct : c < t) (huc : u < c) (hcv : c < v)
    (hcompact : IsCompact (f ⁻¹' Icc s t))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc s t → f x = c) :
    IsCompact (f ⁻¹' Icc s u) ∧ IsCompact (f ⁻¹' Icc v t) ∧
      (∀ x, s ≤ f x → f x ≤ u → mfderiv I 𝓘(ℝ) f x ≠ 0) ∧
      (∀ x, v ≤ f x → f x ≤ t → mfderiv I 𝓘(ℝ) f x ≠ 0) :=
  have h₁ := isCompact_and_mfderiv_ne_zero_of_notMem_Icc hfc hcompact hcrit le_rfl
    (huc.trans hct).le fun h ↦ huc.not_ge h.2
  have h₂ := isCompact_and_mfderiv_ne_zero_of_notMem_Icc hfc hcompact hcrit (hsc.trans hcv).le
    le_rfl fun h ↦ hcv.not_ge h.1
  ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩

/-- For three compact bands around an isolated critical value `c`, the common lower collar
`[min (min s₁ s₂) s₃, s₀]` up to any `s₀ < c` lies in whichever band achieves the minimum lower
endpoint, so it is compact and free of critical points. -/
lemma isCompact_and_mfderiv_ne_zero_lowerCollar (hfc : Continuous f)
    {c s₁ t₁ s₂ t₂ s₃ t₃ s₀ : ℝ} (hct₁ : c < t₁) (hct₂ : c < t₂) (hct₃ : c < t₃)
    (hs₀c : s₀ < c)
    (hcompact₁ : IsCompact (f ⁻¹' Icc s₁ t₁)) (hcompact₂ : IsCompact (f ⁻¹' Icc s₂ t₂))
    (hcompact₃ : IsCompact (f ⁻¹' Icc s₃ t₃))
    (hcrit₁ : ∀ x ∈ criticalPoints I f, f x ∈ Icc s₁ t₁ → f x = c)
    (hcrit₂ : ∀ x ∈ criticalPoints I f, f x ∈ Icc s₂ t₂ → f x = c)
    (hcrit₃ : ∀ x ∈ criticalPoints I f, f x ∈ Icc s₃ t₃ → f x = c) :
    IsCompact (f ⁻¹' Icc (min (min s₁ s₂) s₃) s₀) ∧
      ∀ x, min (min s₁ s₂) s₃ ≤ f x → f x ≤ s₀ → mfderiv I 𝓘(ℝ) f x ≠ 0 := by
  have of_band {s t : ℝ} (hs : s ≤ min (min s₁ s₂) s₃) (hct : c < t)
      (hc : IsCompact (f ⁻¹' Icc s t))
      (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc s t → f x = c) :
      IsCompact (f ⁻¹' Icc (min (min s₁ s₂) s₃) s₀) ∧
        ∀ x, min (min s₁ s₂) s₃ ≤ f x → f x ≤ s₀ → mfderiv I 𝓘(ℝ) f x ≠ 0 :=
    isCompact_and_mfderiv_ne_zero_of_notMem_Icc hfc hc hcrit hs (hs₀c.trans hct).le
      fun hx ↦ hs₀c.not_ge hx.2
  rcases min_choice (min s₁ s₂) s₃ with h | h
  · rcases min_choice s₁ s₂ with h' | h'
    · exact of_band (h.trans h').ge hct₁ hcompact₁ hcrit₁
    · exact of_band (h.trans h').ge hct₂ hcompact₂ hcrit₂
  · exact of_band h.ge hct₃ hcompact₃ hcrit₃

end TauCeti

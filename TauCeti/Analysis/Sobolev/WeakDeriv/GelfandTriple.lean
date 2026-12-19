/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ExtendFrom
import TauCeti.Analysis.Normed.Group.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.MeasureTheory.Integral.Bochner.Oscillation

/-!
# Time-dependent functions in a Gelfand triple are continuous into the pivot space

Let `V ↪ H ↪ V*` be a Gelfand triple, given by a continuous linear map `ι : V →L[ℝ] H` into a
real Hilbert space `H` (`ContinuousLinearMap.gelfandDual`). Let `u ∈ L²(a, b; V)`, and suppose
that `u`, viewed in `V*` through `V → H → V*`, has a weak time derivative `u' ∈ L²(a, b; V*)`.
Neither `u` nor `ι ∘ u` is assumed to have any continuity in time. This file proves:

* `ι ∘ u` agrees almost everywhere on `(a, b)` with a function `w : ℝ → H` continuous on
  `[a, b]` (`TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual`);
* every such `w` satisfies the **energy identity**
  `‖w t‖² - ‖w s‖² = 2 ∫ₛᵗ u'(r)(u r) dr` for all `s, t ∈ [a, b]`
  (`TauCeti.HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_of_gelfandDual`);
* two such functions satisfy the mixed integration-by-parts formula
  (`TauCeti.HasWeakLineDerivOn.inner_sub_inner_eq_integral_of_gelfandDual`);
* and the bound `‖w t‖² ≤ ⨍_{(a, b)} ‖ι u‖² + 2 ∫_{(a, b)} |u'(u)|`, which controls
  `sup_t ‖w t‖` by the norms of `u` in `L²(a, b; V)` and of `u'` in `L²(a, b; V*)`
  (`TauCeti.HasWeakLineDerivOn.norm_sq_le_of_gelfandDual`).

The first two hold more generally for a weak time derivative `d + g` with `d ∈ L²(a, b; V*)` and
`g ∈ L¹(a, b; H)`, with the energy identity `‖w t‖² - ‖w s‖² = 2 ∫ₛᵗ (d(u) + ⟪g, w⟫)`:
`TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual_add` and
`TauCeti.HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_of_gelfandDual_add`. Here `g` need not lie in
`L²(a, b; V*)`, and `⟪g, ι u⟫` is integrable only because `ι u` is bounded
(`TauCeti.HasWeakLineDerivOn.exists_ae_norm_le_of_gelfandDual_add`). To prove this bound,
differentiate `N = √(1 + ‖ι u‖²)` instead of `‖ι u‖²`. Its weak derivative `N⁻¹ (d(u) + ⟪g, ι u⟫)`
is integrable without any bound on `ι u`
(`TauCeti.HasWeakLineDerivOn.sqrt_one_add_norm_sq_of_gelfandDual_add`), so `N` is bounded. Squaring
`N` gives the weak derivative of `‖ι u‖²`
(`TauCeti.HasWeakLineDerivOn.norm_sq_of_gelfandDual_add`). The space `V` is any Banach space, and
the range of `ι` need not be dense.

The results stated for a derivative in `L²(a, b; V*)` are the analytic content of the embedding
`L²(a, b; V) ∩ H¹(a, b; V*) ↪ C([a, b]; H)`: a continuous representative exists, and its supremum
norm is controlled by the norms of `u` and `u'`. They are stated for pointwise representatives `u`,
`u'`; packaging the domain as a normed space and the representative as a bounded linear map is not
done here.

This is the setting of linear parabolic equations: a weak solution of `u' + A u = f` lies in
`L²(0, T; H¹₀(Ω))` with `u' ∈ L²(0, T; H⁻¹(Ω))`, so it has a representative in
`C([0, T]; L²(Ω))`, which gives meaning to the initial condition `u(0) = u₀`, and its energy
identity yields uniqueness.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.9.2, Theorem 3.
* E. Zeidler, *Nonlinear Functional Analysis and its Applications II/A*, Chapter 23.
-/

public section

open MeasureTheory Filter Set Metric intervalIntegral
open scoped Interval Topology InnerProductSpace

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {a b : ℝ} {u : ℝ → V}
  {u' : ℝ → StrongDual ℝ V}

/-- **The oscillation estimate.** Suppose that at `s` and `s'` the functions `‖ι u‖²` and
`ι.gelfandDual ∘ ι ∘ u` agree with primitives of `2 u'(u)` and `u'` based at `t₀ ∈ (a, b)`, and that
`|2 u'(u - u s')| ≤ G + 2 ‖u s'‖²` almost everywhere. If `s, s'` lie in an interval
`(α, β) ⊆ (a, b)`, then `‖ι u s - ι u s'‖² ≤ ∫_{(α, β)} G + 2 (β - α) ‖u s'‖²`. -/
private theorem norm_sub_sq_le {t₀ c₁ α β s s' : ℝ} {c₂ : StrongDual ℝ V} {G : ℝ → ℝ}
    (hp : IntegrableOn (fun r ↦ u' r (u r)) (Ioo a b)) (hu'i : IntegrableOn u' (Ioo a b))
    (hG : IntegrableOn G (Ioo a b))
    (hdom : ∀ᵐ r ∂volume.restrict (Ioo a b),
      ‖2 * u' r (u r) - 2 * u' r (u s')‖ ≤ G r + 2 * ‖u s'‖ ^ 2)
    (hJ : Ioo α β ⊆ Ioo a b) (ht₀ : t₀ ∈ Ioo a b) (hs : s ∈ Ioo α β) (hs' : s' ∈ Ioo α β)
    (hs₁ : ‖ι (u s)‖ ^ 2 = c₁ + ∫ r in t₀..s, 2 * u' r (u r))
    (hs₂ : ι.gelfandDual (ι (u s)) = c₂ + ∫ r in t₀..s, u' r)
    (hs'₁ : ‖ι (u s')‖ ^ 2 = c₁ + ∫ r in t₀..s', 2 * u' r (u r))
    (hs'₂ : ι.gelfandDual (ι (u s')) = c₂ + ∫ r in t₀..s', u' r) :
    ‖ι (u s) - ι (u s')‖ ^ 2 ≤
      (∫ r in Ioo α β, G r) + 2 * (β - α) * ‖u s'‖ ^ 2 := by
  have hsub {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : uIcc x y ⊆ Ioo a b :=
    ordConnected_Ioo.uIcc_subset hx hy
  have hp2 : IntegrableOn (fun r ↦ 2 * u' r (u r)) (Ioo a b) := hp.const_mul 2
  have hc : IntegrableOn (fun r ↦ 2 * u' r (u s')) (Ioo a b) :=
    ((ContinuousLinearMap.apply ℝ ℝ (u s')).integrable_comp hu'i).const_mul 2
  -- Expanding the square, `‖ι u s - ι u s'‖² = ∫_{s'}^{s} 2 u'(r)(u r - u s') dr`.
  have key : ‖ι (u s) - ι (u s')‖ ^ 2 = ∫ r in s'..s, (2 * u' r (u r) - 2 * u' r (u s')) := by
    have e₁ : ‖ι (u s)‖ ^ 2 - ‖ι (u s')‖ ^ 2 = ∫ r in s'..s, 2 * u' r (u r) := by
      rw [hs₁, hs'₁, add_sub_add_left_eq_sub, integral_interval_sub_left
        ((hp2.mono_set (hsub ht₀ (hJ hs))).intervalIntegrable)
        ((hp2.mono_set (hsub ht₀ (hJ hs'))).intervalIntegrable)]
    have e₂ : ⟪ι (u s), ι (u s')⟫_ℝ - ‖ι (u s')‖ ^ 2 = ∫ r in s'..s, u' r (u s') := by
      rw [← real_inner_self_eq_norm_sq, ← ι.gelfandDual_apply, ← ι.gelfandDual_apply, hs₂, hs'₂,
        ← sub_apply, add_sub_add_left_eq_sub, integral_interval_sub_left
          ((hu'i.mono_set (hsub ht₀ (hJ hs))).intervalIntegrable)
          ((hu'i.mono_set (hsub ht₀ (hJ hs'))).intervalIntegrable),
        ContinuousLinearMap.intervalIntegral_apply (φ := u')
          ((hu'i.mono_set (hsub (hJ hs') (hJ hs))).intervalIntegrable)]
    rw [norm_sub_sq_real, intervalIntegral.integral_sub
      ((hp2.mono_set (hsub (hJ hs') (hJ hs))).intervalIntegrable)
      ((hc.mono_set (hsub (hJ hs') (hJ hs))).intervalIntegrable), ← e₁,
      intervalIntegral.integral_const_mul, ← e₂]
    ring
  have hαβ : α ≤ β := (hs.1.trans hs.2).le
  have hG' : IntegrableOn (fun r ↦ G r + 2 * ‖u s'‖ ^ 2) (Ioo α β) :=
    (hG.mono_set hJ).add (integrableOn_const measure_Ioo_lt_top.ne)
  have hdom' := ae_restrict_of_ae_restrict_of_subset hJ hdom
  have hΙ : Ι s' s ⊆ Ioo α β := uIoc_subset_uIcc.trans (ordConnected_Ioo.uIcc_subset hs' hs)
  calc ‖ι (u s) - ι (u s')‖ ^ 2
      ≤ ‖∫ r in s'..s, (2 * u' r (u r) - 2 * u' r (u s'))‖ := key.le.trans (le_abs_self _)
    _ ≤ ∫ r in Ι s' s, ‖2 * u' r (u r) - 2 * u' r (u s')‖ := norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ r in Ι s' s, (G r + 2 * ‖u s'‖ ^ 2) :=
        setIntegral_mono_ae_restrict (((hp2.sub hc).mono_set (hΙ.trans hJ)).norm)
          (hG'.mono_set hΙ) (ae_restrict_of_ae_restrict_of_subset hΙ hdom')
    _ ≤ ∫ r in Ioo α β, (G r + 2 * ‖u s'‖ ^ 2) :=
        setIntegral_mono_set hG' (hdom'.mono fun r hr ↦ (norm_nonneg _).trans hr)
          (Eventually.of_forall hΙ)
    _ = (∫ r in Ioo α β, G r) + 2 * (β - α) * ‖u s'‖ ^ 2 := by
        rw [integral_add (hG.mono_set hJ) (integrableOn_const measure_Ioo_lt_top.ne),
          setIntegral_const, Real.volume_real_Ioo_of_le hαβ, smul_eq_mul]
        ring

/-- **Choice of a good point on a subinterval.** Suppose `‖ι u‖²` and `ι.gelfandDual ∘ ι ∘ u` agree
with primitives of `2 u'(u)` and `u'` based at `t₀ ∈ (a, b)` at every point of `(a, b)` outside a
null set `N`, and that `|2 u'(u - u s')| ≤ G + 2 ‖u s'‖²` almost everywhere for each point `s'` of
`(a, b) \ N`. On a subinterval `(α, β) ⊆ (a, b)` some `s' ∈ (a, b) \ N` then satisfies
`‖ι u s - ι u s'‖² ≤ ∫_{(α, β)} (G + 2 ‖u‖²)` for every `s ∈ (α, β) \ N`. -/
private theorem exists_mem_inter_norm_sub_sq_le {t₀ c₁ : ℝ} {c₂ : StrongDual ℝ V} {N : Set ℝ}
    {G : ℝ → ℝ}
    (hp : IntegrableOn (fun r ↦ u' r (u r)) (Ioo a b)) (hu'i : IntegrableOn u' (Ioo a b))
    (hu2 : IntegrableOn (fun r ↦ ‖u r‖ ^ 2) (Ioo a b))
    (hG : IntegrableOn G (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b) (hN : volume N = 0)
    (hdom : ∀ s' ∈ Ioo a b \ N, ∀ᵐ r ∂volume.restrict (Ioo a b),
      ‖2 * u' r (u r) - 2 * u' r (u s')‖ ≤ G r + 2 * ‖u s'‖ ^ 2)
    (hS : ∀ t ∈ Ioo a b \ N, ‖ι (u t)‖ ^ 2 = c₁ + ∫ r in t₀..t, 2 * u' r (u r) ∧
      ι.gelfandDual (ι (u t)) = c₂ + ∫ r in t₀..t, u' r)
    {α β : ℝ} (haα : a ≤ α) (hαβ : α < β) (hβb : β ≤ b) :
    ∃ s' ∈ (Ioo a b \ N) ∩ Ioo α β, ∀ s ∈ (Ioo a b \ N) ∩ Ioo α β,
      ‖ι (u s) - ι (u s')‖ ^ 2 ≤ ∫ r in Ioo α β, (G r + 2 * ‖u r‖ ^ 2) := by
  have hJ : Ioo α β ⊆ Ioo a b := Ioo_subset_Ioo haα hβb
  have hK : (Ioo a b \ N) ∩ Ioo α β = Ioo α β \ N := by
    ext t
    exact ⟨fun ⟨⟨_, htN⟩, ht⟩ ↦ ⟨ht, htN⟩, fun ⟨ht, htN⟩ ↦ ⟨⟨hJ ht, htN⟩, ht⟩⟩
  have hμK : volume ((Ioo a b \ N) ∩ Ioo α β) = ENNReal.ofReal (β - α) := by
    rw [hK, measure_sdiff_null hN, Real.volume_Ioo]
  -- Choose `s'` with `‖u s'‖²` at most the average of `‖u‖²` over `(α, β)`.
  obtain ⟨s', hs'K, hs'le⟩ := exists_le_setAverage (μ := volume) (f := fun r ↦ ‖u r‖ ^ 2)
    (by rw [hμK]; simpa using hαβ) (by rw [hμK]; exact ENNReal.ofReal_ne_top)
    (hu2.mono_set (inter_subset_right.trans hJ))
  have hav : (β - α) * ‖u s'‖ ^ 2 ≤ ∫ r in Ioo α β, ‖u r‖ ^ 2 := by
    rw [setAverage_eq, measureReal_def, hμK, ENNReal.toReal_ofReal (sub_nonneg.2 hαβ.le),
      smul_eq_mul, setIntegral_congr_set (hK ▸ sdiff_null_ae_eq_self hN)] at hs'le
    calc (β - α) * ‖u s'‖ ^ 2 ≤ (β - α) * ((β - α)⁻¹ * ∫ r in Ioo α β, ‖u r‖ ^ 2) := by
          gcongr
      _ = ∫ r in Ioo α β, ‖u r‖ ^ 2 := by field_simp
  refine ⟨s', hs'K, fun s hsK ↦ ?_⟩
  obtain ⟨hs₁, hs₂⟩ := hS s hsK.1
  obtain ⟨hs'₁, hs'₂⟩ := hS s' hs'K.1
  have hest := norm_sub_sq_le (ι := ι) hp hu'i hG (hdom s' hs'K.1) hJ ht₀ hsK.2 hs'K.2
    hs₁ hs₂ hs'₁ hs'₂
  rw [integral_add (hG.mono_set hJ) ((hu2.mono_set hJ).const_mul 2),
    MeasureTheory.integral_const_mul]
  linarith

/-- **Continuity from the oscillation estimate.** Suppose that `‖ι u‖²` and
`ι.gelfandDual ∘ ι ∘ u` have the weak derivatives `2 u'(u)` and `u'`, and that for almost every `s`
the oscillation `|2 u'(u - u s)|` is almost everywhere at most `G + 2 ‖u s‖²`, with `G` integrable.
Then `ι ∘ u` has a representative continuous on `[a, b]`. -/
private theorem exists_continuousOn_ae_eq_of_dominated [CompleteSpace H] {G : ℝ → ℝ} (hab : a < b)
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ‖ι (u t)‖ ^ 2)
      (fun t ↦ 2 * u' t (u t)) 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hp : IntegrableOn (fun r ↦ u' r (u r)) (Ioo a b)) (hu'i : IntegrableOn u' (Ioo a b))
    (hu2 : IntegrableOn (fun r ↦ ‖u r‖ ^ 2) (Ioo a b)) (hG : IntegrableOn G (Ioo a b))
    (hdom : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ᵐ r ∂volume.restrict (Ioo a b),
      ‖2 * u' r (u r) - 2 * u' r (u s)‖ ≤ G r + 2 * ‖u s‖ ^ 2) :
    ∃ w : ℝ → H, ContinuousOn w (Icc a b) ∧ (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w := by
  -- Outside a measurable null set `N`, `‖ι u‖²` and `ι.gelfandDual ∘ ι ∘ u` are primitives of
  -- `2 u'(u)` and `u'` up to constants, and the domination holds. Call `S₀` the remaining points
  -- of `(a, b)`.
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨c₁, hc₁⟩ := h₁.exists_ae_eq_add_intervalIntegral ht₀
  obtain ⟨c₂, hc₂⟩ := h₂.exists_ae_eq_add_intervalIntegral ht₀
  set P : ℝ → Prop := fun t ↦ ‖ι (u t)‖ ^ 2 = c₁ + ∫ r in (a + b) / 2..t, 2 * u' r (u r) ∧
    ι.gelfandDual (ι (u t)) = c₂ + ∫ r in (a + b) / 2..t, u' r ∧
    ∀ᵐ r ∂volume.restrict (Ioo a b), ‖2 * u' r (u r) - 2 * u' r (u t)‖ ≤ G r + 2 * ‖u t‖ ^ 2
  set N := toMeasurable volume {t | ¬(t ∈ Ioo a b → P t)} with hN_def
  have hN : volume N = 0 := by
    rw [hN_def, measure_toMeasurable, ← ae_iff]
    exact (ae_restrict_iff' measurableSet_Ioo).1 (hc₁.and (hc₂.and hdom))
  set S₀ := Ioo a b \ N
  have hS₀ (t : ℝ) (ht : t ∈ S₀) : P t := by
    by_contra hc
    exact ht.2 (subset_toMeasurable _ _ fun h' ↦ hc (h' ht.1))
  have hS₀sub : S₀ ⊆ Ioo a b := sdiff_subset
  obtain ⟨hdense, hL4⟩ := dense_and_dist_lt_of_oscillation (f := fun t ↦ ι (u t)) hab hS₀sub
    (hG.add (hu2.const_mul 2)) fun α β haα hαβ hβb ↦ by
    simp only [dist_eq_norm]
    exact exists_mem_inter_norm_sub_sq_le hp hu'i hu2 hG ht₀ hN (fun s' hs' ↦ (hS₀ s' hs').2.2)
      (fun t ht ↦ ⟨(hS₀ t ht).1, (hS₀ t ht).2.1⟩) haα hαβ hβb
  -- Hence `ι ∘ u` has a limit along `S₀` at every point of `[a, b]`; extend it from `S₀`.
  have hlim (x : ℝ) (hx : x ∈ Icc a b) : ∃ y, Tendsto (fun t ↦ ι (u t)) (𝓝[S₀] x) (𝓝 y) := by
    have := mem_closure_iff_nhdsWithin_neBot.1 (hdense hx)
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε ↦ ?_⟩)
    obtain ⟨δ, hδ, hosc'⟩ := hL4 x hx ε hε
    refine ⟨(fun t ↦ ι (u t)) '' (S₀ ∩ ball x δ),
      image_mem_map (inter_mem_nhdsWithin _ (ball_mem_nhds x hδ)), ?_⟩
    rintro _ ⟨s, ⟨hs, hsd⟩, rfl⟩ _ ⟨r, ⟨hr, hrd⟩, rfl⟩
    exact hosc' s hs r hr hsd hrd
  refine ⟨extendFrom S₀ (fun t ↦ ι (u t)), continuousOn_extendFrom hdense hlim, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with t htN htI
  have ht : t ∈ S₀ := ⟨htI, htN⟩
  refine (extendFrom_eq (subset_closure ht) (Metric.tendsto_nhdsWithin_nhds.2 fun ε hε ↦ ?_)).symm
  obtain ⟨δ, hδ, h'⟩ := hL4 t (Ioo_subset_Icc_self htI) ε hε
  exact ⟨δ, hδ, fun r hr hrd ↦ h' r hr t ht hrd (by simpa using hδ)⟩

variable [CompleteSpace V]

section Add

variable [CompleteSpace H] {d : ℝ → StrongDual ℝ V} {g : ℝ → H}

/-- **Boundedness in the pivot space.** Let `ι : V →L[ℝ] H` with `H` a Hilbert space and
`u ∈ L²(a, b; V)`. If `t ↦ ι.gelfandDual (ι (u t))` has weak derivative `d + ι.gelfandDual ∘ g` on
`(a, b)` with `d ∈ L²(a, b; V*)` and `g ∈ L¹(a, b; H)`, then `ι ∘ u` is essentially bounded. -/
theorem HasWeakLineDerivOn.exists_ae_norm_le_of_gelfandDual_add
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
      (fun t ↦ d t + ι.gelfandDual (g t)) 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hd : MemLp d 2 (volume.restrict (Ioo a b)))
    (hg : IntegrableOn g (Ioo a b)) :
    ∃ M, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖ι (u t)‖ ≤ M := by
  -- `√(1 + ‖ι u‖²)` has an integrable weak derivative, so it is bounded.
  have hιu := (ι.comp_memLp' hu).aestronglyMeasurable
  obtain ⟨n, hn, hae⟩ :=
    (h.sqrt_one_add_norm_sq_of_gelfandDual_add hu hd hg).exists_continuousOn_ae_eq
      (integrable_inv_sqrt_one_add_norm_sq_mul_add_inner (hd.integrable_apply hu) hg hιu)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hn
  refine ⟨C, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
  calc ‖ι (u t)‖ ≤ √(1 + ‖ι (u t)‖ ^ 2) := norm_le_sqrt_one_add_norm_sq _
    _ = n t := ht
    _ ≤ C := (le_abs_self _).trans (hC t (Ioo_subset_Icc_self htI))

/-- **The weak derivative of `‖ι u‖²` with a derivative in `L²(a, b; V*) + L¹(a, b; H)`.** In the
setting of `TauCeti.HasWeakLineDerivOn.exists_ae_norm_le_of_gelfandDual_add`, `‖ι u‖²` has weak
derivative `2 (d(u) + ⟪g, ι u⟫)` on `(a, b)`. For `g = 0` see
`TauCeti.HasWeakLineDerivOn.norm_sq_of_gelfandDual`, which holds on open subsets of any
finite-dimensional space. -/
theorem HasWeakLineDerivOn.norm_sq_of_gelfandDual_add
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
      (fun t ↦ d t + ι.gelfandDual (g t)) 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hd : MemLp d 2 (volume.restrict (Ioo a b)))
    (hg : IntegrableOn g (Ioo a b)) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ‖ι (u t)‖ ^ 2)
      (fun t ↦ 2 * (d t (u t) + ⟪g t, ι (u t)⟫_ℝ)) 1 := by
  have hN := h.sqrt_one_add_norm_sq_of_gelfandDual_add hu hd hg
  obtain ⟨n, hn, hae⟩ := hN.exists_continuousOn_ae_eq
    (integrable_inv_sqrt_one_add_norm_sq_mul_add_inner (hd.integrable_apply hu) hg
      (ι.comp_memLp' hu).aestronglyMeasurable)
  -- Square the continuous representative `n` of `√(1 + ‖ι u‖²)`.
  have hsq := (((hN.congr_ae hae).hasWeakFDerivOn_toSpanSingleton.sq
    (hn.mono Ioo_subset_Icc_self)).hasWeakLineDerivOn 1).sub (hasWeakLineDerivOn_const (1 : ℝ))
  refine (hsq.congr_ae ?_).congr_ae_deriv ?_ <;>
  filter_upwards [hae] with t ht
  · rw [Pi.sub_apply, ← ht, Real.sq_sqrt (by positivity), add_sub_cancel_left]
  · have hN₀ : √(1 + ‖ι (u t)‖ ^ 2) ≠ 0 := by positivity
    simp [← ht, mul_assoc, hN₀]

/-- **Continuity in time with a derivative in `L²(a, b; V*) + L¹(a, b; H)`.** Let
`ι : V →L[ℝ] H` with `H` a Hilbert space, let `u ∈ L²(a, b; V)`, and suppose that
`t ↦ ι.gelfandDual (ι (u t))` has weak derivative `d + ι.gelfandDual ∘ g` on `(a, b)` with
`d ∈ L²(a, b; V*)` and `g ∈ L¹(a, b; H)`. Then `ι ∘ u` agrees almost everywhere on `(a, b)` with a
function continuous on `[a, b]`. For `g = 0` see
`TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual`. -/
theorem HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual_add
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
      (fun t ↦ d t + ι.gelfandDual (g t)) 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hd : MemLp d 2 (volume.restrict (Ioo a b)))
    (hg : IntegrableOn g (Ioo a b)) :
    ∃ w : ℝ → H, ContinuousOn w (Icc a b) ∧ (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨0, continuousOn_const, by simp [Ioo_eq_empty (not_lt.2 hba), EventuallyEq]⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨M, hM⟩ := h.exists_ae_norm_le_of_gelfandDual_add hu hd hg
  have hu2 : IntegrableOn (fun r ↦ ‖u r‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hd2 : IntegrableOn (fun r ↦ ‖d r‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).1 hd
  have hgu : IntegrableOn (fun r ↦ ⟪g r, ι (u r)⟫_ℝ) (Ioo a b) :=
    (innerSL ℝ).integrable_of_bilin_of_bdd_right M hg (ι.comp_memLp' hu).aestronglyMeasurable hM
  refine exists_continuousOn_ae_eq_of_dominated hab
    (G := fun r ↦ ‖d r‖ ^ 2 + 2 * ‖u r‖ ^ 2 + 4 * M * ‖g r‖)
    ((h.norm_sq_of_gelfandDual_add hu hd hg).congr_ae_deriv (.of_forall fun t ↦ by simp)) h
    (((hd.integrable_apply hu).add hgu).congr (.of_forall fun t ↦ by simp))
    ((hd.integrable one_le_two).add (ι.gelfandDual.integrable_comp hg)) hu2
    ((hd2.add (hu2.const_mul 2)).add (hg.norm.const_mul _)) ?_
  -- Pointwise, `|2 d(u - u s)| ≤ ‖d‖² + 2 ‖u‖² + 2 ‖u s‖²` and `|2 ⟪g, ι (u - u s)⟫| ≤ 4 M ‖g‖`.
  filter_upwards [hM] with s hs
  filter_upwards [hM] with r hr
  have h₁ : |d r (u r - u s)| ≤ ‖d r‖ * (‖u r‖ + ‖u s‖) :=
    ((d r).le_opNorm _).trans (by gcongr; exact norm_sub_le _ _)
  have h₂ : |⟪g r, ι (u r) - ι (u s)⟫_ℝ| ≤ ‖g r‖ * (M + M) :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact (norm_sub_le _ _).trans (add_le_add hr hs))
  have h₃ : 2 * (d r + ι.gelfandDual (g r)) (u r) - 2 * (d r + ι.gelfandDual (g r)) (u s) =
      2 * (d r (u r - u s) + ⟪g r, ι (u r) - ι (u s)⟫_ℝ) := by
    simp only [add_apply, ContinuousLinearMap.gelfandDual_apply, map_sub, inner_sub_right]
    ring
  rw [h₃, norm_mul, Real.norm_two, Real.norm_eq_abs]
  nlinarith [abs_add_le (d r (u r - u s)) ⟪g r, ι (u r) - ι (u s)⟫_ℝ,
    sq_nonneg (‖d r‖ - (‖u r‖ + ‖u s‖)), sq_nonneg (‖u r‖ - ‖u s‖)]

/-- **The energy identity with a derivative in `L²(a, b; V*) + L¹(a, b; H)`.** In the setting of
`TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual_add`, let `w` be continuous on
`[a, b]` and equal to `ι ∘ u` almost everywhere on `(a, b)`. Then for all `s, t ∈ [a, b]`,
`‖w t‖² - ‖w s‖² = 2 ∫ₛᵗ (d(u) + ⟪g, w⟫)`. For `g = 0` see
`TauCeti.HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_of_gelfandDual`. -/
theorem HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_of_gelfandDual_add {w : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
      (fun t ↦ d t + ι.gelfandDual (g t)) 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hd : MemLp d 2 (volume.restrict (Ioo a b)))
    (hg : IntegrableOn g (Ioo a b)) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 - ‖w s‖ ^ 2 = 2 * ∫ r in s..t, (d r (u r) + ⟪g r, w r⟫_ℝ) := by
  have hgw : IntegrableOn (fun r ↦ ⟪g r, w r⟫_ℝ) (Ioo a b) :=
    (innerSL ℝ).integrableOn_of_bilin_of_continuousOn_of_ae_mem hg hw isCompact_Icc
      (ae_restrict_of_forall_mem measurableSet_Ioo Ioo_subset_Icc_self)
  rw [← intervalIntegral.integral_const_mul]
  refine (((h.norm_sq_of_gelfandDual_add hu hd hg).congr_ae_deriv ?_).integral_eq_sub
    (((hd.integrable_apply hu).add hgw).const_mul 2) (hw.norm.pow 2)
    (hae.fun_comp fun x ↦ ‖x‖ ^ 2) hs ht).symm
  filter_upwards [hae] with r hr
  simp [hr]

end Add

/-- **A time-dependent function in a Gelfand triple is continuous into the pivot space.** Let
`ι : V →L[ℝ] H` with `H` a Hilbert space, let `u ∈ L²(a, b; V)`, and suppose that
`t ↦ ι.gelfandDual (ι (u t))` has weak derivative `u' ∈ L²(a, b; V*)` on `(a, b)`. Then `ι ∘ u`
agrees almost everywhere on `(a, b)` with a function continuous on `[a, b]`. -/
theorem HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual [CompleteSpace H]
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b))) :
    ∃ w : ℝ → H, ContinuousOn w (Icc a b) ∧ (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w :=
  HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual_add (g := fun _ ↦ 0)
    (by simpa using h) hu hu' integrableOn_zero

/-- **The energy identity in a Gelfand triple.** Let `u ∈ L²(a, b; V)` be such that
`t ↦ ι.gelfandDual (ι (u t))` has weak derivative `u' ∈ L²(a, b; V*)` on `(a, b)`, and let `w` be
continuous on `[a, b]` and equal to `ι ∘ u` almost everywhere on `(a, b)`. Then for all
`s, t ∈ [a, b]`, `‖w t‖² - ‖w s‖² = 2 ∫ₛᵗ u'(r)(u r) dr`. -/
theorem HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_of_gelfandDual
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    {w : ℝ → H} (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 - ‖w s‖ ^ 2 = 2 * ∫ r in s..t, u' r (u r) := by
  have hp : IntegrableOn (fun r ↦ u' r (u r)) (Ioo a b) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hu' hu)
  rw [← intervalIntegral.integral_const_mul]
  exact ((h.norm_sq_of_gelfandDual hu hu').integral_eq_sub (hp.const_mul 2) (hw.norm.pow 2)
    (hae.fun_comp fun y ↦ ‖y‖ ^ 2) hs ht).symm

/-- **Integration by parts in a Gelfand triple.** If `u, z ∈ L²(a,b;V)` have dual-valued
weak time derivatives `u', z' ∈ L²(a,b;V*)`, then their continuous pivot representatives
`w, q` satisfy `⟪w t, q t⟫ - ⟪w s, q s⟫ = ∫ₛᵗ (u'(z) + z'(u))`, including endpoint times.
Neither injectivity nor dense range of the pivot map is required. -/
theorem HasWeakLineDerivOn.inner_sub_inner_eq_integral_of_gelfandDual
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    {z : ℝ → V} {z' : ℝ → StrongDual ℝ V}
    (hz : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (z t))) z' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hzL : MemLp z 2 (volume.restrict (Ioo a b)))
    (hz' : MemLp z' 2 (volume.restrict (Ioo a b)))
    {w q : ℝ → H} (hw : ContinuousOn w (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (hzae : (fun t ↦ ι (z t)) =ᵐ[volume.restrict (Ioo a b)] q)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ⟪w t, q t⟫_ℝ - ⟪w s, q s⟫_ℝ =
      ∫ r in s..t, (u' r (z r) + z' r (u r)) := by
  have hprod := HasWeakLineDerivOn.bilin ι.flip_gelfandDual_comp h hz hu hu' hzL hz'
  have hp : IntegrableOn (fun r ↦ u' r (z r) + z' r (u r)) (Ioo a b) :=
    (hu'.integrable_apply hzL).add (hz'.integrable_apply hu)
  exact (hprod.integral_eq_sub hp (hw.inner hq) (by
    filter_upwards [hae, hzae] with r hr hzr
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply, hr, hzr])
      hs ht).symm

/-- **The `C([a, b]; H)` bound in a Gelfand triple.** Let `a < b`, let `u ∈ L²(a, b; V)` be such
that `t ↦ ι.gelfandDual (ι (u t))` has weak derivative `u' ∈ L²(a, b; V*)` on `(a, b)`, and let `w`
be continuous on `[a, b]` and equal to `ι ∘ u` almost everywhere on `(a, b)`. Then at every
`t ∈ [a, b]`, `‖w t‖² ≤ ⨍_{(a, b)} ‖ι u‖² + 2 ∫_{(a, b)} |u'(u)|`. -/
theorem HasWeakLineDerivOn.norm_sq_le_of_gelfandDual
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hab : a < b) (hu : MemLp u 2 (volume.restrict (Ioo a b)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo a b))) {w : ℝ → H} (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 ≤ (⨍ s in Ioo a b, ‖ι (u s)‖ ^ 2) + 2 * ∫ s in Ioo a b, |u' s (u s)| := by
  have hp : IntegrableOn (fun r ↦ u' r (u r)) (Ioo a b) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hu' hu)
  have := (h.norm_sq_of_gelfandDual hu hu').norm_le_setAverage_add_integral hab
    (hp.const_mul 2) (hw.norm.pow 2) (hae.fun_comp fun y ↦ ‖y‖ ^ 2) ht
  simpa [MeasureTheory.integral_const_mul] using this

end TauCeti

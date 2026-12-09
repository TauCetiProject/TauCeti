/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Basic
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Perturbation
import TauCeti.Analysis.Calculus.Morse.MorseSmale.SinglePair
import TauCeti.Analysis.Calculus.Morse.MorseSmale.Surjective
import TauCeti.Analysis.Calculus.Morse.MorseSmale.Fredholm
import TauCeti.Analysis.Calculus.Morse.CompactSublevel
import TauCeti.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.Dynamics.Flow.LevelCrossing
import TauCeti.Dynamics.Flow.TangentCone

/-!
# Morse–Smale perturbations of a Morse function, for almost every small parameter

Let `f` be a `C^r` function on a finite-dimensional real inner product space `E`, with
`r ≥ dim E + 2`, whose gradient is globally Lipschitz, whose critical points are nondegenerate and
finite in number, and whose sublevel sets are compact. This file proves that there are a finite
family `h` of admissible `C^r` perturbations of `f` (`TauCeti.IsAdmissiblePerturbation`) and
`ε > 0` such that, for almost every parameter `s` with `‖s‖ < ε`, the function
`f_s = f + ∑ sᵢ hᵢ` (`TauCeti.perturb`) has the same critical points as `f`, all nondegenerate, and
satisfies the Morse–Smale condition `TauCeti.IsMorseSmale`
(`TauCeti.exists_ae_isMorseSmale_perturb`). In particular there are such parameters arbitrarily
close to `0` (`TauCeti.exists_isMorseSmale_perturb`). The family does not depend on how small the
parameter is asked to be, so `f_s - f` tends to `0` with `s` in every vector space topology on a
space of functions containing the `hᵢ`.

Without the finiteness of the critical points the same holds below every level `c` whose sublevel
set `{f ≤ c}` is compact: there are such a family, supported in `{f < c}`, and `ε > 0` such that
for almost every `s` with `‖s‖ < ε` the unstable set of `p` and the stable set of `q` for `f_s`
are transverse for all critical points `p` and `q` with `f p < c`
(`TauCeti.exists_ae_transverse_perturb_below`). Only the finitely many critical points in the
compact sublevel set `{f ≤ c}` enter the proof, and the Morse–Smale statement above is the case of
a level above all critical values.

## The proof

This is Smale's induction over the critical values, perturbing the function rather than a
pseudo-gradient field. Let `v` be a critical value and `c < v` a level with no critical value in
`[c, v)`.

* **The slab** (`TauCeti.exists_slab_admissible_family`). Choose a level `c₃` in `(c, v)`. The part
  `C` at this level of the unstable sets of the critical points of value `v` is compact
  (`TauCeti.isCompact_biUnion_unstableSet_inter_level`). For a short time `T` the flow keeps `C`
  above the level `c`, and it carries it below some level `c₁ < c₃`
  (`TauCeti.exists_pos_exists_forall_value_negativeGradientFlow_mem_Ioo`). Universal
  transversality (`TauCeti.exists_admissible_forall_mem_range_fderiv_perturbedFlow_sup_span_eq_top`)
  gives a family `k` supported in a slab `c₁ < f < c₂`, `c₂ < c₃`, whose parameter derivative at
  time `T` spans `E` with the flow direction at every point of `C`.
* **One parameter for all levels.** The family grows by the slab family of each level, and the
  step at the level `v` is applied to the whole family `H` at once, so that it gives almost every
  joint parameter: no measurability of the good parameters of one level, as functions of those of
  the others, is needed. In the directions of `k` the parameter derivative of `H` is that of `k`
  (`TauCeti.fst_fderiv_perturbedFlow_inr_eq`), and spanning persists for small joint parameters
  (`TauCeti.exists_pos_forall_range_fderiv_perturbedFlow_comp_sup_span_eq_top`).
* **A fixed target.** The stable set of a critical point `q` only stays fixed on a band around
  `f q` that no support meets (`TauCeti.stableSet_perturb_inter_preimage_Iio_of_abs_sub_le`), so
  the single-pair theorem
  (`TauCeti.ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top`) is
  applied at the times `T + n`, `n : ℕ`, at which the orbits reach that band. After the time `T`
  the orbits from `C` stay below the supports of `k`, so the spanning condition is carried along
  (`TauCeti.range_fderiv_perturbedFlow_add_comp_sup_span_eq_top`). Countably many times and
  finitely many pairs give transversality at the time-`T` images of `C` for almost every small
  joint parameter. Every trajectory from a source of value `v` to another critical point crosses
  the level `c₃` inside `C`, and transversality propagates along trajectories.
* **Sources below the slab are not affected**
  (`TauCeti.span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb`). A
  perturbation supported above the value of `p` changes neither the unstable set of `p` nor the
  stable sets near it, so the pairs with lower source stay transverse; for almost every joint
  parameter its block of lower parameters is good, since under the projection to that block
  preimages of Haar-null sets are Haar-null.

The induction runs upward over the critical values below the level, adding the slab family of
each to the family (`TauCeti.perturb_perturb_sumElim`) and keeping a band around every critical
value free of supports.

## Main results

* `TauCeti.exists_ae_transverse_perturb_below`: for one fixed admissible family supported below a
  level `c`, almost every small parameter makes all pairs with source below `c` transverse, with no
  finiteness assumption on the critical points.
* `TauCeti.exists_ae_isMorseSmale_perturb`: for one fixed admissible family, almost every small
  parameter gives a Morse–Smale perturbation of `f` with the same critical points.
* `TauCeti.exists_isMorseSmale_perturb`: such perturbations exist with parameters arbitrarily
  close to `0`.
* `TauCeti.exists_slab_admissible_family`: the slab below a critical level and its family.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Theorem 2.2.5 and Lemma 2.2.8 (the Smale condition is generic; the induction over the critical
  values).
* S. Smale, *On gradient dynamical systems*, Annals of Mathematics 74 (1961), 199–206.
-/

public section

open Set Filter Topology MeasureTheory Module
open scoped Gradient NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {K : ℝ≥0} {ι κ : Type*} [Fintype ι] [Fintype κ] {h : ι → E → ℝ} {k : κ → E → ℝ}

/-! ### The slab below a critical level -/

omit [FiniteDimensional ℝ E] in
/-- The regularity `dim E + 2 ≤ r` of the main theorem gives `2 ≤ r`. -/
private theorem two_le_of_finrank_add_two_le {r : ℕ∞} (hr : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ r) :
    (2 : ℕ∞) ≤ r :=
  le_trans (by exact_mod_cast Nat.le_add_left 2 _) hr

/-- **Slab data below a critical level.** Let `f` be a `C^r` function, `r ≥ 2`, with globally
Lipschitz gradient and nondegenerate critical points. Let `v` be a level whose sublevel set is
compact and `c < v` such that no critical value lies in `[c, v)`. Then there are levels
`c < c₁ < c₂ < c₃ < v`, a time `T > 0` and a finite family `k` of admissible `C^r` perturbations
supported in the slab `c₁ < f < c₂` such that, for every point `x` at the level `c₃` of the unstable
set of a critical point of value `v`: the flow carries `x` at time `T` strictly between the levels
`c` and `c₁`, and the derivative at `0` of the parameter `s ↦ φ^{f + ∑ sᵢ kᵢ}_T x` spans `E`
together with the flow direction. -/
theorem exists_slab_admissible_family {r : ℕ∞} (hr : 2 ≤ r) (hfs : ContDiff ℝ r f)
    (hf : LipschitzWith K (∇ f)) (hM : HasNondegenerateCriticalPointsOn f univ)
    {c v : ℝ} (hcompact : IsCompact {z | f z ≤ v}) (hcv : c < v)
    (hv : ∀ a, fderiv ℝ f a = 0 → f a < v → f a < c) :
    ∃ (c₁ c₂ c₃ T : ℝ) (n : ℕ) (k : Fin n → E → ℝ) (hk : ∀ i, IsAdmissiblePerturbation f (k i)),
      c < c₁ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ c₃ < v ∧ 0 < T ∧ (∀ i, ContDiff ℝ r (k i)) ∧
      (∀ i, tsupport (k i) ⊆ f ⁻¹' Ioo c₁ c₂) ∧
      ∀ p x, fderiv ℝ f p = 0 → f p = v →
        x ∈ Flow.unstableSet (negativeGradientFlow f hf) p → f x = c₃ →
        f (negativeGradientFlow f hf T x) ∈ Ioo c c₁ ∧
        LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin n))).comp
            ((fderiv ℝ (perturbedFlow f k hf (fun i ↦ (hk i).contDiff)
                (fun i ↦ (hk i).hasCompactSupport) T) (x, 0)).comp
              (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (Fin n))))) :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E) ⊔
          (ℝ ∙ ∇ f (negativeGradientFlow f hf T x)) = ⊤ := by
  have hfs2 : ContDiff ℝ 2 f := hfs.of_le (WithTop.coe_le_coe.2 hr)
  have hd : Differentiable ℝ f := hfs2.differentiable (by norm_num)
  obtain ⟨c₃, hc3, h3v⟩ := exists_between hcv
  set C := ⋃ p ∈ {p | fderiv ℝ f p = 0 ∧ f p = v},
    Flow.unstableSet (negativeGradientFlow f hf) p ∩ {z | f z = c₃}
  have hC : IsCompact C := isCompact_biUnion_unstableSet_inter_level hfs2 hf hM hcompact
    fun a ha hlt ↦ (hv a ha hlt).trans hc3
  have hCc : ∀ x ∈ C, f x = c₃ := fun x hx ↦ by
    obtain ⟨p, -, hx⟩ := mem_iUnion₂.1 hx
    exact hx.2
  have hcrit : ∀ x ∈ C, ∇ f x ≠ 0 := fun x hx h0 ↦ by
    have h1 := hv x (gradient_eq_zero_iff.1 h0) (by rw [hCc x hx]; exact h3v)
    rw [hCc x hx] at h1
    exact lt_asymm h1 hc3
  obtain ⟨T, hT, c₁, hc₁, hc₁₃, hTC⟩ :=
    exists_pos_exists_forall_value_negativeGradientFlow_mem_Ioo hd hf hC hc3 hCc hcrit
  obtain ⟨c₂, h12, h23⟩ := exists_between hc₁₃
  -- The orbit of each point of `C` crosses the slab before the time `T`.
  have hCW : ∀ x ∈ C, ∃ σ ∈ Ioo 0 T, negativeGradientFlow f hf σ x ∈ f ⁻¹' Ioo c₁ c₂ :=
    fun x hx ↦ by
      have hcont : ContinuousOn (fun t ↦ f (negativeGradientFlow f hf t x)) (Icc 0 T) :=
        (hd.continuous.comp ((negativeGradientFlow f hf).continuous continuous_id
          continuous_const)).continuousOn
      obtain ⟨c', hc'1, hc'2⟩ := exists_between h12
      have hmem : c' ∈ Ioo (f (negativeGradientFlow f hf T x))
          (f (negativeGradientFlow f hf 0 x)) := by
        rw [Flow.map_zero_apply, hCc x hx]
        exact ⟨(hTC x hx).2.trans hc'1, hc'2.trans h23⟩
      obtain ⟨σ, hσ, hσe⟩ := intermediate_value_Ioo' hT.le hcont hmem
      refine ⟨σ, hσ, ?_⟩
      rw [mem_preimage, mem_Ioo]
      exact ⟨hc'1.trans_eq hσe.symm, hσe.trans_lt hc'2⟩
  obtain ⟨n, k, hk, hkr, hksupp, hspan⟩ :=
    exists_admissible_forall_mem_range_fderiv_perturbedFlow_sup_span_eq_top hr hfs hf hC hcrit
      (hd.continuous.isOpen_preimage _ isOpen_Ioo) hCW
  refine ⟨c₁, c₂, c₃, T, n, k, hk, hc₁, h12, h23, h3v, hT, hkr, hksupp,
    fun p x hp hpv hxu hx3 ↦ ?_⟩
  have hxC : x ∈ C := mem_iUnion₂.2 ⟨p, ⟨hp, hpv⟩, hxu, hx3⟩
  exact ⟨hTC x hxC, hspan x hxC⟩

/-! ### Transversality of the pairs below a level -/

/-- All pairs of nondegenerate critical points of `F` whose source lies strictly below the level
`c` of `f` are transverse. -/
private def TransverseBelow (f F : E → ℝ) {K' : ℝ≥0} (hF : LipschitzWith K' (∇ F)) (c : ℝ) :
    Prop :=
  ∀ ⦃p q y : E⦄, IsNondegenerateCriticalPoint F p → IsNondegenerateCriticalPoint F q → f p < c →
    y ∈ Flow.unstableSet (negativeGradientFlow F hF) p ∩
      Flow.stableSet (negativeGradientFlow F hF) q →
    Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow F hF) p) y) ⊔
      Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow F hF) q) y) = ⊤

/-- The unstable set of `p` and the stable set of `q` for `F` are transverse at the time-`T` image,
under the flow of `F`, of every point at the level `c₃` of the unstable set of `p` for `f` that
this flow carries into the stable set of `q`. -/
private def TransverseAtLevel (f : E → ℝ) (hf : LipschitzWith K (∇ f)) (F : E → ℝ) {K' : ℝ≥0}
    (hF : LipschitzWith K' (∇ F)) (p q : E) (c₃ T : ℝ) : Prop :=
  ∀ ⦃x : E⦄, x ∈ Flow.unstableSet (negativeGradientFlow f hf) p → f x = c₃ →
    negativeGradientFlow F hF T x ∈ Flow.stableSet (negativeGradientFlow F hF) q →
    Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow F hF) p)
        (negativeGradientFlow F hF T x)) ⊔
      Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow F hF) q)
        (negativeGradientFlow F hF T x)) = ⊤

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [Fintype κ] in
/-- A family supported in the slab `c₁ < f < c₂` is supported in the same slab of a perturbation of
`f` supported below a level `c < c₁`. -/
private theorem tsupport_subset_preimage_perturb_Ioo {c c₁ c₂ : ℝ} (hc1 : c < c₁)
    (hh : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c) (hk : ∀ j, tsupport (k j) ⊆ f ⁻¹' Ioo c₁ c₂)
    (s₀ : EuclideanSpace ℝ ι) (j : κ) : tsupport (k j) ⊆ perturb f h s₀ ⁻¹' Ioo c₁ c₂ :=
  (hk j).trans (preimage_subset_preimage_perturb hh s₀ fun _ hw ↦ hc1.le.trans hw.1.le)

/-- **Transversality at a source on the level `v`.** Let `g = perturb f h s₀` with `h` supported
below the level `c`, and `G = perturb g k s₁` with `k` supported in the slab `c₁ < f < c₂`, where
`c < c₁` and `c₂ < c₃ < v`, and no critical value of `f` lies in `[c, v)`. Let `p` be a critical
point of value `v` and `q` a critical point. If, when `q` lies below the level `c`, the unstable set
of `p` and the stable set of `q` for `G` are transverse at the time-`T` image of every point at the
level `c₃` of the unstable set of `p` for `f`, they are transverse at every point. -/
private theorem span_eq_top_of_value_eq (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hha : ∀ i, IsAdmissiblePerturbation f (h i)) (hka : ∀ j, IsAdmissiblePerturbation f (k j))
    {s₀ : EuclideanSpace ℝ ι} {s₁ : EuclideanSpace ℝ κ} {K₀ K₁ : ℝ≥0}
    (hg : LipschitzWith K₀ (∇ (perturb f h s₀)))
    (hG : LipschitzWith K₁ (∇ (perturb (perturb f h s₀) k s₁)))
    {c c₁ c₂ c₃ v T : ℝ} (hc1 : c < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃) (h3v : c₃ < v)
    (hh : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c) (hk : ∀ j, tsupport (k j) ⊆ f ⁻¹' Ioo c₁ c₂)
    (hv : ∀ a, fderiv ℝ f a = 0 → f a < v → f a < c) {p q y : E}
    (hp : IsNondegenerateCriticalPoint (perturb (perturb f h s₀) k s₁) p)
    (hpf : fderiv ℝ f p = 0) (hqf : fderiv ℝ f q = 0) (hpv : f p = v)
    (hy : y ∈ Flow.unstableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) p ∩
      Flow.stableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) q)
    (hstep : f q < c → TransverseAtLevel f hf (perturb (perturb f h s₀) k s₁) hG p q c₃ T) :
    Submodule.span ℝ (tangentConeAt ℝ
        (Flow.unstableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) p) y) ⊔
      Submodule.span ℝ (tangentConeAt ℝ
        (Flow.stableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) q) y) = ⊤ := by
  set g := perturb f h s₀ with hgdef
  set G := perturb g k s₁ with hGdef
  set φ := negativeGradientFlow G hG
  have hd : Differentiable ℝ f := hfs.differentiable (by norm_num)
  have hGs : ContDiff ℝ 2 G :=
    contDiff_perturb (contDiff_perturb hfs (fun i ↦ (hha i).contDiff) s₀)
      (fun j ↦ (hka j).contDiff) s₁
  have hGd : Differentiable ℝ G := hGs.differentiable (by norm_num)
  -- `g` agrees with `f` above the level `c`, and `G` with `f` at the critical points of `f`.
  have hgf : ∀ z, c ≤ f z → g z = f z := fun z hz ↦
    perturb_apply_of_tsupport_subset_preimage_Iio hh s₀ hz
  have hcrit : ∀ a, fderiv ℝ f a = 0 → G a = f a := fun a ha ↦ by
    rw [hGdef, perturb_apply_of_fderiv_eq_zero hka s₁ ha, hgdef,
      perturb_apply_of_fderiv_eq_zero hha s₀ ha]
  have hgk : ∀ j, tsupport (k j) ⊆ g ⁻¹' Iio c₂ := fun j ↦
    (tsupport_subset_preimage_perturb_Ioo hc1 hh hk s₀ j).trans (preimage_mono Ioo_subset_Iio_self)
  have hNG := isNegativeGradient_negativeGradientFlow G hG
  obtain rfl | hpq := eq_or_ne p q
  · obtain rfl := hNG.eq_of_mem_unstableSet_inter_stableSet (fun _ ↦ hGd _)
      hGd.continuous.continuousAt hy
    exact hp.span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_self hGs hG
  -- The trajectory through `y` descends from the level `v` to a level below `c`.
  have hlt : f q < c := hv q hqf (by
    have h1 := hNG.value_lt_of_mem_unstableSet_inter_stableSet (fun _ ↦ hGd _)
      hGd.continuous.continuousAt hGd.continuous.continuousAt hpq hy
    rwa [hcrit q hqf, hcrit p hpf, hpv] at h1)
  obtain ⟨t₀, ht₀⟩ := Flow.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet (f := f)
    (hd.continuous.comp (φ.continuous continuous_id continuous_const))
    hd.continuous.continuousAt hd.continuous.continuousAt hy
    ⟨(hlt.trans hc1).trans (h12.trans h23), hpv ▸ h3v⟩
  -- At the level `c₃` it passes through the unstable set of `p` for `f`.
  have hxu : φ t₀ y ∈ Flow.unstableSet φ p := Flow.isInvariant_unstableSet φ p t₀ hy.1
  have hxg : g (φ t₀ y) = c₃ := by
    rw [hgf _ (by rw [ht₀]; exact (hc1.trans (h12.trans h23)).le), ht₀]
  have hxug : φ t₀ y ∈ Flow.unstableSet (negativeGradientFlow g hg) p :=
    ((unstableSet_perturb_inter_preimage_Ici hg hG hgk p).subset
      ⟨hxu, by rw [mem_preimage, mem_Ici, hxg]; exact h23.le⟩).1
  have hxuf : φ t₀ y ∈ Flow.unstableSet (negativeGradientFlow f hf) p :=
    ((unstableSet_perturb_inter_preimage_Ici hf hg hh p).subset
      ⟨hxug, by rw [mem_preimage, mem_Ici, ht₀]; exact (hc1.trans (h12.trans h23)).le⟩).1
  have h1 := hstep hlt hxuf ht₀
    (Flow.isInvariant_stableSet φ q T (Flow.isInvariant_stableSet φ q t₀ hy.2))
  have hdiff := differentiable_negativeGradientFlow_apply G hG hGs
  have h2 := (_root_.Flow.span_tangentConeAt_sup_span_tangentConeAt_apply_eq_top_iff
    (Flow.isInvariant_unstableSet φ p) (Flow.isInvariant_stableSet φ q)
    (hdiff (-T) _) (hdiff T _)).1 h1
  exact (_root_.Flow.span_tangentConeAt_sup_span_tangentConeAt_apply_eq_top_iff
    (Flow.isInvariant_unstableSet φ p) (Flow.isInvariant_stableSet φ q)
    (hdiff (-t₀) _) (hdiff t₀ _)).1 h2

/-- **The induction step, given the parameter.** In the setting of `span_eq_top_of_value_eq`,
suppose that every critical value of `f` below `c'` is below `c` or equal to `v`. If the pairs with
source below `c` are transverse for `g`, and the pairs with source of value `v` and target below `c`
are transverse for `G` at the time-`T` images of the level `c₃`, then the pairs with source below
`c'` are transverse for `G`. -/
private theorem TransverseBelow.step (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hha : ∀ i, IsAdmissiblePerturbation f (h i)) (hka : ∀ j, IsAdmissiblePerturbation f (k j))
    {s₀ : EuclideanSpace ℝ ι} {s₁ : EuclideanSpace ℝ κ} {K₀ K₁ : ℝ≥0}
    {hg : LipschitzWith K₀ (∇ (perturb f h s₀))}
    (hG : LipschitzWith K₁ (∇ (perturb (perturb f h s₀) k s₁)))
    {c c₁ c₂ c₃ v c' T : ℝ} (hc1 : c < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃) (h3v : c₃ < v)
    (hh : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c) (hk : ∀ j, tsupport (k j) ⊆ f ⁻¹' Ioo c₁ c₂)
    (hv : ∀ a, fderiv ℝ f a = 0 → f a < v → f a < c)
    (hc' : ∀ a, fderiv ℝ f a = 0 → f a < c' → f a < c ∨ f a = v)
    (hiff₀ : ∀ x, IsNondegenerateCriticalPoint (perturb f h s₀) x ↔
      IsNondegenerateCriticalPoint f x)
    (hiff : ∀ x, IsNondegenerateCriticalPoint (perturb (perturb f h s₀) k s₁) x ↔
      IsNondegenerateCriticalPoint f x)
    (htr : TransverseBelow f (perturb f h s₀) hg c)
    (hstep : ∀ ⦃p q : E⦄, fderiv ℝ f p = 0 → f p = v → fderiv ℝ f q = 0 → f q < c →
      TransverseAtLevel f hf (perturb (perturb f h s₀) k s₁) hG p q c₃ T) :
    TransverseBelow f (perturb (perturb f h s₀) k s₁) hG c' := by
  intro p q y hp hq hpc hy
  have hpf := ((hiff p).1 hp).fderiv_eq_zero
  have hqf := ((hiff q).1 hq).fderiv_eq_zero
  rcases hc' p hpf hpc with hlt | hpv
  · -- The source lies below the supports of `k`: nothing changes near its unstable set.
    have hgd : Differentiable ℝ (perturb f h s₀) :=
      (contDiff_perturb hfs (fun i ↦ (hha i).contDiff) s₀).differentiable (by norm_num)
    have hgk : ∀ j, tsupport (k j) ⊆ perturb f h s₀ ⁻¹' Ioi c₁ := fun j ↦
      (tsupport_subset_preimage_perturb_Ioo hc1 hh hk s₀ j).trans
        (preimage_mono Ioo_subset_Ioi_self)
    have hgp : perturb f h s₀ p < c₁ := by
      rw [perturb_apply_of_fderiv_eq_zero hha s₀ hpf]
      exact hlt.trans hc1
    have hy' := (mem_unstableSet_inter_stableSet_of_perturb hgd hg hG hgk hgp hy).1
    rw [span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb hgd hg hG hgk hgp
      hy]
    exact htr ((hiff₀ p).2 ((hiff p).1 hp)) ((hiff₀ q).2 ((hiff q).1 hq)) hlt hy'
  · exact span_eq_top_of_value_eq hfs hf hha hka hg hG hc1 h12 h23 h3v hh hk hv hp hpf hqf hpv hy
      (hstep hpf hpv hqf)

/-! ### Directions of the slab family inside a concatenated family -/

/-- **Spanning in the directions of the slab family, for small joint parameters.** If the family
`k` spans at the parameter `0` at every point of a compact set `C`, then so does the concatenated
family `Sum.elim h k` in the directions of `k`, and this persists for small joint parameters. -/
private theorem exists_pos_forall_range_comp_inr_sup_span_eq_top (hfs : ContDiff ℝ 2 f)
    (hf : LipschitzWith K (∇ f)) {H : ι ⊕ κ → E → ℝ} (hHa : ∀ i, IsAdmissiblePerturbation f (H i))
    (hka : ∀ j, IsAdmissiblePerturbation f (k j)) (hHk : ∀ j, k j = H (Sum.inr j))
    {C : Set E} (hC : IsCompact C) {T : ℝ}
    (hspan : ∀ x ∈ C,
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ κ)).comp
          ((fderiv ℝ (perturbedFlow f k hf (fun j ↦ (hka j).contDiff)
              (fun j ↦ (hka j).hasCompactSupport) T) (x, 0)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ κ)))) :
            EuclideanSpace ℝ κ →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ f (negativeGradientFlow f hf T x)) = ⊤) :
    ∃ δ > 0, ∀ s : EuclideanSpace ℝ (ι ⊕ κ), ‖s‖ < δ → ∀ x ∈ C,
      LinearMap.range ((((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (ι ⊕ κ))).comp
          ((fderiv ℝ (perturbedFlow f H hf (fun i ↦ (hHa i).contDiff)
              (fun i ↦ (hHa i).hasCompactSupport) T)
            (x, s)).comp (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (ι ⊕ κ))))).comp
          (((PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 fun _ : ι ⊕ κ ↦ ℝ).symm.toContinuousLinearEquiv
              |>.toContinuousLinearMap.comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ ι)
              (EuclideanSpace ℝ κ)).symm.toContinuousLinearMap).comp
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)))) :
            EuclideanSpace ℝ κ →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f H s) (perturbedFlow f H hf (fun i ↦ (hHa i).contDiff)
            (fun i ↦ (hHa i).hasCompactSupport) T (x, s)).1) = ⊤ := by
  classical
  refine exists_pos_forall_range_fderiv_perturbedFlow_comp_sup_span_eq_top hfs hf _ _ _ hC
    fun x hx ↦ ?_
  -- In the directions of `k`, the concatenated family moves the flow as `k` does.
  convert hspan x hx using 4
  ext1 d
  simpa using fst_fderiv_perturbedFlow_inr_eq hfs hf _ _ (fun j ↦ (hka j).contDiff)
    (fun j ↦ (hka j).hasCompactSupport) Sum.inr hHk x T (d := d) fun i ↦ by
      rcases i with i | j
      · simp
      · simp [Finset.sum_filter]

/-- **Spanning at every later time, for small joint parameters.** Let `k` be supported above the
level `c₁` and span at the parameter `0` at every point of a compact set `C` that the flow of `f`
carries below `c₁` at the time `T`. Then for small parameters of a family `H` containing `k`, the
parameter derivative of the time-`(T + t)` perturbed flow spans `E` together with the flow direction
at every point of `C`, for every `t ≥ 0`: after the time `T` the orbits stay below the supports of
`k`, so its directions are carried along by the flow. -/
private theorem exists_pos_forall_range_fderiv_perturbedFlow_add_sup_span_eq_top
    (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f)) {H : ι ⊕ κ → E → ℝ}
    (hHa : ∀ i, IsAdmissiblePerturbation f (H i)) (hka : ∀ j, IsAdmissiblePerturbation f (k j))
    (hHk : ∀ j, k j = H (Sum.inr j)) {c₁ : ℝ} (hk : ∀ j, tsupport (k j) ⊆ f ⁻¹' Ioi c₁)
    {C : Set E} (hC : IsCompact C) {T : ℝ}
    (hslab : ∀ x ∈ C, f (negativeGradientFlow f hf T x) < c₁ ∧
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ κ)).comp
          ((fderiv ℝ (perturbedFlow f k hf (fun j ↦ (hka j).contDiff)
              (fun j ↦ (hka j).hasCompactSupport) T) (x, 0)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ κ)))) :
            EuclideanSpace ℝ κ →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ f (negativeGradientFlow f hf T x)) = ⊤) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ s : EuclideanSpace ℝ (ι ⊕ κ), ‖s‖ < δ → ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t →
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (ι ⊕ κ))).comp
          ((fderiv ℝ (perturbedFlow f H hf (fun i ↦ (hHa i).contDiff)
              (fun i ↦ (hHa i).hasCompactSupport) (T + t)) (x, s)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (ι ⊕ κ))))) :
            EuclideanSpace ℝ (ι ⊕ κ) →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f H s) (perturbedFlow f H hf (fun i ↦ (hHa i).contDiff)
            (fun i ↦ (hHa i).hasCompactSupport) (T + t) (x, s)).1) = ⊤ := by
  have hd : Differentiable ℝ f := hfs.differentiable (by norm_num)
  obtain ⟨δ₁, hδ₁, hspan⟩ := exists_pos_forall_range_comp_inr_sup_span_eq_top hfs hf hHa hka
    hHk hC fun x hx ↦ (hslab x hx).2
  obtain ⟨δ₂, hδ₂, hlow⟩ := exists_pos_forall_value_negativeGradientFlow_perturb_lt hd hf
    (fun i ↦ (hHa i).contDiff) (fun i ↦ (hHa i).hasCompactSupport) hC fun x hx ↦ (hslab x hx).1
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, min_le_right _ _,
    fun s hs x hx t ht ↦ ?_⟩
  have hs₁ : ‖s‖ < δ₁ := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs₂ : ‖s‖ < δ₂ := hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨K', hf'⟩ := exists_lipschitzWith_gradient_perturb hd hf (fun i ↦ (hHa i).contDiff)
    (fun i ↦ (hHa i).hasCompactSupport) s
  -- In the directions of `k`, spanning is carried from the time `T` to the time `T + t`.
  have htr := range_fderiv_perturbedFlow_add_comp_sup_span_eq_top hfs hf _ _ _
    (hs.trans_le (min_le_right _ _)) hf' x ht (fun σ hσ v i hi hmem ↦ by
      rcases i with i | j
      · exact hi (by simp)
      · rw [← hHk j] at hmem
        exact (hlow s hs₂ hf' x hx σ hσ.1).not_ge (hk j hmem).le)
    (hspan s hs₁ x hx)
  refine top_unique (htr.symm.le.trans (sup_le_sup_right ?_ _))
  simp only [ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.range_comp_le_range _ _

/-- **Transversality at a later integer time suffices.** If, for an open set `O` containing `q`,
the unstable set of `p` and the stable set of `q` for `F` are transverse at every point
`φ_{T+n} x` (`n : ℕ`) in `O`, for `x` on the level `c₃` of the unstable set of `p` for `f`, then
they are transverse at the time-`T` images of that level: the orbit of such an image in the stable
set of `q` enters `O`, and transversality propagates along the flow. -/
private theorem transverseAtLevel_of_forall_nat (hf : LipschitzWith K (∇ f)) {F : E → ℝ}
    (hFs : ContDiff ℝ 2 F) {K₁ : ℝ≥0} (hG : LipschitzWith K₁ (∇ F)) {p q : E} {c₃ T : ℝ}
    {O : Set E} (hO : IsOpen O) (hqO : q ∈ O)
    (H : ∀ n : ℕ, ∀ x, x ∈ Flow.unstableSet (negativeGradientFlow f hf) p → f x = c₃ →
      negativeGradientFlow F hG (T + n) x ∈ O →
      negativeGradientFlow F hG (T + n) x ∈ Flow.stableSet (negativeGradientFlow F hG) q →
      Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow F hG) p)
          (negativeGradientFlow F hG (T + n) x)) ⊔
        Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow F hG) q)
          (negativeGradientFlow F hG (T + n) x)) = ⊤) :
    TransverseAtLevel f hf F hG p q c₃ T := by
  intro x hxu hx3 hxs
  set φ := negativeGradientFlow F hG
  -- The orbit of `φ_T x` tends to `q`, so at some integer time it enters `O`.
  obtain ⟨n, hn⟩ := (((Flow.mem_stableSet.1 hxs).comp tendsto_natCast_atTop_atTop).eventually
    (hO.mem_nhds hqO)).exists
  have hTn : φ (T + n) x = φ n (φ T x) := by rw [add_comm, Flow.map_add]
  have key := H n x hxu hx3 (by rw [hTn]; exact hn)
    (by rw [hTn]; exact Flow.isInvariant_stableSet φ q n hxs)
  rw [hTn] at key
  have hdiff := differentiable_negativeGradientFlow_apply _ hG hFs
  exact (_root_.Flow.span_tangentConeAt_sup_span_tangentConeAt_apply_eq_top_iff
    (Flow.isInvariant_unstableSet φ p) (Flow.isInvariant_stableSet φ q)
    (hdiff (-n) _) (hdiff n _)).1 key

/-- **One pair with source on the level `v`, for almost every joint parameter.** Let `H` be a
family containing a slab family `k` supported in `c₁ < f < c₂`, with all supports of `H` below
`c₂` and none in the band `|f - f q| < ρ` around the value of a critical point `q`. Suppose that
the flow of `f` carries the level `c₃ > c₂` of the unstable set of `p` at the time `T` below `c₁`,
with the parameter derivative for `k` spanning `E` together with the flow direction. Then for
almost every small parameter `s` of `H`, the unstable set of `p` and the stable set of `q` for
`perturb f H s` are transverse at the time-`T` images of that level. -/
private theorem exists_pos_ae_transverseAtLevel (ν : Measure (EuclideanSpace ℝ (ι ⊕ κ)))
    [ν.IsAddHaarMeasure] {r : WithTop ℕ∞} (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f))
    {H : ι ⊕ κ → E → ℝ} (hHa : ∀ i, IsAdmissiblePerturbation f (H i))
    (hHr : ∀ i, ContDiff ℝ r (H i)) (hka : ∀ j, IsAdmissiblePerturbation f (k j))
    (hHk : ∀ j, k j = H (Sum.inr j)) {c₁ c₂ c₃ T ρ : ℝ} (h23 : c₂ < c₃)
    (hk : ∀ j, tsupport (k j) ⊆ f ⁻¹' Ioi c₁) (hH₂ : ∀ i, tsupport (H i) ⊆ f ⁻¹' Iio c₂)
    {p q : E} (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hr : ((morseIndex f p - morseIndex f q : ℕ) : WithTop ℕ∞) + 2 ≤ r) (hρ : 0 < ρ)
    (hband : ∀ i, Disjoint (tsupport (H i)) (f ⁻¹' Ioo (f q - ρ) (f q + ρ)))
    (hC : IsCompact (Flow.unstableSet (negativeGradientFlow f hf) p ∩ {z | f z = c₃}))
    (hslab : ∀ x ∈ Flow.unstableSet (negativeGradientFlow f hf) p ∩ {z | f z = c₃},
      f (negativeGradientFlow f hf T x) < c₁ ∧
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ κ)).comp
          ((fderiv ℝ (perturbedFlow f k hf (fun j ↦ (hka j).contDiff)
              (fun j ↦ (hka j).hasCompactSupport) T) (x, 0)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ κ)))) :
            EuclideanSpace ℝ κ →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ f (negativeGradientFlow f hf T x)) = ⊤) :
    ∃ δ > 0, ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K₁ : ℝ≥0⦄ (hG : LipschitzWith K₁ (∇ (perturb f H s))),
      TransverseAtLevel f hf (perturb f H s) hG p q c₃ T := by
  set C := Flow.unstableSet (negativeGradientFlow f hf) p ∩ {z | f z = c₃}
  have hfs2 : ContDiff ℝ 2 f := hfs.of_le (le_add_self.trans hr)
  have hfc : Continuous f := hfs2.continuous
  obtain ⟨δ₁, hδ₁, hδ₁1, hspan⟩ := exists_pos_forall_range_fderiv_perturbedFlow_add_sup_span_eq_top
    hfs2 hf hHa hka hHk hk hC hslab
  obtain ⟨δ₂, hδ₂, hM⟩ := exists_pos_forall_abs_perturb_sub_le (f := f)
    (fun i ↦ (hHa i).contDiff.continuous) (fun i ↦ (hHa i).hasCompactSupport) (η := ρ / 4)
    (by positivity)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  -- The band around `f q` in which the stable set of `q` does not move.
  set O := f ⁻¹' Ioo (f q - ρ) (f q + ρ / 2)
  have hall : ∀ n : ℕ, ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f H s))), ∀ x ∈ C,
      negativeGradientFlow (perturb f H s) hf' (T + n) x ∈ O →
      negativeGradientFlow (perturb f H s) hf' (T + n) x ∈
        Flow.stableSet (negativeGradientFlow (perturb f H s) hf') q →
      Submodule.span ℝ (tangentConeAt ℝ
          (Flow.unstableSet (negativeGradientFlow (perturb f H s) hf') p)
          (negativeGradientFlow (perturb f H s) hf' (T + n) x)) ⊔
        Submodule.span ℝ (tangentConeAt ℝ
          (Flow.stableSet (negativeGradientFlow (perturb f H s) hf') q)
          (negativeGradientFlow (perturb f H s) hf' (T + n) x)) = ⊤ := fun n ↦
    ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top ν hfs hf
      (fun i ↦ (hHa i).hasCompactSupport) hHr hp hq hr (C := C) inter_subset_left
      (hfc.isOpen_preimage _ isOpen_Ioo) (hfc.isOpen_preimage _ isOpen_Ioi) (O' := f ⁻¹' Ioi c₂)
      (fun x hx ↦ by rw [mem_preimage, hx.2]; exact h23)
      (fun i ↦ (hband i).mono_right (preimage_mono (Ioo_subset_Ioo_right (by linarith))))
      ((min_le_left _ _).trans hδ₁1)
      (fun s hs K' hf' ↦ by
        refine inter_eq_inter_mono_right (stableSet_perturb_inter_preimage_Iio_of_abs_sub_le
          (hfs2.differentiable two_ne_zero) hf
          ((contDiff_perturb hfs2 (fun i ↦ (hHa i).contDiff) s).differentiable two_ne_zero) hf'
          hband (hM s (hs.trans_le (min_le_right _ _))) (by linarith) (by linarith)) ?_
        exact fun z hz ↦ by simp only [mem_preimage, mem_Iio]; linarith [hz.2])
      (fun s _ K' hf' ↦ inter_eq_inter_mono_right
        (unstableSet_perturb_inter_preimage_Ici hf hf' hH₂ p) (preimage_mono Ioi_subset_Ici_self))
      fun s hs x hx ↦ hspan s (hs.trans_le (min_le_left _ _)) x hx n n.cast_nonneg
  have hqO : q ∈ O := by
    simp only [O, mem_preimage, mem_Ioo]
    constructor <;> linarith
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ae_all_iff.2 hall] with s hs hsδ K₁ hG
  exact transverseAtLevel_of_forall_nat hf (contDiff_perturb hfs2 (fun i ↦ (hHa i).contDiff) s)
    hG (hfc.isOpen_preimage _ isOpen_Ioo) hqO fun n x hxu hx3 ↦ hs n hsδ hG x ⟨hxu, hx3⟩

/-- **All pairs with source on the level `v`, for almost every joint parameter.** The conclusion
of `exists_pos_ae_transverseAtLevel` for all pairs of the finitely many critical points in the
sublevel set at `v` with source of value `v`, for the family `Sum.elim h k` obtained by adding the
slab family `k` below `v`. -/
private theorem exists_pos_ae_forall_transverseAtLevel {r : ℕ∞}
    (hr : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ r) (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f))
    (hM : HasNondegenerateCriticalPointsOn f univ)
    {v : ℝ} (hcompact : IsCompact {z | f z ≤ v})
    (hfin : {x ∈ {z | f z ≤ v} | fderiv ℝ f x = 0}.Finite)
    (hha : ∀ i, IsAdmissiblePerturbation f (h i)) (hhr : ∀ i, ContDiff ℝ r (h i))
    (hka : ∀ j, IsAdmissiblePerturbation f (k j)) (hkr : ∀ j, ContDiff ℝ r (k j))
    {c c₁ c₂ c₃ T ρ : ℝ} (hc1 : c < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃)
    (hh : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c) (hk : ∀ j, tsupport (k j) ⊆ f ⁻¹' Ioo c₁ c₂)
    (hv : ∀ a, fderiv ℝ f a = 0 → f a < v → f a < c) (hρ : 0 < ρ)
    (hband : ∀ i a, fderiv ℝ f a = 0 →
      Disjoint (tsupport (Sum.elim h k i)) (f ⁻¹' Ioo (f a - ρ) (f a + ρ)))
    (hslab : ∀ p x, fderiv ℝ f p = 0 → f p = v →
      x ∈ Flow.unstableSet (negativeGradientFlow f hf) p → f x = c₃ →
      f (negativeGradientFlow f hf T x) ∈ Ioo c c₁ ∧
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ κ)).comp
          ((fderiv ℝ (perturbedFlow f k hf (fun j ↦ (hka j).contDiff)
              (fun j ↦ (hka j).hasCompactSupport) T) (x, 0)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ κ)))) :
            EuclideanSpace ℝ κ →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ f (negativeGradientFlow f hf T x)) = ⊤) :
    ∃ δ > 0, ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (ι ⊕ κ))), ‖s‖ < δ →
      ∀ a ∈ hfin.toFinset ×ˢ hfin.toFinset, f a.1 = v →
      ∀ ⦃K₁ : ℝ≥0⦄ (hG : LipschitzWith K₁ (∇ (perturb f (Sum.elim h k) s))),
      TransverseAtLevel f hf (perturb f (Sum.elim h k) s) hG a.1 a.2 c₃ T := by
  have hfs2 : ContDiff ℝ 2 f :=
    hfs.of_le (WithTop.coe_le_coe.2 (two_le_of_finrank_add_two_le hr))
  have hadm : ∀ i : ι ⊕ κ, IsAdmissiblePerturbation f (Sum.elim h k i) := Sum.rec hha hka
  have hA : ∀ a ∈ hfin.toFinset ×ˢ hfin.toFinset, ∃ δ > 0, ∀ᵐ s
      ∂(volume : Measure (EuclideanSpace ℝ (ι ⊕ κ))), ‖s‖ < δ → f a.1 = v →
      ∀ ⦃K₁ : ℝ≥0⦄ (hG : LipschitzWith K₁ (∇ (perturb f (Sum.elim h k) s))),
      TransverseAtLevel f hf (perturb f (Sum.elim h k) s) hG a.1 a.2 c₃ T := fun a ha ↦ by
    by_cases hpv : f a.1 = v
    · have hp : fderiv ℝ f a.1 = 0 := (hfin.mem_toFinset.1 (Finset.mem_product.1 ha).1).2
      have hq : fderiv ℝ f a.2 = 0 := (hfin.mem_toFinset.1 (Finset.mem_product.1 ha).2).2
      have hrpq : ((morseIndex f a.1 - morseIndex f a.2 : ℕ) : WithTop ℕ∞) + 2 ≤
          (r : WithTop ℕ∞) := by
        have h0 := morseIndex_le_finrank (f := f) (x := a.1)
        generalize hm : morseIndex f a.1 - morseIndex f a.2 = m
        have h1 : m + 2 ≤ finrank ℝ E + 2 := by omega
        have h2 : ((m + 2 : ℕ) : ℕ∞) ≤ r := le_trans (by exact_mod_cast h1) hr
        simpa using WithTop.coe_le_coe.2 h2
      obtain ⟨δ, hδ, h1⟩ := exists_pos_ae_transverseAtLevel volume (r := r) hfs hf hadm
        (Sum.rec hhr hkr) hka (fun j ↦ rfl) h23 (fun j z hz ↦ (hk j hz).1)
        (Sum.rec (fun i z hz ↦ (mem_Iio.1 (hh i hz)).trans (hc1.trans h12))
          fun j z hz ↦ (hk j hz).2)
        (hasNondegenerateCriticalPointsOn_iff.1 hM (mem_univ _) hp)
        (hasNondegenerateCriticalPointsOn_iff.1 hM (mem_univ _) hq) hrpq hρ
        (fun i ↦ hband i a.2 hq)
        (isCompact_unstableSet_inter_level_of_isCompact_sublevel hfs2 hf hM (by rwa [hpv])
          fun b hb hlt ↦ (hv b hb.fderiv_eq_zero (hpv ▸ hlt)).trans (hc1.trans (h12.trans h23)))
        fun x hx ↦ ⟨(hslab a.1 x hp hpv hx.1 hx.2).1.2, (hslab a.1 x hp hpv hx.1 hx.2).2⟩
      exact ⟨δ, hδ, h1.mono fun s hs hsδ _ ↦ hs hsδ⟩
    · exact ⟨1, one_pos, .of_forall fun s _ h ↦ absurd h hpv⟩
  choose! δ hδ hae using hA
  -- A positive lower bound of the finitely many radii.
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ > 0, ∀ a ∈ hfin.toFinset ×ˢ hfin.toFinset, δ₀ ≤ δ a := by
    obtain hempty | hne := (hfin.toFinset ×ˢ hfin.toFinset).eq_empty_or_nonempty
    · exact ⟨1, one_pos, fun a ha ↦ by rw [hempty] at ha; exact absurd ha (Finset.notMem_empty a)⟩
    · exact ⟨_, (Finset.lt_inf'_iff hne).2 hδ, fun a ha ↦ Finset.inf'_le δ ha⟩
  refine ⟨δ₀, hδ₀, ?_⟩
  filter_upwards [(Filter.eventually_all_finset _).2 hae] with s hs hsδ a ha
  exact hs a ha (hsδ.trans_le (hle a ha))

/-! ### The induction over the critical values -/

/-- There is one admissible `C^r` family, supported below the level `c` and away from a band
around every critical value, such that for almost every small parameter all pairs with source
below the level `c` are transverse. -/
private def AeBelow (f : E → ℝ) (r : ℕ∞) (c : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (h : ι → E → ℝ), (∀ i, IsAdmissiblePerturbation f (h i)) ∧
    (∀ i, ContDiff ℝ r (h i)) ∧ (∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c) ∧
    (∃ ρ > 0, ∀ i a, fderiv ℝ f a = 0 →
      Disjoint (tsupport (h i)) (f ⁻¹' Ioo (f a - ρ) (f a + ρ))) ∧
    ∃ ε > 0, ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ ι)), ‖s‖ < ε → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))), TransverseBelow f (perturb f h s) hf' c

/-- Below all critical values there is nothing to prove. -/
private theorem AeBelow.of_forall_le {r : ℕ∞} {c : ℝ}
    (hc : ∀ a, fderiv ℝ f a = 0 → c ≤ f a) : AeBelow f r c := by
  refine ⟨Empty, inferInstance, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim,
    ⟨1, one_pos, fun i ↦ i.elim⟩, 1, one_pos, .of_forall fun s _ K' hf' p q y hp _ hpc _ ↦ ?_⟩
  rw [Subsingleton.elim s 0, perturb_zero] at hp
  exact absurd hpc (not_lt.2 (hc p hp.fderiv_eq_zero))

omit [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] in
/-- **A band around every critical value avoided by the new family.** If the supports of `h`
avoid the bands of half-width `ρ₀` around the critical values, and the slab family `k` below `v`
is supported in `c₁ < f < c₂` with no critical value in `[c, v)`, then the supports of
`Sum.elim h k` avoid the bands of half-width `min ρ₀ (min (c₁ - c) (v - c₂))`. -/
private theorem disjoint_tsupport_sumElim_band {c c₁ c₂ v ρ₀ : ℝ}
    (hband₀ : ∀ i a, fderiv ℝ f a = 0 →
      Disjoint (tsupport (h i)) (f ⁻¹' Ioo (f a - ρ₀) (f a + ρ₀)))
    (hk : ∀ j, tsupport (k j) ⊆ f ⁻¹' Ioo c₁ c₂)
    (hv : ∀ a, fderiv ℝ f a = 0 → f a < v → f a < c) (i : ι ⊕ κ) (a : E)
    (ha : fderiv ℝ f a = 0) :
    Disjoint (tsupport (Sum.elim h k i)) (f ⁻¹' Ioo (f a - min ρ₀ (min (c₁ - c) (v - c₂)))
      (f a + min ρ₀ (min (c₁ - c) (v - c₂)))) := by
  set ρ := min ρ₀ (min (c₁ - c) (v - c₂))
  have hρ0 : ρ ≤ ρ₀ := min_le_left _ _
  rcases i with i | j
  · exact (hband₀ i a ha).mono_right (preimage_mono (Ioo_subset_Ioo (by linarith) (by linarith)))
  · refine disjoint_left.2 fun z hz hz' ↦ ?_
    have hz1 := hk j hz
    simp only [mem_preimage, mem_Ioo] at hz1 hz'
    have hρ1 : ρ ≤ c₁ - c := (min_le_right _ _).trans (min_le_left _ _)
    have hρ2 : ρ ≤ v - c₂ := (min_le_right _ _).trans (min_le_right _ _)
    rcases lt_or_ge (f a) v with hav | hav
    · linarith [hv a ha hav]
    · linarith

/-- **The induction step.** If no critical value lies in `[c, v)` and every critical value below
`c'` is below `c` or equal to `v`, the statement below the level `c` gives the statement below the
level `c'`: add to the family the slab family below `v`, and take the joint parameter. -/
private theorem AeBelow.step {r : ℕ∞} (hr : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ r)
    (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f))
    (hM : HasNondegenerateCriticalPointsOn f univ)
    {c v c' : ℝ} (hcompact : IsCompact {z | f z ≤ v}) (hcv : c < v) (hvc' : v ≤ c')
    (hv : ∀ a, fderiv ℝ f a = 0 → f a < v → f a < c)
    (hc' : ∀ a, fderiv ℝ f a = 0 → f a < c' → f a < c ∨ f a = v) (H : AeBelow f r c) :
    AeBelow f r c' := by
  obtain ⟨ι, _, h, hha, hhr, hh, ⟨ρ₀, hρ₀, hband₀⟩, ε₀, hε₀, hae₀⟩ := H
  have hr2 : (2 : ℕ∞) ≤ r := two_le_of_finrank_add_two_le hr
  have hfs2 : ContDiff ℝ 2 f := hfs.of_le (WithTop.coe_le_coe.2 hr2)
  -- The sublevel set at `v` contains only finitely many critical points.
  have hfin : {x ∈ {z | f z ≤ v} | fderiv ℝ f x = 0}.Finite :=
    (hM.mono (subset_univ _)).finite_setOfPred_fderiv_eq_zero hcompact
      (hfs2.continuous_fderiv two_ne_zero).continuousOn
  obtain ⟨c₁, c₂, c₃, T, n, k, hka, hc1, h12, h23, h3v, -, hkr, hk, hslab⟩ :=
    exists_slab_admissible_family hr2 hfs hf hM hcompact hcv hv
  have hadm : ∀ i : ι ⊕ Fin n, IsAdmissiblePerturbation f (Sum.elim h k i) := Sum.rec hha hka
  -- A band around every critical value avoided by all supports.
  set ρ := min ρ₀ (min (c₁ - c) (v - c₂))
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min (by linarith) (by linarith))
  refine ⟨ι ⊕ Fin n, inferInstance, Sum.elim h k, hadm, Sum.rec hhr hkr, Sum.rec
    (fun i z hz ↦ (mem_Iio.1 (hh i hz)).trans (hcv.trans_le hvc'))
    (fun j z hz ↦ (mem_Ioo.1 (hk j hz)).2.trans ((h23.trans h3v).trans_le hvc')),
    ⟨ρ, hρ, disjoint_tsupport_sumElim_band hband₀ hk hv⟩, ?_⟩
  -- Small parameters keep the nondegenerate critical points.
  obtain ⟨δ₀, hδ₀, hiff₀⟩ := exists_pos_forall_isNondegenerateCriticalPoint_perturb_iff
    (hfs2.of_le one_le_two) (fun i ↦ (hha i).contDiff.of_le one_le_two)
    (fun i ↦ (hha i).hasCompactSupport) fun i ↦ (hha i).disjoint
  obtain ⟨δ₂, hδ₂, hiff₂⟩ := exists_pos_forall_isNondegenerateCriticalPoint_perturb_iff
    (hfs2.of_le one_le_two) (fun i ↦ (hadm i).contDiff.of_le one_le_two)
    (fun i ↦ (hadm i).hasCompactSupport) fun i ↦ (hadm i).disjoint
  -- For almost every small joint parameter, all pairs of the level `v` are transverse.
  obtain ⟨δ₁, hδ₁, hae⟩ := exists_pos_ae_forall_transverseAtLevel hr hfs hf hM hcompact hfin hha
    hhr hka hkr hc1 h12 h23 hh hk hv hρ (disjoint_tsupport_sumElim_band hband₀ hk hv) hslab
  refine ⟨min (min ε₀ δ₀) (min δ₁ δ₂), lt_min (lt_min hε₀ hδ₀) (lt_min hδ₁ hδ₂), ?_⟩
  -- Under the projection to the lower block, preimages of Haar-null sets are Haar-null.
  have hL : Function.Surjective ((LinearMap.fst ℝ _ _).comp
      ((WithLp.linearEquiv 2 ℝ _).toLinearMap.comp
        (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 fun _ : ι ⊕ Fin n ↦ ℝ).toLinearEquiv.toLinearMap) :
      EuclideanSpace ℝ (ι ⊕ Fin n) →ₗ[ℝ] EuclideanSpace ℝ ι) := fun s₀ ↦
    ⟨(PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 fun _ ↦ ℝ).symm (WithLp.toLp 2 (s₀, 0)), by simp⟩
  filter_upwards [(LinearMap.quasiMeasurePreserving_of_surjective _ hL volume volume).ae hae₀, hae]
    with s hs₀ hs₁ hsε K' hf'
  set e := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 fun _ : ι ⊕ Fin n ↦ ℝ
  have hs₀n : ‖(e s).fst‖ ≤ ‖s‖ := (WithLp.norm_fst_le (x := e s)).trans_eq (e.norm_map s)
  have heq : perturb (perturb f h (e s).fst) k (e s).snd = perturb f (Sum.elim h k) s := by
    rw [perturb_perturb_sumElim]
    congr 1
    exact e.symm_apply_apply s
  obtain ⟨K₀, hg⟩ := exists_lipschitzWith_gradient_perturb (hfs2.differentiable (by norm_num)) hf
    (fun i ↦ (hha i).contDiff) (fun i ↦ (hha i).hasCompactSupport) (e s).fst
  -- The perturbation by the concatenated family is the perturbation in two steps.
  have key : ∀ (F : E → ℝ) {K₁ : ℝ≥0} (hF : LipschitzWith K₁ (∇ F)),
      F = perturb (perturb f h (e s).fst) k (e s).snd →
      (∀ x, IsNondegenerateCriticalPoint F x ↔ IsNondegenerateCriticalPoint f x) →
      (∀ ⦃p q : E⦄, fderiv ℝ f p = 0 → f p = v → fderiv ℝ f q = 0 → f q < c →
        TransverseAtLevel f hf F hF p q c₃ T) →
      TransverseBelow f F hF c' := by
    rintro F K₁ hF rfl hiff hstep
    exact TransverseBelow.step hfs2 hf hha hka hF hc1 h12 h23 h3v hh hk hv hc'
      (hiff₀ _ (hs₀n.trans_lt (hsε.trans_le ((min_le_left _ _).trans (min_le_right _ _)))))
      hiff (hs₀ (hs₀n.trans_lt (hsε.trans_le ((min_le_left _ _).trans (min_le_left _ _)))) hg)
      hstep
  exact key _ hf' heq.symm (hiff₂ s (hsε.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    fun p q hp hpv hq hqc ↦ hs₁ (hsε.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (p, q)
      (Finset.mem_product.2 ⟨hfin.mem_toFinset.2 ⟨hpv.le, hp⟩,
        hfin.mem_toFinset.2 ⟨(hqc.trans hcv).le, hq⟩⟩) hpv hf'

/-- The statement holds below every level, by induction on the number of critical values below
it, which are finitely many since the sublevel sets are compact. -/
private theorem aeBelow {r : ℕ∞} (hr : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ r)
    (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f))
    (hM : HasNondegenerateCriticalPointsOn f univ)
    (c : ℝ) (hcompact : IsCompact {z | f z ≤ c}) : AeBelow f r c := by
  classical
  have hfs2 : ContDiff ℝ 2 f :=
    hfs.of_le (WithTop.coe_le_coe.2 (two_le_of_finrank_add_two_le hr))
  have hfin : {x ∈ {z | f z ≤ c} | fderiv ℝ f x = 0}.Finite :=
    (hM.mono (subset_univ _)).finite_setOfPred_fderiv_eq_zero hcompact
      (hfs2.continuous_fderiv two_ne_zero).continuousOn
  -- The sublevel sets at lower levels are closed in `{f ≤ c}`, so compact as well.
  have hcompact' : ∀ c' ≤ c, IsCompact {z | f z ≤ c'} := fun c' hc' ↦
    hcompact.of_isClosed_subset (isClosed_le hfs2.continuous continuous_const)
      fun _ hz ↦ le_trans hz hc'
  set V : Finset ℝ := hfin.toFinset.image f
  have hmem : ∀ a, fderiv ℝ f a = 0 → f a ≤ c → f a ∈ V := fun a ha hac ↦
    Finset.mem_image_of_mem f (hfin.mem_toFinset.2 ⟨hac, ha⟩)
  suffices H : ∀ n : ℕ, ∀ c' ≤ c, (V.filter (· < c')).card ≤ n → AeBelow f r c' from
    H _ c le_rfl le_rfl
  intro n
  induction n with
  | zero =>
    intro c' hc'c hc
    refine AeBelow.of_forall_le fun a ha ↦ not_lt.1 fun hlt ↦ ?_
    have h1 : f a ∈ V.filter (· < c') :=
      Finset.mem_filter.2 ⟨hmem a ha (hlt.le.trans hc'c), hlt⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at h1
    exact Finset.notMem_empty _ h1
  | succ n ih =>
    intro c' hc'c hc
    by_cases hne : (V.filter (· < c')).Nonempty
    · -- The largest critical value `v` below `c'`, and a level `c₀` just below it.
      obtain ⟨-, hvc⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
      obtain ⟨c₀, hc₀, hlow⟩ : ∃ c₀ < (V.filter (· < c')).max' hne,
          ∀ w ∈ V, w < (V.filter (· < c')).max' hne → w < c₀ := by
        generalize (V.filter (· < c')).max' hne = v
        have : Nonempty {w : ℝ // w < v} := ⟨⟨v - 1, sub_one_lt v⟩⟩
        obtain ⟨M, hM⟩ := Finset.exists_le ((V.filter (· < v)).subtype (· < v))
        obtain ⟨c₀, hMc, hc₀⟩ := exists_between M.property
        exact ⟨c₀, hc₀, fun w hw hwv ↦ (Subtype.coe_le_coe.2 (hM ⟨w, hwv⟩
          (Finset.mem_subtype.2 (Finset.mem_filter.2 ⟨hw, hwv⟩)))).trans_lt hMc⟩
      have hmem' : ∀ a, fderiv ℝ f a = 0 → f a < c' → f a ∈ V.filter (· < c') := fun a ha hlt ↦
        Finset.mem_filter.2 ⟨hmem a ha (hlt.le.trans hc'c), hlt⟩
      refine AeBelow.step hr hfs hf hM (hcompact' _ (hvc.le.trans hc'c)) hc₀ hvc.le
        (fun a ha hlt ↦ hlow _ (Finset.mem_filter.1 (hmem' a ha (hlt.trans hvc))).1 hlt)
        (fun a ha hlt ↦ ?_) (ih c₀ ((hc₀.trans hvc).le.trans hc'c) ?_)
      · rcases (Finset.le_max' (V.filter (· < c')) _ (hmem' a ha hlt)).lt_or_eq with h | h
        · exact Or.inl (hlow _ (Finset.mem_filter.1 (hmem' a ha hlt)).1 h)
        · exact Or.inr h
      · have hsub : V.filter (· < c₀) ⊂ V.filter (· < c') := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
            exact Finset.mem_filter.2 ⟨hw1, hw2.trans (hc₀.trans hvc)⟩
          · have h1 : (V.filter (· < c')).max' hne ∈ V.filter (· < c₀) := by
              rw [heq]
              exact Finset.max'_mem _ hne
            exact lt_asymm (Finset.mem_filter.1 h1).2 hc₀
        exact Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le hc)
    · exact AeBelow.of_forall_le fun a ha ↦ not_lt.1 fun hlt ↦
        hne ⟨f a, Finset.mem_filter.2 ⟨hmem a ha (hlt.le.trans hc'c), hlt⟩⟩

/-- **Almost every small perturbation is Morse–Smale below a level.** Let `f` be a `C^r` function
on a finite-dimensional real inner product space `E`, with `r ≥ dim E + 2`, whose gradient is
globally Lipschitz and whose critical points are nondegenerate, and let `c` be a level whose
sublevel set `{f ≤ c}` is compact; `f` may have infinitely many critical points. Then there are a
finite family `h` of admissible `C^r` perturbations of `f`, supported below the level `c`, and
`ε > 0` such that, for almost every parameter `s` with `‖s‖ < ε`, the function `f + ∑ sᵢ hᵢ` has
the same critical points as `f`, all of them nondegenerate, and its unstable set of `p` and stable
set of `q` are transverse for all critical points `p` and `q` with `f p < c`. -/
theorem exists_ae_transverse_perturb_below {r : ℕ∞} (hr : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ r)
    (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f))
    (hM : HasNondegenerateCriticalPointsOn f univ)
    (c : ℝ) (hcompact : IsCompact {z | f z ≤ c}) :
    ∃ (ι : Type) (_ : Fintype ι) (h : ι → E → ℝ), (∀ i, IsAdmissiblePerturbation f (h i)) ∧
      (∀ i, ContDiff ℝ r (h i)) ∧ (∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c) ∧
      ∃ ε > 0, ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ ι)), ‖s‖ < ε →
        (∀ x, fderiv ℝ (perturb f h s) x = 0 ↔ fderiv ℝ f x = 0) ∧
        (∀ x, IsNondegenerateCriticalPoint (perturb f h s) x ↔
          IsNondegenerateCriticalPoint f x) ∧
        ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))) ⦃p q y : E⦄,
          IsNondegenerateCriticalPoint (perturb f h s) p →
          IsNondegenerateCriticalPoint (perturb f h s) q → f p < c →
          y ∈ Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p →
          y ∈ Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q →
          Submodule.span ℝ
              (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p) y) ⊔
            Submodule.span ℝ
              (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q) y) =
            ⊤ := by
  obtain ⟨ι, _, h, hha, hhr, hh, -, ε, hε, hae⟩ := aeBelow hr hfs hf hM c hcompact
  have hfs1 : ContDiff ℝ 1 f :=
    (hfs.of_le (WithTop.coe_le_coe.2 (two_le_of_finrank_add_two_le hr))).of_le one_le_two
  obtain ⟨δ, hδ, hiff⟩ := exists_pos_forall_isNondegenerateCriticalPoint_perturb_iff hfs1
    (fun i ↦ (hha i).contDiff.of_le one_le_two) (fun i ↦ (hha i).hasCompactSupport)
    fun i ↦ (hha i).disjoint
  obtain ⟨δ', hδ', hcrit⟩ := exists_pos_forall_fderiv_perturb_eq_zero_iff hfs1
    (fun i ↦ (hha i).contDiff.of_le one_le_two) (fun i ↦ (hha i).hasCompactSupport)
    fun i ↦ (hha i).disjoint
  refine ⟨ι, inferInstance, h, hha, hhr, hh, min ε (min δ δ'), lt_min hε (lt_min hδ hδ'), ?_⟩
  filter_upwards [hae] with s htr hs
  refine ⟨hcrit s (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))),
    hiff s (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
    fun K' hf' p q y hp hq hpc hyu hys ↦ ?_⟩
  exact htr (hs.trans_le (min_le_left _ _)) hf' hp hq hpc ⟨hyu, hys⟩

/-- **Almost every small perturbation is Morse–Smale.** Let `f` be a `C^r` function on a
finite-dimensional real inner product space `E`, with `r ≥ dim E + 2`, whose gradient is globally
Lipschitz, whose critical points are nondegenerate and finite in number, and whose sublevel sets
are compact. Then there are a finite family `h` of admissible `C^r` perturbations of `f` and
`ε > 0` such that, for almost every parameter `s` with `‖s‖ < ε`, the function `f + ∑ sᵢ hᵢ` has
the same critical points as `f`, all of them nondegenerate, and satisfies the Morse–Smale
condition. -/
theorem exists_ae_isMorseSmale_perturb {r : ℕ∞} (hr : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ r)
    (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f))
    (hM : HasNondegenerateCriticalPointsOn f univ)
    (hcompact : ∀ c : ℝ, IsCompact {z | f z ≤ c}) (hfin : {x | fderiv ℝ f x = 0}.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (h : ι → E → ℝ), (∀ i, IsAdmissiblePerturbation f (h i)) ∧
      (∀ i, ContDiff ℝ r (h i)) ∧ ∃ ε > 0, ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ ι)),
        ‖s‖ < ε → (∀ x, fderiv ℝ (perturb f h s) x = 0 ↔ fderiv ℝ f x = 0) ∧
        (∀ x, IsNondegenerateCriticalPoint (perturb f h s) x ↔
          IsNondegenerateCriticalPoint f x) ∧
        ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
          IsMorseSmale (perturb f h s) hf' := by
  -- All critical values lie below some level `M + 1`.
  obtain ⟨M, hMub⟩ := (hfin.image f).bddAbove
  obtain ⟨ι, _, h, hha, hhr, -, ε, hε, hae⟩ :=
    exists_ae_transverse_perturb_below hr hfs hf hM (M + 1) (hcompact (M + 1))
  refine ⟨ι, inferInstance, h, hha, hhr, ε, hε, ?_⟩
  filter_upwards [hae] with s hs hsε
  obtain ⟨hcrit, hiff, htr⟩ := hs hsε
  refine ⟨hcrit, hiff, fun K' hf' ↦ .of_forall fun p q y hp hq hy ↦ htr hf' hp hq ?_ hy.1 hy.2⟩
  exact (hMub (mem_image_of_mem f ((hiff p).1 hp).fderiv_eq_zero)).trans_lt (lt_add_one M)

/-- **Morse–Smale perturbations exist arbitrarily close to `f`.** In the setting of
`exists_ae_isMorseSmale_perturb`, there is a finite family `h` of admissible `C^r` perturbations of
`f` such that, for parameters `s` arbitrarily close to `0`, the function `f + ∑ sᵢ hᵢ` has the same
critical points as `f`, all of them nondegenerate, and satisfies the Morse–Smale condition. -/
theorem exists_isMorseSmale_perturb {r : ℕ∞} (hr : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ r)
    (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f))
    (hM : HasNondegenerateCriticalPointsOn f univ)
    (hcompact : ∀ c : ℝ, IsCompact {z | f z ≤ c}) (hfin : {x | fderiv ℝ f x = 0}.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (h : ι → E → ℝ), (∀ i, IsAdmissiblePerturbation f (h i)) ∧
      (∀ i, ContDiff ℝ r (h i)) ∧ ∀ ε > 0, ∃ s : EuclideanSpace ℝ ι, ‖s‖ < ε ∧
        (∀ x, fderiv ℝ (perturb f h s) x = 0 ↔ fderiv ℝ f x = 0) ∧
        (∀ x, IsNondegenerateCriticalPoint (perturb f h s) x ↔
          IsNondegenerateCriticalPoint f x) ∧
        ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (perturb f h s))),
          IsMorseSmale (perturb f h s) hf' := by
  obtain ⟨ι, _, h, hha, hhr, ε₀, hε₀, hae⟩ :=
    exists_ae_isMorseSmale_perturb hr hfs hf hM hcompact hfin
  refine ⟨ι, inferInstance, h, hha, hhr, fun ε hε ↦ ?_⟩
  obtain ⟨s, hsb, hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (s := Metric.ball (0 : EuclideanSpace ℝ ι) (min ε ε₀))
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 (lt_min hε hε₀))).ne'
    (ae_restrict_of_ae hae)
  have hsn : ‖s‖ < min ε ε₀ := mem_ball_zero_iff.1 hsb
  exact ⟨s, hsn.trans_le (min_le_left _ _), hs (hsn.trans_le (min_le_right _ _))⟩

end TauCeti

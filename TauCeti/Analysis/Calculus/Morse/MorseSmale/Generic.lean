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
import TauCeti.Analysis.Calculus.Morse.LevelSlice
import TauCeti.Dynamics.Flow.LevelCrossing
import TauCeti.Dynamics.Flow.TangentCone

/-!
# Morse–Smale perturbations arbitrarily close to a Morse function

Let `f` be a `C^r` function on a finite-dimensional real inner product space `E`, with
`r ≥ dim E + 2`, whose gradient is globally Lipschitz, whose critical points are nondegenerate and
finite in number, and whose sublevel sets are compact. This file proves that there is a finite
family `h` of admissible `C^r` perturbations of `f` (`TauCeti.IsAdmissiblePerturbation`) such that,
for parameters `s` arbitrarily close to `0`, the function `f_s = f + ∑ sᵢ hᵢ` (`TauCeti.perturb`)
has the same critical points as `f`, all nondegenerate, and satisfies the Morse–Smale condition
`TauCeti.IsMorseSmale` (`TauCeti.exists_isMorseSmale_perturb`). The family does not depend on how
small the parameter is asked to be, so `f_s - f` tends to `0` with `s` in every vector space
topology on a space of functions containing the `hᵢ`.

The statement gives good parameters arbitrarily close to `0`, for one family fixed in advance, not
that almost every small parameter is good: the step at one critical level holds for almost every
parameter of the family of that level, for each fixed value of the parameters of the lower levels,
and no measurability of the set of good parameters is proved that would let these statements be
combined.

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
* **Lower perturbations do not matter** (`TauCeti.range_fst_fderiv_perturbedFlow_perturb_sup_span`).
  The orbits from `C` stay above the level `c` up to the time `T`. So replacing `f` by a
  perturbation `g` supported below `c` changes neither the time-`T` flow from `C` nor its parameter
  derivative, and the family `k`, chosen for `f`, has the same property for `g`. This is what
  allows one family to be fixed before the parameters are chosen.
* **The step for almost every parameter.** The single-pair theorem, applied to `g` and `k` for each
  pair of critical points with source of value `v`, gives transversality at the time-`T` images of
  `C` for almost every small parameter of `k`. Every trajectory from such a source to another
  critical point crosses the level `c₃` inside `C`, and transversality propagates along
  trajectories, so these pairs are transverse.
* **Sources below the slab are not affected**
  (`TauCeti.span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb`). A
  perturbation supported above the value of `p` changes neither the unstable set of `p` nor the
  stable sets near it, so the pairs with lower source, already transverse, stay transverse.

The induction runs upward over the critical values, adding the slab family of each to the family
(`TauCeti.perturb_perturb_sumElim`) and choosing its parameter small.

## Main results

* `TauCeti.exists_isMorseSmale_perturb`: for one fixed admissible family there are Morse–Smale
  perturbations of `f` with parameters arbitrarily close to `0`.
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
Lipschitz gradient, nondegenerate critical points, finitely many of them, and compact sublevel sets.
Let `v` be a level and `c < v` such that no critical value lies in `[c, v)`. Then there are levels
`c < c₁ < c₂ < c₃ < v`, a time `T > 0` and a finite family `k` of admissible `C^r` perturbations
supported in the slab `c₁ < f < c₂` such that, for every point `x` at the level `c₃` of the unstable
set of a critical point of value `v`: the flow carries `x` at time `T` strictly between the levels
`c` and `c₁`, and the derivative at `0` of the parameter `s ↦ φ^{f + ∑ sᵢ kᵢ}_T x` spans `E`
together with the flow direction. -/
theorem exists_slab_admissible_family {r : ℕ∞} (hr : 2 ≤ r) (hfs : ContDiff ℝ r f)
    (hf : LipschitzWith K (∇ f)) (hM : HasNondegenerateCriticalPointsOn f univ)
    (hcompact : ∀ c : ℝ, IsCompact {z | f z ≤ c}) (hfin : {x | fderiv ℝ f x = 0}.Finite)
    {c v : ℝ} (hcv : c < v) (hv : ∀ a, fderiv ℝ f a = 0 → f a < v → f a < c) :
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
  have hC : IsCompact C := isCompact_biUnion_unstableSet_inter_level hfs2 hf hM hcompact hfin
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

/-- **Transversality at a source on the level `v`.** Let `g = perturb f h s₀` with `h` supported
below the level `c`, and `G = perturb g k s₁` with `k` supported in the slab `c₁ < f < c₂`, where
`c < c₁` and `c₂ < c₃ < v`, and no critical value of `f` lies in `[c, v)`. Let `p` be a critical
point of value `v`. If the unstable set of `p` and the stable set of `q` for `G` are transverse at
the time-`T` image of every point at the level `c₃` of the unstable set of `p` for `f`, they are
transverse at every point. -/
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
    (hstep : ∀ ⦃x : E⦄, x ∈ Flow.unstableSet (negativeGradientFlow f hf) p → f x = c₃ →
      negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG T x ∈
        Flow.stableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) q →
      Submodule.span ℝ (tangentConeAt ℝ
          (Flow.unstableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) p)
          (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG T x)) ⊔
        Submodule.span ℝ (tangentConeAt ℝ
          (Flow.stableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) q)
          (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG T x)) = ⊤) :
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
    rw [hGdef, perturb_apply_of_forall_notMem_tsupport s₁ fun j hmem ↦
        disjoint_left.1 (hka j).disjoint hmem ha,
      hgdef, perturb_apply_of_forall_notMem_tsupport s₀ fun i hmem ↦
        disjoint_left.1 (hha i).disjoint hmem ha]
  have hgk : ∀ j, tsupport (k j) ⊆ g ⁻¹' Iio c₂ := fun j ↦ ((hk j).trans
    (preimage_subset_preimage_perturb hh s₀ fun _ hw ↦ hc1.le.trans hw.1.le)).trans
    (preimage_mono Ioo_subset_Iio_self)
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
  have h1 := hstep hxuf ht₀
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
source below `c` are transverse for `g`, and the pairs with source of value `v` are transverse for
`G` at the time-`T` images of the level `c₃`, then the pairs with source below `c'` are transverse
for `G`. -/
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
    (hstep : ∀ ⦃p q x : E⦄, fderiv ℝ f p = 0 → f p = v → fderiv ℝ f q = 0 →
      x ∈ Flow.unstableSet (negativeGradientFlow f hf) p → f x = c₃ →
      negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG T x ∈
        Flow.stableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) q →
      Submodule.span ℝ (tangentConeAt ℝ
          (Flow.unstableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) p)
          (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG T x)) ⊔
        Submodule.span ℝ (tangentConeAt ℝ
          (Flow.stableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) q)
          (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG T x)) = ⊤) :
    TransverseBelow f (perturb (perturb f h s₀) k s₁) hG c' := by
  intro p q y hp hq hpc hy
  have hpf := ((hiff p).1 hp).fderiv_eq_zero
  have hqf := ((hiff q).1 hq).fderiv_eq_zero
  rcases hc' p hpf hpc with hlt | hpv
  · -- The source lies below the supports of `k`: nothing changes near its unstable set.
    have hgd : Differentiable ℝ (perturb f h s₀) :=
      (contDiff_perturb hfs (fun i ↦ (hha i).contDiff) s₀).differentiable (by norm_num)
    have hgk : ∀ j, tsupport (k j) ⊆ perturb f h s₀ ⁻¹' Ioi c₁ := fun j ↦ ((hk j).trans
      (preimage_subset_preimage_perturb hh s₀ fun _ hw ↦ hc1.le.trans hw.1.le)).trans
      (preimage_mono Ioo_subset_Ioi_self)
    have hgp : perturb f h s₀ p < c₁ := by
      rw [perturb_apply_of_forall_notMem_tsupport s₀ fun i hmem ↦
        disjoint_left.1 (hha i).disjoint hmem hpf]
      exact hlt.trans hc1
    have hy' := (mem_unstableSet_inter_stableSet_of_perturb hgd hg hG hgk hgp hy).1
    rw [span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb hgd hg hG hgk hgp
      hy]
    exact htr ((hiff₀ p).2 ((hiff p).1 hp)) ((hiff₀ q).2 ((hiff q).1 hq)) hlt hy'
  · exact span_eq_top_of_value_eq hfs hf hha hka hg hG hc1 h12 h23 h3v hh hk hv hp hpf hqf hpv hy
      fun x hxu hx3 hxs ↦ hstep hpf hpv hqf hxu hx3 hxs

/-! ### The step at one critical level, for almost every small parameter -/

/-- Finitely many properties that each hold for almost every small parameter hold together for
almost every small parameter. -/
private theorem exists_pos_ae_forall_mem_finset {α : Type*} (ν : Measure (EuclideanSpace ℝ κ))
    (t : Finset α) {A : α → EuclideanSpace ℝ κ → Prop}
    (hA : ∀ a ∈ t, ∃ δ > 0, ∀ᵐ s ∂ν, ‖s‖ < δ → A a s) :
    ∃ δ > 0, ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ a ∈ t, A a s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, .of_forall fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a t ha ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := hA a (Finset.mem_insert_self _ _)
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih fun b hb ↦ hA b (Finset.mem_insert_of_mem hb)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    filter_upwards [h₁, h₂] with s hs₁ hs₂ hs b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hs₁ (hs.trans_le (min_le_left _ _))
    · exact hs₂ (hs.trans_le (min_le_right _ _)) b hb

/-- **One pair with source on the level `v`, for almost every small parameter.** Let
`g = perturb f h s₀` with `h` supported below the level `c`, and let `k` be a family supported in
the slab `c₁ < f < c₂`, with `c < c₁ < c₂ < c₃`. Suppose that the flow of `f` carries the level `c₃`
of the unstable set of `p` at time `T` strictly between the levels `c` and `c₁`, with the parameter
derivative for the family `k` spanning `E` together with the flow direction. Then for almost every
small `s₁` the unstable set of `p` and the stable set of `q` for `perturb g k s₁` are transverse at
the time-`T` images of that level. -/
private theorem exists_pos_ae_span_eq_top_of_value_eq (ν : Measure (EuclideanSpace ℝ κ))
    [ν.IsAddHaarMeasure] {r : ℕ∞} (hr : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ r)
    (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f))
    (hha : ∀ i, IsAdmissiblePerturbation f (h i)) (hhr : ∀ i, ContDiff ℝ r (h i))
    (hka : ∀ j, IsAdmissiblePerturbation f (k j)) (hkr : ∀ j, ContDiff ℝ r (k j))
    {s₀ : EuclideanSpace ℝ ι} {K₀ : ℝ≥0} (hg : LipschitzWith K₀ (∇ (perturb f h s₀)))
    {c c₁ c₂ c₃ T : ℝ} (hc1 : c < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃) (hT : 0 < T)
    (hh : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c) (hk : ∀ j, tsupport (k j) ⊆ f ⁻¹' Ioo c₁ c₂)
    (hiff₀ : ∀ x, IsNondegenerateCriticalPoint (perturb f h s₀) x ↔
      IsNondegenerateCriticalPoint f x)
    {p q : E} (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hC : IsCompact (Flow.unstableSet (negativeGradientFlow f hf) p ∩ {z | f z = c₃}))
    (hslab : ∀ x, x ∈ Flow.unstableSet (negativeGradientFlow f hf) p → f x = c₃ →
      f (negativeGradientFlow f hf T x) ∈ Ioo c c₁ ∧
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ κ)).comp
          ((fderiv ℝ (perturbedFlow f k hf (fun j ↦ (hka j).contDiff)
              (fun j ↦ (hka j).hasCompactSupport) T) (x, 0)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ κ)))) :
            EuclideanSpace ℝ κ →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ f (negativeGradientFlow f hf T x)) = ⊤) :
    ∃ δ > 0, ∀ᵐ s₁ ∂ν, ‖s₁‖ < δ → ∀ ⦃K₁ : ℝ≥0⦄
      (hG : LipschitzWith K₁ (∇ (perturb (perturb f h s₀) k s₁))) ⦃x : E⦄,
      x ∈ Flow.unstableSet (negativeGradientFlow f hf) p → f x = c₃ →
      negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG T x ∈
        Flow.stableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) q →
      Submodule.span ℝ (tangentConeAt ℝ
          (Flow.unstableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) p)
          (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG T x)) ⊔
        Submodule.span ℝ (tangentConeAt ℝ
          (Flow.stableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) q)
          (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG T x)) = ⊤ := by
  set g := perturb f h s₀
  set C := Flow.unstableSet (negativeGradientFlow f hf) p ∩ {z | f z = c₃}
  have hr2 : (2 : WithTop ℕ∞) ≤ r := WithTop.coe_le_coe.2 (two_le_of_finrank_add_two_le hr)
  have hfs2 : ContDiff ℝ 2 f := hfs.of_le hr2
  have hgs : ContDiff ℝ r g := contDiff_perturb hfs hhr s₀
  have hgd : Differentiable ℝ g := (hgs.of_le hr2).differentiable (by norm_num)
  have hgf : ∀ z, c ≤ f z → g z = f z := fun z hz ↦
    perturb_apply_of_tsupport_subset_preimage_Iio hh s₀ hz
  -- The orbits from `C` stay above the supports of `h` up to the time `T`.
  have havoid : ∀ x ∈ C, ∀ τ ∈ uIcc 0 T, ∀ i, negativeGradientFlow f hf τ x ∉ tsupport (h i) :=
    fun x hx τ hτ i hmem ↦ by
      rw [uIcc_of_le hT.le] at hτ
      have h1 : f (negativeGradientFlow f hf τ x) < c := hh i hmem
      have h2 := negativeGradientFlow_orbit_antitone f hf x hτ.2
      exact absurd ((hslab x hx.1 hx.2).1.1.trans_le h2) (not_lt.2 h1.le)
  have hend : ∀ x ∈ C, negativeGradientFlow g hg T x = negativeGradientFlow f hf T x :=
    fun x hx ↦ negativeGradientFlow_perturb_apply_eq hf hg (havoid x hx)
  have hgk : ∀ j, tsupport (k j) ⊆ g ⁻¹' Ioo c₁ c₂ := fun j ↦ (hk j).trans
    (preimage_subset_preimage_perturb hh s₀ fun _ hw ↦ hc1.le.trans hw.1.le)
  have hrpq : ((morseIndex g p - morseIndex g q : ℕ) : WithTop ℕ∞) + 2 ≤ r := by
    have h0 := morseIndex_le_finrank (f := g) (x := p)
    generalize hn : morseIndex g p - morseIndex g q = n
    have h1 : n + 2 ≤ finrank ℝ E + 2 := by omega
    have h2 : ((n + 2 : ℕ) : ℕ∞) ≤ r := le_trans (by exact_mod_cast h1) hr
    simpa using WithTop.coe_le_coe.2 h2
  obtain ⟨δ, hδ, hae⟩ :=
    exists_pos_ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top ν
      hgs hg (fun j ↦ (hka j).hasCompactSupport) hkr ((hiff₀ p).2 hp) ((hiff₀ q).2 hq) hrpq
      (fun j z hz ↦ (hgk j hz).1) (fun j z hz ↦ (hgk j hz).2) hC
      (fun x hx ↦ ((unstableSet_perturb_inter_preimage_Ici hf hg hh p).superset
        ⟨hx.1, by rw [mem_preimage, mem_Ici, hx.2]; exact (hc1.trans (h12.trans h23)).le⟩).1)
      (fun x hx ↦ by
        rw [mem_preimage, mem_Ioi, hgf x (by rw [hx.2]; exact (hc1.trans (h12.trans h23)).le),
          hx.2]
        exact h23)
      (T := T) fun x hx ↦ by
        rw [range_fst_fderiv_perturbedFlow_perturb_sup_span hfs2 hf (fun j ↦ (hka j).contDiff)
          (fun j ↦ (hka j).hasCompactSupport) (fun i ↦ (hha i).contDiff) s₀ hg (havoid x hx)]
        exact (hslab x hx.1 hx.2).2
  obtain ⟨δ', hδ', hlt⟩ := exists_pos_forall_mapsTo_negativeGradientFlow_perturb hgd hg
    (fun j ↦ (hka j).contDiff) (fun j ↦ (hka j).hasCompactSupport) hC
    (isOpen_lt hgd.continuous continuous_const : IsOpen {y | g y < c₁}) (T := T) fun x hx ↦ by
      rw [mem_ofPred_eq, hend x hx, hgf _ (hslab x hx.1 hx.2).1.1.le]
      exact (hslab x hx.1 hx.2).1.2
  refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
  filter_upwards [hae] with s hs hsδ K₁ hG x hxu hx3 hxs
  exact hs (hsδ.trans_le (min_le_left _ _)) hG x ⟨hxu, hx3⟩
    (hlt s (hsδ.trans_le (min_le_right _ _)) hG ⟨hxu, hx3⟩) hxs

/-- A property that holds for almost every small parameter holds for some parameter in every
small ball around `0`. -/
private theorem exists_norm_lt_of_ae {ν : Measure (EuclideanSpace ℝ κ)} [ν.IsAddHaarMeasure]
    {P : EuclideanSpace ℝ κ → Prop} {δ ρ : ℝ} (hae : ∀ᵐ s ∂ν, ‖s‖ < δ → P s) (hρ : 0 < ρ)
    (hρδ : ρ ≤ δ) : ∃ s, ‖s‖ < ρ ∧ P s := by
  have hfreq : ∃ᵐ s ∂ν, s ∈ Metric.ball (0 : EuclideanSpace ℝ κ) ρ :=
    frequently_ae_mem_iff.2 (Metric.isOpen_ball.measure_pos ν (Metric.nonempty_ball.2 hρ)).ne'
  obtain ⟨s, hsb, hs⟩ := (hfreq.and_eventually hae).exists
  have hsρ : ‖s‖ < ρ := mem_ball_zero_iff.1 hsb
  exact ⟨s, hsρ, hs (hsρ.trans_le hρδ)⟩

/-- **All pairs with source on the level `v`, for almost every small parameter.** The conclusion of
`exists_pos_ae_span_eq_top_of_value_eq` for all pairs of critical points of `f` whose source has
value `v` at once, when `f` has finitely many critical points, all nondegenerate, compact sublevel
sets and no critical value in `[c, v)`. -/
private theorem exists_pos_ae_forall_span_eq_top_of_value_eq (ν : Measure (EuclideanSpace ℝ κ))
    [ν.IsAddHaarMeasure] {r : ℕ∞} (hr : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ r)
    (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f))
    (hM : HasNondegenerateCriticalPointsOn f univ)
    (hcompact : ∀ c : ℝ, IsCompact {z | f z ≤ c}) (hfin : {x | fderiv ℝ f x = 0}.Finite)
    (hha : ∀ i, IsAdmissiblePerturbation f (h i)) (hhr : ∀ i, ContDiff ℝ r (h i))
    (hka : ∀ j, IsAdmissiblePerturbation f (k j)) (hkr : ∀ j, ContDiff ℝ r (k j))
    {s₀ : EuclideanSpace ℝ ι} {K₀ : ℝ≥0} (hg : LipschitzWith K₀ (∇ (perturb f h s₀)))
    {c c₁ c₂ c₃ v T : ℝ} (hc1 : c < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃) (hT : 0 < T)
    (hh : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c) (hk : ∀ j, tsupport (k j) ⊆ f ⁻¹' Ioo c₁ c₂)
    (hiff₀ : ∀ x, IsNondegenerateCriticalPoint (perturb f h s₀) x ↔
      IsNondegenerateCriticalPoint f x)
    (hv : ∀ a, fderiv ℝ f a = 0 → f a < v → f a < c)
    (hslab : ∀ p x, fderiv ℝ f p = 0 → f p = v →
      x ∈ Flow.unstableSet (negativeGradientFlow f hf) p → f x = c₃ →
      f (negativeGradientFlow f hf T x) ∈ Ioo c c₁ ∧
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ κ)).comp
          ((fderiv ℝ (perturbedFlow f k hf (fun j ↦ (hka j).contDiff)
              (fun j ↦ (hka j).hasCompactSupport) T) (x, 0)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ κ)))) :
            EuclideanSpace ℝ κ →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ f (negativeGradientFlow f hf T x)) = ⊤) :
    ∃ δ > 0, ∀ᵐ s₁ ∂ν, ‖s₁‖ < δ → ∀ a ∈ hfin.toFinset ×ˢ hfin.toFinset, f a.1 = v →
      ∀ ⦃K₁ : ℝ≥0⦄ (hG : LipschitzWith K₁ (∇ (perturb (perturb f h s₀) k s₁))) ⦃x : E⦄,
      x ∈ Flow.unstableSet (negativeGradientFlow f hf) a.1 → f x = c₃ →
      negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG T x ∈
        Flow.stableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) a.2 →
      Submodule.span ℝ (tangentConeAt ℝ
          (Flow.unstableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) a.1)
          (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG T x)) ⊔
        Submodule.span ℝ (tangentConeAt ℝ
          (Flow.stableSet (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG) a.2)
          (negativeGradientFlow (perturb (perturb f h s₀) k s₁) hG T x)) = ⊤ := by
  have hfs2 : ContDiff ℝ 2 f :=
    hfs.of_le (WithTop.coe_le_coe.2 (two_le_of_finrank_add_two_le hr))
  refine exists_pos_ae_forall_mem_finset ν _ fun a ha ↦ ?_
  by_cases hpv : f a.1 = v
  · have hp : fderiv ℝ f a.1 = 0 := hfin.mem_toFinset.1 (Finset.mem_product.1 ha).1
    have hq : fderiv ℝ f a.2 = 0 := hfin.mem_toFinset.1 (Finset.mem_product.1 ha).2
    obtain ⟨δ, hδ, h1⟩ := exists_pos_ae_span_eq_top_of_value_eq ν hr hfs hf hha hhr hka
      hkr hg hc1 h12 h23 hT hh hk hiff₀
      (hasNondegenerateCriticalPointsOn_iff.1 hM (mem_univ _) hp)
      (hasNondegenerateCriticalPointsOn_iff.1 hM (mem_univ _) hq)
      (isCompact_unstableSet_inter_level_of_isCompact_sublevel hfs2 hf hM (hcompact _)
        fun b hb hlt ↦ (hv b hb.fderiv_eq_zero (hpv ▸ hlt)).trans (hc1.trans (h12.trans h23)))
      fun x hxu hx3 ↦ hslab a.1 x hp hpv hxu hx3
    exact ⟨δ, hδ, h1.mono fun s hs hsδ _ ↦ hs hsδ⟩
  · exact ⟨1, one_pos, .of_forall fun s _ h ↦ absurd h hpv⟩

/-! ### The induction over the critical values -/

/-- There is one admissible `C^r` family, supported below the level `c`, with arbitrarily small
parameters for which all pairs with source below the level `c` are transverse. -/
private def SmallBelow (f : E → ℝ) (r : ℕ∞) (c : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (h : ι → E → ℝ), (∀ i, IsAdmissiblePerturbation f (h i)) ∧
    (∀ i, ContDiff ℝ r (h i)) ∧ (∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c) ∧
    ∀ ε > 0, ∃ s : EuclideanSpace ℝ ι, ‖s‖ < ε ∧ ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))), TransverseBelow f (perturb f h s) hf' c

/-- Below all critical values there is nothing to prove. -/
private theorem SmallBelow.of_forall_le {r : ℕ∞} {c : ℝ}
    (hc : ∀ a, fderiv ℝ f a = 0 → c ≤ f a) : SmallBelow f r c := by
  refine ⟨Empty, inferInstance, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim,
    fun ε hε ↦ ⟨0, by simpa using hε, fun K' hf' p q y hp _ hpc _ ↦ ?_⟩⟩
  rw [perturb_zero] at hp
  exact absurd hpc (not_lt.2 (hc p hp.fderiv_eq_zero))

/-- **The induction step.** If no critical value lies in `[c, v)` and every critical value below
`c'` is below `c` or equal to `v`, the statement below the level `c` gives the statement below the
level `c'`: add to the family the slab family below `v`. -/
private theorem SmallBelow.step {r : ℕ∞} (hr : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ r)
    (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f))
    (hM : HasNondegenerateCriticalPointsOn f univ)
    (hcompact : ∀ c : ℝ, IsCompact {z | f z ≤ c}) (hfin : {x | fderiv ℝ f x = 0}.Finite)
    {c v c' : ℝ} (hcv : c < v) (hvc' : v ≤ c')
    (hv : ∀ a, fderiv ℝ f a = 0 → f a < v → f a < c)
    (hc' : ∀ a, fderiv ℝ f a = 0 → f a < c' → f a < c ∨ f a = v) (H : SmallBelow f r c) :
    SmallBelow f r c' := by
  obtain ⟨ι, _, h, hha, hhr, hh, hsmall⟩ := H
  have hr2 : (2 : ℕ∞) ≤ r := two_le_of_finrank_add_two_le hr
  have hfs2 : ContDiff ℝ 2 f := hfs.of_le (WithTop.coe_le_coe.2 hr2)
  have hd : Differentiable ℝ f := hfs2.differentiable (by norm_num)
  obtain ⟨c₁, c₂, c₃, T, n, k, hka, hc1, h12, h23, h3v, hT, hkr, hk, hslab⟩ :=
    exists_slab_admissible_family hr2 hfs hf hM hcompact hfin hcv hv
  have hadm : ∀ i : ι ⊕ Fin n, IsAdmissiblePerturbation f (Sum.elim h k i) := by
    rintro (i | j)
    exacts [hha i, hka j]
  refine ⟨ι ⊕ Fin n, inferInstance, Sum.elim h k, hadm, ?_, ?_, fun ε hε ↦ ?_⟩
  · rintro (i | j)
    exacts [hhr i, hkr j]
  · rintro (i | j) z hz
    · exact (mem_Iio.1 (hh i hz)).trans (hcv.trans_le hvc')
    · exact (mem_Ioo.1 (hk j hz)).2.trans ((h23.trans h3v).trans_le hvc')
  -- Small parameters keep the nondegenerate critical points.
  obtain ⟨δ₀, hδ₀, hiff₀⟩ := exists_pos_forall_isNondegenerateCriticalPoint_perturb_iff
    (hfs2.of_le one_le_two) (fun i ↦ (hha i).contDiff.of_le one_le_two)
    (fun i ↦ (hha i).hasCompactSupport) fun i ↦ (hha i).disjoint
  obtain ⟨δ₂, hδ₂, hiff₂⟩ := exists_pos_forall_isNondegenerateCriticalPoint_perturb_iff
    (hfs2.of_le one_le_two) (fun i ↦ (hadm i).contDiff.of_le one_le_two)
    (fun i ↦ (hadm i).hasCompactSupport) fun i ↦ (hadm i).disjoint
  obtain ⟨s₀, hs₀, htr⟩ := hsmall (min (min (ε / 2) δ₀) (δ₂ / 2))
    (lt_min (lt_min (half_pos hε) hδ₀) (half_pos hδ₂))
  have hiff₀' := hiff₀ s₀ (hs₀.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨K₀, hg⟩ := exists_lipschitzWith_gradient_perturb hd hf (fun i ↦ (hha i).contDiff)
    (fun i ↦ (hha i).hasCompactSupport) s₀
  -- For almost every small parameter of the slab family, all pairs of the level `v` are transverse.
  obtain ⟨δ₁, hδ₁, hae⟩ := exists_pos_ae_forall_span_eq_top_of_value_eq
    (volume : Measure (EuclideanSpace ℝ (Fin n))) hr hfs hf hM hcompact hfin hha hhr hka hkr hg
    hc1 h12 h23 hT hh hk hiff₀' hv hslab
  -- Choose such a parameter, small.
  obtain ⟨s₁, hs₁n, hs₁⟩ := exists_norm_lt_of_ae hae
    (lt_min hδ₁ (lt_min (half_pos hε) (half_pos hδ₂))) (min_le_left _ _)
  have hs' := norm_sumPiLpEquivProdLpPiLp_symm_toLp_le s₀ s₁
  have hs₀ε : ‖s₀‖ < ε / 2 := hs₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs₀δ : ‖s₀‖ < δ₂ / 2 := hs₀.trans_le (min_le_right _ _)
  have hs₁ε : ‖s₁‖ < ε / 2 := hs₁n.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs₁δ : ‖s₁‖ < δ₂ / 2 := hs₁n.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨_, hs'.trans_lt (by linarith), ?_⟩
  -- The perturbation by the concatenated family is the perturbation in two steps.
  have key : ∀ (F : E → ℝ) {K' : ℝ≥0} (hF : LipschitzWith K' (∇ F)),
      F = perturb (perturb f h s₀) k s₁ →
      (∀ x, IsNondegenerateCriticalPoint F x ↔ IsNondegenerateCriticalPoint f x) →
      TransverseBelow f F hF c' := by
    rintro F K' hF rfl hiff
    exact TransverseBelow.step hfs2 hf hha hka hF hc1 h12 h23 h3v hh hk hv hc' hiff₀' hiff
      (htr hg) fun p q x hp hpv hq hxu hx3 hxs ↦
        hs₁ (p, q) (Finset.mem_product.2 ⟨hfin.mem_toFinset.2 hp, hfin.mem_toFinset.2 hq⟩) hpv hF
          hxu hx3 hxs
  intro K' hf'
  exact key _ hf' (perturb_perturb_sumElim f h k s₀ s₁).symm
    (hiff₂ _ (hs'.trans_lt (by linarith)))

/-- Below a real number there is a level above all the smaller elements of a finite set. -/
private theorem exists_lt_forall_mem_finset_lt (V : Finset ℝ) (v : ℝ) :
    ∃ c < v, ∀ w ∈ V, w < v → w < c := by
  by_cases hW : (V.filter (· < v)).Nonempty
  · obtain ⟨-, hmv⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hW)
    refine ⟨((V.filter (· < v)).max' hW + v) / 2, by linarith, fun w hw hwv ↦ ?_⟩
    have h1 := Finset.le_max' (V.filter (· < v)) w (Finset.mem_filter.2 ⟨hw, hwv⟩)
    linarith
  · exact ⟨v - 1, by linarith, fun w hw hwv ↦
      absurd (⟨w, Finset.mem_filter.2 ⟨hw, hwv⟩⟩ : (V.filter (· < v)).Nonempty) hW⟩

/-- The statement holds below every level, by induction on the number of critical values below
it. -/
private theorem smallBelow {r : ℕ∞} (hr : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ r)
    (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f))
    (hM : HasNondegenerateCriticalPointsOn f univ)
    (hcompact : ∀ c : ℝ, IsCompact {z | f z ≤ c}) (hfin : {x | fderiv ℝ f x = 0}.Finite)
    (c : ℝ) : SmallBelow f r c := by
  classical
  set V : Finset ℝ := hfin.toFinset.image f
  have hmem : ∀ a, fderiv ℝ f a = 0 → f a ∈ V := fun a ha ↦
    Finset.mem_image_of_mem f (hfin.mem_toFinset.2 ha)
  suffices H : ∀ n : ℕ, ∀ c, (V.filter (· < c)).card ≤ n → SmallBelow f r c from H _ c le_rfl
  intro n
  induction n with
  | zero =>
    intro c hc
    refine SmallBelow.of_forall_le fun a ha ↦ not_lt.1 fun hlt ↦ ?_
    have h1 : f a ∈ V.filter (· < c) := Finset.mem_filter.2 ⟨hmem a ha, hlt⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at h1
    exact Finset.notMem_empty _ h1
  | succ n ih =>
    intro c hc
    by_cases hne : (V.filter (· < c)).Nonempty
    · -- The largest critical value `v` below `c`, and a level `c₀` just below it.
      obtain ⟨-, hvc⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
      obtain ⟨c₀, hc₀, hlow⟩ := exists_lt_forall_mem_finset_lt V ((V.filter (· < c)).max' hne)
      refine SmallBelow.step hr hfs hf hM hcompact hfin hc₀ hvc.le
        (fun a ha hlt ↦ hlow _ (hmem a ha) hlt) (fun a ha hlt ↦ ?_) (ih c₀ ?_)
      · rcases (Finset.le_max' (V.filter (· < c)) _
          (Finset.mem_filter.2 ⟨hmem a ha, hlt⟩)).lt_or_eq with h | h
        · exact Or.inl (hlow _ (hmem a ha) h)
        · exact Or.inr h
      · have hsub : V.filter (· < c₀) ⊂ V.filter (· < c) := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
            exact Finset.mem_filter.2 ⟨hw1, hw2.trans (hc₀.trans hvc)⟩
          · have h1 : (V.filter (· < c)).max' hne ∈ V.filter (· < c₀) := by
              rw [heq]
              exact Finset.max'_mem _ hne
            exact lt_asymm (Finset.mem_filter.1 h1).2 hc₀
        exact Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le hc)
    · exact SmallBelow.of_forall_le fun a ha ↦ not_lt.1 fun hlt ↦
        hne ⟨f a, Finset.mem_filter.2 ⟨hmem a ha, hlt⟩⟩

/-- **Morse–Smale perturbations exist arbitrarily close to `f`.** Let `f` be a `C^r` function on a
finite-dimensional real inner product space `E`, with `r ≥ dim E + 2`, whose gradient is globally
Lipschitz, whose critical points are nondegenerate and finite in number, and whose sublevel sets
are compact. Then there is a finite family `h` of admissible `C^r` perturbations of `f` such that,
for parameters `s` arbitrarily close to `0`, the function `f + ∑ sᵢ hᵢ` has the same critical
points as `f`, all of them nondegenerate, and satisfies the Morse–Smale condition. -/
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
  obtain ⟨M, hMub⟩ := (hfin.image f).bddAbove
  obtain ⟨ι, _, h, hha, hhr, -, hsmall⟩ := smallBelow hr hfs hf hM hcompact hfin (M + 1)
  have hfs1 : ContDiff ℝ 1 f :=
    (hfs.of_le (WithTop.coe_le_coe.2 (two_le_of_finrank_add_two_le hr))).of_le one_le_two
  obtain ⟨δ, hδ, hiff⟩ := exists_pos_forall_isNondegenerateCriticalPoint_perturb_iff hfs1
    (fun i ↦ (hha i).contDiff.of_le one_le_two) (fun i ↦ (hha i).hasCompactSupport)
    fun i ↦ (hha i).disjoint
  obtain ⟨δ', hδ', hcrit⟩ := exists_pos_forall_fderiv_perturb_eq_zero_iff hfs1
    (fun i ↦ (hha i).contDiff.of_le one_le_two) (fun i ↦ (hha i).hasCompactSupport)
    fun i ↦ (hha i).disjoint
  refine ⟨ι, inferInstance, h, hha, hhr, fun ε hε ↦ ?_⟩
  obtain ⟨s, hs, htr⟩ := hsmall (min ε (min δ δ')) (lt_min hε (lt_min hδ hδ'))
  have hiff' := hiff s (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨s, hs.trans_le (min_le_left _ _),
    hcrit s (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))), hiff',
    fun K' hf' ↦ .of_forall fun p q y hp hq hy ↦ ?_⟩
  exact htr hf' hp hq
    ((hMub (mem_image_of_mem f ((hiff' p).1 hp).fderiv_eq_zero)).trans_lt (lt_add_one M)) hy

end TauCeti

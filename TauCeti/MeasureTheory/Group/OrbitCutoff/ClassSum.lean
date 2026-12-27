/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.MeasureTheory.Measure.Haar.ContinuousMulEquiv
import TauCeti.MeasureTheory.Group.Action

/-!
# Class decomposition of integrals over quotients of product groups

Let `G` be a group identified with a product `G₁ × G₂` via `e : G₁ × G₂ ≃* G`, let `Γ ≤ G` be a
countable subgroup, and let `K ≤ G₂` be a subgroup. Suppose finitely many representatives
`h : C → G₂` index the double cosets of `Γ` and `K` in the second factor: every `g ∈ G` can be
translated on the left by some `γ ∈ Γ` into `G₁ × h c · K`, and distinct `c` yield disjoint double
cosets. For each `c`, the stabilizer of `h c · K` in `Γ` is the subgroup
`classStabilizer e Γ K (h c)` of `γ ∈ Γ` with `(h c)⁻¹ (e⁻¹ γ)₂ (h c) ∈ K`.

If `β c : G₁ → ℝ≥0∞` is a measurable weight whose translates under all elements of
`classStabilizer e Γ K (h c)` acting through their first coordinates sum to `1`, then the sum over
`c` of `classWeight e K h β c` (equal to `β c (e⁻¹ g)₁` on `G₁ × h c · K` and `0` elsewhere) is an
orbit cutoff for `Γ` on `G` (`MeasureTheory.isOrbitCutoff_sum_classWeight`).

When `e : G₁ × G₂ ≃ₜ* G` is an isomorphism of locally compact second countable topological groups,
`μ` and `ν₁` are Haar measures on `G` and `G₁`, and `K` is compact and open in `G₂`, integrating
an invariant function `F` over `Γ \ G` (with respect to `Γ.cutoffMeasure μ`) reduces to a finite
sum of integrals over `G₁` weighted by `β c` (`MeasureTheory.exists_integral_cutoffMeasure_eq_sum`),
up to a positive constant depending only on `e`, `μ`, `ν₁`, and `K`.

## Main definitions

* `MeasureTheory.classStabilizer`: the stabilizer in `Γ` of a coset `x K` in the second factor.
* `MeasureTheory.classWeight`: the weight on `G` equal to `β c (e⁻¹ g)₁` when `(e⁻¹ g)₂ ∈ h c · K`
  and `0` otherwise.

## Main results

* `MeasureTheory.isOrbitCutoff_sum_classWeight`: the sum of `classWeight` over `c : C` is an
  orbit cutoff for `Γ` acting on `G`.
* `MeasureTheory.exists_integral_cutoffMeasure_eq_sum`: integrals over `Γ \ G` of right
  `K`-invariant functions decompose as a positive constant times the sum over `c : C` of the
  `β c`-weighted integrals on `G₁` along the sections `s ↦ e (s, h c)`.

## Attribution

Adapted from `New.Filling.Fits.classWeight`, `New.Filling.Fits.isCutoff_sum_classWeight` and
`New.Filling.Fits.exists_integral_besselMeasure_eq_sum` in
`src/New/Spanning/Unfolding/SeriesPeriod.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
group is the adelic Bessel group of a graded hermitian space; here it is any product of groups.
-/

public section
noncomputable section

open MeasureTheory Measure Set
open scoped ENNReal

namespace MeasureTheory

section Cutoff

variable {G₁ G₂ G C : Type*} [Group G₁] [Group G₂] [Group G]

/-- The stabilizer in `Γ ≤ G` of the left coset `x K` in the second factor of `e : G₁ × G₂ ≃* G`:
the elements `γ ∈ Γ` whose second component satisfies `x⁻¹ (e⁻¹ γ)₂ x ∈ K`. -/
def classStabilizer (e : G₁ × G₂ ≃* G) (Γ : Subgroup G) (K : Subgroup G₂) (x : G₂) :
    Subgroup Γ :=
  (K.comap (MulAut.conj x⁻¹ : G₂ →* G₂)).comap
    ((MonoidHom.snd G₁ G₂).comp (e.symm.toMonoidHom.comp Γ.subtype))

/-- Membership in `classStabilizer`: `γ` stabilizes `x K` iff `x⁻¹ (e⁻¹ γ)₂ x ∈ K`. -/
@[simp] theorem mem_classStabilizer_iff (e : G₁ × G₂ ≃* G) (Γ : Subgroup G) (K : Subgroup G₂)
    (x : G₂) (γ : Γ) :
    γ ∈ classStabilizer e Γ K x ↔ x⁻¹ * (e.symm γ).2 * x ∈ K := by
  simp [classStabilizer]

/-- The weight on `G` that equals `β c (e⁻¹ g)₁` when `(e⁻¹ g)₂ ∈ h c · K` and `0` otherwise. -/
def classWeight (e : G₁ × G₂ ≃* G) (K : Subgroup G₂) (h : C → G₂) (β : C → G₁ → ℝ≥0∞)
    (c : C) (g : G) : ℝ≥0∞ :=
  {g : G | (h c)⁻¹ * (e.symm g).2 ∈ K}.indicator (fun g ↦ β c (e.symm g).1) g

/-- The defining formula of `classWeight`. -/
theorem classWeight_def (e : G₁ × G₂ ≃* G) (K : Subgroup G₂) (h : C → G₂) (β : C → G₁ → ℝ≥0∞)
    (c : C) (g : G) :
    classWeight e K h β c g =
      {g : G | (h c)⁻¹ * (e.symm g).2 ∈ K}.indicator (fun g ↦ β c (e.symm g).1) g :=
  (rfl)

/-- On the coset `G₁ × h c · K`, `classWeight` evaluates to `β c (e⁻¹ g)₁`. -/
@[simp] theorem classWeight_of_mem {e : G₁ × G₂ ≃* G} {K : Subgroup G₂} {h : C → G₂}
    {β : C → G₁ → ℝ≥0∞} {c : C} {g : G} (hg : (h c)⁻¹ * (e.symm g).2 ∈ K) :
    classWeight e K h β c g = β c (e.symm g).1 := by
  simp [classWeight_def, hg]

/-- Off the coset `G₁ × h c · K`, `classWeight` vanishes. -/
@[simp] theorem classWeight_of_notMem {e : G₁ × G₂ ≃* G} {K : Subgroup G₂} {h : C → G₂}
    {β : C → G₁ → ℝ≥0∞} {c : C} {g : G} (hg : (h c)⁻¹ * (e.symm g).2 ∉ K) :
    classWeight e K h β c g = 0 := by
  simp [classWeight_def, hg]

/-- Each `classWeight` is measurable when `e⁻¹`, `β c`, and the coset `K` are measurable. -/
theorem measurable_classWeight [MeasurableSpace G₁] [MeasurableSpace G₂] [MeasurableSpace G]
    [MeasurableMul G₂] {e : G₁ × G₂ ≃* G} (he : Measurable e.symm) {K : Subgroup G₂}
    (hK : MeasurableSet (K : Set G₂)) (h : C → G₂) {β : C → G₁ → ℝ≥0∞} {c : C}
    (hβ : Measurable (β c)) :
    Measurable (classWeight e K h β c) := by
  refine (hβ.comp (measurable_fst.comp he)).indicator ?_
  exact ((measurable_const_mul (h c)⁻¹).comp (measurable_snd.comp he)) hK

/-- **The sum of the class weights is an orbit cutoff for `Γ` acting on `G`.**
Suppose finitely many representatives `h : C → G₂` cover the `Γ`-orbits modulo `K` in the second
factor with disjoint double cosets, and for each `c : C` the measurable weight `β c` on `G₁` has
translates under `classStabilizer e Γ K (h c)` summing to `1`. Then
`g ↦ ∑ c, classWeight e K h β c g` is an orbit cutoff for the left action of `Γ` on `G` with
counting measure. -/
theorem isOrbitCutoff_sum_classWeight [Fintype C] [MeasurableSpace G₁] [MeasurableSpace G₂]
    [MeasurableSpace G] [MeasurableMul G₂] {e : G₁ × G₂ ≃* G} (he : Measurable e.symm)
    {Γ : Subgroup G} [MeasurableSingletonClass Γ] {K : Subgroup G₂}
    (hK : MeasurableSet (K : Set G₂)) {h : C → G₂} {β : C → G₁ → ℝ≥0∞}
    (hβ_meas : ∀ c, Measurable (β c))
    (h_cover : ∀ g : G, ∃ (γ : Γ) (c : C), (h c)⁻¹ * (e.symm (γ * g)).2 ∈ K)
    (h_disj : ∀ (c d : C) (γ : Γ), (h c)⁻¹ * (e.symm γ).2 * h d ∈ K → c = d)
    (hβ_one : ∀ (c : C) (s : G₁),
      ∑' u : classStabilizer e Γ K (h c), β c ((e.symm u.val).1 * s) = 1) :
    IsOrbitCutoff (count : Measure Γ) (fun g : G ↦ ∑ c : C, classWeight e K h β c g) := by
  refine isOrbitCutoff_count_iff.2
    ⟨Finset.measurable_sum _ fun c _ ↦ measurable_classWeight he hK h (hβ_meas c), fun g ↦ ?_⟩
  -- Move `g` into `G₁ × h d · K` for some class `d`.
  wlog hg : ∃ d : C, (h d)⁻¹ * (e.symm g).2 ∈ K generalizing g with h_moved
  · obtain ⟨γ₀, d, hd⟩ := h_cover g
    rw [← (Equiv.mulRight γ₀).tsum_eq]
    simpa only [Equiv.coe_mulRight, mul_smul] using h_moved (γ₀ • g) ⟨d, hd⟩
  obtain ⟨d, hd⟩ := hg
  -- Only the class `d` and the stabilizer of `h d · K` contribute.
  have h_mem_iff {γ : Γ} {c : C} :
      (h c)⁻¹ * (e.symm γ).2 * h d ∈ K ↔ (h c)⁻¹ * (e.symm (γ * g)).2 ∈ K := by
    rw [← K.mul_mem_cancel_right hd, map_mul, Prod.snd_mul]
    simp only [mul_assoc, mul_inv_cancel_left]
  have h_mem_imp {γ : Γ} {c : C} (hc : (h c)⁻¹ * (e.symm (γ * g)).2 ∈ K) :
      c = d ∧ γ ∈ classStabilizer e Γ K (h d) := by
    have hconj : (h c)⁻¹ * (e.symm γ).2 * h d ∈ K := h_mem_iff.2 hc
    obtain rfl := h_disj c d γ hconj
    exact ⟨rfl, (mem_classStabilizer_iff e Γ K (h c) γ).2 hconj⟩
  have h_ne {γ : Γ} {c : C} (hc : classWeight e K h β c (γ • g) ≠ 0) :
      c = d ∧ γ ∈ classStabilizer e Γ K (h d) :=
    h_mem_imp (by_contra fun hnot ↦ hc (classWeight_of_notMem hnot))
  have h_term (u : classStabilizer e Γ K (h d)) :
      classWeight e K h β d (u.val • g) = β d ((e.symm u.val).1 * (e.symm g).1) := by
    have hu : (h d)⁻¹ * (e.symm (u.val * g)).2 ∈ K :=
      h_mem_iff.1 ((mem_classStabilizer_iff e Γ K (h d) u.val).1 u.property)
    simpa only [Subgroup.smul_def, smul_eq_mul, map_mul, Prod.fst_mul] using
      classWeight_of_mem (e := e) (K := K) (h := h) (β := β) hu
  calc ∑' γ : Γ, ∑ c : C, classWeight e K h β c (γ • g)
      = ∑' γ : Γ, classWeight e K h β d (γ • g) :=
        tsum_congr fun γ ↦ Finset.sum_eq_single d
          (fun c _ hcd ↦ by_contra fun hc ↦ hcd (h_ne hc).1)
          (fun hd' ↦ absurd (Finset.mem_univ d) hd')
    _ = ∑' u : classStabilizer e Γ K (h d), classWeight e K h β d (u.val • g) :=
        (Subtype.val_injective.tsum_eq fun γ hγ ↦ ⟨⟨γ, (h_ne hγ).2⟩, rfl⟩).symm
    _ = 1 := by simp only [h_term, hβ_one]

end Cutoff

section Integral

variable {G₁ G₂ G : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [LocallyCompactSpace G₁] [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [SecondCountableTopology G₂]
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Class decomposition of integrals over `Γ \ G`.**
Let `e : G₁ × G₂ ≃ₜ* G` be an isomorphism of locally compact second countable topological groups,
`μ` and `ν₁` Haar measures on `G` and `G₁`, `K` an open compact subgroup of `G₂`, and `Γ` a
countable subgroup of `G` with measurable singletons. Suppose finitely many representatives
`h : C → G₂` index the double cosets of `Γ` and `K` in the second factor, with cutoffs `β c` on
`G₁` for `classStabilizer e Γ K (h c)`.

Then there is a constant `c > 0` such that for every normed space `W` over `ℝ` with its Borel
σ-algebra and every measurable `F : G → W` that is left `Γ`-invariant, right `K`-invariant, and
integrable over `Γ.cutoffMeasure μ`:
1. each slice `s ↦ (β i s).toReal • F (e (s, h i))` is `ν₁`-integrable, and
2. `∫ r, F r ∂Γ.cutoffMeasure μ = c • ∑ i : C, ∫ s, (β i s).toReal • F (e (s, h i)) ∂ν₁`. -/
theorem exists_integral_cutoffMeasure_eq_sum {C : Type*} [Fintype C] (e : G₁ × G₂ ≃ₜ* G)
    (μ : Measure G) [μ.IsHaarMeasure] (ν₁ : Measure G₁) [ν₁.IsHaarMeasure]
    {Γ : Subgroup G} [Countable Γ] [MeasurableSingletonClass Γ]
    {K : Subgroup G₂} (hKo : IsOpen (K : Set G₂)) (hKc : IsCompact (K : Set G₂))
    (h : C → G₂) (β : C → G₁ → ℝ≥0∞)
    (hβ_meas : ∀ i, Measurable (β i))
    (h_cover : ∀ g : G, ∃ (γ : Γ) (i : C), (h i)⁻¹ * (e.symm (γ * g)).2 ∈ K)
    (h_disj : ∀ (i j : C) (γ : Γ), (h i)⁻¹ * (e.symm γ).2 * h j ∈ K → i = j)
    (hβ_one : ∀ (i : C) (s : G₁),
      ∑' u : classStabilizer e.toMulEquiv Γ K (h i), β i ((e.symm u.val).1 * s) = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
      [MeasurableSpace W] [BorelSpace W] {F : G → W},
      Measurable F →
      (∀ (γ : Γ) (g : G), F (γ * g) = F g) →
      (∀ (g : G) (k : G₂), k ∈ K → F (g * e (1, k)) = F g) →
      Integrable F (Γ.cutoffMeasure μ) →
        (∀ i : C, Integrable (fun s : G₁ ↦ (β i s).toReal • F (e (s, h i))) ν₁) ∧
        ∫ r, F r ∂Γ.cutoffMeasure μ =
          c • ∑ i : C, ∫ s : G₁, (β i s).toReal • F (e (s, h i)) ∂ν₁ := by
  borelize G₂
  have : IsTopologicalGroup G :=
    e.symm.toHomeomorph.isInducing.isTopologicalGroup e.symm.toMonoidHom
  have : LocallyCompactSpace G₂ :=
    hKc.locallyCompactSpace_of_mem_nhds_of_group (hKo.mem_nhds K.one_mem)
  have : LocallyCompactSpace G := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.symm.toHomeomorph.secondCountableTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  obtain ⟨c, hc, h_coset⟩ := e.exists_integral_eq_smul_integral_fst μ ν₁ ⟨1, K.one_mem⟩ hKo hKc
  set w := classWeight e.toMulEquiv K h β
  have h_cut : IsOrbitCutoff (count : Measure Γ) (fun g : G ↦ ∑ i : C, w i g) :=
    isOrbitCutoff_sum_classWeight e.symm.continuous.measurable hKo.measurableSet hβ_meas
      h_cover h_disj hβ_one
  refine ⟨c, hc, fun {W} _ _ _ _ {F} hF hF_left hF_right hF_int ↦ ?_⟩
  have h_fin : ∀ᵐ g : G ∂μ, ∑ i : C, w i g < ∞ := h_cut.ae_lt_top
  have h_wd_sum : Integrable F (μ.withDensity (fun g : G ↦ ∑ i : C, w i g)) :=
    (h_cut.identDistrib_cutoffMeasure hF hF_left).integrable_iff.1 hF_int
  have h_int (i : C) : Integrable (fun g : G ↦ (w i g).toReal • F g) μ := by
    have hle : ∀ g, w i g ≤ ∑ j : C, w j g :=
      fun g ↦ Finset.single_le_sum (f := fun j ↦ w j g) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    exact (integrable_withDensity_iff_integrable_smul'
      (measurable_classWeight e.symm.continuous.measurable hKo.measurableSet h (hβ_meas i))
      (h_fin.mono fun g hg ↦ lt_of_le_of_lt (hle g) hg)).1
      (h_wd_sum.mono_measure (withDensity_mono (ae_of_all _ hle)))
  have h_class (i : C) :
      Integrable (fun s : G₁ ↦ (β i s).toReal • F (e (s, h i))) ν₁ ∧
      ∫ r, (w i r).toReal • F r ∂μ = c • ∫ s : G₁, (β i s).toReal • F (e (s, h i)) ∂ν₁ := by
    refine h_coset (h i) (fun s k ↦ ?_) (h_int i)
    have heq : e (s, h i * k) = e (s, h i) * e (1, k) := by rw [← map_mul, Prod.mk_mul_mk, mul_one]
    by_cases hk : k ∈ K
    · rw [heq, hF_right _ k hk, indicator_of_mem hk, one_smul]
      simp [w, ← heq, hk]
    · simp [w, hk]
  refine ⟨fun i ↦ (h_class i).1, ?_⟩
  calc ∫ r, F r ∂Γ.cutoffMeasure μ
      = ∫ r, (∑ i : C, w i r).toReal • F r ∂μ := h_cut.integral_cutoffMeasure hF hF_left
    _ = ∫ r, ∑ i : C, (w i r).toReal • F r ∂μ := by
        refine integral_congr_ae (h_fin.mono fun r hr ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_sum fun i hi ↦ (ENNReal.sum_lt_top.1 hr i hi).ne, Finset.sum_smul]
    _ = ∑ i : C, ∫ r, (w i r).toReal • F r ∂μ := integral_finsetSum _ fun i _ ↦ h_int i
    _ = c • ∑ i : C, ∫ s : G₁, (β i s).toReal • F (e (s, h i)) ∂ν₁ := by
        simp only [fun i ↦ (h_class i).2, Finset.smul_sum]

end Integral

end MeasureTheory

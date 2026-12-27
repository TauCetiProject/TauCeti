/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Flat.LipschitzPushforward
import TauCeti.Analysis.Distribution.Flat.LipschitzHomotopy
import TauCeti.Analysis.Distribution.Mass.Compactness
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Pushforward along maps which are Lipschitz off a closed set

Let `T` be a normal `k`-current with compact support, and let `f` be a map which is locally
Lipschitz off a closed set `{u ≤ 0}`, with local Lipschitz constants `σ(x)` that blow up along it.
The retraction of `ℝⁿ` onto the skeleton of a grid in the deformation theorem of Federer and Fleming
is of this kind. If `T` does not charge the bad set and `∫ σ ^ k d‖T‖ < ∞`, then `f_# T` still
makes sense as a current of finite mass.

We construct it from Lipschitz truncations of `f` (`Distribution.IsLipschitzTruncation`): maps `fₘ`,
`m > 0`, which agree with `f` on `{m ≤ u}` and whose local Lipschitz constants are at most `σ`,
uniformly in `m`. The key point is that two Lipschitz maps which agree on the support of `T` off a
closed set `B` have pushforwards whose difference has mass at most the integral of the `k`-th powers
of their Lipschitz constants over `B`
(`Distribution.mass_lipschitzPushforward_sub_le_setLIntegral`). So the pushforwards `fₘ# T` form a
Cauchy family for the mass as `m → 0`, and their limit is `Distribution.singularPushforward T fs`.
It does not depend on the truncations (`Distribution.IsLipschitzTruncation.singularPushforward_eq`).

## Main results

* `Distribution.IsNormal.exists_eq_add_dsupport_subset`: a normal current with compact support is
  the sum of a normal current supported off a closed set `B` and one whose mass measure is carried
  by a small neighbourhood of `B`.
* `Distribution.IsLipschitzTruncation.mass_singularPushforward_sub_le`: the rate of convergence in
  mass, `M(f_# T - fₘ# T) ≤ 2 ∫_{u ≤ m} σ ^ k d‖T‖`.
* `Distribution.IsLipschitzTruncation.mass_singularPushforward_le`: `M(f_# T) ≤ ∫ σ ^ k d‖T‖`.
* `Distribution.IsLipschitzTruncation.mass_singularPushforward_comp_extDerivCLM_le`:
  `M(∂ (f_# T)) ≤ ∫ σ ^ (k - 1) d‖∂T‖`.
* `Distribution.IsLipschitzTruncation.singularPushforward_comp_extDerivCLM`:
  `∂ (f_# T) = f_# (∂ T)`.
* `Distribution.IsLipschitzTruncation.dsupport_singularPushforward_subset`: the support of `f_# T`
  lies in the closure of the image of the part of the support of `T` off the bad set.
* `Distribution.IsLipschitzTruncation.exists_singularPushforward_sub_eq_add_comp_extDerivCLM`: the
  homotopy decomposition `f_# T - g_# T = R + ∂ S` for a Lipschitz map `g`, with mass bounds.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.14 (Lipschitz maps) and 4.2.6–4.2.9 (the deformation
  theorem).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §5 (the deformation theorem).
-/

public section

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TestFunction
open scoped Distributions Topology NNReal ENNReal

namespace Distribution

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {Ω' : Opens E'} {k : ℕ} {B : Set E}

section Localization

variable {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ}

/-- **Cutting a normal current near a closed set**: let `T` be a normal current whose support is a
compact subset of `Ω`, `B` a closed set and `h` a bounded function. Then `T = T₁ + T₂` with `T₁` and
`T₂` normal, `T₂` supported in the support of `T` off `B`, and the integral of `h` against the mass
measure of `T₁` at most its integral over `B` against the mass measure of `T`, up to a given error.
-/
theorem IsNormal.exists_eq_add_dsupport_subset (hT : IsNormal T) (hKc : IsCompact (dsupport T))
    (hKΩ : dsupport T ⊆ Ω) (hB : IsClosed B) {h : Ω → ℝ≥0∞} {C : ℝ≥0} (hC : ∀ x, h x ≤ C)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ T₁ T₂ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ, T = T₁ + T₂ ∧ IsNormal T₁ ∧ IsNormal T₂ ∧
      dsupport T₁ ⊆ dsupport T ∧ dsupport T₂ ⊆ dsupport T \ B ∧
      ∫⁻ x, h x ∂massMeasure T₁ ≤ ∫⁻ x in (↑) ⁻¹' B, h x ∂massMeasure T + δ := by
  have hTf := hT.isLocallyNormal.hasLocallyFiniteMass
  have hfin : IsFiniteMeasure (massMeasure T) :=
    ⟨by rw [massMeasure_univ hTf]; exact hT.mass_ne_top.lt_top⟩
  have hhfin : ∫⁻ x, h x ∂massMeasure T ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hT.mass_ne_top)
      (lintegral_massMeasure_le_mul_mass hTf hC)
  have hνfin : IsFiniteMeasure ((massMeasure T).withDensity h) := isFiniteMeasure_withDensity hhfin
  -- An open neighbourhood `W` of `B` on which the integral of `h` is almost that over `B`.
  obtain ⟨W₀, hBW, hW₀, hW⟩ := ((↑) ⁻¹' B : Set Ω).exists_isOpen_lt_add
    (measure_ne_top ((massMeasure T).withDensity h) _) hδ
  rw [withDensity_apply _ hW₀.measurableSet,
    withDensity_apply _ (hB.preimage continuous_subtypeVal).measurableSet] at hW
  obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.1 hW₀
  -- Cut off with a test function equal to one near `B` on the support, and supported in `W`.
  obtain ⟨χ, hχ01, hχ1, hχW⟩ := exists_cutoff_tsupport_subset (Ω := Ω) (n := ⊤)
    (hKc.inter_right hB) (hWo.mem_nhdsSet.2 fun x hx ↦ hBW (a := ⟨x, hKΩ hx.1⟩) hx.2)
    (inter_subset_left.trans hKΩ)
  have hχd : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ 1 - χ x := contDiff_const.sub χ.contDiff
  set T₁ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ := T ∘L TestFunction.smulLeftCLM _ _ _ ⇑χ
  have hT₁ : IsNormal T₁ := hT.isLocallyNormal.isNormal_comp_smulLeftCLM χ
  have hT₂ : T - T₁ = T ∘L TestFunction.smulLeftCLM _ _ _ (fun x ↦ 1 - χ x) := by
    ext ω
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_sub]
    congr 1
    ext x : 1
    rw [_root_.sub_apply, TestFunction.smulLeftCLM_apply_apply χ.contDiff,
      TestFunction.smulLeftCLM_apply_apply hχd, sub_smul, one_smul]
  refine ⟨T₁, T - T₁, (add_sub_cancel _ _).symm, hT₁, hT.sub hT₁,
    (dsupport_comp_smulLeftCLM_subset T _).trans inter_subset_right, ?_, ?_⟩
  · rw [hT₂]
    intro x hx
    obtain ⟨hx1, hxT⟩ := dsupport_comp_smulLeftCLM_subset T _ hx
    refine ⟨hxT, fun hxB ↦ (notMem_tsupport_iff_eventuallyEq.2 ?_) hx1⟩
    have hev : ∀ᶠ y in 𝓝 x, χ y = 1 := mem_nhdsSet_iff_forall.1 hχ1 x ⟨hxT, hxB⟩
    exact hev.mono fun y hy ↦ by simp [hy]
  · have hle : massMeasure T₁ ≤ (massMeasure T).restrict ((↑) ⁻¹' W) := by
      refine massMeasure_le_of_enorm_apply_le _ fun φ ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ← lintegral_indicator hW₀.measurableSet]
      refine (enorm_apply_le_lintegral_massMeasure hTf _).trans (lintegral_mono fun x ↦ ?_)
      rw [TestFunction.smulLeftCLM_apply_apply χ.contDiff, eNorm_smul]
      by_cases hx : (x : E) ∈ W
      · rw [indicator_of_mem (show x ∈ ((↑) ⁻¹' W : Set Ω) from hx)]
        refine mul_le_of_le_one_left' ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (hχ01 x).1]
        exact ENNReal.ofReal_le_one.2 (hχ01 x).2
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχW h)]
    exact (lintegral_mono' hle le_rfl).trans hW.le

variable [FiniteDimensional ℝ E'] [CompleteSpace F] {f g : E → E'} {ρ σ : E → ℝ≥0}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] in
/-- Local Lipschitz constants may be capped by a Lipschitz constant near the whole set. -/
private theorem local_lipschitz_min {K U : Set E} {L : ℝ≥0} (hfU : LipschitzOnWith L f U)
    (hU : U ∈ 𝓝ˢ K) (hf : ∀ x ∈ K, ∀ M : ℝ≥0, ρ x < M → ∃ V ∈ 𝓝 x, LipschitzOnWith M f V) :
    ∀ x ∈ K, ∀ M : ℝ≥0, min (ρ x) L < M → ∃ V ∈ 𝓝 x, LipschitzOnWith M f V := fun x hx M hM ↦ by
  rcases min_lt_iff.1 hM with h | h
  · exact hf x hx M h
  · exact ⟨U, mem_nhdsSet_iff_forall.1 hU x hx, hfU.weaken h.le⟩

/-- **Two Lipschitz pushforwards along maps which agree off a closed set**: let `ρ` and `σ` be such
that, for every `x` in the support of `T`, every `L > ρ x` is a Lipschitz constant of `f` near `x`
and every `L > σ x` is one of `g`. If `f = g` on the support of `T` off the closed set `B`, then
`M(f_# T - g_# T) ≤ ∫_B (ρ ^ k + σ ^ k) d‖T‖`. No measurability of `ρ` and `σ` is assumed. -/
theorem mass_lipschitzPushforward_sub_le_setLIntegral
    (hf : ∀ x ∈ dsupport T, ∀ L : ℝ≥0, ρ x < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L f V)
    (hg : ∀ x ∈ dsupport T, ∀ L : ℝ≥0, σ x < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L g V)
    (hB : IsClosed B) (hfg : EqOn f g (dsupport T \ B)) :
    mass (lipschitzPushforward T f - lipschitzPushforward T g :
        𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      ∫⁻ x in (↑) ⁻¹' B, ((ρ x : ℝ≥0∞) ^ k + (σ x : ℝ≥0∞) ^ k) ∂massMeasure T := by
  -- The pushforwards are zero unless `T` is normal with compact support in `Ω`.
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · simp [lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset hTK]
  obtain ⟨hT, hKc, hKΩ⟩ := hTK
  obtain ⟨M, U, hU, hfU⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith fun x hx ↦
    ⟨ρ x + 1, hf x hx _ (lt_add_one _)⟩
  obtain ⟨M', U', hU', hgU'⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith fun x hx ↦
    ⟨σ x + 1, hg x hx _ (lt_add_one _)⟩
  let h (x : Ω) : ℝ≥0∞ := (min (ρ x) M : ℝ≥0) ^ k + (min (σ x) M' : ℝ≥0) ^ k
  have hh (x : Ω) : h x ≤ ((M ^ k + M' ^ k : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    dsimp only [h]
    gcongr <;> exact min_le_right _ _
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  obtain ⟨T₁, T₂, hTT, hT₁, hT₂, hs₁, hs₂, hle⟩ :=
    hT.exists_eq_add_dsupport_subset hKc hKΩ hB hh (ENNReal.coe_ne_zero.2 hδ.ne')
  have hs₂' := hs₂.trans sdiff_subset
  have hc₁ := hKc.of_isClosed_subset isClosed_dsupport hs₁
  have hc₂ := hKc.of_isClosed_subset isClosed_dsupport hs₂'
  -- The two pushforwards of the part of `T` supported off `B` agree.
  have hsub : (lipschitzPushforward T f - lipschitzPushforward T g :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) =
        lipschitzPushforward T₁ f - lipschitzPushforward T₁ g := by
    rw [hTT, lipschitzPushforward_add hT₁ hT₂ hc₁ hc₂ (hs₁.trans hKΩ) (hs₂'.trans hKΩ) hfU
        (nhdsSet_mono hs₁ hU) (nhdsSet_mono hs₂' hU),
      lipschitzPushforward_add hT₁ hT₂ hc₁ hc₂ (hs₁.trans hKΩ) (hs₂'.trans hKΩ) hgU'
        (nhdsSet_mono hs₁ hU') (nhdsSet_mono hs₂' hU'),
      lipschitzPushforward_congr fun x hx ↦ hfg (hs₂ hx)]
    abel
  rw [hsub]
  calc mass (lipschitzPushforward T₁ f - lipschitzPushforward T₁ g :
        𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)
      ≤ ∫⁻ x, (min (ρ x) M : ℝ≥0) ^ k ∂massMeasure T₁ +
          ∫⁻ x, (min (σ x) M' : ℝ≥0) ^ k ∂massMeasure T₁ :=
        mass_sub_le.trans (add_le_add
          (mass_lipschitzPushforward_le_lintegral (ρ := fun x ↦ min (ρ x) M)
            fun x hx ↦ local_lipschitz_min hfU hU hf x (hs₁ hx))
          (mass_lipschitzPushforward_le_lintegral (ρ := fun x ↦ min (σ x) M')
            fun x hx ↦ local_lipschitz_min hgU' hU' hg x (hs₁ hx)))
    _ ≤ ∫⁻ x, h x ∂massMeasure T₁ := le_lintegral_add _ _
    _ ≤ ∫⁻ x in (↑) ⁻¹' B, h x ∂massMeasure T + δ := hle
    _ ≤ _ := by
        refine add_le_add_left (lintegral_mono fun x ↦ ?_) _
        dsimp only [h]
        gcongr
        exacts [min_le_left _ _, min_le_left _ _]

/-- **The localized mass bound for a Lipschitz pushforward**: let `ρ` be such that, for every `x` in
the support of `T`, every `L > ρ x` is a Lipschitz constant of `f` near `x`. If `f` maps the support
of `T` off the closed set `B` outside the support of the test form `ω`, then
`|f_# T (ω)| ≤ (∫_B ρ ^ k d‖T‖) sup ‖ω‖`. -/
theorem enorm_lipschitzPushforward_apply_le_setLIntegral
    (hf : ∀ x ∈ dsupport T, ∀ L : ℝ≥0, ρ x < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L f V)
    (hB : IsClosed B) {ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)}
    (hω : ∀ x ∈ dsupport T \ B, f x ∉ tsupport ω) :
    ‖lipschitzPushforward T f ω‖ₑ ≤
      (∫⁻ x in (↑) ⁻¹' B, (ρ x : ℝ≥0∞) ^ k ∂massMeasure T) *
        ‖ω.toBoundedContinuousFunction‖ₑ := by
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · simp [lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset hTK]
  obtain ⟨hT, hKc, hKΩ⟩ := hTK
  obtain ⟨M, U, hU, hfU⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith fun x hx ↦
    ⟨ρ x + 1, hf x hx _ (lt_add_one _)⟩
  -- It suffices to prove the bound with an error `δ` in the integral.
  have hlim : Tendsto (fun δ : ℝ≥0 ↦ (∫⁻ x in (↑) ⁻¹' B, (ρ x : ℝ≥0∞) ^ k ∂massMeasure T + δ) *
      ‖ω.toBoundedContinuousFunction‖ₑ) (𝓝[>] 0)
        (𝓝 ((∫⁻ x in (↑) ⁻¹' B, (ρ x : ℝ≥0∞) ^ k ∂massMeasure T) *
          ‖ω.toBoundedContinuousFunction‖ₑ)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr eNorm_ne_top)
    refine ((continuous_const.add ENNReal.continuous_coe).tendsto' 0 _ ?_).mono_left
      nhdsWithin_le_nhds
    simp
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_)
  obtain ⟨T₁, T₂, hTT, hT₁, hT₂, hs₁, hs₂, hle⟩ :=
    hT.exists_eq_add_dsupport_subset hKc hKΩ hB (h := fun x ↦ (min (ρ x) M : ℝ≥0) ^ k)
      (C := M ^ k) (fun x ↦ by push_cast; gcongr; exact min_le_right _ _)
      (ENNReal.coe_ne_zero.2 hδ.ne')
  have hs₂' := hs₂.trans sdiff_subset
  have hc₁ := hKc.of_isClosed_subset isClosed_dsupport hs₁
  have hc₂ := hKc.of_isClosed_subset isClosed_dsupport hs₂'
  -- The pushforward of the part of `T` supported off `B` vanishes on `ω`.
  have h₂ : lipschitzPushforward T₂ f ω = 0 := by
    refine map_eq_zero_of_disjoint_dsupport _ (disjoint_left.2 fun y hy hyT ↦ ?_)
    obtain ⟨x, hx, rfl⟩ := dsupport_lipschitzPushforward_subset hT₂ hc₂ (hs₂'.trans hKΩ) hfU
      (nhdsSet_mono hs₂' hU) hyT
    exact hω x (hs₂ hx) hy
  have hadd : lipschitzPushforward T f ω = lipschitzPushforward T₁ f ω := by
    rw [hTT, lipschitzPushforward_add hT₁ hT₂ hc₁ hc₂ (hs₁.trans hKΩ) (hs₂'.trans hKΩ) hfU
      (nhdsSet_mono hs₁ hU) (nhdsSet_mono hs₂' hU), _root_.add_apply, h₂, add_zero]
  rw [hadd]
  refine (enorm_apply_le_mass_mul _ ω).trans ?_
  gcongr
  calc mass (lipschitzPushforward T₁ f : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)
      ≤ ∫⁻ x, (min (ρ x) M : ℝ≥0) ^ k ∂massMeasure T₁ :=
        mass_lipschitzPushforward_le_lintegral (ρ := fun x ↦ min (ρ x) M)
          fun x hx ↦ local_lipschitz_min hfU hU hf x (hs₁ hx)
    _ ≤ ∫⁻ x in (↑) ⁻¹' B, (min (ρ x) M : ℝ≥0) ^ k ∂massMeasure T + δ := hle
    _ ≤ _ := by
        gcongr
        exact min_le_left _ _

end Localization

variable [CompleteSpace F]

/-- `fs` is a family of **Lipschitz truncations** of a map `f`, which is singular where `u ≤ 0`:
for every `m > 0` the map `fs m` agrees with `f` on `{m ≤ u}`, and near every `x` it has every
Lipschitz constant above some `r ≤ σ x`. The bound `σ` does not depend on `m`; it may be infinite.
-/
structure IsLipschitzTruncation (u : E → ℝ) (σ : E → ℝ≥0∞) (f : E → E') (fs : ℝ → E → E') :
    Prop where
  /-- The function measuring the distance to the singular set is continuous. -/
  continuous : Continuous u
  /-- The truncation at `m` agrees with the map where `m ≤ u`. -/
  eqOn : ∀ m > 0, EqOn (fs m) f {x | m ≤ u x}
  /-- The local Lipschitz constants are bounded by `σ`, uniformly in `m`. -/
  exists_lipschitzOnWith : ∀ m > 0, ∀ x, ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ σ x ∧
    ∀ L : ℝ≥0, r < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L (fs m) V

open scoped Classical in
/-- The **pushforward along a singular map** given by Lipschitz truncations `fs m`, `m > 0`: the
limit in mass of the Lipschitz pushforwards `fs m # T` as `m → 0`. It exists if
`Distribution.IsLipschitzTruncation u σ f fs` holds, the mass measure of `T` does not charge
`{u ≤ 0}` and `∫ σ ^ k d‖T‖ < ∞`, and then only depends on `f`
(`Distribution.IsLipschitzTruncation.singularPushforward_eq`). If there is no limit, it is `0`. -/
def singularPushforward (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) (fs : ℝ → E → E') :
    𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ :=
  if h : ∃ P : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ, Tendsto (fun m ↦ mass
      (P - lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0)
    then Classical.choose h else 0

section Limit

variable {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} {f : E → E'} {fs fs' : ℝ → E → E'} {u : E → ℝ}
  {σ : E → ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The singular pushforward is the only limit in mass of the pushforwards along the truncations. -/
theorem singularPushforward_eq_of_tendsto {P : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ}
    (hP : Tendsto (fun m ↦ mass (P - lipschitzPushforward T (fs m) :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0)) : singularPushforward T fs = P := by
  have h : ∃ P : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ, Tendsto (fun m ↦ mass
    (P - lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0) :=
      ⟨P, hP⟩
  rw [singularPushforward, dite_eq_left h]
  have hQ := Classical.choose_spec h
  set Q := Classical.choose h
  have h0 : mass (Q - P) = 0 := by
    refine le_antisymm (ge_of_tendsto (by simpa using hQ.add hP) (Eventually.of_forall fun m ↦ ?_))
      zero_le
    have heq : Q - P = (Q - lipschitzPushforward T (fs m)) - (P - lipschitzPushforward T (fs m)) :=
      by abel
    rw [heq]
    exact mass_sub_le
  exact sub_eq_zero.1 (DFunLike.coe_injective ((mass_eq_zero_iff _).1 h0))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The singular pushforward is zero, or the limit in mass of the pushforwards along the
truncations. -/
theorem singularPushforward_eq_zero_or_tendsto_mass_sub
    (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) (fs : ℝ → E → E') :
    (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) = 0 ∨
      Tendsto (fun m ↦ mass (singularPushforward T fs - lipschitzPushforward T (fs m) :
        𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : ∃ P : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ, Tendsto (fun m ↦ mass
    (P - lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0)
  · obtain ⟨P, hP⟩ := h
    exact .inr (by rwa [singularPushforward_eq_of_tendsto hP])
  · exact .inl (by rw [singularPushforward, dite_eq_right h])

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The integral of an integrable function over `{u ≤ m}` tends to zero as `m → 0` if the measure
does not charge `{u ≤ 0}`. -/
private theorem tendsto_setLIntegral_le {μ : Measure Ω} {h : Ω → ℝ≥0∞} (hh : ∫⁻ x, h x ∂μ ≠ ⊤)
    (hu : Continuous u) (h0 : ∀ᵐ x : Ω ∂μ, 0 < u x) :
    Tendsto (fun m : ℝ ↦ ∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, h x ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hν : IsFiniteMeasure (μ.withDensity h) := isFiniteMeasure_withDensity hh
  have hmeas (m : ℝ) : MeasurableSet ((↑) ⁻¹' {x : E | u x ≤ m} : Set Ω) :=
    ((isClosed_le hu continuous_const).preimage continuous_subtypeVal).measurableSet
  have hzero : μ.withDensity h (⋂ m > (0 : ℝ), (↑) ⁻¹' {x : E | u x ≤ m}) = 0 := by
    refine withDensity_absolutelyContinuous μ h (measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 h0))
    simp only [mem_iInter, mem_preimage, mem_ofPred_eq] at hx ⊢
    exact not_lt.2 (le_of_forall_gt_imp_ge_of_dense hx)
  rw [← hzero]
  refine (tendsto_measure_biInter_gt (fun m _ ↦ (hmeas m).nullMeasurableSet)
    (fun i j _ hij x (hx : u x ≤ i) ↦ hx.trans hij)
    ⟨1, one_pos, measure_ne_top _ _⟩).congr fun m ↦ ?_
  exact withDensity_apply _ (hmeas m)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The singular pushforward is zero unless `T` is normal and `dsupport T` is a compact subset of
`Ω`. -/
theorem singularPushforward_of_not_isNormal_and_isCompact_and_subset
    (h : ¬(IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω)) :
    (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) = 0 :=
  singularPushforward_eq_of_tendsto
    (by simp [lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset h])

variable [FiniteDimensional ℝ E']

namespace IsLipschitzTruncation

variable (h : IsLipschitzTruncation u σ f fs)
include h

/-- The difference of two pushforwards along maps which agree with `f` on `{m ≤ u}`. -/
private theorem mass_sub_le_two_mul (h' : IsLipschitzTruncation u σ f fs') {m₁ m₂ m : ℝ}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₁m : m₁ ≤ m) (h₂m : m₂ ≤ m) :
    mass (lipschitzPushforward T (fs m₁) - lipschitzPushforward T (fs' m₂) :
        𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      2 * ∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T := by
  choose ρ₁ hρ₁ hf₁ using h.exists_lipschitzOnWith m₁ h₁
  choose ρ₂ hρ₂ hf₂ using h'.exists_lipschitzOnWith m₂ h₂
  refine (mass_lipschitzPushforward_sub_le_setLIntegral (B := {x : E | u x ≤ m})
    (fun x _ ↦ hf₁ x) (fun x _ ↦ hf₂ x) (isClosed_le h.continuous continuous_const)
      fun x hx ↦ ?_).trans ?_
  · have hx' : m ≤ u x := (not_le.1 hx.2).le
    rw [h.eqOn m₁ h₁ (h₁m.trans hx'), h'.eqOn m₂ h₂ (h₂m.trans hx')]
  · rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    gcongr with x
    rw [two_mul]
    gcongr
    exacts [hρ₁ x, hρ₂ x]

/-- `M(fₘ# T) ≤ ∫ σ ^ k d‖T‖`, uniformly in the truncation. -/
theorem mass_lipschitzPushforward_le {m : ℝ} (hm : 0 < m) :
    mass (lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      ∫⁻ x, σ x ^ k ∂massMeasure T := by
  choose ρ hρ hf using h.exists_lipschitzOnWith m hm
  refine (mass_lipschitzPushforward_le_lintegral fun x _ ↦ hf x).trans ?_
  gcongr with x
  exact hρ x

/-- **The mass of the pushforward along a singular map**: `M(f_# T) ≤ ∫ σ ^ k d‖T‖`. If the limit
defining the pushforward does not exist, the left-hand side is zero. -/
theorem mass_singularPushforward_le :
    mass (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      ∫⁻ x, σ x ^ k ∂massMeasure T := by
  obtain h0 | hlim := singularPushforward_eq_zero_or_tendsto_mass_sub (Ω' := Ω') T fs
  · simp [h0]
  · exact (mass_le_liminf (fs := fun m ↦ ⇑(lipschitzPushforward T (fs m) :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (tendsto_apply_of_tendsto_mass_sub hlim)).trans
        (liminf_le_of_frequently_le' (eventually_nhdsWithin_of_forall fun _ hm ↦
          h.mass_lipschitzPushforward_le hm).frequently)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] in
/-- The truncations are Lipschitz near a compact set. -/
theorem exists_mem_nhdsSet_lipschitzOnWith {m : ℝ} (hm : 0 < m) {K : Set E} (hK : IsCompact K) :
    ∃ L : ℝ≥0, ∃ U ∈ 𝓝ˢ K, LipschitzOnWith L (fs m) U :=
  hK.exists_mem_nhdsSet_lipschitzOnWith fun x _ ↦
    let ⟨r, _, hr⟩ := h.exists_lipschitzOnWith m hm x
    ⟨r + 1, hr _ (lt_add_one r)⟩

variable (h0 : ∀ᵐ x : Ω ∂massMeasure T, 0 < u x) (hσ : ∫⁻ x, σ x ^ k ∂massMeasure T ≠ ⊤)
include h0 hσ

/-- There is a limit in mass, with a rate. -/
private theorem exists_forall_mass_sub_le : ∃ P : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ,
    (∀ m > 0, mass (P - lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      2 * ∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T) ∧
    Tendsto (fun m ↦ mass (P - lipschitzPushforward T (fs m) :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0) := by
  -- A weak limit along an ultrafilter is a limit in mass, by lower semicontinuity.
  let l : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)
  have hl : (l : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨P, hP⟩ := exists_tendsto_ultrafilter_of_mass_le
    (S := fun m ↦ (lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) l hσ
      (hl (eventually_nhdsWithin_of_forall fun m hm ↦ h.mass_lipschitzPushforward_le hm))
  have hrate (m : ℝ) (hm : 0 < m) : mass (P - lipschitzPushforward T (fs m) :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
        2 * ∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T := by
    refine (mass_le_liminf (l := (l : Filter ℝ)) (fs := fun m' ↦ ⇑(lipschitzPushforward T (fs m') -
      lipschitzPushforward T (fs m) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) fun ω ↦ ?_).trans ?_
    · simpa using (hP ω).sub_const (lipschitzPushforward T (fs m) ω)
    · refine liminf_le_of_frequently_le' (Eventually.frequently (hl ?_))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hm)] with m' hm' hle
      exact h.mass_sub_le_two_mul h hm' hm hle le_rfl
  refine ⟨P, hrate, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ zero_le) (eventually_nhdsWithin_of_forall hrate)
  have hlim := ENNReal.Tendsto.const_mul (tendsto_setLIntegral_le hσ h.continuous h0)
    (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
  rwa [mul_zero] at hlim

/-- **The rate of convergence in mass** of the pushforwards along the truncations:
`M(f_# T - fₘ# T) ≤ 2 ∫_{u ≤ m} σ ^ k d‖T‖`. -/
theorem mass_singularPushforward_sub_le {m : ℝ} (hm : 0 < m) :
    mass (singularPushforward T fs - lipschitzPushforward T (fs m) :
        𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      2 * ∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T := by
  obtain ⟨P, hP, hlim⟩ := h.exists_forall_mass_sub_le (Ω' := Ω') h0 hσ
  rw [singularPushforward_eq_of_tendsto hlim]
  exact hP m hm

/-- **Convergence in mass** of the pushforwards along the truncations. -/
theorem tendsto_mass_singularPushforward_sub :
    Tendsto (fun m ↦ mass (singularPushforward T fs - lipschitzPushforward T (fs m) :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨P, -, hlim⟩ := h.exists_forall_mass_sub_le (Ω' := Ω') h0 hσ
  rwa [singularPushforward_eq_of_tendsto hlim]

/-- Weak convergence of the pushforwards along the truncations. -/
theorem tendsto_lipschitzPushforward_apply (ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)) :
    Tendsto (fun m ↦ lipschitzPushforward T (fs m) ω) (𝓝[>] 0)
      (𝓝 (singularPushforward T fs ω)) :=
  tendsto_apply_of_tendsto_mass_sub (h.tendsto_mass_singularPushforward_sub h0 hσ) ω

/-- The pushforward does not depend on the truncations, only on the singular map. -/
theorem singularPushforward_eq (h' : IsLipschitzTruncation u σ f fs') :
    (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) =
      singularPushforward T fs' := by
  -- The pushforwards along the truncations `fs m` also converge to the limit for `fs'`.
  have hlim : Tendsto (fun m ↦ mass (singularPushforward T fs' - lipschitzPushforward T (fs' m) :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) +
        2 * ∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T) (𝓝[>] 0) (𝓝 0) := by
    have := (h'.tendsto_mass_singularPushforward_sub (Ω' := Ω') h0 hσ).add
      (ENNReal.Tendsto.const_mul (tendsto_setLIntegral_le hσ h.continuous h0)
        (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
    rwa [mul_zero, add_zero] at this
  refine singularPushforward_eq_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ zero_le)
      (eventually_nhdsWithin_of_forall fun m hm ↦ ?_))
  rw [← sub_add_sub_cancel _ (lipschitzPushforward T (fs' m))]
  exact mass_add_le.trans (add_le_add_right (h'.mass_sub_le_two_mul h hm hm le_rfl le_rfl) _)

/-- **The support of the pushforward along a singular map** lies in the closure of the image of the
part of the support off the singular set. -/
theorem dsupport_singularPushforward_subset :
    dsupport (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ⊆
      closure (f '' {x ∈ dsupport T | 0 < u x}) := by
  have hvan : IsVanishingOn (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)
      (closure (f '' {x ∈ dsupport T | 0 < u x}))ᶜ := by
    intro ω hω
    have hbound (m : ℝ) (hm : 0 < m) : ‖lipschitzPushforward T (fs m) ω‖ₑ ≤
        (∫⁻ x in (↑) ⁻¹' {x : E | u x ≤ m}, σ x ^ k ∂massMeasure T) *
          ‖ω.toBoundedContinuousFunction‖ₑ := by
      choose ρ hρ hf using h.exists_lipschitzOnWith m hm
      refine (enorm_lipschitzPushforward_apply_le_setLIntegral (fun x _ ↦ hf x)
        (isClosed_le h.continuous continuous_const) (B := {x : E | u x ≤ m})
          fun x hx hxω ↦ ?_).trans ?_
      · have hx' : m < u x := not_le.1 hx.2
        rw [h.eqOn m hm hx'.le] at hxω
        exact hω hxω (subset_closure ⟨x, ⟨hx.1, hm.trans hx'⟩, rfl⟩)
      · gcongr with x
        exact hρ x
    refine tendsto_nhds_unique (h.tendsto_lipschitzPushforward_apply h0 hσ ω)
      (tendsto_zero_iff_eNorm_tendsto_zero.2 ?_)
    have hlim := ENNReal.Tendsto.mul_const (tendsto_setLIntegral_le hσ h.continuous h0)
      (Or.inr (eNorm_ne_top (x := ω.toBoundedContinuousFunction)))
    rw [zero_mul] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ zero_le) (eventually_nhdsWithin_of_forall hbound)
  have h := (hvan.disjoint_dsupport isClosed_closure.isOpen_compl).subset_compl_left
  rwa [compl_compl] at h

end IsLipschitzTruncation

end Limit

section Homotopy

variable {f f₀ : E → E'} {fs : ℝ → E → E'} {u : E → ℝ} {σ : E → ℝ≥0∞} [FiniteDimensional ℝ E']
  {A : ℝ≥0} {Z : Set E'}

namespace IsLipschitzTruncation

/-- **The pushforward along a singular map commutes with the boundary**: `∂ (f_# T) = f_# (∂ T)`. -/
theorem singularPushforward_comp_extDerivCLM (h : IsLipschitzTruncation u σ f fs)
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hKc : IsCompact (dsupport T)) (hKΩ : dsupport T ⊆ Ω)
    (h0 : ∀ᵐ x : Ω ∂massMeasure T, 0 < u x) (hσ : ∫⁻ x, σ x ^ (k + 1) ∂massMeasure T ≠ ⊤)
    (h0' : ∀ᵐ x : Ω ∂massMeasure (T ∘L extDerivCLM), 0 < u x)
    (hσ' : ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) ≠ ⊤) :
    (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) ∘L extDerivCLM =
      singularPushforward (T ∘L extDerivCLM) fs := by
  ext ω
  refine tendsto_nhds_unique ((h.tendsto_lipschitzPushforward_apply h0 hσ (extDerivCLM ω)).congr'
    (eventually_nhdsWithin_of_forall fun m hm ↦ ?_))
      (h.tendsto_lipschitzPushforward_apply h0' hσ' ω)
  obtain ⟨L, U, hU, hL⟩ := h.exists_mem_nhdsSet_lipschitzOnWith hm hKc
  exact congr($(lipschitzPushforward_comp_extDerivCLM hT hKc hKΩ hL hU) ω)

/-- The boundaries of the pushforwards along the truncations have mass at most `∫ σ ^ k d‖∂T‖`. -/
private theorem mass_lipschitzPushforward_comp_extDerivCLM_le (h : IsLipschitzTruncation u σ f fs)
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} {m : ℝ} (hm : 0 < m) :
    mass ((lipschitzPushforward T (fs m) :
        𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) ∘L extDerivCLM) ≤
      ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) := by
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  · obtain ⟨L, U, hU, hL⟩ := h.exists_mem_nhdsSet_lipschitzOnWith hm hTK.2.1
    rw [lipschitzPushforward_comp_extDerivCLM hTK.1 hTK.2.1 hTK.2.2 hL hU]
    exact h.mass_lipschitzPushforward_le hm
  · simp [lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset hTK]

/-- **The mass of the boundary of the pushforward along a singular map**:
`M(∂ (f_# T)) ≤ ∫ σ ^ k d‖∂T‖` for a `(k + 1)`-current `T`. -/
theorem mass_singularPushforward_comp_extDerivCLM_le (h : IsLipschitzTruncation u σ f fs)
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} :
    mass ((singularPushforward T fs :
        𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) ∘L extDerivCLM) ≤
      ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) := by
  obtain h0 | hlim := singularPushforward_eq_zero_or_tendsto_mass_sub (Ω' := Ω') T fs
  · simp [h0]
  · exact (mass_le_liminf (fs := fun m ↦ ⇑((lipschitzPushforward T (fs m) :
      𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) ∘L extDerivCLM)) fun ω ↦
        tendsto_apply_of_tendsto_mass_sub hlim (extDerivCLM ω)).trans
          (liminf_le_of_frequently_le' (eventually_nhdsWithin_of_forall fun _ hm ↦
            h.mass_lipschitzPushforward_comp_extDerivCLM_le hm).frequently)

/-- The pushforward of a `(k + 1)`-current along a singular map is normal if `∫ σ ^ k d‖∂T‖ < ∞`.
-/
theorem isNormal_singularPushforward (h : IsLipschitzTruncation u σ f fs)
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hσ' : ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) ≠ ⊤) :
    IsNormal (singularPushforward T fs : 𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) := by
  refine isNormal_succ_iff.2
    ⟨?_, ne_top_of_le_ne_top hσ' h.mass_singularPushforward_comp_extDerivCLM_le⟩
  obtain h0 | hlim := singularPushforward_eq_zero_or_tendsto_mass_sub (Ω' := Ω') T fs
  · simp [h0]
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · simp [singularPushforward_of_not_isNormal_and_isCompact_and_subset hTK]
  -- Some truncation has a pushforward at finite mass from the limit.
  obtain ⟨m, hm1, hm⟩ := ((hlim.eventually_lt_const one_pos).and self_mem_nhdsWithin).exists
  obtain ⟨L, U, hU, hL⟩ := h.exists_mem_nhdsSet_lipschitzOnWith hm hTK.2.1
  rw [← sub_add_cancel (singularPushforward T fs) (lipschitzPushforward T (fs m))]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hm1.ne_top,
    (isNormal_lipschitzPushforward hTK.1 hTK.2.1 hTK.2.2 hL hU).mass_ne_top⟩) mass_add_le

/-- The homotopy decomposition for one of the truncations. -/
private theorem exists_lipschitzPushforward_sub_eq_add (h : IsLipschitzTruncation u σ f fs)
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hf₀ : ∀ x ∈ dsupport T, ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ σ x ∧
      ∀ L : ℝ≥0, r < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L f₀ V) {m : ℝ} (hm : 0 < m)
    (hA : ∀ x ∈ dsupport T, ‖fs m x - f₀ x‖ₑ ≤ A)
    (hfZ : ∀ x ∈ dsupport T, segment ℝ (f₀ x) (fs m x) ⊆ Z) :
    ∃ (R : 𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ)
      (S : 𝓓(Ω', E' [⋀^Fin (k + 2)]→L[ℝ] F) →L[ℝ] ℝ), dsupport R ⊆ Z ∧ dsupport S ⊆ Z ∧
        lipschitzPushforward T (fs m) - lipschitzPushforward T f₀ = R + S ∘L extDerivCLM ∧
        mass R ≤ A * ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) ∧
        mass S ≤ A * ∫⁻ x, σ x ^ (k + 1) ∂massMeasure T := by
  choose ρ hρ hf using h.exists_lipschitzOnWith m hm
  choose! ρ₀ hρ₀ hf₀ using hf₀
  obtain ⟨R, S, -, -, hRs, hSs, heq, hR, hS⟩ :=
    exists_lipschitzPushforward_sub_eq_add_comp_extDerivCLM (Ω' := Ω') (T := T)
      (ρ := fun x ↦ max (ρ₀ x) (ρ x)) (f := f₀) (g := fs m)
      (fun x hx L hL ↦ hf₀ x hx L ((le_max_left _ _).trans_lt hL))
      (fun x _ L hL ↦ hf x L ((le_max_right _ _).trans_lt hL))
  have hsub : (⋃ x ∈ dsupport T, segment ℝ (f₀ x) (fs m x)) ⊆ Z := iUnion₂_subset hfZ
  have hbound {i j : ℕ} {T' : 𝓓(Ω, E [⋀^Fin i]→L[ℝ] F) →L[ℝ] ℝ} (hT' : IsNormal T')
      (hTT' : dsupport T' ⊆ dsupport T) :
      ∫⁻ x, ‖fs m x - f₀ x‖ₑ * ((max (ρ₀ x) (ρ x) : ℝ≥0) : ℝ≥0∞) ^ j ∂massMeasure T' ≤
        A * ∫⁻ x, σ x ^ j ∂massMeasure T' := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_dsupport_massMeasure hT'.isLocallyNormal.hasLocallyFiniteMass]
      with x hx
    gcongr
    · exact hA x (hTT' hx)
    · rw [ENNReal.coe_max]
      exact max_le (hρ₀ x (hTT' hx)) (hρ x)
  exact ⟨R, S, hRs.trans hsub, hSs.trans hsub, heq,
    hR.trans (hbound hT.comp_extDerivCLM (dsupport_comp_extDerivCLM_subset T)),
    hS.trans (hbound hT subset_rfl)⟩

/-- **The homotopy decomposition for the pushforward along a singular map**: let `T` be a
`(k + 1)`-current, and let `f₀` be a map with local Lipschitz constants at most `σ` on the support,
at distance at most `A` from all the truncations `fs m`. Then `f_# T - f₀_# T = R + ∂ S` for normal
currents `R` and `S` with `M(R) ≤ A ∫ σ ^ k d‖∂ T‖` and `M(S) ≤ A ∫ σ ^ (k + 1) d‖T‖`, supported in
any compact set which contains the segments from `f₀ x` to `fs m x` for all `m` and all `x` in the
support. The pushforwards are zero unless `T` is normal with compact support in `Ω`. -/
theorem exists_singularPushforward_sub_eq_add_comp_extDerivCLM
    (h : IsLipschitzTruncation u σ f fs) {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (h0 : ∀ᵐ x : Ω ∂massMeasure T, 0 < u x) (hσ : ∫⁻ x, σ x ^ (k + 1) ∂massMeasure T ≠ ⊤)
    (hσ' : ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) ≠ ⊤)
    (hf₀ : ∀ x ∈ dsupport T, ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ σ x ∧
      ∀ L : ℝ≥0, r < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L f₀ V)
    (hA : ∀ m > 0, ∀ x ∈ dsupport T, ‖fs m x - f₀ x‖ₑ ≤ A) (hZ : IsCompact Z)
    (hfZ : ∀ m > 0, ∀ x ∈ dsupport T, segment ℝ (f₀ x) (fs m x) ⊆ Z) :
    ∃ (R : 𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ)
      (S : 𝓓(Ω', E' [⋀^Fin (k + 2)]→L[ℝ] F) →L[ℝ] ℝ),
      IsNormal R ∧ IsNormal S ∧ dsupport R ⊆ Z ∧ dsupport S ⊆ Z ∧
        singularPushforward T fs - lipschitzPushforward T f₀ = R + S ∘L extDerivCLM ∧
        mass R ≤ A * ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) ∧
        mass S ≤ A * ∫⁻ x, σ x ^ (k + 1) ∂massMeasure T := by
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · exact ⟨0, 0, isNormal_zero, isNormal_zero, by simp [dsupport_zero], by simp [dsupport_zero],
      by simp [singularPushforward_of_not_isNormal_and_isCompact_and_subset hTK,
        lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset hTK],
      by simp, by simp⟩
  obtain ⟨hT, hKc, hKΩ⟩ := hTK
  choose! R S hRs hSs heq hR hS using fun m (hm : 0 < m) ↦
    h.exists_lipschitzPushforward_sub_eq_add (Ω' := Ω') hT hf₀ hm (hA m hm) (hfZ m hm)
  -- Pass to the limit along an ultrafilter.
  let l : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)
  have hl : (l : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hpos : ∀ᶠ m in (l : Filter ℝ), 0 < m := hl self_mem_nhdsWithin
  have hR0 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := A)) hσ'
  have hS0 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := A)) hσ
  obtain ⟨R', hR'⟩ := exists_tendsto_ultrafilter_of_mass_le l hR0 (hpos.mono hR)
  obtain ⟨S', hS'⟩ := exists_tendsto_ultrafilter_of_mass_le l hS0 (hpos.mono hS)
  have hmR : mass R' ≤ A * ∫⁻ x, σ x ^ k ∂massMeasure (T ∘L extDerivCLM) :=
    (mass_le_liminf (fs := fun j ↦ ⇑(R j)) hR').trans
      (liminf_le_of_frequently_le' (hpos.mono hR).frequently)
  have hmS : mass S' ≤ A * ∫⁻ x, σ x ^ (k + 1) ∂massMeasure T :=
    (mass_le_liminf (fs := fun j ↦ ⇑(S j)) hS').trans
      (liminf_le_of_frequently_le' (hpos.mono hS).frequently)
  have heq' : (singularPushforward T fs - lipschitzPushforward T f₀ :
      𝓓(Ω', E' [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) = R' + S' ∘L extDerivCLM := by
    ext ω
    refine tendsto_nhds_unique (((h.tendsto_lipschitzPushforward_apply h0 hσ ω).mono_left
      hl).sub_const (lipschitzPushforward T f₀ ω))
        (((hR' ω).add (hS' (extDerivCLM ω))).congr' (hpos.mono fun m hm ↦ ?_))
    simpa using congr($(heq m hm) ω).symm
  obtain ⟨L, U, hU, hL⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith (f := f₀) fun x hx ↦
    let ⟨r, _, hr⟩ := hf₀ x hx
    ⟨r + 1, hr _ (lt_add_one r)⟩
  obtain ⟨hRn, hSn⟩ := ((h.isNormal_singularPushforward hσ').sub
    (isNormal_lipschitzPushforward hT hKc hKΩ
      hL hU)).isNormal_and_isNormal_of_eq_add_comp_extDerivCLM
        (ne_top_of_le_ne_top hR0 hmR) (ne_top_of_le_ne_top hS0 hmS) heq'
  exact ⟨R', S', hRn, hSn,
    dsupport_subset_of_tendsto hR' hZ fun δ hδ ↦ hpos.mono fun m hm ↦
      (hRs m hm).trans (Metric.self_subset_thickening hδ _),
    dsupport_subset_of_tendsto hS' hZ fun δ hδ ↦ hpos.mono fun m hm ↦
      (hSs m hm).trans (Metric.self_subset_thickening hδ _), heq', hmR, hmS⟩

/-- **The homotopy decomposition for the pushforward of a `0`-current along a singular map**: let
`T` be a `0`-current whose mass measure does not charge the singular set, and let `f₀` be a map
which is Lipschitz near every point of the support, at distance at most `A` from all the truncations
`fs m`. Then `f_# T - f₀_# T = ∂ S` for a normal current `S` with `M(S) ≤ A M(T)`, supported in any
compact set which contains the segments from `f₀ x` to `fs m x` for all `m` and all `x` in the
support. The pushforwards are zero unless `T` is normal with compact support in `Ω`. -/
theorem exists_singularPushforward_sub_finZero_eq_comp_extDerivCLM
    (h : IsLipschitzTruncation u σ f fs) {T : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ}
    (h0 : ∀ᵐ x : Ω ∂massMeasure T, 0 < u x)
    (hf₀ : ∀ x ∈ dsupport T, ∃ L : ℝ≥0, ∃ V ∈ 𝓝 x, LipschitzOnWith L f₀ V)
    (hA : ∀ m > 0, ∀ x ∈ dsupport T, ‖fs m x - f₀ x‖ₑ ≤ A) (hZ : IsCompact Z)
    (hfZ : ∀ m > 0, ∀ x ∈ dsupport T, segment ℝ (f₀ x) (fs m x) ⊆ Z) :
    ∃ S : 𝓓(Ω', E' [⋀^Fin 1]→L[ℝ] F) →L[ℝ] ℝ, IsNormal S ∧ dsupport S ⊆ Z ∧
      singularPushforward T fs - lipschitzPushforward T f₀ = S ∘L extDerivCLM ∧
      mass S ≤ A * mass T := by
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · exact ⟨0, isNormal_zero, by simp [dsupport_zero],
      by simp [singularPushforward_of_not_isNormal_and_isCompact_and_subset hTK,
        lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset hTK],
      by simp⟩
  obtain ⟨hT, hKc, hKΩ⟩ := hTK
  have hTf := hT.isLocallyNormal.hasLocallyFiniteMass
  have hσ : ∫⁻ x, σ x ^ 0 ∂massMeasure T ≠ ⊤ := by
    simpa [massMeasure_univ hTf] using hT.mass_ne_top
  have key (m : ℝ) (hm : 0 < m) : ∃ S : 𝓓(Ω', E' [⋀^Fin 1]→L[ℝ] F) →L[ℝ] ℝ, dsupport S ⊆ Z ∧
      lipschitzPushforward T (fs m) - lipschitzPushforward T f₀ = S ∘L extDerivCLM ∧
        mass S ≤ A * mass T := by
    obtain ⟨S, -, hSs, heq, hS⟩ := exists_lipschitzPushforward_sub_finZero_eq_comp_extDerivCLM
      (Ω' := Ω') (T := T) hf₀ fun x _ ↦
        let ⟨r, _, hr⟩ := h.exists_lipschitzOnWith m hm x
        ⟨r + 1, hr _ (lt_add_one r)⟩
    refine ⟨S, hSs.trans (iUnion₂_subset (hfZ m hm)), heq, hS.trans ?_⟩
    rw [← massMeasure_univ hTf, ← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_dsupport_massMeasure hTf] with x hx using hA m hm x hx
  choose! S hSs heq hS using key
  let l : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)
  have hl : (l : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hpos : ∀ᶠ m in (l : Filter ℝ), 0 < m := hl self_mem_nhdsWithin
  have hS0 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := A)) hT.mass_ne_top
  obtain ⟨S', hS'⟩ := exists_tendsto_ultrafilter_of_mass_le l hS0 (hpos.mono hS)
  have hmS : mass S' ≤ A * mass T := (mass_le_liminf (fs := fun j ↦ ⇑(S j)) hS').trans
    (liminf_le_of_frequently_le' (hpos.mono hS).frequently)
  have heq' : (singularPushforward T fs - lipschitzPushforward T f₀ :
      𝓓(Ω', E' [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ) = S' ∘L extDerivCLM := by
    ext ω
    refine tendsto_nhds_unique (((h.tendsto_lipschitzPushforward_apply h0 hσ ω).mono_left
      hl).sub_const (lipschitzPushforward T f₀ ω))
        ((hS' (extDerivCLM ω)).congr' (hpos.mono fun m hm ↦ ?_))
    simpa using congr($(heq m hm) ω).symm
  obtain ⟨L, U, hU, hL⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith hf₀
  refine ⟨S', isNormal_succ_iff.2 ⟨ne_top_of_le_ne_top hS0 hmS, ?_⟩,
    dsupport_subset_of_tendsto hS' hZ fun δ hδ ↦ hpos.mono fun m hm ↦
      (hSs m hm).trans (Metric.self_subset_thickening hδ _), heq', hmS⟩
  rw [← heq']
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top hσ h.mass_singularPushforward_le,
      (isNormal_lipschitzPushforward hT hKc hKΩ hL hU).mass_ne_top⟩) mass_sub_le

end IsLipschitzTruncation

end Homotopy

end Distribution

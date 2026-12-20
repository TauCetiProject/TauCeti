/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Tangent
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.Probability.IdentDistrib.Copy
import TauCeti.Probability.IdentDistrib.Product
import TauCeti.Probability.Martingale.OnCover.Independent

/-!
# Terminal comparison for tangent martingales

Suppose two Banach-valued martingales start at the same value and their increments are tangent:
at each step the two increments have the same conditional law given the past. A UMD cube bound
`C` controls every predictable scalar contraction of the second path by `C ^ 2` times the
terminal Lᵖ seminorm of the first. Taking all coefficients equal to one compares the terminal
seminorms, and interchanging the paths gives the reverse bound.

Only the conditional laws of the two increments are compared, not the joint law of the pair, so
the comparison for conditionally exchangeable pairs does not apply directly. Both paths are
compared with a common conditional copy instead. On the product of the sample space with a
sequence of independent uniform variables, the copy of the `j`-th increment is sampled from its
conditional law using the `j`-th uniform variable. The filtration reveals the original past
together with the uniform variables used so far. Each original increment is then conditionally
exchangeable with the sampled one, and the comparison for exchangeable pairs applies twice.

The paths may be martingales on a cover with σ-finite initial level, and the ambient measure may
be infinite. The estimate is proved on each initially measurable set of finite measure and glued.
No separability of the space is required, and no terminal Lᵖ assumption is imposed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, Theorems 4.4.9–4.4.14, pp. 324–328.
* T. R. McConnell, *Decoupling and stochastic integration in UMD Banach spaces*,
  Probab. Math. Statist. 10 (1989), 283–295, Theorem 2.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Filtration ℕ m} {f g : ℕ → Ω → E} {p : ℝ≥0∞} {C : ℝ≥0}

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]

/-! ### The enlarged filtration -/

/-- The law of a sequence of independent uniform variables on the unit interval. -/
private abbrev noiseMeasure : Measure (ℕ → I) := Measure.infinitePi fun _ ↦ volume

/-- The filtration on `Ω × (ℕ → I)` revealing `F j` and the uniform variables of index at most
`j`. -/
private def noiseFiltration (F : Filtration ℕ m) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω × (ℕ → I))) :=
  F.comap measurable_fst ⊔ (Filtration.piLE (X := fun _ : ℕ ↦ I)).comap measurable_snd

private theorem comap_fst_le_noiseFiltration (F : Filtration ℕ m) (j : ℕ) :
    (F j).comap Prod.fst ≤ noiseFiltration F j :=
  (F.comap_apply measurable_fst j).symm.le.trans ((le_sup_left : F.comap _ ≤ _) j)

/-- The step at time `j` reads the past and the uniform variable of index `j + 1`. -/
private theorem measurable_noise (F : Filtration ℕ m) (j : ℕ) :
    @Measurable (Ω × (ℕ → I)) (Ω × I) (noiseFiltration F (j + 1))
      (@Prod.instMeasurableSpace Ω I (F j) _) (fun w ↦ (w.1, w.2 (j + 1))) := by
  have h₁ : @Measurable _ _ (noiseFiltration F (j + 1)) (F j) Prod.fst :=
    Measurable.of_comap_le ((MeasurableSpace.comap_mono (F.mono j.le_succ)).trans
      (comap_fst_le_noiseFiltration F (j + 1)))
  have heval : MeasurableSpace.comap (fun u : ℕ → I ↦ u (j + 1)) inferInstance ≤
      Filtration.piLE (X := fun _ : ℕ ↦ I) (j + 1) := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact (MeasurableSpace.comap_comp (f := fun x : Finset.Iic (j + 1) → I ↦
      x ⟨j + 1, Finset.mem_Iic.2 le_rfl⟩)
        (g := Preorder.frestrictLe (π := fun _ : ℕ ↦ I) (j + 1))).symm.le.trans
          (MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le)
  have h₂ : @Measurable _ I (noiseFiltration F (j + 1)) _ (fun w : Ω × (ℕ → I) ↦ w.2 (j + 1)) :=
    Measurable.of_comap_le ((MeasurableSpace.comap_comp (f := fun u : ℕ → I ↦ u (j + 1))
      (g := Prod.snd)).symm.le.trans ((MeasurableSpace.comap_mono heval).trans
        ((Filtration.comap_apply _ measurable_snd (j + 1)).symm.le.trans
          ((le_sup_right : _ ≤ noiseFiltration F) (j + 1)))))
  exact h₁.prodMk h₂

/-- The uniform variable of index `j + 1` is independent of those of index at most `j`. -/
private theorem measurePreserving_noise [IsProbabilityMeasure μ] (j : ℕ) :
    MeasurePreserving (fun w : Ω × (ℕ → I) ↦ ((w.1, w.2 (j + 1)), Preorder.frestrictLe j w.2))
      (μ.prod noiseMeasure)
      ((μ.prod volume).prod (noiseMeasure.map (Preorder.frestrictLe j))) := by
  have hind : IndepFun (fun u : ℕ → I ↦ u (j + 1)) (Preorder.frestrictLe j) noiseMeasure := by
    have h := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ (volume : Measure I))
      (X := fun _ x ↦ x) fun _ ↦ measurable_id).indepFun_finset {j + 1} (Finset.Iic j)
        (by simp) fun _ ↦ measurable_pi_apply _
    exact h.comp (measurable_pi_apply ⟨j + 1, Finset.mem_singleton_self _⟩) measurable_id
  have hψ : MeasurePreserving (fun u : ℕ → I ↦ (u (j + 1), Preorder.frestrictLe j u))
      noiseMeasure (volume.prod (noiseMeasure.map (Preorder.frestrictLe j))) := by
    refine ⟨(measurable_pi_apply _).prodMk (Preorder.measurable_frestrictLe j), ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
      (Preorder.measurable_frestrictLe j).aemeasurable).1 hind, Measure.infinitePi_map_eval]
  exact (measurePreserving_prodAssoc μ volume _).symm.comp ((MeasurePreserving.id μ).prod hψ)

/-- A pair that is conditionally exchangeable given `F j` on `Ω × I` stays conditionally
exchangeable on `Ω × (ℕ → I)` given the enlarged filtration, when the noise is read from the
uniform variable of index `j + 1`. -/
private theorem condIdentDistrib_noise {α : Type*} [MeasurableSpace α] [IsProbabilityMeasure μ]
    {j : ℕ} {D : Ω → α} {c : Ω → I → α} (hD : Measurable D) (hc : Measurable (Function.uncurry c))
    (h : CondIdentDistrib ((F j).comap Prod.fst) (fun q : Ω × I ↦ (D q.1, c q.1 q.2))
      (fun q ↦ (c q.1 q.2, D q.1)) (μ.prod volume)) :
    CondIdentDistrib (noiseFiltration F j) (fun w : Ω × (ℕ → I) ↦ (D w.1, c w.1 (w.2 (j + 1))))
      (fun w ↦ (c w.1 (w.2 (j + 1)), D w.1)) (μ.prod noiseMeasure) := by
  have hm : (F j).comap (Prod.fst : Ω × I → Ω) ≤ (inferInstance : MeasurableSpace (Ω × I)) :=
    (MeasurableSpace.comap_mono (F.le j)).trans measurable_fst.comap_le
  have h2 := h.comp_fst_prod (ν := noiseMeasure.map (Preorder.frestrictLe j)) hm
    ((hD.comp measurable_fst).prodMk hc) (hc.prodMk (hD.comp measurable_fst))
  have h3 := h2.comp_measurePreserving
    (sup_le ((MeasurableSpace.comap_mono hm).trans measurable_fst.comap_le)
      measurable_snd.comap_le) (measurePreserving_noise (μ := μ) j)
  convert h3 using 1
  · -- The pulled-back conditioning σ-algebra is the level `j` of the enlarged filtration.
    simp only [noiseFiltration, Filtration.coeFn_sup, Pi.sup_apply, Filtration.comap_apply,
      Filtration.piLE_eq_comap_frestrictLe, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    rfl
  · rfl
  · rfl

/-! ### The common conditional copy -/

/-- Adding conditional copies of the increments of `f`, sampled from the uniform variables,
to the initial value of `f` gives a martingale on a cover for the enlarged filtration. -/
private theorem martingaleOnCover_copy [IsProbabilityMeasure μ] (hf : MartingaleOnCover f F μ)
    {e : ℕ → Ω × (ℕ → I) → E} (he : ∀ j, StronglyMeasurable[noiseFiltration F (j + 1)] (e j))
    (hx : ∀ j, CondIdentDistrib (noiseFiltration F j) (fun w ↦ (f (j + 1) w.1 - f j w.1, e j w))
      (fun w ↦ (e j w, f (j + 1) w.1 - f j w.1)) (μ.prod noiseMeasure)) :
    MartingaleOnCover (fun k w ↦ f 0 w.1 + ∑ j ∈ Finset.range k, e j w) (noiseFiltration F)
      (μ.prod noiseMeasure) := by
  have hF := hf.comp_fst_sup (ν := noiseMeasure) (Filtration.piLE (X := fun _ : ℕ ↦ I))
  have hm (j : ℕ) : CondIdentDistrib (noiseFiltration F j) (fun w ↦ f (j + 1) w.1 - f j w.1)
      (e j) (μ.prod noiseMeasure) := (hx j).comp measurable_fst
  refine martingaleOnCover_sum_range (u := f 0 ∘ Prod.fst) (hF.stronglyAdapted 0)
    (hF.sigmaIntegrable le_rfl) he (fun j ↦ ?_) (fun j ↦ ?_)
  · -- The copy is integrable wherever the original increment is.
    obtain ⟨A, hA, hAU, hint⟩ := sigmaIntegrable_def.1
      ((hF.sigmaIntegrable (Nat.zero_le (j + 1))).sub (hF.sigmaIntegrable (Nat.zero_le j)))
    exact sigmaIntegrable_def.2 ⟨A, hA, hAU, fun k ↦ (condIdentDistrib_iff.1 (hm j) (A k)
      ((noiseFiltration F).mono (Nat.zero_le j) _ (hA k))).integrable_iff.1 (hint k)⟩
  · -- The copy has the same integral as the original increment on every past event.
    refine ⟨⟨0, finStronglyMeasurable_zero, .rfl⟩, fun S hS hSint _ ↦ ?_⟩
    have hab := condIdentDistrib_iff.1 (hm j) S hS
    exact ((hF.isRelativeCondExp_sub (Nat.le_succ j)).setIntegral_eq hS
      (hab.integrable_iff.2 hSint) integrableOn_zero).trans hab.integral_eq

/-- On a probability space, two martingales with tangent increments at every time have a common
conditional copy on `Ω × (ℕ → I)`: a martingale for the enlarged filtration, starting at the
initial value of `f`, whose increments are conditionally exchangeable with those of `f` and of
`g`. -/
private theorem exists_common_copy [IsProbabilityMeasure μ] (hf : MartingaleOnCover f F μ)
    (hg : MartingaleOnCover g F μ)
    (htan : ∀ j, CondIdentDistrib (F j) (fun ω ↦ f (j + 1) ω - f j ω)
      (fun ω ↦ g (j + 1) ω - g j ω) μ) :
    ∃ h : ℕ → Ω × (ℕ → I) → E, MartingaleOnCover h (noiseFiltration F) (μ.prod noiseMeasure) ∧
      h 0 = f 0 ∘ Prod.fst ∧
      (∀ j, CondIdentDistrib (noiseFiltration F j)
        (fun w ↦ (f (j + 1) w.1 - f j w.1, h (j + 1) w - h j w))
        (fun w ↦ (h (j + 1) w - h j w, f (j + 1) w.1 - f j w.1)) (μ.prod noiseMeasure)) ∧
      ∀ j, CondIdentDistrib (noiseFiltration F j)
        (fun w ↦ (h (j + 1) w - h j w, g (j + 1) w.1 - g j w.1))
        (fun w ↦ (g (j + 1) w.1 - g j w.1, h (j + 1) w - h j w)) (μ.prod noiseMeasure) := by
  have hsm {h : ℕ → Ω → E} (hh : MartingaleOnCover h F μ) (j : ℕ) :
      StronglyMeasurable (fun ω ↦ h (j + 1) ω - h j ω) :=
    ((hh.stronglyAdapted (j + 1)).mono (F.le _)).sub ((hh.stronglyAdapted j).mono (F.le _))
  -- Sample a common conditional copy of the `j`-th increments of `f` and `g`.
  choose c hcm hcf hcg using fun j ↦ (htan j).exists_common_exchangeable_copy_of_stronglyMeasurable
    (F.le j) (hsm hf j) (hsm hg j)
  have hc (j : ℕ) : Measurable (Function.uncurry (c j)) :=
    ((hcm j).mono (MeasurableSpace.prod_mono (F.le j) le_rfl)).measurable
  have hxf (j : ℕ) := condIdentDistrib_noise (F := F) (hsm hf j).measurable (hc j) (hcf j)
  have hinc (j : ℕ) (w : Ω × (ℕ → I)) :
      (f 0 w.1 + ∑ i ∈ Finset.range (j + 1), c i w.1 (w.2 (i + 1))) -
        (f 0 w.1 + ∑ i ∈ Finset.range j, c i w.1 (w.2 (i + 1))) = c j w.1 (w.2 (j + 1)) := by
    rw [Finset.sum_range_succ]
    abel
  refine ⟨_, martingaleOnCover_copy hf (e := fun j w ↦ c j w.1 (w.2 (j + 1)))
    (fun j ↦ (hcm j).comp_measurable (measurable_noise F j)) hxf, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · funext w
    simp
  · simpa only [hinc] using hxf j
  · simpa only [hinc] using
      (condIdentDistrib_noise (F := F) (hsm hg j).measurable (hc j) (hcg j)).symm

/-- On a probability space, with tangency at every time, a predictable contraction of `g` is
bounded by `C ^ 2` times the terminal value of `f`. -/
private theorem eLpNorm_scalarTransform_le_of_isProbabilityMeasure [IsProbabilityMeasure μ]
    (hC : CubeBound 𝕜 E p C) (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (htan : ∀ j, CondIdentDistrib (F j) (fun ω ↦ f (j + 1) ω - f j ω)
      (fun ω ↦ g (j + 1) ω - g j ω) μ)
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞) (n : ℕ) (v : ℕ → Ω → 𝕜)
    (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) :
    eLpNorm (scalarTransform v g n) p μ ≤ C ^ 2 * eLpNorm (f n) p μ := by
  have hfst : MeasurePreserving Prod.fst (μ.prod noiseMeasure) μ := measurePreserving_fst
  obtain ⟨h, hh, h0, hxf, hxg⟩ := exists_common_copy hf hg htan
  have hF : MartingaleOnCover (fun i ↦ f i ∘ Prod.fst) (noiseFiltration F)
      (μ.prod noiseMeasure) := hf.comp_fst_sup _
  have hG : MartingaleOnCover (fun i ↦ g i ∘ Prod.fst) (noiseFiltration F)
      (μ.prod noiseMeasure) := hg.comp_fst_sup _
  -- Compare the transform of `g` with the copy, and the copy with `f`.
  have h₁ := hC.eLpNorm_scalarTransform_predictable_le_of_exchangeable_martingaleOnCover hh hG n
    (fun j _ ↦ hxg j) (h0 ▸ hfst.quasiMeasurePreserving.ae_eq_comp hstart) hp hptop
    (fun j w ↦ v j w.1) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have h₂ := hC.eLpNorm_scalarTransform_predictable_le_of_exchangeable_martingaleOnCover
      hF hh n (fun j _ ↦ hxf j) (.of_eq h0.symm) hp hptop (fun _ _ ↦ (1 : 𝕜))
      (fun _ _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ by
        simpa only [eLpNorm_exponent_top aestronglyMeasurable_const] using
          eLpNormEssSup_le_of_ae_eNorm_bound (f := fun _ : Ω × (ℕ → I) ↦ (1 : 𝕜)) (C := 1)
            (by simp))
    rw [scalarTransform_one, eLpNorm_comp_measurePreserving
      ((hf.stronglyAdapted n).mono (F.le n)).aestronglyMeasurable hfst] at h₂
    have hT : scalarTransform (fun j (w : Ω × (ℕ → I)) ↦ v j w.1) (fun j ↦ g j ∘ Prod.fst) n =
        scalarTransform v g n ∘ Prod.fst := by
      funext w
      simp only [scalarTransform_apply, Function.comp_apply]
    rw [hT, eLpNorm_comp_measurePreserving (aestronglyMeasurable_scalarTransform_of_coeff
      (fun j hj ↦ (hv j hj).mono (F.le _))
      (fun j _ ↦ ((hg.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable)) hfst] at h₁
    calc _ ≤ C * (C * eLpNorm (f n) p μ) := h₁.trans (by gcongr)
      _ = C ^ 2 * eLpNorm (f n) p μ := by ring
  · obtain ⟨w', hw', hvw⟩ := hv j hj
    exact ⟨w' ∘ Prod.fst, hw'.comp_measurable (Measurable.of_comap_le
      (comap_fst_le_noiseFiltration F (j - 1))), hfst.quasiMeasurePreserving.ae_eq_comp hvw⟩
  · exact (eLpNorm_comp_measurePreserving ((hv j hj).mono (F.le _)) hfst).trans_le (hB j hj)

/-- The comparison on an initially measurable set of finite measure, after normalizing the
restricted measure to a probability measure. -/
private theorem eLpNorm_scalarTransform_restrict_le (hC : CubeBound 𝕜 E p C)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (htan : ∀ j, CondIdentDistrib (F j) (fun ω ↦ f (j + 1) ω - f j ω)
      (fun ω ↦ g (j + 1) ω - g j ω) μ)
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞) (n : ℕ) (v : ℕ → Ω → 𝕜)
    (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) {s : Set Ω} (hs : MeasurableSet[F 0] s)
    (hμs : μ s ≠ ∞) :
    eLpNorm (scalarTransform v g n) p (μ.restrict s) ≤
      C ^ 2 * eLpNorm (f n) p (μ.restrict s) := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  have hsF (i : ℕ) : MeasurableSet[F i] s := F.mono i.zero_le _ hs
  have hctop : (μ s)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  have : IsProbabilityMeasure ((μ s)⁻¹ • μ.restrict s) :=
    ⟨by rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel h0 hμs]⟩
  have hac : (μ s)⁻¹ • μ.restrict s ≪ μ :=
    Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le
      Measure.restrict_le_self)
  have key := eLpNorm_scalarTransform_le_of_isProbabilityMeasure hC
    ((hf.restrict hsF).smul_measure hctop) ((hg.restrict hsF).smul_measure hctop)
    (fun j ↦ ((htan j).restrict (F.le j) (hsF j)).smul_measure _) (hac.ae_le hstart) hp hptop n
    v (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hptop,
      eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hptop, smul_eq_mul, smul_eq_mul,
      mul_left_comm] at key
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.rpow_pos (ENNReal.inv_pos.2 hμs) hctop).ne'
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hctop)).1 key
  · obtain ⟨w, hw, hvw⟩ := hv j hj
    exact ⟨w, hw, hac.ae_le hvw⟩
  · have hvm : AEStronglyMeasurable (v j) μ := (hv j hj).mono (F.le _)
    have h := hB j hj
    rw [eLpNorm_exponent_top hvm] at h
    rw [eLpNorm_exponent_top (hvm.mono_ac hac)]
    exact (eLpNormEssSup_mono_measure _ hac).trans h

/-- **Tangent martingales, predictable transforms.** Let `f` and `g` be martingales on a cover
with the same initial value whose increments are tangent through time `n`: each increment of `f`
has the same conditional law given the past as the corresponding increment of `g`. If `E` has
the UMD cube bound `C` at the exponent `1 ≤ p < ∞`, then every predictable scalar contraction of
`g` at time `n` has `Lᵖ` seminorm at most `C ^ 2` times that of `f n`. Real and complex
coefficients are allowed, including an initially measurable coefficient on the initial value.
Only the initial conditioning measure needs to be σ-finite. -/
theorem CubeBound.eLpNorm_scalarTransform_predictable_le_of_tangent_martingaleOnCover
    [SigmaFinite (μ.trim (F.le 0))] (hC : CubeBound 𝕜 E p C)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ) (n : ℕ)
    (htan : ∀ j < n, CondIdentDistrib (F j) (fun ω ↦ f (j + 1) ω - f j ω)
      (fun ω ↦ g (j + 1) ω - g j ω) μ)
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (v : ℕ → Ω → 𝕜) (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) :
    eLpNorm (scalarTransform v g n) p μ ≤ C ^ 2 * eLpNorm (f n) p μ := by
  -- Stop both paths at time `n`; afterwards their increments vanish and are tangent.
  have htan' (j : ℕ) : CondIdentDistrib (F j) (fun ω ↦ f (min (j + 1) n) ω - f (min j n) ω)
      (fun ω ↦ g (min (j + 1) n) ω - g (min j n) ω) μ := by
    rcases lt_or_ge j n with hj | hj
    · simpa only [min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)] using htan j hj
    · simp only [min_eq_right hj, min_eq_right (hj.trans j.le_succ), sub_self]
      exact .refl aemeasurable_const
  have hT : scalarTransform v (fun j ↦ g (min j n)) n =ᵐ[μ] scalarTransform v g n :=
    scalarTransform_congr_ae v (fun j hj ↦ by rw [min_eq_left hj])
  rw [← eLpNorm_congr_ae hT, show f n = f (min n n) by rw [min_self]]
  -- Glue the estimates on a partition into initially measurable sets of finite measure.
  set A := disjointed (spanningSets (μ.trim (F.le 0)))
  have hA (k : ℕ) : MeasurableSet[F 0] (A k) :=
    MeasurableSet.disjointed (fun i ↦ measurableSet_spanningSets _ i) k
  have hμ : μ = Measure.sum fun k ↦ μ.restrict (A k) := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed _) fun k ↦ F.le 0 _ (hA k),
      iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]
  rw [hμ]
  refine eLpNorm_sum_measure_le_mul_of_forall_le _ fun k ↦
    eLpNorm_scalarTransform_restrict_le hC (hf.min_const n) (hg.min_const n) htan'
      (by simpa only [Nat.zero_min] using hstart) hp hptop n v hv hB (hA k) ?_
  rw [← trim_measurableSet_eq (F.le 0) (hA k)]
  exact ((measure_mono (disjointed_subset _ k)).trans_lt
    (measure_spanningSets_lt_top _ k)).ne

/-- **Tangent martingales, terminal values.** Let `f` and `g` be martingales on a cover with the
same initial value whose increments have the same conditional laws given the past through time
`n`. If `E` has the UMD cube bound `C` at the exponent `1 ≤ p < ∞`, then
`‖g n‖ₚ ≤ C ^ 2 ‖f n‖ₚ`. Interchanging the paths gives the reverse bound. Only the initial
conditioning measure needs to be σ-finite, and neither terminal value is assumed to be in `Lᵖ`. -/
theorem CubeBound.eLpNorm_le_of_tangent_martingaleOnCover
    [SigmaFinite (μ.trim (F.le 0))] (hC : CubeBound 𝕜 E p C)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ) (n : ℕ)
    (htan : ∀ j < n, CondIdentDistrib (F j) (fun ω ↦ f (j + 1) ω - f j ω)
      (fun ω ↦ g (j + 1) ω - g j ω) μ)
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (g n) p μ ≤ C ^ 2 * eLpNorm (f n) p μ := by
  simpa only [scalarTransform_one] using
    hC.eLpNorm_scalarTransform_predictable_le_of_tangent_martingaleOnCover hf hg n htan
      hstart hp hptop (fun _ _ ↦ (1 : 𝕜)) (fun _ _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ by
        simpa only [eLpNorm_exponent_top aestronglyMeasurable_const] using
          eLpNormEssSup_le_of_ae_eNorm_bound (μ := μ) (f := fun _ : Ω ↦ (1 : 𝕜)) (C := 1)
            (by simp))

end TauCeti.UMD

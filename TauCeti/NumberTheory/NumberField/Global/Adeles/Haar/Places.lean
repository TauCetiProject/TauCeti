/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.SelfDualHaar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.StandardFiniteAdeleHaar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ReadsAt

/-!
# The adelic Haar measures read at the infinite places and finitely many finite places

Let `K` be a number field and `T` a finite set of finite places of `K`. Write
`K_T = ∏_{v ∈ T} K_v`, read from the finite adeles by
`IsDedekindDomain.FiniteAdeleRing.restrictAt`, and `K_∞` for the mixed space
`ℝ^{r₁} × ℂ^{r₂}`. The measure `TauCeti.GlobalNumberFields.placesVolume T` on `K_∞ × K_T` is
Lebesgue measure on `K_∞` times the product of the normalized local Haar measures on the `K_v`,
which give `∏_{v ∈ T} 𝒪_v` mass one. It is σ-finite and an additive Haar measure.

On the adeles integral at every place outside `T`, reading the coordinates at `T` carries the
Haar measures of the finite adeles to measures on `K_T`:

* `TauCeti.GlobalNumberFields.measurePreserving_restrictAt_finiteAdeleHaar_restrict`: the
  normalized measure `finiteAdeleHaar` goes to the product of the local Haar measures;
* `TauCeti.GlobalNumberFields.measurePreserving_restrictAt_finiteAdeleSelfDualHaar_restrict`:
  the self-dual measure goes to `|d_K|^{-1/2}` times it;
* `TauCeti.GlobalNumberFields.measurePreserving_mul_restrictAt_adeleSelfDualHaar_restrict`:
  with the scaling of the infinite coordinates by a unit `r` of the mixed space, the self-dual
  measure on the adeles goes to `vol(Ô) / N(r)` times `placesVolume T`, where
  `vol(Ô) = volIntegralAdeles K = 2^{r₂} / √|d_K|` and `N(r)` is the mixed norm of `r`.

## References

These measures are used in `New.Filling.measurePreserving_scale_evalPlaces` in
`src/New/Spanning/MainTerm/GlobalSieve.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), for a CM field
and `ℂ^{places}` in place of the mixed space.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
  NumberField.mixedEmbedding Set
open scoped NumberField.AdeleRing NNReal ENNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] (T : Finset (HeightOneSpectrum (𝓞 K)))

local notation "eK" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

open scoped Classical in
/-- The measure on `K_∞ × ∏_{v ∈ T} K_v`: Lebesgue measure on the mixed space `K_∞` times the
product of the normalized local Haar measures, which give `∏_{v ∈ T} 𝒪_v` mass one. -/
def placesVolume :
    Measure (mixedSpace K × ∀ v : (T : Set (HeightOneSpectrum (𝓞 K))), v.val.adicCompletion K) :=
  (volume : Measure (mixedSpace K)).prod
    (Measure.pi fun v : (T : Set (HeightOneSpectrum (𝓞 K))) ↦ localAddHaar (v.val.adicCompletion K))

open scoped Classical in
theorem placesVolume_def :
    placesVolume T = (volume : Measure (mixedSpace K)).prod
      (Measure.pi fun v : (T : Set (HeightOneSpectrum (𝓞 K))) ↦
        localAddHaar (v.val.adicCompletion K)) :=
  (rfl)

instance : SigmaFinite (placesVolume T) := by
  rw [placesVolume_def]
  infer_instance

instance : (placesVolume T).IsAddHaarMeasure := by
  rw [placesVolume_def]
  infer_instance

/-- Reading a finite adele at the places of a finite set `T` carries the normalized Haar measure
`finiteAdeleHaar`, restricted to the finite adeles integral at every place outside `T`, to the
product of the normalized local Haar measures at the places of `T`. -/
theorem measurePreserving_restrictAt_finiteAdeleHaar_restrict :
    MeasurePreserving (restrictAt K (T : Set (HeightOneSpectrum (𝓞 K))))
      ((finiteAdeleHaar K).restrict (sIntegralAdeles (𝓞 K) K T))
      (Measure.pi fun v : (T : Set (HeightOneSpectrum (𝓞 K))) ↦
        localAddHaar (v.val.adicCompletion K)) := by
  set S : Set (HeightOneSpectrum (𝓞 K)) := ↑T
  set μ := Measure.pi fun v : S ↦ localAddHaar (v.val.adicCompletion K)
  have hμ : μ (piIntegers K S) = 1 := by
    have hO : (piIntegers K S : Set (∀ v : S, v.val.adicCompletion K)) =
        univ.pi fun v : S ↦ (v.val.adicCompletionIntegers K : Set (v.val.adicCompletion K)) :=
      Set.ext fun y ↦ by simp [mem_piIntegers]
    rw [hO, Measure.pi_pi]
    exact Finset.prod_eq_one fun v _ ↦ v.val.localAddHaar_adicCompletionIntegers
  -- Read a finite adele as a vector indexed by `Unit`, and apply the vector form.
  have h₁ := (measurePreserving_funUnique (finiteAdeleHaar K) Unit).symm.restrict_preimage_emb
    (MeasurableEquiv.funUnique Unit _).symm.measurableEmbedding
    (integralBox (K := K) (ι := Unit) Sᶜ : Set (Unit → FiniteAdeleRing (𝓞 K) K))
  have hpre : (MeasurableEquiv.funUnique Unit (FiniteAdeleRing (𝓞 K) K)).symm ⁻¹'
      (integralBox (K := K) (ι := Unit) Sᶜ : Set (Unit → FiniteAdeleRing (𝓞 K) K)) =
        sIntegralAdeles (𝓞 K) K T :=
    Set.ext fun x ↦ by simp [mem_integralBox_iff_forall_mem, mem_sIntegralAdeles, S]
  have h₂ := (readsAt_restrictAt (K := K) T.finite_toSet).measurePreserving_comp (p := Unit) μ hμ
  rw [finiteVectorMeasure_def, ← finiteAdeleHaar_def] at h₂
  rw [hpre] at h₁
  exact (measurePreserving_funUnique μ Unit).comp (h₂.comp h₁)

/-- Reading a finite adele at the places of a finite set `T` carries the self-dual Haar measure,
restricted to the finite adeles integral at every place outside `T`, to `|d_K|^{-1/2}` times the
product of the normalized local Haar measures at the places of `T`. -/
theorem measurePreserving_restrictAt_finiteAdeleSelfDualHaar_restrict :
    MeasurePreserving (restrictAt K (T : Set (HeightOneSpectrum (𝓞 K))))
      ((finiteAdeleSelfDualHaar K).restrict (sIntegralAdeles (𝓞 K) K T))
      ((((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) : ℝ≥0∞) •
        Measure.pi fun v : (T : Set (HeightOneSpectrum (𝓞 K))) ↦
          localAddHaar (v.val.adicCompletion K)) := by
  have h := measurePreserving_restrictAt_finiteAdeleHaar_restrict T
  refine ⟨h.measurable, ?_⟩
  rw [finiteAdeleSelfDualHaar_eq_smul, ENNReal.smul_def, Measure.restrict_smul,
    Measure.map_smul, h.map_eq]
  exact h.measurable.aemeasurable

/-- The constant `vol(Ô) / n` as the product of the factors at infinity and at the finite places
of the self-dual measure. -/
private theorem ofReal_volIntegralAdeles_div (n : ℝ) :
    ENNReal.ofReal (volIntegralAdeles K / n) =
      (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K * ENNReal.ofReal n⁻¹ *
        (((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hd : ‖(discr K : ℝ)‖₊ = ‖discr K‖₊ := NNReal.eq (Int.norm_cast_real _)
  rw [div_eq_mul_inv (volIntegralAdeles K : ℝ), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal, volIntegralAdeles_def, hd, div_eq_mul_inv, ENNReal.coe_mul,
    ENNReal.coe_pow, ENNReal.coe_ofNat]
  ring

/-- Scaling the infinite coordinates by a unit `r` of the mixed space and reading the finite
coordinates at the places of a finite set `T` carries the self-dual measure, restricted to the
adeles whose finite part is integral at every place outside `T`, to `vol(Ô) / N(r)` times
`placesVolume T`. Here `vol(Ô) = volIntegralAdeles K = 2^{r₂} / √|d_K|` and `N(r)` is the mixed
norm of `r`. -/
theorem measurePreserving_mul_restrictAt_adeleSelfDualHaar_restrict (r : (mixedSpace K)ˣ) :
    MeasurePreserving
      (fun w : 𝔸[K] ↦ ((r : mixedSpace K) * eK w.1,
        restrictAt K (T : Set (HeightOneSpectrum (𝓞 K))) w.2))
      ((adeleSelfDualHaar K).restrict
        (univ ×ˢ (sIntegralAdeles (𝓞 K) K T : Set (FiniteAdeleRing (𝓞 K) K))))
      (ENNReal.ofReal (volIntegralAdeles K / mixedEmbedding.norm (r : mixedSpace K)) •
        placesVolume T) := by
  classical
  have hA : Algebra.norm ℝ (r : mixedSpace K) ≠ 0 :=
    (Units.map (Algebra.norm ℝ : mixedSpace K →* ℝ) r).ne_zero
  have hme : Measurable fun x : InfiniteAdeleRing K ↦ (r : mixedSpace K) * eK x :=
    (continuous_const.mul (map_continuous eK)).measurable
  have hinf : MeasurePreserving (fun x ↦ (r : mixedSpace K) * eK x) (infiniteAdeleHaar K)
      (((2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K *
        ENNReal.ofReal (mixedEmbedding.norm (r : mixedSpace K))⁻¹) • volume) := by
    have hcomp : (fun x ↦ (r : mixedSpace K) * eK x) ∘ (eK).symm = ((r : mixedSpace K) * ·) :=
      funext fun z ↦ by simp only [Function.comp_apply, ContinuousAddEquiv.apply_symm_apply]
    refine ⟨hme, ?_⟩
    rw [infiniteAdeleHaar_def, Measure.map_smul,
      Measure.map_map hme (map_continuous (eK).symm).measurable, hcomp,
      mixedSpace.map_volume_mul_left _ hA, smul_smul]
    exact hme.aemeasurable
  have h := hinf.prod (measurePreserving_restrictAt_finiteAdeleSelfDualHaar_restrict T)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ofReal_volIntegralAdeles_div] at h
  rw [adeleSelfDualHaar_def, ← Measure.prod_restrict, Measure.restrict_univ, placesVolume_def]
  exact h

end TauCeti.GlobalNumberFields

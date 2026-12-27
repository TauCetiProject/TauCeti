/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Inequalities.HomogeneousKernel.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.LIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.MultHaar.Pi

/-!
# Multilinear homogeneous-kernel integral inequalities on `(0, ∞)`

Multilinear homogeneous-kernel integral inequalities on `(0, ∞)^ι` (Hardy–Littlewood–Pólya,
Theorem 322) and their specializations to two variables and the multilinear Hilbert kernel:

* `TauCeti.multilinearKernelConstant`, `TauCeti.multilinearKernelConstant_def`: the constant of a
  kernel `K : (ι → ℝ) → ℝ≥0∞` homogeneous of degree `-(card ι - 1)` with coordinate `i₀` fixed at
  `1`;
* `TauCeti.multilinearKernelConstant_eq`: coordinate invariance of `multilinearKernelConstant`
  under homogeneity of degree `-(card ι - 1)` and `∑ i, (p i)⁻¹ = 1` (with no measurability
  assumption on `K`);
* `TauCeti.lintegral_multilinearKernel_le`: the multilinear integral bound
  `∫_{(0, ∞)^ι} K(x) ∏ i, f i (x i) ≤ multilinearKernelConstant K p i₀ * ∏ i, ‖f i‖_{p i}`;
* `TauCeti.multilinearKernelConstant_fin_zero`, `TauCeti.multilinearKernelConstant_finOne`,
  `TauCeti.multilinearKernelConstant_finTwo_eq_kernelConstant`: `Fin (n + 1)` expression,
  singleton normal form, and two-variable reduction to `TauCeti.kernelConstant` for any
  `p⁻¹ + q⁻¹ = 1`;
* `TauCeti.multilinearKernelConstant_hilbert`, `TauCeti.multilinear_hilbert_lintegral_le`,
  `TauCeti.trilinear_hilbert_lintegral_le`: exact constant and integral bounds for the
  `(n + 1)`-variable and trilinear Hilbert kernels `(∑ x_i)⁻ⁿ`.

## References

* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 322, pp. 231–232.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-! ### Multilinear homogeneous-kernel integral inequality -/

section MultilinearHomogeneousKernel

/-- The constant of a multilinear kernel `K : (ι → ℝ) → ℝ≥0∞` homogeneous of degree `-(card ι - 1)`
with coordinate `i₀` fixed at `1`: `∫_{(0, ∞)^{ι \ {i₀}}} K(1_{i₀}, u) ∏_{j ≠ i₀} u_j ^ (-(p j)⁻¹)`
(Hardy–Littlewood–Pólya, Theorem 322). -/
noncomputable def multilinearKernelConstant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : (ι → ℝ) → ℝ≥0∞) (p : ι → ℝ) (i₀ : ι) : ℝ≥0∞ :=
  ∫⁻ u in Set.univ.pi (fun _ : {j : ι // j ≠ i₀} ↦ Ioi (0 : ℝ)),
    K (fun j ↦ if hj : j = i₀ then 1 else u ⟨j, hj⟩) *
      ∏ j : {j : ι // j ≠ i₀}, ENNReal.ofReal (u j ^ (-(p j)⁻¹))

/-- The defining formula of `TauCeti.multilinearKernelConstant`. -/
theorem multilinearKernelConstant_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : (ι → ℝ) → ℝ≥0∞) (p : ι → ℝ) (i₀ : ι) :
    multilinearKernelConstant K p i₀ =
      ∫⁻ u in Set.univ.pi (fun _ : {j : ι // j ≠ i₀} ↦ Ioi (0 : ℝ)),
        K (fun j ↦ if hj : j = i₀ then 1 else u ⟨j, hj⟩) *
          ∏ j : {j : ι // j ≠ i₀}, ENNReal.ofReal (u j ^ (-(p j)⁻¹)) :=
  (rfl)

private noncomputable def multSchurKernel {ι : Type*} [Fintype ι]
    (K : (ι → ℝ) → ℝ≥0∞) (p : ι → ℝ) (x : ι → ℝ) : ℝ≥0∞ :=
  K x * ∏ i : ι, ENNReal.ofReal (x i ^ (1 - (p i)⁻¹))

private theorem measurable_multSchurKernel {ι : Type*} [Fintype ι]
    {K : (ι → ℝ) → ℝ≥0∞} (hKm : Measurable K) (p : ι → ℝ) : Measurable (multSchurKernel K p) :=
  hKm.mul <| Finset.measurable_prod _ fun i _ ↦ ((measurable_pi_apply i).pow_const _).ennreal_ofReal

private theorem multSchurKernel_smul {ι : Type*} [Fintype ι] [Nonempty ι] {K : (ι → ℝ) → ℝ≥0∞}
    (hK : ∀ c : ℝ, 0 < c → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
      K (c • x) = (ENNReal.ofReal c)⁻¹ ^ (Fintype.card ι - 1) * K x)
    {p : ι → ℝ} (hp : ∑ i : ι, (p i)⁻¹ = 1) {c : ℝ} (hc : 0 < c) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) : multSchurKernel K p (c • x) = multSchurKernel K p x := by
  have hexp : ∑ i : ι, (1 - (p i)⁻¹) = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub Fintype.card_pos]
    simp [hp]
  have hcprod : ∏ i : ι, ENNReal.ofReal (c ^ (1 - (p i)⁻¹)) =
      ENNReal.ofReal c ^ (Fintype.card ι - 1) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg hc.le _,
      ← Real.rpow_sum_of_pos hc, hexp, Real.rpow_natCast, ENNReal.ofReal_pow hc.le]
  have hprod : ∏ i : ι, ENNReal.ofReal ((c * x i) ^ (1 - (p i)⁻¹)) =
      ENNReal.ofReal c ^ (Fintype.card ι - 1) * ∏ i : ι, ENNReal.ofReal (x i ^ (1 - (p i)⁻¹)) := by
    rw [← hcprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Real.mul_rpow hc.le (hx i).le, ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
  rw [multSchurKernel, multSchurKernel, hK c hc x hx]; simp only [Pi.smul_apply, smul_eq_mul, hprod]
  rw [mul_mul_mul_comm, ← mul_pow,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top, one_pow, one_mul]

private theorem multilinearKernelConstant_eq_lintegral_pi_multHaar {ι : Type*} [Fintype ι]
    [DecidableEq ι] (K : (ι → ℝ) → ℝ≥0∞) (p : ι → ℝ) (i₀ : ι) :
    multilinearKernelConstant K p i₀ =
      ∫⁻ u, multSchurKernel K p ((MeasurableEquiv.piSplitAt i₀ fun _ ↦ ℝ).symm (1, u))
        ∂Measure.pi fun _ : {j : ι // j ≠ i₀} ↦ multHaar := by
  rw [multilinearKernelConstant_def, setLIntegral_pi_Ioi_eq_lintegral_pi_multHaar]
  refine lintegral_congr_ae ((Measure.ae_pi_of_ae fun _ ↦ ae_pos_multHaar).mono fun u hu ↦ ?_)
  dsimp only
  rw [show (MeasurableEquiv.piSplitAt i₀ fun _ ↦ ℝ).symm (1, u) =
      fun j ↦ if hj : j = i₀ then 1 else u ⟨j, hj⟩ by ext j; by_cases hj : j = i₀ <;> simp [hj],
    multSchurKernel, mul_left_comm]
  congr 1
  rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [↓reduceDIte, Real.one_rpow, ENNReal.ofReal_one, one_mul]
  refine Finset.prod_bij (fun j _ ↦ j.val)
    (fun j _ ↦ Finset.mem_erase.2 ⟨j.property, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.1 hj).left⟩, Finset.mem_univ _, rfl⟩) (fun j _ ↦ ?_)
  simp only [j.property, ↓reduceDIte]
  rw [ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow (hu j) (p j)⁻¹,
    mul_comm (ENNReal.ofReal (u j ^ (p j)⁻¹)), mul_assoc, ← ENNReal.ofReal_rpow_add (hu j),
    add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]

private theorem lintegral_multSchurKernel_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : (ι → ℝ) → ℝ≥0∞}
    (hK : ∀ c : ℝ, 0 < c → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
      K (c • x) = (ENNReal.ofReal c)⁻¹ ^ (Fintype.card ι - 1) * K x)
    {p : ι → ℝ} (hp : ∑ i : ι, (p i)⁻¹ = 1) (i₀ : ι) {t : ℝ} (ht : 0 < t) :
    ∫⁻ u, multSchurKernel K p ((MeasurableEquiv.piSplitAt i₀ fun _ ↦ ℝ).symm (t, u))
        ∂Measure.pi (fun _ : {j : ι // j ≠ i₀} ↦ multHaar) = multilinearKernelConstant K p i₀ := by
  have : Nonempty ι := ⟨i₀⟩
  rw [multilinearKernelConstant_eq_lintegral_pi_multHaar,
    ← (measurePreserving_smul_pi_multHaar ht).lintegral_comp_emb
      (MeasurableEquiv.piCongrRight fun _ ↦
        (Homeomorph.mulLeft₀ t ht.ne').toMeasurableEquiv).measurableEmbedding]
  refine lintegral_congr_ae ((Measure.ae_pi_of_ae fun _ ↦ ae_pos_multHaar).mono fun u hu ↦ ?_)
  dsimp only
  rw [show (MeasurableEquiv.piSplitAt i₀ fun _ ↦ ℝ).symm (t, t • u) =
      t • (MeasurableEquiv.piSplitAt i₀ fun _ ↦ ℝ).symm (1, u) by
        ext j; by_cases hj : j = i₀ <;> simp [hj]]
  exact multSchurKernel_smul hK hp ht fun j ↦
    if hj : j = i₀ then by subst hj; simp else by simpa [hj] using hu ⟨j, hj⟩

private def piSwapRestEquiv {ι : Type*} {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    {k : {j : ι // j ≠ i₀} // k ≠ ⟨i₁, hne.symm⟩} ≃
      {k : {j : ι // j ≠ i₁} // k ≠ ⟨i₀, hne⟩} :=
  ⟨fun k ↦ ⟨⟨k.val.val, fun h ↦ k.property (Subtype.ext h)⟩,
      fun h ↦ k.val.property (congrArg Subtype.val h)⟩,
    fun k ↦ ⟨⟨k.val.val, fun h ↦ k.property (Subtype.ext h)⟩,
      fun h ↦ k.val.property (congrArg Subtype.val h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def piMultHaarSkewInvEquiv (κ : Type*) :
    (ℝ × (κ → ℝ)) ≃ᵐ (ℝ × (κ → ℝ)) := by
  let f : ℝ × (κ → ℝ) → ℝ × (κ → ℝ) := fun z ↦ (z.fst⁻¹, (if z.fst = 0 then 1 else z.fst)⁻¹ • z.snd)
  have hf : Measurable f := (measurable_inv.comp measurable_fst).prodMk <|
    measurable_pi_iff.2 fun k ↦
      ((Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        measurable_const measurable_fst).inv).mul ((measurable_pi_apply k).comp measurable_snd)
  have hinv : Function.LeftInverse f f := fun z ↦ by
    rcases eq_or_ne z.fst 0 with hz | hz
    · ext <;> simp [f, hz]
    · ext <;> simp [f, hz, inv_inv]
  exact ⟨⟨f, f, hinv, hinv⟩, hf, hf⟩

private theorem measurePreserving_piMultHaarSkewInvEquiv (κ : Type*) [Fintype κ] :
    MeasurePreserving (piMultHaarSkewInvEquiv κ)
      (multHaar.prod (Measure.pi fun _ : κ ↦ multHaar))
      (multHaar.prod (Measure.pi fun _ : κ ↦ multHaar)) := by
  have hg : Measurable (fun z : ℝ × (κ → ℝ) ↦ (if z.fst = 0 then 1 else z.fst)⁻¹ • z.snd) :=
    measurable_pi_iff.2 fun k ↦
      ((Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        measurable_const measurable_fst).inv).mul ((measurable_pi_apply k).comp measurable_snd)
  have hae : ∀ᵐ t ∂multHaar,
      Measure.map (fun w : κ → ℝ ↦ (if t = 0 then 1 else t)⁻¹ • w)
        (Measure.pi fun _ : κ ↦ multHaar) = Measure.pi fun _ : κ ↦ multHaar :=
    ae_pos_multHaar.mono fun t ht ↦ by
      simp only [ht.ne', ↓reduceIte]
      exact (measurePreserving_smul_pi_multHaar (inv_pos.2 ht)).map_eq
  exact MeasurePreserving.skew_product ⟨measurable_inv, map_multHaar_inv⟩ hg hae

private theorem piSplitAt_swap_smul {ι : Type*} [DecidableEq ι] {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    {t : ℝ} (ht : 0 < t)
    (w : {k : {j : ι // j ≠ i₁} // k ≠ ⟨i₀, hne⟩} → ℝ) (hw : ∀ k, 0 < w k) :
    let e₀ := MeasurableEquiv.piSplitAt (⟨i₁, hne.symm⟩ : {j : ι // j ≠ i₀}) fun _ ↦ ℝ
    let e₁ := MeasurableEquiv.piSplitAt (⟨i₀, hne⟩ : {j : ι // j ≠ i₁}) fun _ ↦ ℝ
    (MeasurableEquiv.piSplitAt i₀ fun _ ↦ ℝ).symm
        (1, e₀.symm (t⁻¹, t⁻¹ • fun k ↦ w (piSwapRestEquiv hne k))) =
      t⁻¹ • (MeasurableEquiv.piSplitAt i₁ fun _ ↦ ℝ).symm (1, e₁.symm (t, w)) ∧
    ∀ j, 0 < (MeasurableEquiv.piSplitAt i₁ fun _ ↦ ℝ).symm (1, e₁.symm (t, w)) j := by
  refine ⟨?_, fun j ↦ ?_⟩
  · ext j; by_cases h0 : j = i₀
    · subst h0; simp [hne, inv_mul_cancel₀ ht.ne']
    · by_cases h1 : j = i₁
      · subst h1; simp [h0]
      · have hs0 : (⟨j, h0⟩ : {k // k ≠ i₀}) ≠ ⟨i₁, hne.symm⟩ := fun h ↦ h1 (congrArg Subtype.val h)
        have hs1 : (⟨j, h1⟩ : {k // k ≠ i₁}) ≠ ⟨i₀, hne⟩ := fun h ↦ h0 (congrArg Subtype.val h)
        simp [h0, h1, hs0, hs1, piSwapRestEquiv]
  · exact if h1 : j = i₁ then by subst h1; simp else if h0 : j = i₀ then
      by subst h0; simpa [hne] using ht else
      have hs1 : (⟨j, h1⟩ : {k // k ≠ i₁}) ≠ ⟨i₀, hne⟩ := fun h ↦ h0 (congrArg Subtype.val h)
      by simpa [h1, hs1] using hw ⟨⟨j, h1⟩, hs1⟩

/-- **Coordinate invariance of the multilinear kernel constant**: fixing `i₀` or `i₁` to `1`
gives the same constant when `K` is homogeneous of degree `-(card ι - 1)` and `∑ (p i)⁻¹ = 1`,
with no measurability hypothesis on `K`. -/
theorem multilinearKernelConstant_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : (ι → ℝ) → ℝ≥0∞}
    (hK : ∀ c : ℝ, 0 < c → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
      K (c • x) = (ENNReal.ofReal c)⁻¹ ^ (Fintype.card ι - 1) * K x)
    {p : ι → ℝ} (hp : ∑ i : ι, (p i)⁻¹ = 1) (i₀ i₁ : ι) :
    multilinearKernelConstant K p i₀ = multilinearKernelConstant K p i₁ := by
  have : Nonempty ι := ⟨i₀⟩
  rcases eq_or_ne i₀ i₁ with rfl | hne
  · rfl
  let e₀ := MeasurableEquiv.piSplitAt (⟨i₁, hne.symm⟩ : {j : ι // j ≠ i₀}) fun _ ↦ ℝ
  let e₁ := MeasurableEquiv.piSplitAt (⟨i₀, hne⟩ : {j : ι // j ≠ i₁}) fun _ ↦ ℝ
  let eR : ({k : {j : ι // j ≠ i₁} // k ≠ ⟨i₀, hne⟩} → ℝ) ≃ᵐ
      ({k : {j : ι // j ≠ i₀} // k ≠ ⟨i₁, hne.symm⟩} → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (piSwapRestEquiv hne)).symm
  let Φ := (MeasurableEquiv.prodCongr (.refl ℝ) eR).trans (piMultHaarSkewInvEquiv _)
  have hΦ : MeasurePreserving Φ
      (multHaar.prod (Measure.pi fun _ ↦ multHaar)) (multHaar.prod (Measure.pi fun _ ↦ multHaar)) :=
    (measurePreserving_piMultHaarSkewInvEquiv _).comp
      ((MeasurePreserving.id multHaar).prod
        (measurePreserving_pi_comp_equiv (fun _ ↦ multHaar) (piSwapRestEquiv hne)))
  rw [multilinearKernelConstant_eq_lintegral_pi_multHaar,
    multilinearKernelConstant_eq_lintegral_pi_multHaar,
    ← (measurePreserving_piSplitAt (fun _ : {j : ι // j ≠ i₀} ↦ multHaar)
      ⟨i₁, hne.symm⟩).symm.lintegral_comp_emb e₀.symm.measurableEmbedding,
    ← (measurePreserving_piSplitAt (fun _ : {j : ι // j ≠ i₁} ↦ multHaar)
      ⟨i₀, hne⟩).symm.lintegral_comp_emb e₁.symm.measurableEmbedding,
    ← hΦ.lintegral_comp_emb Φ.measurableEmbedding]
  refine lintegral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae ae_pos_multHaar).and
    (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_pi_of_ae fun _ ↦ ae_pos_multHaar)) |>.mono
      fun ⟨t, w⟩ ⟨ht, hw⟩ ↦ ?_)
  obtain ⟨hpt, hpos⟩ := piSplitAt_swap_smul hne ht w hw
  have hΦz : Φ (t, w) = (t⁻¹, t⁻¹ • fun k ↦ w (piSwapRestEquiv hne k)) := by
    change (t⁻¹, (if t = 0 then 1 else t)⁻¹ • fun k ↦ w (piSwapRestEquiv hne k)) = _
    simp [ht.ne']
  dsimp only
  rw [hΦz, hpt, multSchurKernel_smul hK hp (inv_pos.2 ht) hpos]

private theorem lintegral_multSchurKernel_mul_rpow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : (ι → ℝ) → ℝ≥0∞} (hKm : Measurable K)
    (hK : ∀ c : ℝ, 0 < c → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
      K (c • x) = (ENNReal.ofReal c)⁻¹ ^ (Fintype.card ι - 1) * K x)
    {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp : ∑ i : ι, (p i)⁻¹ = 1) (i₀ i : ι)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x, multSchurKernel K p x * (ENNReal.ofReal (x i ^ (p i)⁻¹) * f (x i)) ^ p i
        ∂Measure.pi (fun _ : ι ↦ multHaar) =
      multilinearKernelConstant K p i₀ * ∫⁻ t in Ioi (0 : ℝ), f t ^ p i := by
  set φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (p i)⁻¹) * f t
  have hφ : AEMeasurable φ multHaar :=
    ((aestronglyMeasurable_volume_Ioi_iff_multHaar_rpow_mul (p i)⁻¹).1
      hf.aestronglyMeasurable).aemeasurable
  have hL : Measurable (multSchurKernel K p) := measurable_multSchurKernel hKm p
  have hprod : AEMeasurable (fun z : ℝ × ({j : ι // j ≠ i} → ℝ) ↦
      multSchurKernel K p ((MeasurableEquiv.piSplitAt i fun _ ↦ ℝ).symm z) * φ z.fst ^ p i)
      (multHaar.prod (Measure.pi fun _ : {j : ι // j ≠ i} ↦ multHaar)) :=
    (hL.comp (MeasurableEquiv.piSplitAt i fun _ ↦ ℝ).symm.measurable).aemeasurable.mul
      (hφ.pow_const (p i)).comp_fst
  rw [← (measurePreserving_piSplitAt (fun _ : ι ↦ multHaar) i).symm.lintegral_comp_emb
      (MeasurableEquiv.piSplitAt i fun _ ↦ ℝ).symm.measurableEmbedding]
  simp_rw [MeasurableEquiv.piSplitAt_symm_apply_self]
  rw [lintegral_prod _ hprod, setLIntegral_Ioi_rpow_eq_lintegral_multHaar (hp0 i),
    multilinearKernelConstant_eq hK hp i₀ i, ← lintegral_const_mul'' _ (hφ.pow_const (p i))]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun t ht ↦ ?_)
  have hLy : Measurable (fun y : {j : ι // j ≠ i} → ℝ ↦
      multSchurKernel K p ((MeasurableEquiv.piSplitAt i fun _ ↦ ℝ).symm (t, y))) :=
    hL.comp ((MeasurableEquiv.piSplitAt i fun _ ↦ ℝ).symm.measurable.comp measurable_prodMk_left)
  dsimp only; rw [lintegral_mul_const _ hLy, lintegral_multSchurKernel_fiber hK hp i ht]

private theorem setLIntegral_pi_kernel_mul_prod_eq_pi_multHaar {ι : Type*} [Fintype ι]
    (K : (ι → ℝ) → ℝ≥0∞) (p : ι → ℝ) (f : ι → ℝ → ℝ≥0∞) :
    ∫⁻ x in Set.univ.pi (fun _ : ι ↦ Ioi (0 : ℝ)), K x * ∏ i : ι, f i (x i) =
      ∫⁻ x, multSchurKernel K p x *
        ∏ i : ι, (ENNReal.ofReal (x i ^ (p i)⁻¹) * f i (x i))
          ∂Measure.pi fun _ : ι ↦ multHaar := by
  rw [setLIntegral_pi_Ioi_eq_lintegral_pi_multHaar]
  refine lintegral_congr_ae ((Measure.ae_pi_of_ae fun _ ↦ ae_pos_multHaar).mono fun x hx ↦ ?_)
  have hsplit : ∏ i : ι, ENNReal.ofReal (x i) = (∏ i : ι, ENNReal.ofReal (x i ^ (1 - (p i)⁻¹))) *
      ∏ i : ι, ENNReal.ofReal (x i ^ (p i)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [mul_comm, ← ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow (hx i) (p i)⁻¹]
  dsimp only; rw [multSchurKernel, Finset.prod_mul_distrib, hsplit]; ring

/-- **The multilinear homogeneous-kernel integral inequality** (Hardy–Littlewood–Pólya,
Theorem 322): for `K` homogeneous of degree `-(card ι - 1)` and `p i > 0` with `∑ (p i)⁻¹ = 1`,
`∫_{(0, ∞)^ι} K(x) ∏ i, f i (x i) ≤ multilinearKernelConstant K p i₀ * ∏ i, ‖f i‖_{p i}`. -/
theorem lintegral_multilinearKernel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : (ι → ℝ) → ℝ≥0∞} (hKm : Measurable K)
    (hK : ∀ c : ℝ, 0 < c → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
      K (c • x) = (ENNReal.ofReal c)⁻¹ ^ (Fintype.card ι - 1) * K x)
    {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp : ∑ i : ι, (p i)⁻¹ = 1) (i₀ : ι)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) (volume.restrict (Ioi 0))) :
    ∫⁻ x in Set.univ.pi (fun _ : ι ↦ Ioi (0 : ℝ)), K x * ∏ i : ι, f i (x i) ≤
      multilinearKernelConstant K p i₀ *
        ∏ i : ι, (∫⁻ t in Ioi (0 : ℝ), f i t ^ p i) ^ (p i)⁻¹ := by
  set φ : ι → ℝ → ℝ≥0∞ := fun i t ↦ ENNReal.ofReal (t ^ (p i)⁻¹) * f i t
  have hφ (i : ι) :
      AEMeasurable (fun x : ι → ℝ ↦ φ i (x i)) (Measure.pi fun _ : ι ↦ multHaar) :=
    (((aestronglyMeasurable_volume_Ioi_iff_multHaar_rpow_mul (p i)⁻¹).1
      (hf i).aestronglyMeasurable).aemeasurable).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (fun _ : ι ↦ multHaar) i)
  have hpt (x : ι → ℝ) : multSchurKernel K p x * ∏ i : ι, φ i (x i) =
      ∏ i : ι, (multSchurKernel K p x * φ i (x i) ^ p i) ^ (p i)⁻¹ := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 (hp0 _).le),
      ENNReal.rpow_rpow_inv (hp0 _).ne', Finset.prod_mul_distrib,
      ← ENNReal.rpow_sum_of_nonneg _ (fun i _ ↦ inv_nonneg.2 (hp0 i).le), hp, ENNReal.rpow_one]
  calc _ = ∫⁻ x, ∏ i : ι, (multSchurKernel K p x * φ i (x i) ^ p i) ^ (p i)⁻¹
            ∂Measure.pi fun _ : ι ↦ multHaar :=
        (setLIntegral_pi_kernel_mul_prod_eq_pi_multHaar K p f).trans (lintegral_congr hpt)
    _ ≤ ∏ i : ι, (∫⁻ x, multSchurKernel K p x * φ i (x i) ^ p i
            ∂Measure.pi fun _ : ι ↦ multHaar) ^ (p i)⁻¹ :=
        ENNReal.lintegral_prod_norm_pow_le Finset.univ
          (fun i _ ↦ (measurable_multSchurKernel hKm p).aemeasurable.mul ((hφ i).pow_const (p i)))
          hp (fun i _ ↦ inv_nonneg.2 (hp0 i).le)
    _ = ∏ i : ι, (multilinearKernelConstant K p i₀ * ∫⁻ t in Ioi (0 : ℝ), f i t ^ p i) ^ (p i)⁻¹ :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [lintegral_multSchurKernel_mul_rpow hKm hK hp0 hp i₀ i (hf i)]
    _ = _ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 (hp0 _).le), Finset.prod_mul_distrib,
          ← ENNReal.rpow_sum_of_nonneg _ (fun i _ ↦ inv_nonneg.2 (hp0 i).le), hp, ENNReal.rpow_one]

end MultilinearHomogeneousKernel

/-! ### `Fin (n + 1)` form, two-variable reduction, and multilinear Hilbert kernels -/

section MultilinearApplications

/-- On `Fin (n + 1)`, fixing coordinate `0` to `1` expresses `multilinearKernelConstant K p 0`
as the `n`-dimensional integral over `(0, ∞)^n` with `Fin.cons 1 u`. -/
theorem multilinearKernelConstant_fin_zero {n : ℕ} (K : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (p : Fin (n + 1) → ℝ) :
    multilinearKernelConstant K p 0 =
      ∫⁻ u in Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)),
        K (Fin.cons 1 u) * ∏ j : Fin n, ENNReal.ofReal (u j ^ (-(p j.succ)⁻¹)) := by
  let e := finSuccAboveEquiv (0 : Fin (n + 1))
  have he (j : Fin n) : (e j : Fin (n + 1)) = j.succ := by
    simp [e, finSuccAboveEquiv_apply, Fin.zero_succAbove]
  rw [multilinearKernelConstant_def, volume_pi, volume_pi,
    Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi),
    Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi),
    ← (measurePreserving_pi_comp_equiv (fun _ ↦ volume.restrict (Ioi (0 : ℝ))) e).lintegral_comp_emb
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm).measurableEmbedding]
  refine lintegral_congr fun u ↦ ?_; dsimp only
  rw [show (Fin.cons 1 fun j : Fin n ↦ u (e j)) =
      fun j : Fin (n + 1) ↦ if hj : j = 0 then 1 else u ⟨j, hj⟩ by
        ext j; cases j using Fin.cases with
        | zero => simp
        | succ j =>
          have hsub : e j = ⟨j.succ, Fin.succ_ne_zero j⟩ := Subtype.ext (he j)
          simp [hsub]]
  exact congrArg _ (Fintype.prod_equiv e
    (fun j : Fin n ↦ ENNReal.ofReal (u (e j) ^ (-(p j.succ)⁻¹)))
    (fun j : {j : Fin (n + 1) // j ≠ 0} ↦ ENNReal.ofReal (u j ^ (-(p j)⁻¹)))
    fun j ↦ by rw [he j]).symm

/-- Singleton normal form: on `Fin 1`, `multilinearKernelConstant K p 0` evaluates `K` at `1`. -/
@[simp]
theorem multilinearKernelConstant_finOne (K : (Fin 1 → ℝ) → ℝ≥0∞) (p : Fin 1 → ℝ) :
    multilinearKernelConstant K p 0 = K (fun _ ↦ 1) := by
  rw [multilinearKernelConstant_fin_zero, volume_pi,
    Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi)]
  simp [show ∀ u : Fin 0 → ℝ, (Fin.cons 1 u : Fin 1 → ℝ) = fun _ ↦ 1 from
    fun _ ↦ funext fun i ↦ by rw [Fin.eq_zero i]; rfl]

/-- **Two-variable reduction**: the `Fin 2` multilinear kernel constant equals
`TauCeti.kernelConstant K p` for any exponents `p` and `q` satisfying `p⁻¹ + q⁻¹ = 1`
(including the reversed regime `0 < p < 1`, `q < 0`). -/
theorem multilinearKernelConstant_finTwo_eq_kernelConstant {K : ℝ → ℝ → ℝ≥0∞}
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p⁻¹ + q⁻¹ = 1) :
    multilinearKernelConstant (fun x : Fin 2 → ℝ ↦ K (x 0) (x 1)) ![p, q] 0 =
      kernelConstant K p := by
  rw [multilinearKernelConstant_fin_zero, volume_pi,
    Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi),
    kernelConstant_eq_lintegral_multHaar_one_left hK, lintegral_multHaar_eq_setLIntegral]
  have h1 : ∫⁻ u : Fin 1 → ℝ, K 1 (u 0) * ENNReal.ofReal (u 0 ^ (-q⁻¹))
      ∂Measure.pi (fun _ : Fin 1 ↦ volume.restrict (Ioi (0 : ℝ))) =
      ∫⁻ y in Ioi (0 : ℝ), K 1 y * ENNReal.ofReal (y ^ (-q⁻¹)) :=
    lintegral_pi_unique (fun _ : Fin 1 ↦ volume.restrict (Ioi (0 : ℝ)))
      (fun y ↦ K 1 y * ENNReal.ofReal (y ^ (-q⁻¹)))
  refine (lintegral_congr fun u ↦ by simp).trans (h1.trans ?_)
  refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  rw [mul_left_comm, ← Real.rpow_neg_one y, ← ENNReal.ofReal_rpow_add hy,
    show -1 + p⁻¹ = -q⁻¹ by linarith]

/-- **Constant of the `(n + 1)`-variable multilinear Hilbert kernel** `(∑ x_i)⁻ⁿ`: for `1 ≤ n`
and `p i > 0` with `∑ i, (p i)⁻¹ = 1`, the constant is `(∏ i, Γ(1 - (p i)⁻¹)) / Γ(n)`. -/
theorem multilinearKernelConstant_hilbert {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp : ∑ i, (p i)⁻¹ = 1) :
    multilinearKernelConstant
        (fun x : Fin (n + 1) → ℝ ↦ (ENNReal.ofReal (∑ i, x i))⁻¹ ^ n) p 0 =
      ENNReal.ofReal ((∏ i, Real.Gamma (1 - (p i)⁻¹)) / Real.Gamma n) := by
  have hα (j : Fin n) : 0 < 1 - (p j.succ)⁻¹ := by
    rw [Fin.sum_univ_succ] at hp
    linarith [inv_pos.2 (hp0 0), Finset.single_le_sum (f := fun k : Fin n ↦ (p k.succ)⁻¹)
      (fun k _ ↦ inv_nonneg.2 (hp0 k.succ).le) (Finset.mem_univ j)]
  have hsum : ∑ j : Fin n, (1 - (p j.succ)⁻¹) = (n : ℝ) - (1 - (p 0)⁻¹) := by
    rw [Fin.sum_univ_succ] at hp
    have h : ∑ j : Fin n, (1 - (p j.succ)⁻¹) = (n : ℝ) - ∑ j : Fin n, (p j.succ)⁻¹ := by simp
    linarith
  have hlt : ∑ j : Fin n, (1 - (p j.succ)⁻¹) < (n : ℝ) := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
    linarith [Finset.sum_pos (fun (j : Fin n) _ ↦ inv_pos.2 (hp0 j.succ)) Finset.univ_nonempty,
      Fin.sum_univ_succ (f := fun i ↦ (p i)⁻¹)]
  rw [multilinearKernelConstant_fin_zero,
    setLIntegral_congr_fun (.univ_pi fun _ ↦ measurableSet_Ioi)
      (g := fun u ↦ ENNReal.ofReal ((1 + ∑ j, u j) ^ (-(n : ℝ))) *
        ∏ j : Fin n, ENNReal.ofReal (u j ^ ((1 - (p j.succ)⁻¹) - 1))) fun u hu ↦ by
        have hpos : 0 < 1 + ∑ j : Fin n, u j := by
          linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin n) _ ↦ (hu j (mem_univ j)).le]
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
        rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hpos n),
          ENNReal.ofReal_pow hpos.le, ENNReal.inv_pow]
        exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by
          rw [show -(p j.succ)⁻¹ = (1 - (p j.succ)⁻¹) - 1 by ring]),
    lintegral_pi_one_add_sum_rpow hα hlt, hsum, sub_sub_cancel, Fin.prod_univ_succ]
  congr 1; ring

/-- **The `(n + 1)`-variable multilinear Hilbert inequality** (`1 ≤ n`, `∑ (p i)⁻¹ = 1`):
`∫_{(0, ∞)^{n+1}} (∏ i, f i (x i)) / (∑ i, x i)^n ≤ ((∏ i, Γ(1 - (p i)⁻¹)) / Γ(n)) ∏ ‖f i‖_{p i}`. -/
theorem multilinear_hilbert_lintegral_le {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp : ∑ i, (p i)⁻¹ = 1) {f : Fin (n + 1) → ℝ → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) (volume.restrict (Ioi 0))) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin (n + 1) ↦ Ioi (0 : ℝ)),
        (∏ i, f i (x i)) / ENNReal.ofReal (∑ i, x i) ^ n ≤
      ENNReal.ofReal ((∏ i, Real.Gamma (1 - (p i)⁻¹)) / Real.Gamma n) *
        ∏ i, (∫⁻ t in Ioi (0 : ℝ), f i t ^ p i) ^ (p i)⁻¹ := by
  set K : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (∑ i, x i))⁻¹ ^ n
  have hK : ∀ c : ℝ, 0 < c → ∀ x : Fin (n + 1) → ℝ, (∀ i, 0 < x i) →
      K (c • x) = (ENNReal.ofReal c)⁻¹ ^ (Fintype.card (Fin (n + 1)) - 1) * K x := fun c hc x _ ↦ by
    simp only [K, Fintype.card_fin, Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, ENNReal.ofReal_mul hc.le,
      ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.2 hc).ne') (.inl ENNReal.ofReal_ne_top), mul_pow]
  rw [← multilinearKernelConstant_hilbert hn hp0 hp]
  refine le_of_eq_of_le (setLIntegral_congr_fun (.univ_pi fun _ ↦ measurableSet_Ioi) fun x _ ↦ by
      rw [div_eq_mul_inv, ENNReal.inv_pow, mul_comm])
    (lintegral_multilinearKernel_le (K := K) (((Finset.measurable_sum _ fun i _ ↦
      measurable_pi_apply i).ennreal_ofReal.inv).pow_const n) hK hp0 hp 0 hf)

/-- **The trilinear Hilbert integral inequality** (`n = 2`): for `p i > 0` with `∑ i, (p i)⁻¹ = 1`,
`∫_{(0, ∞)³} f₀(x) f₁(y) f₂(z) / (x + y + z)² ≤ (∏ i, Γ(1 - (p i)⁻¹)) ∏ ‖fᵢ‖_{pᵢ}`. -/
theorem trilinear_hilbert_lintegral_le {p : Fin 3 → ℝ} (hp0 : ∀ i, 0 < p i)
    (hp : ∑ i, (p i)⁻¹ = 1) {f : Fin 3 → ℝ → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) (volume.restrict (Ioi 0))) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin 3 ↦ Ioi (0 : ℝ)),
        (∏ i, f i (x i)) / ENNReal.ofReal (∑ i, x i) ^ 2 ≤
      ENNReal.ofReal (∏ i, Real.Gamma (1 - (p i)⁻¹)) *
        ∏ i, (∫⁻ t in Ioi (0 : ℝ), f i t ^ p i) ^ (p i)⁻¹ := by
  simpa only [Nat.cast_ofNat, Real.Gamma_two, div_one] using
    multilinear_hilbert_lintegral_le (n := 2) (by decide) hp0 hp hf

end MultilinearApplications

/-! ### Sharpness checks -/

section SharpnessChecks

/-- Sharpness check: `∑ i, (p i)⁻¹ = 1` in `lintegral_multilinearKernel_le` cannot be dropped
(`ι = Fin 1`, `K = 1`, `p = 2`, `f = 1_{(0, 4)}`: `k ‖f‖₂ = 2 < 4 = ∫ f`). -/
example :
    let K : (Fin 1 → ℝ) → ℝ≥0∞ := fun _ ↦ 1
    let p : Fin 1 → ℝ := fun _ ↦ 2
    let f : Fin 1 → ℝ → ℝ≥0∞ := fun _ ↦ (Ioo 0 4).indicator (fun _ ↦ 1)
    multilinearKernelConstant K p 0 * ∏ i : Fin 1, (∫⁻ t in Ioi (0 : ℝ), f i t ^ p i) ^ (p i)⁻¹ <
      ∫⁻ x in Set.univ.pi (fun _ : Fin 1 ↦ Ioi (0 : ℝ)), K x * ∏ i : Fin 1, f i (x i) := by
  intro K p f
  have hf4 : ∫⁻ t in Ioi (0 : ℝ), f 0 t = 4 := by
    rw [show f 0 = (Ioo (0 : ℝ) 4).indicator (fun _ ↦ 1) from rfl,
      setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self,
      setLIntegral_one, Real.volume_Ioo]
    norm_num
  have hpi4 : ∫⁻ x : Fin 1 → ℝ, K x * ∏ i : Fin 1, f i (x i)
      ∂Measure.pi (fun _ : Fin 1 ↦ volume.restrict (Ioi (0 : ℝ))) = 4 := by
    have hcongr : (fun x : Fin 1 → ℝ ↦ K x * ∏ i : Fin 1, f i (x i)) = fun x ↦ f 0 (x default) := by
      ext x
      simp [K]
    rw [hcongr, lintegral_pi_unique (fun _ : Fin 1 ↦ volume.restrict (Ioi (0 : ℝ))) (f 0), hf4]
  rw [multilinearKernelConstant_finOne, one_mul, Fin.prod_univ_one, volume_pi,
    Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi), hpi4]
  rw [show (fun t ↦ f 0 t ^ p 0) = f 0 by
      ext t; by_cases ht : t ∈ Ioo (0 : ℝ) 4 <;> simp [f, p, ht],
    hf4, show (4 : ℝ≥0∞) = ENNReal.ofReal (2 ^ (2 : ℝ)) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ← Real.rpow_mul (by norm_num)]
  norm_num [p]

/-- Sharpness check: the homogeneity degree `-(card ι - 1)` in `lintegral_multilinearKernel_le`
cannot be altered (`ι = Fin 1`, `p = 1`, `K x = x 0`, `f = 1_{(2, 3)}`: `1 < 2 ≤ ∫ x f`). -/
example :
    let K : (Fin 1 → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (x 0)
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let f : Fin 1 → ℝ → ℝ≥0∞ := fun _ ↦ (Ioo 2 3).indicator (fun _ ↦ 1)
    multilinearKernelConstant K p 0 * ∏ i : Fin 1, (∫⁻ t in Ioi (0 : ℝ), f i t ^ p i) ^ (p i)⁻¹ <
      ∫⁻ x in Set.univ.pi (fun _ : Fin 1 ↦ Ioi (0 : ℝ)), K x * ∏ i : Fin 1, f i (x i) := by
  intro K p f
  have hIoo23 : ∫⁻ t in Ioi (0 : ℝ), (Ioo (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ≥0∞)) t = 1 := by
    rw [setLIntegral_indicator measurableSet_Ioo,
      inter_eq_left.2 (fun _ (hx : _ ∈ Ioo (2 : ℝ) 3) ↦
        lt_of_le_of_lt (by norm_num : (0 : ℝ) ≤ 2) hx.left),
      setLIntegral_one, Real.volume_Ioo]
    norm_num
  have hpi : ∫⁻ x : Fin 1 → ℝ, ENNReal.ofReal (x 0) * (Ioo (2 : ℝ) 3).indicator (fun _ ↦ 1) (x 0)
      ∂Measure.pi (fun _ : Fin 1 ↦ volume.restrict (Ioi (0 : ℝ))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * (Ioo (2 : ℝ) 3).indicator (fun _ ↦ 1) t :=
    lintegral_pi_unique (fun _ : Fin 1 ↦ volume.restrict (Ioi (0 : ℝ)))
      (fun t ↦ ENNReal.ofReal t * (Ioo (2 : ℝ) 3).indicator (fun _ ↦ 1) t)
  rw [multilinearKernelConstant_finOne, Fin.prod_univ_one]
  simp only [K, p, f, ENNReal.rpow_one, inv_one, ENNReal.ofReal_one, one_mul, Fin.prod_univ_one]
  rw [hIoo23, volume_pi, Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi), hpi]
  refine lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) ?_
  refine le_trans (by rw [← mul_one (2 : ℝ≥0∞), ← hIoo23,
      ← lintegral_const_mul' _ _ (by finiteness)])
    (setLIntegral_mono' measurableSet_Ioi fun t _ ↦ by
      by_cases ht : t ∈ Ioo (2 : ℝ) 3
      · simp only [indicator_of_mem ht, mul_one]
        exact (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) ▸ ENNReal.ofReal_le_ofReal ht.left.le
      · simp [ht])

end SharpnessChecks

end TauCeti

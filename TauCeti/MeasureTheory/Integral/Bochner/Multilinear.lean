/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Bochner integration of multilinear maps on product measures

A continuous multilinear map of integrable functions on separate coordinates is integrable.
Its integral over the product measure is the map applied to the individual integrals. Unlike
scalar product integration, this applies to arbitrary multilinear tests of local vector-valued
integrals. For example, it combines the local Bessel averages into a single integral when pairing
their tensor product with a linear form. This application is in
`New.Filling.Fits.exists_dotProduct_besselFn_eq_integral` in
`New/Spanning/Unfolding/SeriesPeriod.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/SeriesPeriod.lean
-/

public section

open MeasureTheory

namespace ContinuousMultilinearMap

variable {𝕜 F : Type*} [NormedAddCommGroup F]

/-- Applying a continuous multilinear map to integrable functions of separate coordinates gives
an integrable function on the finite product measure. -/
theorem integrable_pi [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    {ι : Type*} [Fintype ι] {X E : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (L : ContinuousMultilinearMap 𝕜 E F) {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, X i → E i} (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun x ↦ L (fun i ↦ f i (x i))) (Measure.pi μ) := by
  classical
  have hm (i : ι) : AEStronglyMeasurable (fun x : ∀ j, X j ↦ f i (x i)) (Measure.pi μ) :=
    (hf i).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval μ i)
  have htuple : AEStronglyMeasurable (fun x : ∀ j, X j ↦ fun i ↦ f i (x i)) (Measure.pi μ) := by
    simpa only [Finset.univ_sum_single] using
      Finset.aestronglyMeasurable_fun_sum Finset.univ
        (fun i _ ↦ (continuous_single (A := E) i).comp_aestronglyMeasurable (hm i))
  exact ((Integrable.fintype_prod_dep fun i ↦ (hf i).norm).const_mul ‖L‖).mono'
    (L.coe_continuous.comp_aestronglyMeasurable htuple) (.of_forall fun x ↦ L.le_opNorm _)

variable [RCLike 𝕜] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The product integral formula with coordinates indexed by `Fin n`. -/
private theorem integral_pi_fin {n : ℕ} {X E : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] (L : ContinuousMultilinearMap 𝕜 E F)
    {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)] {f : ∀ i, X i → E i}
    (hf : ∀ i, Integrable (f i) (μ i)) :
    ∫ x, L (fun i ↦ f i (x i)) ∂Measure.pi μ = L fun i ↦ ∫ t, f i t ∂μ i := by
  induction n with
  | zero =>
    let v : ∀ i, E i := fun i ↦ ∫ t, f i t ∂μ i
    calc
      _ = ∫ _ : ∀ i, X i, L v ∂Measure.pi μ := integral_congr_ae
        (.of_forall fun _ ↦ congrArg L (Subsingleton.elim _ _))
      _ = _ := by simp [measureReal_def, v]
  | succ n ih =>
    have hp := TauCeti.integrable_pi_succ μ (L.integrable_pi hf)
    rw [TauCeti.integral_pi_succ μ, integral_prod_symm _ hp]
    have hcons (t : X 0) (z : ∀ i : Fin n, X i.succ) :
        (fun i ↦ f i (((MeasurableEquiv.piFinSuccAbove X 0).symm (t, z)) i)) =
          Fin.cons (f 0 t) (fun i ↦ f i.succ (z i)) := by
      have he : (MeasurableEquiv.piFinSuccAbove X 0).symm (t, z) = Fin.cons t z := by
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
        exact Fin.consEquiv_apply X (t, z)
      rw [he]
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    have hhead (z : ∀ i : Fin n, X i.succ) :
        (∫ t, L (Fin.cons (f 0 t) (fun i ↦ f i.succ (z i))) ∂μ 0) =
          L.curryLeft (∫ t, f 0 t ∂μ 0) (fun i ↦ f i.succ (z i)) := by
      exact (((ContinuousMultilinearMap.apply 𝕜 _ _ (fun i ↦ f i.succ (z i))).comp
        L.curryLeft).integral_comp_comm (hf 0))
    calc
      _ = ∫ z : ∀ i : Fin n, X i.succ,
          L.curryLeft (∫ t, f 0 t ∂μ 0) (fun i ↦ f i.succ (z i))
          ∂Measure.pi (fun i ↦ μ i.succ) := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        refine Eq.trans (integral_congr_ae (.of_forall fun t ↦ congrArg L (hcons t z))) (hhead z)
      _ = L (Fin.cons (∫ t, f 0 t ∂μ 0) (fun i ↦ ∫ t, f i.succ t ∂μ i.succ)) :=
        (ih (L.curryLeft (∫ t, f 0 t ∂μ 0)) (fun i ↦ hf i.succ)).trans (curryLeft_apply ..)
      _ = _ := congrArg L (funext fun i ↦ Fin.cases (Fin.cons_zero ..) (fun j ↦ Fin.cons_succ ..) i)

/-- **Multilinear Fubini formula.** The product integral of a continuous multilinear map applied
to integrable functions in separate coordinates is that map applied to the individual Bochner
integrals. In particular there is no finite-dimensionality restriction on the vector spaces. -/
theorem integral_pi {ι : Type*} [Fintype ι] {X E : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] (L : ContinuousMultilinearMap 𝕜 E F)
    {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)] {f : ∀ i, X i → E i}
    (hf : ∀ i, Integrable (f i) (μ i)) :
    ∫ x, L (fun i ↦ f i (x i)) ∂Measure.pi μ = L fun i ↦ ∫ t, f i t ∂μ i := by
  classical
  let e := Fintype.equivFin ι
  let L' : ContinuousMultilinearMap 𝕜 (fun j ↦ E (e.symm j)) F :=
    ⟨MultilinearMap.domDomCongrLinearEquiv' 𝕜 (.id 𝕜) E F e L.toMultilinearMap,
      L.coe_continuous.comp (Homeomorph.piCongrLeft (Y := E) e.symm).continuous⟩
  have hL (v : ∀ i, E i) : L' (fun j ↦ v (e.symm j)) = L v := by
    -- Name the forward transport so simp can match `Equiv.symm_apply_apply`.
    change L' ((e.piCongrLeft' E) v) = L v
    rw [← coe_coe L']
    simp only [L', MultilinearMap.domDomCongrLinearEquiv'_apply, MultilinearMap.coe_mk,
      Function.comp_apply, Equiv.symm_apply_apply, coe_coe]
  calc
    _ = ∫ y, L (fun i ↦ f i (MeasurableEquiv.piCongrLeft X e.symm y i))
        ∂Measure.pi (fun j ↦ μ (e.symm j)) :=
      ((measurePreserving_piCongrLeft μ e.symm).integral_comp' (fun x ↦ L (fun i ↦ f i (x i)))).symm
    _ = ∫ y, L' (fun j ↦ f (e.symm j) (y j)) ∂Measure.pi (fun j ↦ μ (e.symm j)) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simpa only [MeasurableEquiv.piCongrLeft_apply_apply] using
        (hL (fun i ↦ f i (MeasurableEquiv.piCongrLeft X e.symm y i))).symm
    _ = L' (fun j ↦ ∫ t, f (e.symm j) t ∂μ (e.symm j)) := integral_pi_fin L' (fun j ↦ hf (e.symm j))
    _ = _ := hL (fun i ↦ ∫ t, f i t ∂μ i)

end ContinuousMultilinearMap

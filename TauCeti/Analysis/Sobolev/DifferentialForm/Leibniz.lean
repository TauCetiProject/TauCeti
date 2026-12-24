/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.WeakExtDeriv
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.DifferentialForm.LocallyIntegrable
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The weak exterior derivative of a wedge product

Multiplication by a smooth form preserves weak exterior differentiability. Only local
integrability is required, so neither the multiplier nor its derivative needs a global bound.

We first collect the scalar tests into one alternating-map-valued integral. Wedging with
a constant form and expanding a test form in a basis then gives integration by parts for
the wedge pairing in arbitrary degrees. Testing with a scalar test times a smooth form
gives the graded Leibniz rule without differentiating the coefficients of the weak form.

The signs and normalization use the same two alternatization identities as
`TauCeti.extDerivWithin_pairedWedge`. The expansion of tests follows the duality argument
in `TauCeti.Analysis.Sobolev.DifferentialForm.Duality`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace TestFunction ContinuousAlternatingMap
open scoped Distributions

namespace TauCeti

open Covector

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]
  {μ : Measure V} {Ω : Opens V} {j k : ℕ}
  {u : V → Covector V k} {w : V → Covector V (k + 1)}

private theorem integrable_testDifferential (hu : LocallyIntegrableOn u Ω μ) (ψ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ alternatizeUncurryFin
      ((fderiv ℝ ψ x).smulRight (u x).ofCovector)) μ := by
  have h := (fderivCLM ℝ ⊤ ⊤ ψ).integrable_bilin (𝕜 := ℝ)
    (F₃ := V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ)
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V (V [⋀^Fin k]→L[ℝ] ℝ))
    ((ofCovectorL V k).toContinuousLinearMap.locallyIntegrableOn_comp hu)
  simpa [fderivCLM_apply, Function.comp_def] using
    (alternatizeUncurryFinCLM (n := k) ℝ V ℝ).integrable_comp (σ := RingHom.id ℝ)
      (E := V [⋀^Fin (k + 1)]→L[ℝ] ℝ) h

/-- Testing a weak exterior derivative with a scalar function gives the alternating-map
identity `∫ ψ w = -∫ dψ ∧ u`. The alternatization puts the one-form in the first slot. -/
theorem hasWeakExtDerivOn_iff_integral_smul (hu : LocallyIntegrableOn u Ω μ)
    (hw : LocallyIntegrableOn w Ω μ) :
    HasWeakExtDerivOn μ Ω u w ↔ ∀ ψ : 𝓓(Ω, ℝ),
      (∫ x, ψ x • (w x).ofCovector ∂μ) =
        -∫ x, alternatizeUncurryFin ((fderiv ℝ ψ x).smulRight (u x).ofCovector) ∂μ := by
  rw [hasWeakExtDerivOn_iff_testFunction, and_iff_right hu, and_iff_right hw]
  refine forall_congr' fun ψ ↦ ?_
  have hw' : LocallyIntegrableOn (fun x ↦ (w x).ofCovector) Ω μ := by
    simpa [Function.comp_def] using
      (ofCovectorL V _).toContinuousLinearMap.locallyIntegrableOn_comp hw
  rw [ContinuousAlternatingMap.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [neg_apply, integral_apply (ψ.integrable_smul hw'),
    integral_apply (integrable_testDifferential hu ψ)]
  simp only [smul_apply, alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply,
    ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ψ.lineDeriv_eq_fderiv (by simp)]
  rw [integral_finsetSum]
  · simp only [integral_smul]
  · intro i _
    simpa only [ψ.lineDeriv_eq_fderiv (by simp), ← Pi.smul_def] using
      (integrable_lineDeriv_smul_of_locallyIntegrableOn
        (hu.covector_coefficient (i.removeNth v)) ψ (v i)).smul ((-1 : ℝ) ^ (i : ℕ))

namespace HasWeakExtDerivOn

private theorem integral_wedge_const (h : HasWeakExtDerivOn μ Ω u w)
    (ψ : 𝓓(Ω, ℝ)) (α : V [⋀^Fin j]→L[ℝ] ℝ) (v : Fin (j + k + 1) → V) :
    (∫ x, (alternatizeUncurryFin ((fderiv ℝ ψ x).smulRight α)).wedge
      (u x).ofCovector (v ∘ Fin.cast (by omega)) ∂μ) =
      -((-1 : ℝ) ^ j • ∫ x, (ψ x • α).wedge (w x).ofCovector v ∂μ) := by
  let L := (wedgeApplyCLM (k := j) (l := k + 1) v).flip α
  have hw : LocallyIntegrableOn (fun x ↦ (w x).ofCovector) Ω μ := by
    simpa [Function.comp_def] using
      (ofCovectorL V _).toContinuousLinearMap.locallyIntegrableOn_comp h.locallyIntegrableOn_deriv
  have he := congrArg L ((hasWeakExtDerivOn_iff_integral_smul h.locallyIntegrableOn
    h.locallyIntegrableOn_deriv).mp h ψ)
  rw [map_neg, ← L.integral_comp_comm (ψ.integrable_smul hw),
    ← L.integral_comp_comm (integrable_testDifferential h.locallyIntegrableOn ψ)] at he
  simp only [L, ContinuousLinearMap.flip_apply, wedgeApplyCLM_apply, wedge_smul_right] at he
  -- Move the differential of the scalar test through α. Both expressions are
  -- alternatizations of y ↦ a y • (α ∧ β).
  have hmove (a : V →L[ℝ] ℝ) (β : V [⋀^Fin k]→L[ℝ] ℝ) :
      (alternatizeUncurryFin (a.smulRight α)).wedge β (v ∘ Fin.cast (by omega)) =
        (-1 : ℝ) ^ j • α.wedge (alternatizeUncurryFin (a.smulRight β)) v := by
    let B := pairedWedgeCLM (E := V) (k := j) (l := k) (ContinuousLinearMap.mul ℝ ℝ)
    have he : (B.flip β).comp (a.smulRight α) = (B α).comp (a.smulRight β) := by
      ext y : 1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        map_smul, ContinuousLinearMap.flip_apply]
    have ha := congrArg (fun f ↦ alternatizeUncurryFin f v) he
    have hv : v ∘ Fin.cast (show j + (k + 1) = j + k + 1 by omega) = v :=
      funext fun _ ↦ congrArg v (Fin.ext rfl)
    simpa only [B, alternatizeUncurryFin_pairedWedgeCLM_flip_comp_apply,
      alternatizeUncurryFin_pairedWedgeCLM_comp_apply, hv,
      wedge_def] using ha
  simp only [hmove, integral_smul, wedge_smul_left, he, smul_neg, neg_neg]

/-- Integration by parts against a test form of any degree. Evaluating on a fixed tuple
does not require a choice of orientation, even in complementary degrees. -/
theorem integral_extDeriv_wedge (h : HasWeakExtDerivOn μ Ω u w)
    (φ : 𝓓(Ω, V [⋀^Fin j]→L[ℝ] ℝ)) (v : Fin (j + k + 1) → V) :
    (∫ x, (extDerivCLM φ x).wedge (u x).ofCovector (v ∘ Fin.cast (by omega)) ∂μ) =
      -((-1 : ℝ) ^ j • ∫ x, (φ x).wedge (w x).ofCovector v ∂μ) := by
  have hu : LocallyIntegrableOn (fun x ↦ (u x).ofCovector) Ω μ := by
    simpa [Function.comp_def] using
      (ofCovectorL V _).toContinuousLinearMap.locallyIntegrableOn_comp h.locallyIntegrableOn
  have hw : LocallyIntegrableOn (fun x ↦ (w x).ofCovector) Ω μ := by
    simpa [Function.comp_def] using
      (ofCovectorL V _).toContinuousLinearMap.locallyIntegrableOn_comp h.locallyIntegrableOn_deriv
  let B := (wedgeApplyCLM (k := j + 1) (l := k) (v ∘ Fin.cast (by omega))).flip
  let C := (wedgeApplyCLM (k := j) (l := k + 1) v).flip
  have hB (η : 𝓓(Ω, V [⋀^Fin (j + 1)]→L[ℝ] ℝ)) :=
    integralAgainstBilinCLM_eq_integral (B := B) (f := η) hu
  have hC (η : 𝓓(Ω, V [⋀^Fin j]→L[ℝ] ℝ)) :=
    integralAgainstBilinCLM_eq_integral (B := C) (f := η) hw
  simp only [B, C, ContinuousLinearMap.flip_apply, wedgeApplyCLM_apply] at hB hC
  rw [← hB, ← hC, ← sum_postcompCLM_toSpanSingleton_coord (Module.finBasis ℝ _) φ]
  simp only [_root_.map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB, hC]
  have hd (ψ : 𝓓(Ω, ℝ)) (α : V [⋀^Fin j]→L[ℝ] ℝ) (x : V) :
      extDerivCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) ψ) x =
        alternatizeUncurryFin ((fderiv ℝ ψ x).smulRight α) := by
    rw [extDerivCLM_apply, extDeriv, postcompCLM_apply]
    congr 1
    simp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply]
    exact ((ψ.contDiff.differentiable (by simp) x).hasFDerivAt.smul_const α).fderiv
  simp only [hd]
  rw [h.integral_wedge_const]
  simp only [postcompCLM_apply, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]

private theorem integral_wedge_add_eq_zero (h : HasWeakExtDerivOn μ Ω u w)
    (φ : 𝓓(Ω, V [⋀^Fin j]→L[ℝ] ℝ)) (v : Fin (j + k + 1) → V) :
    (∫ x, (extDerivCLM φ x).wedge (u x).ofCovector (v ∘ Fin.cast (by omega)) +
      (-1 : ℝ) ^ j • (φ x).wedge (w x).ofCovector v ∂μ) = 0 := by
  have hi {a b : ℕ} (η : 𝓓(Ω, V [⋀^Fin a]→L[ℝ] ℝ)) {f : V → Covector V b}
      (hf : LocallyIntegrableOn f Ω μ) (z : Fin (a + b) → V) :
      Integrable (fun x ↦ (η x).wedge (f x).ofCovector z) μ := by
    simpa [Function.comp_def] using
      η.integrable_bilin (𝕜 := ℝ) (wedgeApplyCLM (k := a) (l := b) z).flip
        ((ofCovectorL V b).toContinuousLinearMap.locallyIntegrableOn_comp hf)
  rw [integral_add (hi _ h.locallyIntegrableOn _) (by
    simpa only [← Pi.smul_def] using
      (hi φ h.locallyIntegrableOn_deriv v).smul ((-1 : ℝ) ^ j)),
    integral_smul, h.integral_extDeriv_wedge, neg_add_cancel]

variable {φ : V → V [⋀^Fin j]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V] in
private theorem test_smul_wedge_apply (hφ : DifferentiableOn ℝ φ Ω)
    (ψ : 𝓓(Ω, ℝ)) (x : V) (β : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin (j + k + 1) → V) :
    (extDeriv (⇑ψ • φ) x).wedge β (v ∘ Fin.cast (by omega)) =
      ψ x • (extDeriv φ x).wedge β (v ∘ Fin.cast (by omega)) +
        alternatizeUncurryFin ((fderiv ℝ ψ x).smulRight ((φ x).wedge β)) v := by
  have hd : extDeriv (⇑ψ • φ) x = ψ x • extDeriv φ x +
      alternatizeUncurryFin ((fderiv ℝ ψ x).smulRight (φ x)) := by
    by_cases hx : x ∈ tsupport ψ
    · exact extDeriv_function_smul (ψ.contDiff.differentiable (by simp) x)
        (hφ.differentiableAt (Ω.isOpen.mem_nhds (ψ.tsupport_subset hx)))
    · have hz : x ∉ tsupport (extDeriv (⇑ψ • φ)) :=
        fun h ↦ hx (tsupport_smul_subset_left _ _ (tsupport_extDeriv_subset h))
      simp [image_eq_zero_of_notMem_tsupport hz, image_eq_zero_of_notMem_tsupport hx,
        fderiv_of_notMem_tsupport ℝ hx, ← alternatizeUncurryFinCLM_apply]
  rw [hd, wedge_add_left, wedge_smul_left, add_apply, smul_apply]
  let B := pairedWedgeCLM (E := V) (k := j) (l := k) (ContinuousLinearMap.mul ℝ ℝ)
  have he : (fderiv ℝ ψ x).smulRight ((φ x).wedge β) =
      (B.flip β).comp ((fderiv ℝ ψ x).smulRight (φ x)) := by
    ext y : 1
    simp [B, wedge_def]
  rw [he, alternatizeUncurryFin_pairedWedgeCLM_flip_comp_apply]
  simp only [wedge_def]

private theorem locallyIntegrableOn_wedge (hu : LocallyIntegrableOn u Ω μ)
    (hφ : ContinuousOn φ Ω) :
    LocallyIntegrableOn (fun x ↦ (φ x).wedge (u x).ofCovector) Ω μ := by
  let B := pairedWedgeCLM (E := V) (k := j) (l := k) (ContinuousLinearMap.mul ℝ ℝ)
  have hB : ContinuousOn (fun x ↦ B (φ x)) Ω := B.continuous.comp_continuousOn hφ
  simpa only [B, Function.comp_apply, ContinuousLinearEquiv.coe_coe, ofCovectorL_apply,
    pairedWedgeCLM_apply, wedge_def] using
    ((ofCovectorL V k).toContinuousLinearMap.locallyIntegrableOn_comp hu).continuousOn_clm_apply
      Ω.isOpen.isLocallyClosed hB

-- Evaluate the first term of the weak product rule in the degree of the product.
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V] in
private theorem cast_extDeriv_wedge_apply (x : V) (φ : V → V [⋀^Fin j]→L[ℝ] ℝ)
    (β : Covector V k) (v : Fin (j + k + 1) → V) :
    LinearEquiv.cast (R := ℝ) (M := fun q ↦ V [⋀^Fin q]→L[ℝ] ℝ)
      (show j + 1 + k = j + k + 1 by omega) ((extDeriv φ x).wedge β.ofCovector) v =
        (extDeriv φ x).wedge β.ofCovector (v ∘ Fin.cast (by omega)) := by
  have he {m n : ℕ} (hmn : m = n) (α : V [⋀^Fin m]→L[ℝ] ℝ) (v : Fin n → V) :
      LinearEquiv.cast (R := ℝ) (M := fun q ↦ V [⋀^Fin q]→L[ℝ] ℝ) hmn α v =
        α (v ∘ Fin.cast hmn) := by
    subst m
    simp [LinearEquiv.cast]
  exact he _ _ _

/-- **Graded Leibniz rule for weak exterior derivatives.** If `du = w` weakly and `φ` is
a smooth `j`-form on the open set, then `d(φ ∧ u) = dφ ∧ u + (-1)^j φ ∧ w` weakly.
The cast identifies the degree `(j + 1) + k` of the first term with `(j + k) + 1`. -/
theorem wedge (h : HasWeakExtDerivOn μ Ω u w) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ Ω) :
    HasWeakExtDerivOn μ Ω (fun x ↦ toCovector ((φ x).wedge (u x).ofCovector))
      (fun x ↦ toCovector
        (LinearEquiv.cast (R := ℝ) (M := fun q ↦ V [⋀^Fin q]→L[ℝ] ℝ)
          (show j + 1 + k = j + k + 1 by omega) ((extDeriv φ x).wedge (u x).ofCovector) +
          (-1 : ℝ) ^ j • (φ x).wedge (w x).ofCovector)) := by
  let e := LinearEquiv.cast (R := ℝ) (M := fun q ↦ V [⋀^Fin q]→L[ℝ] ℝ)
    (show j + 1 + k = j + k + 1 by omega)
  have hu := locallyIntegrableOn_wedge h.locallyIntegrableOn hφ.continuousOn
  have hd := locallyIntegrableOn_wedge h.locallyIntegrableOn
    (contDiffOn_extDeriv (r := 0) hφ Ω.isOpen (by simp)).continuousOn
  have hw := locallyIntegrableOn_wedge h.locallyIntegrableOn_deriv hφ.continuousOn
  have hsum := (e.toContinuousLinearEquiv.toContinuousLinearMap.locallyIntegrableOn_comp hd).add
    (hw.smul ((-1 : ℝ) ^ j))
  have wrap {m : ℕ} {f : V → V [⋀^Fin m]→L[ℝ] ℝ} (hf : LocallyIntegrableOn f Ω μ) :
      LocallyIntegrableOn (fun x ↦ toCovector (f x)) Ω μ := by
    simpa [Function.comp_def] using
      (ofCovectorL V m).symm.toContinuousLinearMap.locallyIntegrableOn_comp hf
  refine (hasWeakExtDerivOn_iff_integral_smul (wrap hu) (wrap hsum)).mpr fun ψ ↦ ?_
  obtain ⟨η, hη⟩ := exists_coe_eq_of_tsupport_subset (φ := ψ)
    (ψ.contDiff.contDiffOn.smul hφ) (tsupport_smul_subset_left ψ φ)
  apply ContinuousAlternatingMap.ext
  intro v
  rw [neg_apply, integral_apply (ψ.integrable_smul hsum),
    integral_apply (integrable_testDifferential (wrap hu) ψ), ← add_eq_zero_iff_eq_neg,
    ← integral_add]
  · have hi := h.integral_wedge_add_eq_zero η v
    rw [← hi]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [extDerivCLM_apply, hη, test_smul_wedge_apply (hφ.differentiableOn (by simp)),
      Pi.smul_apply,
      Pi.add_apply, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearEquiv.coe_toContinuousLinearEquiv', e, cast_extDeriv_wedge_apply, smul_apply,
      add_apply, wedge_smul_left,
      Pi.smul_apply', smul_add]
    rw [smul_comm (ψ x), add_right_comm]
  · exact (ContinuousAlternatingMap.apply ℝ V ℝ v).integrable_comp (ψ.integrable_smul hsum)
  · exact (ContinuousAlternatingMap.apply ℝ V ℝ v).integrable_comp
      (integrable_testDifferential (wrap hu) ψ)

/-- The scalar cutoff rule `d(f u) = df ∧ u + f du`, with no casts of the degree.
This form is useful for localizing by a smooth partition of unity. -/
theorem smul {f : V → ℝ} (h : HasWeakExtDerivOn μ Ω u w) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) :
    HasWeakExtDerivOn μ Ω (f • u) (fun x ↦
      toCovector (alternatizeUncurryFin ((fderiv ℝ f x).smulRight (u x).ofCovector)) +
        f x • w x) := by
  have hf' : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ constOfIsEmpty ℝ V (Fin 0) (f x)) Ω :=
    (constOfIsEmptyLIE ℝ V ℝ (Fin 0)).contDiff.comp_contDiffOn hf
  -- Compare coefficients after transporting the degree of the product along 0 + k = k.
  have transport {m : ℕ} {a : V → Covector V m} {b : V → Covector V (m + 1)}
      {c : V → Covector V k} {d : V → Covector V (k + 1)}
      (hab : HasWeakExtDerivOn μ Ω a b) (hm : m = k)
      (ha : ∀ x v, (a x).ofCovector (v ∘ Fin.cast hm) = (c x).ofCovector v)
      (hb : ∀ x v, (b x).ofCovector (v ∘ Fin.cast (congrArg Nat.succ hm)) =
        (d x).ofCovector v) : HasWeakExtDerivOn μ Ω c d := by
    subst m
    have hac : a = c := by ext x v; simpa using ha x v
    have hbd : b = d := by ext x v; simpa using hb x v
    rwa [← hac, ← hbd]
  refine transport (h.wedge hf') (Nat.zero_add k) ?_ ?_
  · intro x v
    simp [wedge_def, pairedWedge_apply_zero_left, Fin.comp_cast_comp_cast]
  · intro x v
    simp only [ofCovector_add, ofCovector_smul, add_apply, smul_apply,
      cast_extDeriv_wedge_apply]
    simp only [extDeriv_constOfIsEmpty, alternatizeUncurryFin_smulRight_apply_eq_wedge,
      wedge_def, Fin.comp_cast_comp_cast]
    rw [pairedWedge_apply_zero_left]
    simp [Fin.comp_cast_comp_cast]

end HasWeakExtDerivOn
end TauCeti

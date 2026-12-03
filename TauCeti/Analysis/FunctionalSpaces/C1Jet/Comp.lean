/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.C1Jet.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.ParametricIntegral.Segment
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Pullbacks of C¹ jets

Composition by a C¹ map between compact convex sets acts as a bounded linear map on C¹ jets.
The derivative obeys the chain rule, including at the boundary, and the pullback has operator
norm at most `max 1 ‖DΦ‖`. No condition on the image of the interior is needed: the chain rule
uses derivatives within the two convex sets.

These pullbacks supply the composition part of the weighted composition operators used in
transfer operators. They preserve identity maps and reverse composition.

## References

* A. Gamburd, M. Magee, R. Ronan, *An asymptotic formula for integer points on Markoff–Hurwitz
  varieties*, Ann. of Math. 190 (2019), Lemma 46 and the proof of Lemma 38.
-/

public section

noncomputable section

open AffineMap MeasureTheory Set
open scoped unitInterval

namespace TauCeti.C1Jet

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Set E} [CompactSpace K] {J : Set F} [CompactSpace J]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  [SMulCommClass ℝ 𝕜 V] [CompleteSpace V]

private theorem comp_sub_eq_integral (j : C1Jet 𝕜 J V) (Φ : C1Jet ℝ K F)
    (hK : Convex ℝ K) (hJ : Convex ℝ J) (hΦ : ∀ x : K, Φ.value x ∈ J)
    (x y : K) (h : segment ℝ (x : E) y ⊆ K) :
    j.value ⟨Φ.value y, hΦ y⟩ - j.value ⟨Φ.value x, hΦ x⟩ =
      ∫ t : I, (j.deriv ⟨Φ.value ⟨lineMap (x : E) y (t : ℝ),
        h (lineMap_mem_segment ℝ _ _ t.property)⟩, hΦ _⟩).comp
          (Φ.deriv ⟨lineMap (x : E) y (t : ℝ),
            h (lineMap_mem_segment ℝ _ _ t.property)⟩) ((y : E) - x) := by
  classical
  let φ : E → F := Function.extend Subtype.val Φ.value 0
  let g : F → V := Function.extend Subtype.val j.value 0
  let D₀ : C(K, E →L[ℝ] V) :=
    ⟨fun z => (j.deriv ⟨Φ.value z, hΦ z⟩).comp (Φ.deriv z), by fun_prop⟩
  let D : E → E →L[ℝ] V := Function.extend Subtype.val D₀ 0
  have hφ (z : K) : φ z = Φ.value z := Subtype.val_injective.extend_apply _ _ _
  have hg (z : J) : g z = j.value z := Subtype.val_injective.extend_apply _ _ _
  have hD (z : K) : D z = D₀ z := Subtype.val_injective.extend_apply _ _ _
  have hmaps : MapsTo φ K J := fun z hz => hφ ⟨z, hz⟩ ▸ hΦ ⟨z, hz⟩
  have hderiv (z : K) : HasFDerivWithinAt (g ∘ φ) (D z) K z := by
    rw [hD]
    have hj : HasFDerivWithinAt g (j.deriv ⟨Φ.value z, hΦ z⟩) J (φ z) := by
      convert j.hasFDerivWithinAt hJ hg ⟨Φ.value z, hΦ z⟩ using 1
      exact hφ z
    exact hj.comp (z : E) (Φ.hasFDerivWithinAt hK hφ z) hmaps
  have hDc : ContinuousOn D K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact D₀.continuous.congr fun z => (hD z).symm
  have hftc := ((convex_segment (x : E) y).starConvex (left_mem_segment ℝ _ _))
    |>.sub_eq_intervalIntegral_lineMap_apply (hDc.mono h)
      (fun z hz => (hderiv ⟨z, h hz⟩).mono h) (right_mem_segment ℝ _ _)
  rw [intervalIntegral_eq_integral_unitInterval] at hftc
  rw [Function.comp_apply, Function.comp_apply, hφ y, hφ x,
    hg ⟨Φ.value y, hΦ y⟩, hg ⟨Φ.value x, hΦ x⟩] at hftc
  rw [hftc]
  exact integral_congr_ae (.of_forall fun t =>
    congrArg (fun L : E →L[ℝ] V => L ((y : E) - x))
      (hD ⟨lineMap (x : E) y (t : ℝ), h (lineMap_mem_segment ℝ _ _ t.property)⟩))

/-- Composition of jets, with value `j ∘ Φ` and derivative `(Dj ∘ Φ) DΦ`.
The chain rule uses derivatives within the convex sets and applies at boundary points too. -/
def comp (j : C1Jet 𝕜 J V) (Φ : C1Jet ℝ K F) (hK : Convex ℝ K) (hJ : Convex ℝ J)
    (hΦ : ∀ x : K, Φ.value x ∈ J) : C1Jet 𝕜 K V :=
  mk ⟨fun x => j.value ⟨Φ.value x, hΦ x⟩, by fun_prop⟩
    ⟨fun x => (j.deriv ⟨Φ.value x, hΦ x⟩).comp (Φ.deriv x), by fun_prop⟩
    (comp_sub_eq_integral j Φ hK hJ hΦ)

@[simp]
theorem value_comp_apply (j : C1Jet 𝕜 J V) (Φ : C1Jet ℝ K F) (hK : Convex ℝ K)
    (hJ : Convex ℝ J) (hΦ : ∀ x : K, Φ.value x ∈ J) (x : K) :
    (j.comp Φ hK hJ hΦ).value x = j.value ⟨Φ.value x, hΦ x⟩ := by
  simp [comp]

@[simp]
theorem deriv_comp_apply (j : C1Jet 𝕜 J V) (Φ : C1Jet ℝ K F) (hK : Convex ℝ K)
    (hJ : Convex ℝ J) (hΦ : ∀ x : K, Φ.value x ∈ J) (x : K) :
    (j.comp Φ hK hJ hΦ).deriv x = (j.deriv ⟨Φ.value x, hΦ x⟩).comp (Φ.deriv x) := by
  simp [comp]

/-- Pullback does not increase the sup norm of the value. -/
theorem norm_value_comp_le (j : C1Jet 𝕜 J V) (Φ : C1Jet ℝ K F) (hK : Convex ℝ K)
    (hJ : Convex ℝ J) (hΦ : ∀ x : K, Φ.value x ∈ J) :
    ‖(j.comp Φ hK hJ hΦ).value‖ ≤ ‖j.value‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => by
    simpa using j.value.norm_coe_le_norm ⟨Φ.value x, hΦ x⟩

/-- The derivative sup norm of a composition is bounded by the product of derivative sup norms. -/
theorem norm_deriv_comp_le (j : C1Jet 𝕜 J V) (Φ : C1Jet ℝ K F) (hK : Convex ℝ K)
    (hJ : Convex ℝ J) (hΦ : ∀ x : K, Φ.value x ∈ J) :
    ‖(j.comp Φ hK hJ hΦ).deriv‖ ≤ ‖j.deriv‖ * ‖Φ.deriv‖ :=
  (ContinuousMap.norm_le (j.comp Φ hK hJ hΦ).deriv
    (mul_nonneg (norm_nonneg j.deriv) (norm_nonneg Φ.deriv))).2 fun x => by
    rw [deriv_comp_apply]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (j.deriv.norm_coe_le_norm _) (Φ.deriv.norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _))

/-- Composition by `Φ` has norm at most `max 1 ‖DΦ‖` in the value-plus-derivative norm. -/
theorem norm_comp_le (j : C1Jet 𝕜 J V) (Φ : C1Jet ℝ K F) (hK : Convex ℝ K)
    (hJ : Convex ℝ J) (hΦ : ∀ x : K, Φ.value x ∈ J) :
    ‖j.comp Φ hK hJ hΦ‖ ≤ max 1 ‖Φ.deriv‖ * ‖j‖ := by
  rw [norm_def, norm_def]
  calc
    _ ≤ ‖j.value‖ + ‖j.deriv‖ * ‖Φ.deriv‖ :=
      add_le_add (norm_value_comp_le j Φ hK hJ hΦ) (norm_deriv_comp_le j Φ hK hJ hΦ)
    _ ≤ _ := by
      nlinarith [norm_nonneg j.value, norm_nonneg j.deriv,
        le_max_left (1 : ℝ) ‖Φ.deriv‖, le_max_right (1 : ℝ) ‖Φ.deriv‖]

variable (𝕜 V) in
/-- Pullback by a jet mapping `K` into `J`, as a continuous linear map. -/
def compCLM (Φ : C1Jet ℝ K F) (hK : Convex ℝ K) (hJ : Convex ℝ J)
    (hΦ : ∀ x : K, Φ.value x ∈ J) : C1Jet 𝕜 J V →L[𝕜] C1Jet 𝕜 K V :=
  LinearMap.mkContinuous
    { toFun := fun j => j.comp Φ hK hJ hΦ
      map_add' := fun j k => by ext x <;> simp [ContinuousLinearMap.add_comp]
      map_smul' := fun c j => by ext x <;> simp [ContinuousLinearMap.smul_comp] }
    (max 1 ‖Φ.deriv‖) fun j => norm_comp_le j Φ hK hJ hΦ

@[simp]
theorem compCLM_apply (Φ : C1Jet ℝ K F) (hK : Convex ℝ K) (hJ : Convex ℝ J)
    (hΦ : ∀ x : K, Φ.value x ∈ J) (j : C1Jet 𝕜 J V) :
    compCLM 𝕜 V Φ hK hJ hΦ j = j.comp Φ hK hJ hΦ :=
  (rfl)

/-- The pullback operator has norm at most `max 1 ‖DΦ‖`. -/
theorem norm_compCLM_le (Φ : C1Jet ℝ K F) (hK : Convex ℝ K) (hJ : Convex ℝ J)
    (hΦ : ∀ x : K, Φ.value x ∈ J) :
    ‖compCLM 𝕜 V Φ hK hJ hΦ‖ ≤ max 1 ‖Φ.deriv‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _))
    fun j => norm_comp_le j Φ hK hJ hΦ

/-- Pullback by the identity leaves a jet unchanged. -/
@[simp]
theorem comp_id [CompleteSpace E] (j : C1Jet 𝕜 K V) (hK : Convex ℝ K) :
    j.comp (id K) hK hK (fun x => by simp) = j := by
  ext x <;> simp

/-- Composing a jet with the identity on its codomain leaves it unchanged. -/
@[simp]
theorem id_comp (Φ : C1Jet ℝ K F) (hK : Convex ℝ K) (hJ : Convex ℝ J)
    (hΦ : ∀ x : K, Φ.value x ∈ J) :
    (id J).comp Φ hK hJ hΦ = Φ := by
  ext x <;> simp

/-- The pullback operator of the identity is the identity operator. -/
@[simp]
theorem compCLM_id [CompleteSpace E] (hK : Convex ℝ K) :
    compCLM 𝕜 V (id K) hK hK (fun x => by simp) =
      ContinuousLinearMap.id 𝕜 (C1Jet 𝕜 K V) := by
  ext1 j
  simp

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {L : Set G} [CompactSpace L]

/-- Composition of jets is associative, with the usual chronological order. -/
theorem comp_assoc (j : C1Jet 𝕜 L V) (Φ : C1Jet ℝ J G) (Ψ : C1Jet ℝ K F)
    (hK : Convex ℝ K) (hJ : Convex ℝ J) (hL : Convex ℝ L)
    (hΦ : ∀ x : J, Φ.value x ∈ L) (hΨ : ∀ x : K, Ψ.value x ∈ J) :
    (j.comp Φ hJ hL hΦ).comp Ψ hK hJ hΨ =
      j.comp (Φ.comp Ψ hK hJ hΨ) hK hL (fun x => by simpa using hΦ ⟨Ψ.value x, hΨ x⟩) := by
  ext x <;> simp [ContinuousLinearMap.comp_assoc]

/-- Pullbacks reverse composition of the maps. -/
theorem compCLM_comp (Φ : C1Jet ℝ J G) (Ψ : C1Jet ℝ K F)
    (hK : Convex ℝ K) (hJ : Convex ℝ J) (hL : Convex ℝ L)
    (hΦ : ∀ x : J, Φ.value x ∈ L) (hΨ : ∀ x : K, Ψ.value x ∈ J) :
    compCLM 𝕜 V (Φ.comp Ψ hK hJ hΨ) hK hL (fun x => by simpa using hΦ ⟨Ψ.value x, hΨ x⟩) =
      (compCLM 𝕜 V Ψ hK hJ hΨ).comp (compCLM 𝕜 V Φ hJ hL hΦ) := by
  ext1 j
  simp [comp_assoc]

end TauCeti.C1Jet

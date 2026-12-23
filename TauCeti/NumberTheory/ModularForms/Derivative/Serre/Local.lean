/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate

/-!
# Local changing-weight Serre calculus

Pointwise derivative rules, local holomorphy and slash covariance for the normalized
derivative and the changing-weight Serre iterates `TauCeti.serreIter`, on open subdomains of `ℍ`
and at single points. The localized slash proofs adapt
Seewoo Lee's proofs in `Mathlib.NumberTheory.ModularForms.Derivative`.
-/

open Matrix UpperHalfPlane TauCeti.UpperHalfPlane
open _root_.Derivative
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

public noncomputable section

namespace TauCeti

/-- Pointwise normalized-derivative covariance only needs holomorphy at the transformed
point. -/
theorem normalizedDerivOfComplex_slash_at {k : ℤ} {F : ℍ → ℂ}
    {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) {z : ℍ} (hF : MDiffAt F (g • z)) :
    normalizedDerivOfComplex (F ∣[k] g) z =
      (g.val.det : ℂ)⁻¹ *
        (normalizedDerivOfComplex F ∣[k + 2] g) z -
      (k : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
        (g 1 0 / denom g z) * (F ∣[k] g) z := by
  have hdet : g.det.val = g.val.det := Matrix.GeneralLinearGroup.val_det_apply g
  have hdetℂ : (g.val.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hσ (x) : σ g x = x := by grind [σ, ContinuousAlgEquiv.refl_apply]
  have hz := denom_ne_zero g z
  have h_smul : HasDerivAt (fun w ↦ ↑(g • ofComplex w) : ℂ → ℂ)
      ((g.val.det : ℂ) / denom g z ^ 2) ↑z :=
    (hasStrictDerivAt_smul hg z).hasDerivAt
  have h_F : HasDerivAt (F ∘ ofComplex)
      (deriv (F ∘ ofComplex) ↑(g • ofComplex (z : ℂ)))
      ↑(g • ofComplex (z : ℂ)) :=
    (ofComplex_apply z).symm ▸ (UpperHalfPlane.mdifferentiableAt_iff.mp hF).hasDerivAt
  have h_denom : HasDerivAt (fun w ↦ (denom g w) ^ (-k))
      (-k * (g 1 0 : ℂ) * (denom g z) ^ (-k - 1)) ↑z := by
    simpa using hasDerivAt_denom_zpow g (-k) z
  have hcomp : ((F ∣[k] g) ∘ ofComplex) =ᶠ[𝓝 ↑z]
      fun w ↦ (g.val.det : ℂ) ^ (k - 1) *
        ((F ∘ ofComplex) ↑(g • ofComplex w) * (denom g w) ^ (-k)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    grind [ofComplex_apply_of_im_pos, ofComplex_apply, ModularForm.slash_apply]
  simp only [normalizedDerivOfComplex, ModularForm.slash_apply]
  rw [((((h_F.comp (z : ℂ) h_smul).mul h_denom).const_mul _).congr_of_eventuallyEq
    hcomp).deriv]
  simp only [hσ, hdet, abs_of_pos hg, ofComplex_apply, Function.comp_apply]
  rw [show k + 2 - 1 = (k - 1) + 2 by ring, show -(k + 2) = -k + -2 by ring,
    zpow_add₀ hdetℂ, zpow_add₀ hz, zpow_sub_one₀ hz]
  field

/-- Pointwise Serre covariance only needs holomorphy at the transformed point. -/
theorem serreDerivative_slash_equivariant_at {k : ℤ} {F : ℍ → ℂ}
    {γ : SL(2, ℤ)} {z : ℍ} (hF : MDiffAt F (γ • z)) :
    (serreDerivative k F ∣[k + 2] γ) z =
      serreDerivative k (F ∣[k] γ) z := by
  have hdet : (γ : GL (Fin 2) ℝ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    simp
  have hD := normalizedDerivOfComplex_slash_at (k := k) (F := F)
    (g := (γ : GL (Fin 2) ℝ)) (by rw [hdet]; norm_num) hF
  rw [hdet] at hD
  have hD' : normalizedDerivOfComplex (F ∣[k] γ) z =
      (normalizedDerivOfComplex F ∣[k + 2] γ) z -
        (k : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
          (γ 1 0 / denom γ z) * (F ∣[k] γ) z := by
    simpa [ModularForm.SL_slash] using hD
  have hE2 := EisensteinSeries.E2_slash_action γ
  simp only [serreDerivative_apply, ModularForm.SL_slash_apply]
  have hE2z := congrFun hE2 z
  simp only [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hE2z
  have hz := denom_ne_zero γ z
  have hEterm :
      (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 (γ • z) * F (γ • z) *
          (denom γ z ^ (-k) * denom γ z ^ (-2 : ℤ)) =
        (k : ℂ) * 12⁻¹ *
          (EisensteinSeries.E2 z -
            1 / (2 * riemannZeta 2) * EisensteinSeries.D2 γ z) *
          (F (γ • z) * denom γ z ^ (-k)) := by
    calc
      _ = (k : ℂ) * 12⁻¹ *
          (EisensteinSeries.E2 (γ • z) * denom γ z ^ (-2 : ℤ)) *
          (F (γ • z) * denom γ z ^ (-k)) := by ring
      _ = _ := by rw [hE2z]
  simp only [ModularForm.SL_slash_apply] at hD'
  have hDterm :
      normalizedDerivOfComplex F (γ • z) *
          (denom γ z ^ (-k) * denom γ z ^ (-2 : ℤ)) =
        normalizedDerivOfComplex (F ∣[k] γ) z +
          (k : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
            (γ 1 0 / denom γ z) * (F (γ • z) * denom γ z ^ (-k)) := by
    rw [← zpow_add₀ hz, show -k + -2 = -(k + 2) by ring]
    rw [hD']
    ring
  rw [show -(k + 2) = -k + -2 by ring, zpow_add₀ hz]
  rw [show (normalizedDerivOfComplex F (γ • z) -
      (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 (γ • z) * F (γ • z)) *
        (denom γ z ^ (-k) * denom γ z ^ (-2 : ℤ)) =
      normalizedDerivOfComplex F (γ • z) *
          (denom γ z ^ (-k) * denom γ z ^ (-2 : ℤ)) -
        ((k : ℂ) * 12⁻¹ * EisensteinSeries.E2 (γ • z) * F (γ • z) *
          (denom γ z ^ (-k) * denom γ z ^ (-2 : ℤ))) by ring,
    hDterm, hEterm]
  simp [EisensteinSeries.D2, riemannZeta_two]
  field

/-- The normalized derivative only depends on the germ of a function at the evaluation point. -/
theorem normalizedDerivOfComplex_eq_of_eventuallyEq {F G : ℍ → ℂ} {z : ℍ}
    (hFG : F =ᶠ[𝓝 z] G) :
    normalizedDerivOfComplex F z = normalizedDerivOfComplex G z := by
  rw [normalizedDerivOfComplex, normalizedDerivOfComplex]
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  have hof : Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
    have hof' := (UpperHalfPlane.mdifferentiableAt_ofComplex z.im_pos).continuousAt
    have hof'' : Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ))
        (𝓝 (UpperHalfPlane.ofComplex (z : ℂ))) := hof'
    rw [UpperHalfPlane.ofComplex_apply] at hof''
    exact hof''
  exact hFG.comp_tendsto hof

/-- Restricting a complex-differentiable function to the upper half-plane converts its ordinary
derivative to the normalized derivative by the factor `(2πi)⁻¹`. -/
theorem normalizedDerivOfComplex_restrict_of_hasDerivAt {g : ℂ → ℂ} {g' : ℂ} (z : ℍ)
    (hg : HasDerivAt g g' (z : ℂ)) :
    normalizedDerivOfComplex (fun w : ℍ ↦ g w) z =
      (2 * Real.pi * Complex.I)⁻¹ * g' := by
  rw [normalizedDerivOfComplex]
  have heq : ((fun w : ℍ ↦ g w) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)] g := by
    simpa [Function.comp_def] using
      (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos).fun_comp g
  rw [Filter.EventuallyEq.deriv_eq heq, hg.deriv]

/-- The complex derivative of the local upper-half-plane representative is `2πi` times the
normalized derivative. -/
theorem hasDerivAt_comp_ofComplex_normalizedDeriv {F : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) :
    HasDerivAt (F ∘ UpperHalfPlane.ofComplex)
      ((2 * Real.pi * Complex.I) * normalizedDerivOfComplex F z) (z : ℂ) := by
  have hd := UpperHalfPlane.mdifferentiableAt_iff.mp hF
  rw [normalizedDerivOfComplex]
  convert hd.hasDerivAt using 1
  have hC : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    Complex.two_pi_I_ne_zero
  field_simp [hC]

/-- The normalized derivative preserves holomorphy on an open subdomain. -/
theorem normalizedDerivOfComplex_mdifferentiableOn {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) :
    MDiff[U] (normalizedDerivOfComplex F) := by
  let V : Set ℂ := ((↑) : ℍ → ℂ) '' U
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hFc : DifferentiableOn ℂ (F ∘ UpperHalfPlane.ofComplex) V :=
    differentiableOn_comp_ofComplex_image hF
  have hDc : DifferentiableOn ℂ
      (fun w ↦ (2 * Real.pi * Complex.I)⁻¹ *
        deriv (F ∘ UpperHalfPlane.ofComplex) w) V :=
    (hFc.deriv hV).const_mul _
  intro z hz
  apply MDifferentiableAt.mdifferentiableWithinAt
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hzV : (z : ℂ) ∈ V := ⟨z, hz, rfl⟩
  apply (hDc.differentiableAt (hV.mem_nhds hzV)).congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hzV] with w hw
  obtain ⟨u, _hu, rfl⟩ := hw
  simp [normalizedDerivOfComplex, Function.comp_apply,
    UpperHalfPlane.ofComplex_apply]

/-- A Serre derivative only depends on the germ of its input at the evaluation point. -/
theorem serreDerivative_eq_of_eventuallyEq (k : ℂ) {F G : ℍ → ℂ} {z : ℍ}
    (hFG : F =ᶠ[𝓝 z] G) :
    serreDerivative k F z = serreDerivative k G z := by
  rw [serreDerivative_apply, serreDerivative_apply,
    normalizedDerivOfComplex_eq_of_eventuallyEq hFG, hFG.self_of_nhds]

/-- The Serre derivative preserves holomorphy on an open subdomain. -/
theorem serreDerivative_mdifferentiableOn (k : ℂ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) :
    MDiff[U] (serreDerivative k F) := by
  refine (normalizedDerivOfComplex_mdifferentiableOn hU hF).sub ?_
  convert (mdifferentiable_const.mdifferentiableOn.mul
    (E2_mdifferentiable.mdifferentiableOn.mul hF) :
      MDiff[U] (fun z ↦ (k * 12⁻¹) * (EisensteinSeries.E2 z * F z)))
  simp [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm]

/-- The normalized product rule at one point only requires differentiability at that point. -/
theorem normalizedDerivOfComplex_mul_at {F G : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) (hG : MDiffAt G z) :
    normalizedDerivOfComplex (F * G) z =
      normalizedDerivOfComplex F z * G z +
        F z * normalizedDerivOfComplex G z := by
  have hFz := UpperHalfPlane.mdifferentiableAt_iff.mp hF
  have hGz := UpperHalfPlane.mdifferentiableAt_iff.mp hG
  simp only [normalizedDerivOfComplex]
  rw [show (F * G) ∘ UpperHalfPlane.ofComplex =
      (F ∘ UpperHalfPlane.ofComplex) * (G ∘ UpperHalfPlane.ofComplex) from rfl,
    deriv_mul hFz hGz]
  simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply]
  ring

/-- The normalized derivative is additive at a point where both summands are differentiable. -/
theorem normalizedDerivOfComplex_add_at {F G : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) (hG : MDiffAt G z) :
    normalizedDerivOfComplex (F + G) z =
      normalizedDerivOfComplex F z +
        normalizedDerivOfComplex G z := by
  have hFz := UpperHalfPlane.mdifferentiableAt_iff.mp hF
  have hGz := UpperHalfPlane.mdifferentiableAt_iff.mp hG
  simp only [normalizedDerivOfComplex]
  rw [show (F + G) ∘ UpperHalfPlane.ofComplex =
      (F ∘ UpperHalfPlane.ofComplex) + (G ∘ UpperHalfPlane.ofComplex) from rfl,
    deriv_add hFz hGz]
  ring

/-- The graded Serre product rule localized at one point. -/
theorem serreDerivative_mul_at (k₁ k₂ : ℂ) {F G : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) (hG : MDiffAt G z) :
    serreDerivative (k₁ + k₂) (F * G) z =
      serreDerivative k₁ F z * G z +
        F z * serreDerivative k₂ G z := by
  simp [serreDerivative_apply, normalizedDerivOfComplex_mul_at hF hG]
  ring

/-- The Serre derivative is additive at a point where both summands are differentiable. -/
theorem serreDerivative_add_at (k : ℂ) {F G : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) (hG : MDiffAt G z) :
    serreDerivative k (F + G) z =
      serreDerivative k F z + serreDerivative k G z := by
  simp [serreDerivative_apply, normalizedDerivOfComplex_add_at hF hG]
  ring

/-- On an open set, equality of two functions is preserved by every changing-weight Serre
iterate. -/
theorem serreIter_eqOn_of_eqOn (k : ℤ) {F G : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hFG : Set.EqOn F G U) :
    ∀ j, Set.EqOn (serreIter k j F) (serreIter k j G) U := by
  intro j
  induction j with
  | zero => simpa only [serreIter_zero] using hFG
  | succ j ih =>
      intro z hz
      rw [serreIter_succ, serreIter_succ]
      apply serreDerivative_eq_of_eventuallyEq
      exact Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw

/-- Every changing-weight Serre iterate of a function vanishing on an open set vanishes there. -/
theorem serreIter_eqOn_zero (k : ℤ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : Set.EqOn F 0 U) :
    ∀ j, Set.EqOn (serreIter k j F) 0 U := by
  intro j
  simpa only [serreIter_zero_fun] using serreIter_eqOn_of_eqOn k hU hF j

/-- Every changing-weight Serre iterate remains holomorphic on an open subdomain. -/
theorem mdifferentiableOn_serreIter (k : ℤ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) :
    ∀ j, MDiff[U] (serreIter k j F) := by
  intro j
  induction j with
  | zero => simpa using hF
  | succ j ih =>
      simpa only [serreIter_succ] using
        serreDerivative_mdifferentiableOn (((k + 2 * j : ℤ)) : ℂ) hU ih

/-- Changing-weight Serre iteration is slash-equivariant on an invariant open domain. -/
theorem serreIter_slash_eqOn (k : ℤ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) (γ : SL(2, ℤ))
    (hγU : Set.MapsTo (fun z : ℍ ↦ γ • z) U U) :
    ∀ j : ℕ, Set.EqOn (serreIter k j F ∣[k + 2 * (j : ℤ)] γ)
      (serreIter k j (F ∣[k] γ)) U := by
  intro j
  induction j with
  | zero =>
      intro z _hz
      simp only [serreIter_zero, Nat.cast_zero, mul_zero, add_zero]
  | succ j ih =>
      intro z hz
      rw [show k + 2 * ((j + 1 : ℕ) : ℤ) = (k + 2 * (j : ℤ)) + 2 by
        push_cast
        ring]
      rw [serreIter_succ, serreIter_succ]
      have hlocal := serreDerivative_slash_equivariant_at
        (k := k + 2 * (j : ℤ)) (γ := γ) (z := z)
        ((mdifferentiableOn_serreIter k hU hF j).mdifferentiableAt
          (hU.mem_nhds (hγU hz)))
      exact hlocal.trans (serreDerivative_eq_of_eventuallyEq _
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw))

/-- One changing-weight Serre derivative preserves a slash equality on an invariant open
domain, raising the weight by two. -/
theorem serreIter_one_slash_eqOn_of_slash_eqOn (w : ℤ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) {γ : SL(2, ℤ)}
    (hγU : Set.MapsTo (fun z : ℍ ↦ γ • z) U U) (h : Set.EqOn (F ∣[w] γ) F U) :
    Set.EqOn (serreIter w 1 F ∣[w + 2] γ) (serreIter w 1 F) U := by
  intro z hz
  have hs := serreIter_slash_eqOn w hU hF γ hγU 1 hz
  rw [Nat.cast_one, mul_one] at hs
  exact hs.trans (serreIter_eqOn_of_eqOn w hU h 1 hz)

/-- The graded Leibniz rule for the first changing-weight iterate, localized at one point. -/
theorem serreIter_one_mul_at (ka kb : ℤ) {F G : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) (hG : MDiffAt G z) :
    serreIter (ka + kb) 1 (F * G) z =
      serreIter ka 1 F z * G z + F z * serreIter kb 1 G z := by
  simpa only [serreIter_succ, serreIter_zero, Nat.cast_zero, mul_zero, add_zero,
    Int.cast_add] using serreDerivative_mul_at (ka : ℂ) (kb : ℂ) hF hG

/-- Changing-weight iteration is additive on an open subdomain. -/
theorem serreIter_add_eqOn (k : ℤ) {F G : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) (hG : MDiff[U] G) :
    ∀ j, Set.EqOn (serreIter k j (F + G))
      (serreIter k j F + serreIter k j G) U := by
  intro j
  induction j with
  | zero => intro z _hz; simp only [serreIter_zero]
  | succ j ih =>
      intro z hz
      rw [serreIter_succ, serreIter_succ, serreIter_succ]
      calc
        serreDerivative ((k + 2 * j : ℤ) : ℂ) (serreIter k j (F + G)) z =
            serreDerivative ((k + 2 * j : ℤ) : ℂ)
              (serreIter k j F + serreIter k j G) z := by
          apply serreDerivative_eq_of_eventuallyEq
          exact Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw
        _ = serreDerivative ((k + 2 * j : ℤ) : ℂ) (serreIter k j F) z +
            serreDerivative ((k + 2 * j : ℤ) : ℂ) (serreIter k j G) z := by
          apply serreDerivative_add_at
          · exact (mdifferentiableOn_serreIter k hU hF j).mdifferentiableAt
              (hU.mem_nhds hz)
          · exact (mdifferentiableOn_serreIter k hU hG j).mdifferentiableAt
              (hU.mem_nhds hz)

/-- Changing-weight iteration preserves differences on an open subdomain. -/
theorem serreIter_sub_eqOn (k : ℤ) {F G : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) (hG : MDiff[U] G) :
    ∀ j, Set.EqOn (serreIter k j (F - G))
      (serreIter k j F - serreIter k j G) U := by
  intro j z hz
  have hneg : serreIter k j (-G) = -serreIter k j G := by
    have h := serreIter_smul (-1 : ℂ) k j G
    rwa [neg_one_smul, neg_one_smul] at h
  rw [sub_eq_add_neg F G, serreIter_add_eqOn k hU hF hG.neg j hz, Pi.add_apply, hneg,
    Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg]

/-- Changing-weight iteration commutes with a finite sum on an open subdomain. -/
theorem serreIter_sum_eqOn {ι : Type*} (s : Finset ι) (k : ℤ)
    (F : ι → ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hF : ∀ i ∈ s, MDiff[U] (F i)) (j : ℕ) :
    Set.EqOn (serreIter k j (∑ i ∈ s, F i))
      (∑ i ∈ s, serreIter k j (F i)) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro z _hz
      simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      intro z hz
      rw [serreIter_add_eqOn k hU (hF a (Finset.mem_insert_self a s))
        (MDifferentiableOn.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) j hz]
      simp only [Pi.add_apply]
      rw [ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) hz]

end TauCeti

end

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

import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.Derivative.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Local changing-weight Serre calculus

Pointwise derivative rules, local holomorphy, the slash transformation law for the normalized
derivative, and slash equivariance of the changing-weight Serre iterates `TauCeti.serreIter`
on open subdomains of `ℍ` and at single points. The localized slash, product, addition and
Serre-holomorphy proofs adapt Seewoo Lee's work in `Mathlib.NumberTheory.ModularForms.Derivative`.

The normalization and changing-weight convention agree with Terry Gannon,
*The theory of vector-valued modular forms for the modular group*, arXiv:1310.4458v1,
§2.4, equation (15), p. 7.
-/

open Matrix UpperHalfPlane TauCeti.UpperHalfPlane
open _root_.Derivative
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

public noncomputable section

namespace TauCeti

/-- For a matrix `g` of positive determinant and `F` holomorphic at `g • z`, the normalized
derivative of `F ∣[k] g` at `z` is the weight-`k + 2` slash of the derivative of `F` scaled
by `det(g)⁻¹`, minus the correction
`(k : ℂ) * (2 * Real.pi * Complex.I)⁻¹ * (g 1 0 / denom g z) * (F ∣[k] g) z`. -/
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
  simp only [normalizedDerivOfComplex, ModularForm.slash_apply]
  rw [(((h_denom.const_mul _).mul (h_F.comp (z : ℂ) h_smul)).congr_of_eventuallyEq
    (ModularForm.slash_comp_ofComplex_eventuallyEq hg k F z)).deriv]
  simp only [hσ, hdet, abs_of_pos hg, ofComplex_apply, Function.comp_apply]
  rw [show k + 2 - 1 = (k - 1) + 2 by ring, show -(k + 2) = -k + -2 by ring,
    zpow_add₀ hdetℂ, zpow_add₀ hz, zpow_sub_one₀ hz]
  field

/-- At a point `z` where `F` is holomorphic at `γ • z`, the Serre derivative intertwines
the weight-`k` and weight-`k + 2` slash actions of `γ`. -/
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
  simp only [serreDerivative_eq, ← smul_eq_mul ((k : ℂ) * 12⁻¹), ← Pi.sub_def,
    ← Pi.mul_def, ← Pi.smul_def]
  rw [SlashAction.sub_slash, add_comm k 2, ModularForm.mul_slash_SL2,
    ModularForm.SL_smul_slash]
  simp [hD', EisensteinSeries.E2_slash_action, EisensteinSeries.D2,
    riemannZeta_two, add_comm k 2]
  field

/-- The normalized derivative only depends on the germ of a function at the evaluation point. -/
theorem normalizedDerivOfComplex_eq_of_eventuallyEq {F G : ℍ → ℂ} {z : ℍ}
    (hFG : F =ᶠ[𝓝 z] G) :
    normalizedDerivOfComplex F z = normalizedDerivOfComplex G z := by
  rw [normalizedDerivOfComplex, normalizedDerivOfComplex, hFG.comp_ofComplex.deriv_eq]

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

/-- A Serre derivative only depends on the germ of its input at the evaluation point. -/
theorem serreDerivative_eq_of_eventuallyEq (k : ℂ) {F G : ℍ → ℂ} {z : ℍ}
    (hFG : F =ᶠ[𝓝 z] G) :
    serreDerivative k F z = serreDerivative k G z := by
  rw [serreDerivative_apply, serreDerivative_apply,
    normalizedDerivOfComplex_eq_of_eventuallyEq hFG, hFG.self_of_nhds]

/-- Convert the derivative of a germ representative to its Serre derivative. -/
theorem serreDerivative_eq_of_eventuallyEq_of_hasDerivAt (c : ℂ) {F : ℍ → ℂ}
    {g : ℂ → ℂ} {g' : ℂ} {w : ℍ} (heq : F =ᶠ[𝓝 w] (fun u ↦ g u))
    (hg : HasDerivAt g g' (w : ℂ)) :
    serreDerivative c F w = (2 * Real.pi * Complex.I)⁻¹ * g' -
      c * 12⁻¹ * EisensteinSeries.E2 w * g w := by
  rw [serreDerivative_apply, normalizedDerivOfComplex_eq_of_eventuallyEq heq,
    heq.self_of_nhds, normalizedDerivOfComplex_restrict_of_hasDerivAt w hg]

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

/-- Every changing-weight Serre iterate remains holomorphic on an open subdomain. -/
theorem mdifferentiableOn_serreIter (k : ℤ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) :
    ∀ j, MDiff[U] (serreIter k j F) := by
  intro j z hz
  have hV : IsOpen (((↑) : ℍ → ℂ) '' U) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have h := (differentiableOn_comp_ofComplex_image hF).eventually_differentiableAt
    (hV.mem_nhds ⟨z, hz, rfl⟩)
  exact (UpperHalfPlane.mdifferentiableAt_iff.mpr
    (SerreDerivative.eventually_differentiableAt_serreIter_comp_ofComplex
      k z.im_pos h j).self_of_nhds).mdifferentiableWithinAt

/-- Expand the derivative of the first Serre iterate at a holomorphic germ. -/
theorem normalizedDerivOfComplex_serreIter_one (k : ℤ) (y : ℍ → ℂ)
    {U : Set ℍ} (hU : IsOpen U) (hy : MDiff[U] y) {z : ℍ} (hz : z ∈ U) :
    normalizedDerivOfComplex (serreIter k 1 y) z =
      normalizedDerivOfComplex (normalizedDerivOfComplex y) z -
        ((k : ℂ) * 12⁻¹) * (normalizedDerivOfComplex EisensteinSeries.E2 z * y z +
          EisensteinSeries.E2 z * normalizedDerivOfComplex y z) := by
  have hyz : MDiffAt y z := hy.mdifferentiableAt (hU.mem_nhds hz)
  have hDy : MDiffAt (normalizedDerivOfComplex y) z := by
    apply UpperHalfPlane.mdifferentiableAt_iff.mpr
    apply (SerreDerivative.analyticAt_normalizedDerivOfComplex_comp_ofComplex z.im_pos
      (Complex.analyticAt_iff_eventually_differentiableAt.mpr
        ((TauCeti.UpperHalfPlane.differentiableOn_comp_ofComplex_image
          hy).eventually_differentiableAt
          ((UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU).mem_nhds
            ⟨z, hz, rfl⟩)))).differentiableAt
  let c : ℂ := (k : ℂ) * 12⁻¹
  have hE : MDiffAt EisensteinSeries.E2 z := E2_mdifferentiable.mdifferentiableAt
  have hserre : serreIter k 1 y =
      normalizedDerivOfComplex y + (-c) • (EisensteinSeries.E2 * y) := by
    funext w
    simp only [serreIter_one, serreDerivative_apply, Pi.add_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul, c]
    ring
  rw [hserre, normalizedDerivOfComplex_add_at hDy ((hE.mul hyz).const_smul (-c)),
    normalizedDerivOfComplex_smul', Pi.smul_apply, smul_eq_mul,
    normalizedDerivOfComplex_mul_at hE hyz]
  dsimp only [c]
  ring

/-- Changing-weight Serre iteration is slash-equivariant on the inverse image of its
open holomorphy domain. -/
theorem serreIter_slash_eqOn (k : ℤ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) (γ : SL(2, ℤ)) :
    ∀ j : ℕ, Set.EqOn (serreIter k j F ∣[k + 2 * (j : ℤ)] γ)
      (serreIter k j (F ∣[k] γ)) ((fun z : ℍ ↦ γ • z) ⁻¹' U) := by
  have hcont : Continuous (fun z : ℍ ↦ γ • z) := by
    have hdet : (γ : GL (Fin 2) ℝ).val.det = 1 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]
      simp
    simpa only [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      Matrix.SpecialLinearGroup.mapGL_smul] using
      (mdifferentiable_smul (g := (γ : GL (Fin 2) ℝ))
        (by rw [Matrix.GeneralLinearGroup.val_det_apply, hdet]; norm_num)).continuous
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
          (hU.mem_nhds hz))
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
        hlocal.trans (serreDerivative_eq_of_eventuallyEq _
          (Filter.eventuallyEq_of_mem
            ((hU.preimage (hcont)).mem_nhds hz) fun w hw ↦ ih hw))

/-- One changing-weight Serre derivative preserves a local scalar character law,
raising the weight by two, including when the character is zero. -/
theorem serreIter_one_slash_eqOn_of_character (w : ℤ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) {γ : SL(2, ℤ)} (χ : ℂ)
    (h : Set.EqOn (F ∣[w] γ) (χ • F) U) :
    Set.EqOn (serreIter w 1 F ∣[w + 2] γ) (χ • serreIter w 1 F) U := by
  intro z hz
  have hslash : MDiffAt (F ∣[w] γ) z :=
    ((hF.mdifferentiableAt (hU.mem_nhds hz)).const_smul χ).congr_of_eventuallyEq
      (h.eventuallyEq_of_mem (hU.mem_nhds hz))
  have htrans : MDiffAt F (γ • z) := by
    simpa only [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      Matrix.SpecialLinearGroup.mapGL_smul] using
      (mdifferentiableAt_smul_of_slash (g := (γ : GL (Fin 2) ℝ))
        (by simpa only [ModularForm.SL_slash] using hslash))
  have hs : (serreIter w 1 F ∣[w + 2] γ) z = serreIter w 1 (F ∣[w] γ) z := by
    simpa only [serreIter_one] using serreDerivative_slash_equivariant_at (k := w) htrans
  rw [hs, serreIter_eqOn_of_eqOn w hU h 1 hz, serreIter_smul]

/-- One changing-weight Serre derivative preserves a slash equality on an open set,
raising the weight by two. -/
theorem serreIter_one_slash_eqOn_of_slash_eqOn (w : ℤ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) {γ : SL(2, ℤ)}
    (h : Set.EqOn (F ∣[w] γ) F U) :
    Set.EqOn (serreIter w 1 F ∣[w + 2] γ) (serreIter w 1 F) U := by
  simpa only [one_smul] using
    serreIter_one_slash_eqOn_of_character w hU hF 1 (by simpa only [one_smul] using h)

/-- The graded Leibniz rule for the first changing-weight iterate, localized at one point. -/
theorem serreIter_one_mul_at (ka kb : ℤ) {F G : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) (hG : MDiffAt G z) :
    serreIter (ka + kb) 1 (F * G) z =
      serreIter ka 1 F z * G z + F z * serreIter kb 1 G z := by
  simpa only [serreIter_one, Int.cast_add] using serreDerivative_mul_at (ka : ℂ) (kb : ℂ) hF hG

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
      have hadd :
          serreDerivative ((k : ℂ) + 2 * (j : ℂ)) (serreIter k j (F + G)) z =
            serreDerivative ((k : ℂ) + 2 * (j : ℂ)) (serreIter k j F) z +
              serreDerivative ((k : ℂ) + 2 * (j : ℂ)) (serreIter k j G) z := by
        calc
          _ = serreDerivative ((k : ℂ) + 2 * (j : ℂ))
              (serreIter k j F + serreIter k j G) z := by
            apply serreDerivative_eq_of_eventuallyEq
            exact Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw
          _ = _ := by
            apply serreDerivative_add_at
            · exact (mdifferentiableOn_serreIter k hU hF j).mdifferentiableAt
                (hU.mem_nhds hz)
            · exact (mdifferentiableOn_serreIter k hU hG j).mdifferentiableAt
                (hU.mem_nhds hz)
      simpa only [Pi.add_apply, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
        using hadd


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

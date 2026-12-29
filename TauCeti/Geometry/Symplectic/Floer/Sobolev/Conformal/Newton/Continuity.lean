/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Puncture
import TauCeti.Analysis.Normed.Operator.Constraint

/-!
# Solutions near a continuous family of maps, selected by a constraint, form a continuous family

Let `ρ (ds² + dt²)` be a conformal metric of bounded geometry on an open set `U ⊆ ℝ × ℝ` with finite
complement, and let `w_a` be maps on `U` depending on a parameter `a` such that the differences
`w_b - w_a` represent sections in `W^{1,p}_0(U)`, `2 < p < ∞`, tending to zero as `b → a`. The maps
`w_a` themselves need not lie in this space. Pre-glued maps, with the length of the neck as the
parameter, are the example of interest.

Near each `w_a` the Newton iteration finds solutions `w_a + ξ` of the Floer equation, and when the
linearized operator `D_{w_a}` has a kernel, a linear condition `ℓ_a ξ = 0` for which
`(D_{w_a}, ℓ_a)` is invertible singles out one of them. This file proves that the solutions so
chosen depend continuously on `a`
(`TauCeti.SymplecticForm.exists_pos_continuousOn_of_ae_floerConformal_add_of_comp_prod_eq_id`).

To compare the solutions `w_b + ξ_b` and `w_a + ξ_a`, the first is written over the base map `w_a`
as `w_a + (ξ_b + δ)`, where `δ` represents `w_b - w_a`
(`TauCeti.SymplecticForm.ae_floerConformal_add_of_ae_eq_orthonormalJet_sub`). Solutions near `w_a`
are determined by the value of `ℓ_a`
(`TauCeti.SymplecticForm.`
`one_sub_mul_norm_sub_le_mul_norm_of_ae_floerConformal_add_of_comp_prod_eq_id`), so
`‖ξ_b - ξ_a‖` is controlled by `‖ℓ_a (ξ_b - ξ_a)‖` and `‖δ‖`.

For a real parameter `R` and solutions with `ℓ_R ξ_R = 0` and `ξ_R → 0` as `R → ∞`, it is enough
that all this holds for large `R`, and then `R ↦ ξ_R` is continuous for large `R`
(`TauCeti.SymplecticForm.exists_continuousOn_Ioi_of_eventually_ae_floerConformal_add`). This is the
form in which it is applied to the solutions glued along the ends of punctured spheres.

This is the counterpart, for punctured surfaces, of the continuity of glued Floer cylinders in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.Continuity`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory Real TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- **Solutions near a continuous family of maps, selected by a constraint, form a continuous
family.** Let `ρ` be a weight of bounded geometry on an open set `U` with finite complement, let
`2 < p < ∞`, and let the Floer data satisfy the uniform bounds of
`TauCeti.SymplecticForm.`
`one_sub_mul_norm_sub_le_mul_norm_of_ae_floerConformal_add_of_comp_prod_eq_id`. For all bounds `A`
and `B` there is `r > 0` with the following property. Let `w_a`, `a ∈ I`, be maps differentiable on
`U` with `ρ^(-1/2) ‖∂t w_a‖ ≤ B` such that `w_b - w_a` represents an element of `W^{1,p}_0(U)` that
tends to zero as `b → a` in `I`. Let `ℓ_a` be bounded linear maps on `W^{1,p}_0(U)`, continuous in
`a ∈ I` in the operator norm, such that `(D_{w_a}, ℓ_a)` has a left inverse of norm at most `A`. If
`w_a + ξ_a` solves the Floer equation in jet form, with `‖ξ_a‖ ≤ r`, and the values `ℓ_a ξ_a` are
continuous in `a ∈ I`, for instance zero, then `a ↦ ξ_a` is continuous on `I` into
`W^{1,p}_0(U)`. -/
theorem exists_pos_continuousOn_of_ae_floerConformal_add_of_comp_prod_eq_id
    {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    {C : ℝ} {K L M N : ℝ≥0} (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) (A : ℝ≥0) (B : ℝ) :
    ∃ r > 0, ∀ (I : Set P) (w : P → ℝ × ℝ → V) (ℓ : P → W1p V U ρ p →L[ℝ] F)
      (ξ : P → W1p V U ρ p),
      (∀ a ∈ I, DifferentiableOn ℝ (w a) U) →
      (∀ a ∈ I, ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ (w a) z (0, 1)‖ ≤ B) →
      (∀ a ∈ I, ∃ δ : P → W1p V U ρ p, Tendsto δ (𝓝[I] a) (𝓝 0) ∧
        ∀ᶠ b in 𝓝[I] a, (δ b : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
          orthonormalJet ρ (w b - w a)) →
      ContinuousOn ℓ I →
      (∀ a ∈ I, ∃ S : Lp V p (areaMeasure U ρ) × F →L[ℝ] W1p V U ρ p,
        S.comp ((ω.floerConformalW1pOperator U ρ p J Ks Kt (w a)).prod (ℓ a)) =
          ContinuousLinearMap.id ℝ _ ∧ ‖S‖ ≤ A) →
      (∀ a ∈ I, ‖ξ a‖ ≤ r) →
      (∀ a ∈ I, ∀ᵐ z ∂areaMeasure U ρ,
        (√(ρ z))⁻¹ • fderiv ℝ (w a) z (1, 0) +
            ((ξ a : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w a z + continuousValue p hρ (ξ a) z)
            ((√(ρ z))⁻¹ • fderiv ℝ (w a) z (0, 1) +
              ((ξ a : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w a z + continuousValue p hρ (ξ a) z) = 0) →
      ContinuousOn (fun a ↦ ℓ a (ξ a)) I → ContinuousOn ξ I := by
  set Λ := ‖continuousValue (V := V) p hρ‖ * (2 * K + M * max B 0 + N)
  have : 0 ≤ Λ := by positivity
  obtain ⟨r, hr0, hr⟩ := exists_pos_mul_lt one_pos (4 * A * Λ)
  have hAr : 2 * (A * (Λ * (r + r))) ≤ 1 := by linarith
  refine ⟨r, hr0, fun I w ℓ ξ hw hwB hδ hℓ hS hξr hξ hℓξ ↦ ?_⟩
  choose! δ hδ0 hδw using hδ
  -- Near `a` the section `δ a b` is small and represents `w_b - w_a`; elsewhere no bound is needed.
  classical
  refine continuousOn_of_norm_sub_le (a := 2 * A)
    (g := fun a b ↦ if ‖δ a b‖ ≤ r ∧
        (δ a b : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
          orthonormalJet ρ (w b - w a)
      then (1 + 2 * A * ‖ℓ a‖) * ‖δ a b‖ else ‖ξ b - ξ a‖) hℓ hℓξ (fun a ha ↦ ?_)
    fun b hb a ha ↦ ?_
  · have h0 : Tendsto (fun b ↦ ‖δ a b‖) (𝓝[I] a) (𝓝 0) := by simpa using (hδ0 a ha).norm
    have h1 := h0.const_mul (1 + 2 * A * ‖ℓ a‖)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [h0.eventually_le_const hr0, hδw a ha] with b hb hb'
    rw [ite_eq_left ⟨hb, hb'⟩]
  split_ifs with hgood
  · obtain ⟨S, hS, hSA⟩ := hS a ha
    have hd {c : P} (hc : c ∈ I) (z) (hz : z ∈ U) : DifferentiableAt ℝ (w c) z :=
      (hw c hc).differentiableAt (hρ.isWeight.isOpen.mem_nhds hz)
    have hm : AEStronglyMeasurable (w a) (areaMeasure U ρ) :=
      ((hw a ha).continuousOn.aestronglyMeasurable hρ.isWeight.isOpen.measurableSet).mono_ac
        areaMeasure_absolutelyContinuous
    have h := one_sub_mul_norm_sub_le_mul_norm_of_ae_floerConformal_add_of_comp_prod_eq_id hρ hU hp
      hpt hJc hGc hJ'c hG'c hm (hwB a ha) hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hS
      ((norm_add_le (ξ b) (δ a b)).trans (add_le_add (hξr b hb) hgood.1))
      ((hξr a ha).trans (by linarith))
      (ae_floerConformal_add_of_ae_eq_orthonormalJet_sub hρ hp hpt (hd hb) (hd ha) hgood.2
        (hξ b hb)) (hξ a ha)
    rw [add_sub_right_comm, mul_assoc ‖S‖] at h
    linarith [norm_le_of_one_sub_mul_norm_add_le A.coe_nonneg (by positivity) hSA hAr h]
  · have : 0 ≤ 2 * A * ‖ℓ a (ξ b - ξ a)‖ := by positivity
    linarith

/-- **Small solutions near a family of maps with a real parameter form a continuous family for large
parameters.** Let `ρ`, `U`, `p` and the Floer data be as in `TauCeti.SymplecticForm.`
`exists_pos_continuousOn_of_ae_floerConformal_add_of_comp_prod_eq_id`. Let `w_R`, `R ∈ ℝ`, be maps
such that for all large `R` they are differentiable on `U` with `ρ^(-1/2) ‖∂t w_R‖ ≤ B`, and
`w_b - w_R` represents an element of `W^{1,p}_0(U)` that tends to zero as `b → R`. Let `ℓ_R` be
bounded linear maps on `W^{1,p}_0(U)`, continuous in the operator norm at every large `R`, such that
`(D_{w_R}, ℓ_R)` has a left inverse of norm at most `A`.

If `ξ_R ∈ W^{1,p}_0(U)` tend to zero as `R → ∞`, and for large `R` satisfy `ℓ_R ξ_R = 0` and
`w_R + ξ_R` solves the Floer equation in jet form, then `R ↦ ξ_R` is continuous into `W^{1,p}_0(U)`
for large `R`. Pre-glued maps, with half the length of the neck as the parameter, are the example of
interest. -/
theorem exists_continuousOn_Ioi_of_eventually_ae_floerConformal_add
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    {C : ℝ} {K L M N : ℝ≥0} (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {w : ℝ → ℝ × ℝ → V} {ℓ : ℝ → W1p V U ρ p →L[ℝ] F} {A B : ℝ}
    (hw : ∀ᶠ R in atTop, DifferentiableOn ℝ (w R) U)
    (hB : ∀ᶠ R in atTop, ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B)
    (hδ : ∀ᶠ R in atTop, ∃ δ : ℝ → W1p V U ρ p, Tendsto δ (𝓝 R) (𝓝 0) ∧
      ∀ᶠ b in 𝓝 R, (δ b : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
        orthonormalJet ρ (w b - w R))
    (hℓ : ∀ᶠ R in atTop, ContinuousAt ℓ R)
    (hA : ∀ᶠ R in atTop, ∃ S : Lp V p (areaMeasure U ρ) × F →L[ℝ] W1p V U ρ p,
      S.comp ((ω.floerConformalW1pOperator U ρ p J Ks Kt (w R)).prod (ℓ R)) =
        ContinuousLinearMap.id ℝ _ ∧ ‖S‖ ≤ A)
    {ξ : ℝ → W1p V U ρ p} (hξ : Tendsto ξ atTop (𝓝 0)) (hℓξ : ∀ᶠ R in atTop, ℓ R (ξ R) = 0)
    (hξF : ∀ᶠ R in atTop, ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
          ((ξ R : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
        J z (w R z + continuousValue p hρ (ξ R) z)
          ((√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
            ((ξ R : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
      ω.floerConformalZerothOrder ρ J Ks Kt z (w R z + continuousValue p hρ (ξ R) z) = 0) :
    ∃ R₀, ContinuousOn ξ (Ioi R₀) := by
  obtain ⟨r, hr, hcont⟩ :=
    exists_pos_continuousOn_of_ae_floerConformal_add_of_comp_prod_eq_id (P := ℝ) (F := F)
      hρ hU hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt A.toNNReal B
  -- Beyond some `R₀` all the bounds hold and `ξ_R` is small.
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hw.and (hB.and (hδ.and (hℓ.and (hA.and (hℓξ.and
    (hξF.and (hξ.norm.eventually_le_const (by simpa using hr)))))))))
  refine ⟨R₀, hcont (Ioi R₀) w ℓ ξ (fun R hR ↦ (hR₀ R (le_of_lt hR)).1)
    (fun R hR ↦ (hR₀ R (le_of_lt hR)).2.1) (fun R hR ↦ ?_) (fun R hR ↦ ?_) (fun R hR ↦ ?_)
    (fun R hR ↦ ?_) (fun R hR ↦ ?_) ((continuousOn_const (c := 0)).congr fun R hR ↦ ?_)⟩ <;>
    obtain ⟨-, -, ⟨δ, hδ0, hδw⟩, hℓ, hS, hl, hF, hr⟩ := hR₀ R (le_of_lt hR)
  · exact ⟨δ, hδ0.mono_left nhdsWithin_le_nhds, nhdsWithin_le_nhds hδw⟩
  · exact hℓ.continuousWithinAt
  · exact hS.imp fun S hS ↦ ⟨hS.1, hS.2.trans (Real.le_coe_toNNReal A)⟩
  · exact hr
  · exact hF
  · exact hl

end TauCeti.SymplecticForm

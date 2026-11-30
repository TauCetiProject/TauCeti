/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.Integrated.Basic
public import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Group convolution and adjoint identities for vector-valued integrated forms

This file builds on `TauCeti.Analysis.CStarAlgebra.Representation.Integrated.Basic` to prove the
group-specific identities for `NonUnitalStarAlgHom.integratedOperator`:

* `NonUnitalStarAlgHom.integratedOperator_eq_mul`: on a topological group with `[MeasurableMul G]`
  and a left-invariant measure finite on compact sets, compact-support Fubini and left-translation
  invariance turn a convolution-type integral `h s = ∫ r, F r (r⁻¹ * s) ∂μ` satisfying
  `π (f r) * U r * (π (g t) * U t) = π (F r t) * U (r * t)` into the operator product of the
  integrated forms of `f` and `g`, without σ-finiteness.
* `NonUnitalStarAlgHom.integratedOperator_eq_star`: on a locally compact topological group with a
  left-invariant Borel measure finite on compact sets, an almost-everywhere modular-weighted adjoint
  identity
  `∀ᵐ s ∂μ, π (g s) * U s = ((Measure.modularCharacter s : ℝ) : ℂ) • star (π (f s⁻¹) * U s⁻¹)`
  turns `π.integratedOperator U hU hbdd μ g` into the adjoint of
  `π.integratedOperator U hU hbdd μ f`.

## References

* Dana Williams, *Crossed Products of C*-Algebras*, Chapter 2.
-/

public section

noncomputable section

open MeasureTheory
open scoped CompactlySupported InnerProductSpace CStarAlgebra

namespace NonUnitalStarAlgHom

section Group

variable {G A H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {U : G → H →L[ℂ] H}

/-- On a topological group with a left-invariant measure finite on compacts, if `h : C_c(G, A)` is
given pointwise by `h s = ∫ r, F r (r⁻¹ * s) ∂μ` for a jointly continuous compactly supported
kernel `F : G → G → A` satisfying `π (f r) * U r * (π (g t) * U t) = π (F r t) * U (r * t)`, then
`π.integratedOperator U hU hbdd μ h` is the operator product of the integrated forms of `f` and `g`.
Compact-support Fubini exchanges the integrals without assuming σ-finiteness. -/
theorem integratedOperator_eq_mul (hU : ∀ v : H, Continuous fun g => U g v)
    (hbdd : ∃ C, ∀ g, ‖U g‖ ≤ C) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] {f g h : C_c(G, A)} {F : G → G → A}
    (hF_cont : Continuous (Function.uncurry F))
    (hF_supp : HasCompactSupport (Function.uncurry F))
    (hh : ∀ s, h s = ∫ r, F r (r⁻¹ * s) ∂μ)
    (hmul : ∀ r t, π (f r) * U r * (π (g t) * U t) = π (F r t) * U (r * t)) :
    π.integratedOperator U hU hbdd μ h =
      π.integratedOperator U hU hbdd μ f * π.integratedOperator U hU hbdd μ g := by
  ext v
  have hF_int (s : G) : Integrable (fun r => F r (r⁻¹ * s)) μ :=
    (hF_cont.comp (continuous_id.prodMk
      (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
      ((hF_supp.image continuous_fst).closure_of_subset fun r hr =>
        ⟨(r, r⁻¹ * s), subset_tsupport _ hr, rfl⟩)
  -- The integrand on `G × G` obtained by expanding `h s` inside the Hilbert-space integral.
  set Ψ : G → G → H := fun s r => π (F r (r⁻¹ * s)) (U s v)
  have hcont : Continuous (Function.uncurry Ψ) :=
    ((map_continuous π).comp (hF_cont.comp
      (continuous_snd.prodMk (continuous_snd.inv.mul continuous_fst)))).clm_apply
      ((hU v).comp continuous_fst)
  have hsupp : HasCompactSupport (Function.uncurry Ψ) :=
    (hF_supp.image ((continuous_fst.mul continuous_snd).prodMk
      continuous_fst)).closure_of_subset fun p hp =>
        ⟨(p.2, p.2⁻¹ * p.1), subset_tsupport _ fun h0 => hp <| by
          simp only [Function.uncurry_apply_pair] at h0
          simp [Function.uncurry, Ψ, h0],
          Prod.ext (mul_inv_cancel_left p.2 p.1) rfl⟩
  calc π.integratedOperator U hU hbdd μ h v
      = ∫ s, ∫ r, Ψ s r ∂μ ∂μ := by
        rw [integratedOperator_apply]
        congr 1 with s
        rw [hh s, ← π.integral_apply_apply (hF_int s)]
    _ = ∫ r, ∫ s, Ψ s r ∂μ ∂μ := integral_integral_swap_of_hasCompactSupport hcont hsupp
    _ = ∫ r, (π (f r) * U r) (π.integratedOperator U hU hbdd μ g v) ∂μ := by
        congr 1 with r
        -- Substitute `s ↦ r * t`, then use `hmul` to pull `π (f r) * U r` out of the integral.
        rw [← integral_mul_left_eq_self (Ψ · r) r, integratedOperator_apply,
          ← ContinuousLinearMap.integral_comp_comm _ (π.integrable_integrand hU μ g v)]
        congr 1 with t
        simpa [Ψ, inv_mul_cancel_left, mul_apply_eq_comp] using congr($((hmul r t).symm) v)
    _ = (π.integratedOperator U hU hbdd μ f * π.integratedOperator U hU hbdd μ g) v := by
        simp [integratedOperator_apply]

end Group

section GroupStar

variable {G A H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {U : G → H →L[ℂ] H}

/-- On a locally compact topological group with a left-invariant Borel measure finite on compacts,
if `f g : C_c(G, A)` satisfy the almost-everywhere modular-weighted adjoint identity
`∀ᵐ s ∂μ, π (g s) * U s = ((Measure.modularCharacter s : ℝ) : ℂ) • star (π (f s⁻¹) * U s⁻¹)`,
then `π.integratedOperator U hU hbdd μ g` is the adjoint of `π.integratedOperator U hU hbdd μ f`.
-/
theorem integratedOperator_eq_star (hU : ∀ v : H, Continuous fun g => U g v)
    (hbdd : ∃ C, ∀ g, ‖U g‖ ≤ C) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] {f g : C_c(G, A)}
    (hstar : ∀ᵐ s ∂μ, π (g s) * U s =
      ((Measure.modularCharacter s : ℝ) : ℂ) • star (π (f s⁻¹) * U s⁻¹)) :
    π.integratedOperator U hU hbdd μ g = star (π.integratedOperator U hU hbdd μ f) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_
  rw [← inner_conj_symm _ w, π.inner_integratedOperator_apply hU hbdd μ g,
    π.inner_integratedOperator_apply hU hbdd μ f, ← integral_conj]
  calc
    (∫ s, starRingEnd ℂ ⟪w, π (g s) (U s v)⟫_ℂ ∂μ) =
        ∫ s, (Measure.modularCharacter s : ℝ) • ⟪v, π (f s⁻¹) (U s⁻¹ w)⟫_ℂ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hstar] with s hs
      have hgv : π (g s) (U s v) =
          (Measure.modularCharacter s : ℝ) •
            ContinuousLinearMap.adjoint (π (f s⁻¹) * U s⁻¹) v := by
        simpa only [mul_apply_eq_comp, smul_apply, ContinuousLinearMap.star_eq_adjoint,
          ← Complex.coe_smul] using congrArg (fun T => T v) hs
      simp only [inner_conj_symm, hgv, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
        ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp]
    _ = ∫ s, ⟪v, π (f s) (U s w)⟫_ℂ ∂μ :=
      TauCeti.integral_modularCharacter_smul_inv_eq_self (μ := μ)
        (continuous_const.inner (π.continuous_integrand hU f w))
        ((π.hasCompactSupport_integrand U f w).comp_left (inner_zero_right v))

end GroupStar

end NonUnitalStarAlgHom

/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Group.LocalCompactness
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Commutativity of L¹ convolution on an abelian group

The scalar L¹ convolution `Lp.convolutionL` is commutative when the group is abelian.
For a locally finite left-invariant Borel measure inner regular on sets of finite measure,
a nontrivial L¹ space already forces local compactness. We can then compare the integrals on
continuous functions of compact support and pass to L¹ by density.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal

variable {G 𝕜 : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [RCLike 𝕜]

/-- Convolution is commutative on abelian groups. It suffices to check compactly supported
continuous representatives, where inversion preserves the integral. -/
theorem MeasureTheory.Lp.convolutionL_comm (f g : Lp 𝕜 1 μ) :
    Lp.convolutionL μ 1 ENNReal.one_ne_top f g =
      Lp.convolutionL μ 1 ENNReal.one_ne_top g f := by
  rcases subsingleton_or_nontrivial (Lp 𝕜 1 μ) with _ | ht
  · exact Subsingleton.elim _ _
  obtain ⟨S, hS, hS₀, hSfin⟩ := ((nontrivial_Lp_iff ENNReal.one_ne_top).mp ht).2
  obtain ⟨K, -, hK, hK₀⟩ := hS.exists_lt_isCompact_of_ne_top hSfin (pos_iff_ne_zero.mpr hS₀)
  have := hK.locallyCompactSpace_of_measure_ne_zero_of_group_of_isLocallyFiniteMeasure hK₀.ne'
  have hc := (Lp.convolutionL (𝕜 := 𝕜) (E := 𝕜) μ 1 ENNReal.one_ne_top).continuous₂
  have hd := Lp.dense_setOf_continuous_hasCompactSupport (E := 𝕜) (μ := μ) ENNReal.one_ne_top
  refine congrFun (Continuous.ext_on (hd.prod hd) hc (hc.comp continuous_swap) ?_) (f, g)
  rintro ⟨u, v⟩ ⟨⟨a, hac, has, hu⟩, ⟨b, hbc, hbs, hv⟩⟩
  obtain rfl : u = _ :=
    Lp.ext (hu.trans (hac.integrable_of_hasCompactSupport (μ := μ) has).coeFn_toL1.symm)
  obtain rfl : v = _ :=
    Lp.ext (hv.trans (hbc.integrable_of_hasCompactSupport (μ := μ) hbs).coeFn_toL1.symm)
  apply Lp.ext
  refine (Lp.convolutionL_toL1_ae_eq hac has hbc hbs).trans
    (Filter.EventuallyEq.trans ?_ (Lp.convolutionL_toL1_ae_eq hbc hbs hac has).symm)
  filter_upwards with x
  let F := fun y ↦ b y * a (y⁻¹ * x)
  have hF : Continuous F := hbc.mul (hac.comp (continuous_inv.mul continuous_const))
  have hmod := Measure.modularCharacter_eq_one_of_isMulRightInvariant (Measure.haar (G := G))
  have hinv := integral_inv_eq_integral_modularCharacter_smul (μ := μ) hF hbs.mul_right
  simp only [hmod, one_apply, NNReal.coe_one, one_smul] at hinv
  refine Eq.trans ?_ hinv
  rw [← integral_mul_right_eq_self (μ := μ) (fun y ↦ F y⁻¹) x⁻¹]
  simp [F, smul_eq_mul, mul_comm]

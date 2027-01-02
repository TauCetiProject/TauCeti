/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.RepresentationTheory.Automorphic.EquivariantKernel
public import TauCeti.RepresentationTheory.Continuous.Integrated.Trace
public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.RightTranslation
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace
import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.DiscreteDecomposition

/-!
# The trace of a test function on `L²(H \ G, ω)`

Let `H` be a closed subgroup of a second countable locally compact Hausdorff group `G` with `H \ G`
compact, and let `ω` be a continuous unitary character of `H`. Let `ρ` be a right invariant measure
on `H \ G`, and let `R` be the representation of `G` by right translation on the space
`L²(H \ G, ω; ρ)` of functions `u` with `u (h x) = ω h * u x` that are square integrable over
`H \ G`. For `f` continuous of compact support, `R(f) = ∫ g, f g • R(g)` is given by the kernel
`K_f (x, y) = ∫ h : H, ω h * f (x⁻¹ * h * y)` (`Subgroup.equivariantKernel`):

`(R(f) u) (x) = ∫_{H \ G} K_f (x, y) * u y dy`.

This file deduces that `R(f)` is Hilbert–Schmidt, and that for a convolution `f = f₁ ⋆ f₂` it is
trace class, with trace the integral of `K_f (x, x)` over `H \ G`. If `L²(H \ G, ω; ρ)` is the
Hilbert sum of closed invariant subspaces, the sum of the traces of `f` on these is therefore the
integral of `K_f` over the diagonal. This is the step of the trace formula that precedes the
expansion of the diagonal integral into orbital integrals.

The case of a division algebra `D` over a number field is `G = D(𝔸)ˣ` and `H = Dˣ 𝔸ˣ`, where `ω`
comes from a character of the idele class group. Then `L²(H \ G, ω; ρ)` is the space
`TauCeti.GlobalNumberFields.UnitsCentralCharacterL2` of automorphic forms with a fixed central
character. For `H` discrete and `ω` trivial, see
`TauCeti/RepresentationTheory/Automorphic/TraceFormula/Compact.lean`.

## Main results

* `TauCeti.EquivariantL2.integral_smul_eq_integral_equivariantKernel_mul`: `R(f)` is given by the
  kernel. Here `H \ G` need not be compact.
* `TauCeti.EquivariantL2.integratedOperatorCc_rightTranslation_mem_hilbertSchmidt`: `R(f)` is
  Hilbert–Schmidt.
* `TauCeti.EquivariantL2.integratedOperatorCc_rightTranslation_mem_traceClass`: `R(f₁ ⋆ f₂)` is
  trace class.
* `TauCeti.EquivariantL2.trace_integratedOperatorCc_rightTranslation`: its trace is the integral of
  the kernel over the diagonal.
* `TauCeti.EquivariantL2.hasSum_trace_subrepresentation_rightTranslation`: the diagonal integral as
  the sum of the traces on the constituents.

## Implementation notes

The functions in `L²(H \ G, ω; ρ)` and the kernel live on `G`, not on `H \ G`. So we choose a finite
measure `m` on `G` with image `ρ`, and the isometric embedding `J = TauCeti.EquivariantL2.toLp` of
`L²(H \ G, ω; ρ)` into `L²(G, m)`. If `T` is the integral operator of `K_f` on `L²(G, m)`, then
`J R(f) = T J`, and `T J J† = T` because `y ↦ conj (K_f (x, y))` lies in the image of `J`. Hence
traces can be computed for operators on `L²(G, m)`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16.
* J. Arthur, *An introduction to the trace formula*, in: Harmonic analysis, the trace formula, and
  Shimura varieties, Clay Math. Proc. 4 (2005), §1.
-/

public section

open ContRepresentation MeasureTheory Measure MulAction Set Function TauCeti
open scoped CompactlySupported ComplexConjugate InnerProductSpace

namespace TauCeti.EquivariantL2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
  [IsClosed (H : Set G)] {ω : H →* unitary ℂ} {ρ : Measure (orbitRel.Quotient H G)}
  [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ]
  {η : Measure H} [IsFiniteMeasureOnCompacts η] [η.IsMulRightInvariant]
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]

/-- **`R(f)` is given by the kernel of `f`.** Let `μ` be the left invariant measure on `G` with
`∫_G = ∫_{H \ G} ∫_H`. For `f` continuous of compact support and `u` square integrable modulo `H`
with character `ω`, the integral `∫ g, f g * u (x * g) ∂μ` is, for every `x`, the integral over
`H \ G` of `K_f (x, y) * u y`. -/
theorem integral_smul_eq_integral_equivariantKernel_mul [IsFiniteMeasureOnCompacts ρ]
    (hμ : η.orbitUnfold ρ = μ) (f : C_c(G, ℂ)) {u : G → ℂ} (hu : IsEquivariantL2 ω ρ u) (x : G) :
    ∫ g, f g • u (x * g) ∂μ =
      ∫ q : orbitRel.Quotient H G, Subgroup.equivariantKernel ω η f x q.out * u q.out ∂ρ := by
  have : LocallyCompactSpace H := IsClosed.locallyCompactSpace (s := (H : Set G)) inferInstance
  refine Subgroup.integral_smul_eq_integral_equivariantKernel_smul hμ
    (fun h y ↦ by simpa only [Subgroup.smul_def, smul_eq_mul] using hu.map_smul h y) x ?_
  obtain rfl | _ := eq_zero_or_neZero μ
  · exact integrable_zero_measure
  have : NeZero ρ := ⟨fun h ↦ NeZero.ne μ (by rw [← hμ, h, orbitUnfold_zero])⟩
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_regular
  have : μ.IsHaarMeasure := { }
  exact (hu.locallyIntegrable μ).integrable_smul_left_of_hasCompactSupport
    (f.continuous.comp (continuous_const_mul x⁻¹))
    (f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft x⁻¹))

variable [CompactSpace (orbitRel.Quotient H G)]

/-! ### The operator of the kernel on `L²(G, m)` -/

section Kernel

variable {m : Measure G} [IsFiniteMeasure m] [η.IsMulLeftInvariant]

omit [T2Space G] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] in
private theorem memLp_equivariantKernel (hω : Continuous ω) (f : C_c(G, ℂ)) :
    MemLp (uncurry (Subgroup.equivariantKernel ω η f)) 2 (m.prod m) := by
  obtain ⟨C, hC⟩ := Subgroup.exists_norm_equivariantKernel_le (η := η) hω f.continuous
    f.hasCompactSupport
  exact .of_bound (Subgroup.continuous_equivariantKernel hω f.continuous
    f.hasCompactSupport).aestronglyMeasurable C (.of_forall fun p ↦ hC p.1 p.2)

/-- The integral operator of the kernel of `f` on `L²(G, m)`, for a finite measure `m` on `G`. -/
private noncomputable def kernelOperator (m : Measure G) [IsFiniteMeasure m] (hω : Continuous ω)
    (η : Measure H) [IsFiniteMeasureOnCompacts η] [η.IsMulLeftInvariant] [η.IsMulRightInvariant]
    (f : C_c(G, ℂ)) : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m :=
  integralOperatorL2 m m (memLp_equivariantKernel (η := η) hω f).toLp

omit [T2Space G] in
private theorem coeFn_kernelOperator (hω : Continuous ω) (f : C_c(G, ℂ)) (v : Lp ℂ 2 m) :
    kernelOperator m hω η f v =ᵐ[m] fun x ↦ ∫ y, Subgroup.equivariantKernel ω η f x y * v y ∂m :=
  coeFn_integralOperatorL2_toLp (memLp_equivariantKernel hω f) v

variable [IsFiniteMeasureOnCompacts ρ]

/-- The embedding `J` into `L²(G, m)` intertwines `R(f)` with the operator of the kernel of `f`. -/
private theorem toLp_comp_integratedOperatorCc
    (hm : MeasurePreserving (Quotient.mk (orbitRel H G)) m ρ) (hω : Continuous ω)
    (hμ : η.orbitUnfold ρ = μ) (f : C_c(G, ℂ)) :
    (toLp hm).toContinuousLinearMap ∘L integratedOperatorCc (rightTranslation G ℂ ω ρ)
        continuous_rightTranslation_apply_of_isClosed μ f =
      kernelOperator m hω η f ∘L (toLp hm).toContinuousLinearMap := by
  ext1 u
  induction u using induction_on with | h u hu => ?_
  rw [ContinuousLinearMap.comp_apply, integratedOperatorCc_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, toLp_toEquivariantL2]
  refine Lp.ext ?_
  filter_upwards [coeFn_toLp_integral_smul_rightTranslation (μ := μ) hm f.continuous
    f.hasCompactSupport hu, coeFn_kernelOperator (η := η) hω f (hu.memLp hm).toLp] with x h₁ h₂
  have hK : Continuous (Subgroup.equivariantKernel ω η f x) :=
    (Subgroup.continuous_equivariantKernel hω f.continuous f.hasCompactSupport).comp
      (.prodMk_right x)
  refine h₁.trans ?_
  rw [h₂]
  refine (integral_smul_eq_integral_equivariantKernel_mul hμ f hu x).trans ?_
  rw [hm.integral_smul_out_eq (f := fun y ↦ Subgroup.equivariantKernel ω η f x y * u y)
      (hK.stronglyMeasurable.mul hu.stronglyMeasurable) fun h y ↦ ?_]
  · exact integral_congr_ae ((hu.memLp hm).coeFn_toLp.mono fun y hy ↦ by simp only [hy])
  · exact Subgroup.equivariantKernel_mul_right_mul
      (fun h y ↦ by simpa only [Subgroup.smul_def, smul_eq_mul] using hu.map_smul h y) h x y

omit [T2Space G] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] in
/-- The operator `T` of the kernel satisfies `T J J† = T`, since `y ↦ conj (K_f (x, y))` transforms
under `ω` for every `x`. -/
private theorem kernelOperator_comp_toLp_comp_adjoint
    (hm : MeasurePreserving (Quotient.mk (orbitRel H G)) m ρ) (hω : Continuous ω)
    (f : C_c(G, ℂ)) :
    kernelOperator m hω η f ∘L (toLp (ω := ω) (E := ℂ) hm).toContinuousLinearMap ∘L
        (toLp (ω := ω) (E := ℂ) hm).toContinuousLinearMap.adjoint = kernelOperator m hω η f := by
  set J := (toLp (ω := ω) (E := ℂ) hm).toContinuousLinearMap with hJ
  ext1 v
  refine Lp.ext ?_
  filter_upwards [coeFn_kernelOperator (η := η) hω f v,
    coeFn_kernelOperator (η := η) hω f (J (J.adjoint v))] with x h₁ h₂
  refine h₂.trans (.trans ?_ h₁.symm)
  obtain ⟨C, hC⟩ := Subgroup.exists_norm_equivariantKernel_le (η := η) hω f.continuous
    f.hasCompactSupport
  have hK : Continuous fun y ↦ conj (Subgroup.equivariantKernel ω η f x y) :=
    Complex.continuous_conj.comp ((Subgroup.continuous_equivariantKernel hω f.continuous
      f.hasCompactSupport).comp (.prodMk_right x))
  have hk : IsEquivariantL2 ω ρ fun y ↦ conj (Subgroup.equivariantKernel ω η f x y) :=
    .of_norm_le hK.stronglyMeasurable (fun h y ↦ by
      rw [Subgroup.smul_def, smul_eq_mul, Subgroup.equivariantKernel_mul_right, map_mul,
        RCLike.conj_conj, smul_eq_mul]) (memLp_const C)
      (.of_forall fun q ↦ (RCLike.norm_conj _).trans_le (hC x q.out))
  have key (w : Lp ℂ 2 m) : ∫ y, Subgroup.equivariantKernel ω η f x y * w y ∂m =
      ⟪J hk.toEquivariantL2, w⟫_ℂ := by
    rw [hJ, LinearIsometry.coe_toContinuousLinearMap, toLp_toEquivariantL2, L2.inner_def]
    refine integral_congr_ae ((hk.memLp hm).coeFn_toLp.mono fun y hy ↦ ?_)
    simp only [hy, RCLike.inner_apply, RCLike.conj_conj, mul_comm]
  rw [key, key, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
    LinearIsometry.adjoint_comp_self, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_inner_right]

omit [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] [IsFiniteMeasureOnCompacts ρ] in
/-- For `f = f₁ ⋆ f₂` the trace of the product of the operators of the kernels of `f₁` and `f₂` is
the integral of the kernel of `f` over the diagonal. -/
private theorem trace_kernelOperator_comp_kernelOperator
    (hm : MeasurePreserving (Quotient.mk (orbitRel H G)) m ρ) (hω : Continuous ω)
    (hμ : η.orbitUnfold ρ = μ) {f f₁ f₂ : C_c(G, ℂ)} (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g) :
    (kernelOperator m hω η f₁ ∘L kernelOperator m hω η f₂).trace =
      ∫ x, Subgroup.equivariantKernel ω η f x x ∂m := by
  have hcont (f : C_c(G, ℂ)) : Continuous (uncurry (Subgroup.equivariantKernel ω η f)) :=
    Subgroup.continuous_equivariantKernel hω f.continuous f.hasCompactSupport
  refine trace_integralOperatorL2_comp_eq_integral_diag _ _
    (K := uncurry (Subgroup.equivariantKernel ω η f)) ?_
  filter_upwards [ae_ae_of_ae_prod (memLp_equivariantKernel (m := m) (η := η) hω f₁).coeFn_toLp,
    ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
      (memLp_equivariantKernel (m := m) (η := η) hω f₂).coeFn_toLp)] with x h₁ h₂
  rw [uncurry_apply_pair, funext hf, Subgroup.equivariantKernel_mconvolution hμ hω
    (map_continuous f₁) f₁.hasCompactSupport (map_continuous f₂) f₂.hasCompactSupport,
    hm.integral_smul_out_eq (f := fun y ↦ Subgroup.equivariantKernel ω η f₁ x y *
      Subgroup.equivariantKernel ω η f₂ y x)
      (((hcont f₁).comp (.prodMk_right x)).mul
        ((hcont f₂).comp (.prodMk_left x))).stronglyMeasurable fun h y ↦ ?_]
  · refine integral_congr_ae ?_
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    simp only [comp_apply, Prod.swap_prod_mk] at hy₂
    rw [hy₁, hy₂, uncurry_apply_pair, uncurry_apply_pair]
  · exact Subgroup.equivariantKernel_mul_right_mul
      (u := fun y ↦ Subgroup.equivariantKernel ω η f₂ y x)
      (fun h y ↦ Subgroup.equivariantKernel_mul_left h y x) h x y

end Kernel

/-! ### The trace -/

variable [IsFiniteMeasureOnCompacts ρ] {f f₁ f₂ : C_c(G, ℂ)}

omit [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ]
  [CompactSpace (orbitRel.Quotient H G)] [IsFiniteMeasureOnCompacts ρ] in
/-- The measure on `H` is left invariant, because it is right invariant and the nonzero measure on
`G` is left invariant. -/
private theorem isMulLeftInvariant_of_orbitUnfold_eq [NeZero ρ] (hμ : η.orbitUnfold ρ = μ) :
    η.IsMulLeftInvariant := by
  have : LocallyCompactSpace H := IsClosed.locallyCompactSpace (s := (H : Set G)) inferInstance
  subst hμ
  exact isMulLeftInvariant_of_smulInvariantMeasure_orbitUnfold ρ

/-- For `H \ G` compact and `f` continuous of compact support, the operator `R(f)` on
`L²(H \ G, ω; ρ)` is Hilbert–Schmidt. -/
theorem integratedOperatorCc_rightTranslation_mem_hilbertSchmidt (hω : Continuous ω)
    (hμ : η.orbitUnfold ρ = μ) (f : C_c(G, ℂ)) :
    integratedOperatorCc (rightTranslation G ℂ ω ρ) continuous_rightTranslation_apply_of_isClosed
      μ f ∈ ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge (EquivariantL2 ω ρ ℂ)
        (EquivariantL2 ω ρ ℂ)).finiteSubmodule := by
  obtain rfl | _ := eq_zero_or_neZero ρ
  · rw [Subsingleton.elim (integratedOperatorCc _ _ _ _) 0]
    exact zero_mem _
  have := isMulLeftInvariant_of_orbitUnfold_eq hμ
  obtain ⟨m, _, hm⟩ := H.exists_isFiniteMeasure_measurePreserving_quotient_mk ρ
  rw [← ContinuousLinearMap.id_comp (integratedOperatorCc _ _ _ _), ← ContinuousLinearMap.one_def,
    ← (toLp hm).adjoint_comp_self, ContinuousLinearMap.comp_assoc,
    toLp_comp_integratedOperatorCc hm hω hμ]
  exact OperatorIdealFamily.comp_left_mem_finiteSubmodule _
    (OperatorIdealFamily.comp_right_mem_finiteSubmodule
      (integralOperatorL2_mem_finiteSubmodule_hilbertSchmidt _) _)

/-- For `H \ G` compact and `f = f₁ ⋆ f₂` with `f₁`, `f₂` continuous of compact support, the
operator `R(f)` on `L²(H \ G, ω; ρ)` is trace class. -/
theorem integratedOperatorCc_rightTranslation_mem_traceClass (hω : Continuous ω)
    (hμ : η.orbitUnfold ρ = μ) (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g) :
    integratedOperatorCc (rightTranslation G ℂ ω ρ) continuous_rightTranslation_apply_of_isClosed
      μ f ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge (EquivariantL2 ω ρ ℂ)
        (EquivariantL2 ω ρ ℂ)).finiteSubmodule := by
  rw [integratedOperatorCc_eq_comp_of_mconvolution _ _ μ hf]
  exact OperatorIdealFamily.comp_mem_traceClass
    (integratedOperatorCc_rightTranslation_mem_hilbertSchmidt hω hμ f₁)
    (integratedOperatorCc_rightTranslation_mem_hilbertSchmidt hω hμ f₂)

/-- **The trace is the integral over the diagonal.** For `H \ G` compact and `f = f₁ ⋆ f₂` with
`f₁`, `f₂` continuous of compact support, the trace of `R(f)` on `L²(H \ G, ω; ρ)` is the integral
over `H \ G` of `K_f (x, x)`, which depends only on the coset `H x`. -/
theorem trace_integratedOperatorCc_rightTranslation (hω : Continuous ω)
    (hμ : η.orbitUnfold ρ = μ) (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g) :
    (integratedOperatorCc (rightTranslation G ℂ ω ρ)
      continuous_rightTranslation_apply_of_isClosed μ f).trace =
      ∫ q : orbitRel.Quotient H G, Subgroup.equivariantKernel ω η f q.out q.out ∂ρ := by
  obtain rfl | _ := eq_zero_or_neZero ρ
  · rw [integral_zero_measure, Subsingleton.elim (integratedOperatorCc _ _ _ _) 0,
      ContinuousLinearMap.trace_zero]
  have := isMulLeftInvariant_of_orbitUnfold_eq hμ
  obtain ⟨m, _, hm⟩ := H.exists_isFiniteMeasure_measurePreserving_quotient_mk ρ
  have hT : kernelOperator m hω η f₁ ∘L kernelOperator m hω η f₂ ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge _ _).finiteSubmodule :=
    OperatorIdealFamily.comp_mem_traceClass
      (integralOperatorL2_mem_finiteSubmodule_hilbertSchmidt _)
      (integralOperatorL2_mem_finiteSubmodule_hilbertSchmidt _)
  set J := (toLp (ω := ω) (E := ℂ) hm).toContinuousLinearMap
  have hR : integratedOperatorCc (rightTranslation G ℂ ω ρ)
      continuous_rightTranslation_apply_of_isClosed μ f =
      J.adjoint ∘L ((kernelOperator m hω η f₁ ∘L kernelOperator m hω η f₂) ∘L J) := by
    rw [integratedOperatorCc_eq_comp_of_mconvolution _ _ μ hf, ContinuousLinearMap.comp_assoc,
      ← toLp_comp_integratedOperatorCc hm hω hμ,
      ← ContinuousLinearMap.comp_assoc (kernelOperator ..),
      ← toLp_comp_integratedOperatorCc hm hω hμ, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc, LinearIsometry.adjoint_comp_self,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  rw [hR, ContinuousLinearMap.trace_comp_comm _
      (OperatorIdealFamily.comp_right_mem_finiteSubmodule hT J), ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, kernelOperator_comp_toLp_comp_adjoint,
    hm.integral_smul_out_eq (f := fun x ↦ Subgroup.equivariantKernel ω η f x x)
      ((Subgroup.continuous_equivariantKernel hω f.continuous f.hasCompactSupport).comp
        (continuous_id.prodMk continuous_id)).stronglyMeasurable
      fun h x ↦ Subgroup.equivariantKernel_self_mul_left h x]
  exact trace_kernelOperator_comp_kernelOperator hm hω hμ hf

/-- **The diagonal integral as a sum over the spectrum.** Let `H \ G` be compact, let
`L²(H \ G, ω; ρ)` be the Hilbert sum of closed subspaces `W i` invariant under right translation,
and let `f = f₁ ⋆ f₂` with `f₁`, `f₂` continuous of compact support. The traces of `f` on the
subrepresentations `W i` sum to the integral over `H \ G` of `K_f (x, x)`. The `W i` can be chosen
irreducible, by `TauCeti.EquivariantL2.isDiscretelyDecomposable_rightTranslation`. -/
theorem hasSum_trace_subrepresentation_rightTranslation (hω : Continuous ω)
    (hμ : η.orbitUnfold ρ = μ) (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g) {ι : Type*}
    {W : ι → Submodule ℂ (EquivariantL2 ω ρ ℂ)} [∀ i, CompleteSpace (W i)]
    (hsum : IsHilbertSum ℂ (fun i ↦ W i) fun i ↦ (W i).subtypeₗᵢ)
    (hW : ∀ i g, ∀ u ∈ W i, rightTranslation G ℂ ω ρ g u ∈ W i) :
    HasSum (fun i ↦ (integratedOperatorCc ((rightTranslation G ℂ ω ρ).subrepresentation (W i)
        (hW i)) (continuous_subrepresentation_apply
          continuous_rightTranslation_apply_of_isClosed) μ f).trace)
      (∫ q : orbitRel.Quotient H G, Subgroup.equivariantKernel ω η f q.out q.out ∂ρ) := by
  rw [← trace_integratedOperatorCc_rightTranslation hω hμ hf]
  exact hasSum_trace_integratedOperatorCc _ μ hsum hW
    (integratedOperatorCc_rightTranslation_mem_traceClass hω hμ hf)

end TauCeti.EquivariantL2

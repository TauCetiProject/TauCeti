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
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Basic
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace
import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.DiscreteDecomposition

/-!
# The trace of a test function on `L²(H \ G, ω)`

Let `H` be a closed subgroup of a second countable locally compact Hausdorff group `G` with `H \ G`
compact, and let `ω` be a continuous unitary character of `H`. Let `ρ` be a right invariant measure
on `H \ G`, and let `R` be the representation of `G` by right translation on the space
`L²(H \ G, ω; ρ)` of functions `u` with `u (h x) = ω h * u x` that are square integrable over
`H \ G`. Let `η` be a right invariant measure on `H` such that the measure `μ` on `G` with
`∫_G = ∫_{H \ G} ∫_H` is left invariant, where `η`, `ρ` and `μ` are finite on compact sets. For `f`
continuous of compact support, `R(f) = ∫ g, f g • R(g)` is given by the kernel
`K_f (x, y) = ∫ h : H, ω h * f (x⁻¹ * h * y)` (`Subgroup.equivariantKernel`):

`(R(f) u) (x) = ∫_{H \ G} K_f (x, y) * u y dy`.

The operator `R(f)` is Hilbert–Schmidt, because its values are bounded functions. So for a
convolution `f = f₁ ⋆ f₂` it is trace class. This file shows that its trace is the integral of
`K_f (x, x)` over `H \ G`. If `L²(H \ G, ω; ρ)` is the
Hilbert sum of closed invariant subspaces, the sum of the traces of `f` on these is therefore the
integral of `K_f` over the diagonal. This is the step of the trace formula that precedes the
expansion of the diagonal integral into orbital integrals.

The case of a division algebra `D` over a number field is `G = D(𝔸)ˣ` and `H = Dˣ 𝔸ˣ`, where `ω`
comes from a character of the idele class group. Then `L²(H \ G, ω; ρ)` is the space
`TauCeti.GlobalNumberFields.UnitsCentralCharacterL2` of automorphic forms with a fixed central
character. For `H` discrete and `ω` trivial, see
`TauCeti/RepresentationTheory/Automorphic/TraceFormula/Compact.lean`.

## Main results

* `TauCeti.EquivariantL2.integral_smul_eq_integral_equivariantKernel_smul`: `R(f)` is given by the
  kernel. Here `H \ G` need not be compact and `ω` need not be continuous.
* `TauCeti.EquivariantL2.integratedOperatorCc_rightTranslation_mem_hilbertSchmidt`: `R(f)` is
  Hilbert–Schmidt. This and the next result hold for every unitary character `ω` and every left
  invariant measure `μ` on `G` that is finite on compact sets.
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

omit [IsFiniteMeasureOnCompacts μ] in
/-- **`R(f)` is given by the kernel of `f`.** Let `μ` be the left invariant measure on `G` with
`∫_G = ∫_{H \ G} ∫_H`. For `f` continuous of compact support and `u` square integrable modulo `H`
with character `ω`, the integral `∫ g, f g • u (x * g) ∂μ` is, for every `x`, the integral over
`H \ G` of `K_f (x, y) • u y`. -/
theorem integral_smul_eq_integral_equivariantKernel_smul [IsFiniteMeasureOnCompacts ρ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (hμ : η.orbitUnfold ρ = μ)
    (f : C_c(G, ℂ)) {u : G → E} (hu : IsEquivariantL2 ω ρ u) (x : G) :
    ∫ g, f g • u (x * g) ∂μ =
      ∫ q : orbitRel.Quotient H G, H.equivariantKernel ω η f x q.out • u q.out ∂ρ := by
  have : LocallyCompactSpace H := IsClosed.locallyCompactSpace (s := (H : Set G)) inferInstance
  have : IsFiniteMeasureOnCompacts μ := hμ ▸ inferInstance
  refine Subgroup.integral_smul_eq_integral_equivariantKernel_smul hμ hu.map_smul x ?_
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
    MemLp (uncurry (H.equivariantKernel ω η f)) 2 (m.prod m) := by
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
    kernelOperator m hω η f v =ᵐ[m] fun x ↦ ∫ y, H.equivariantKernel ω η f x y * v y ∂m :=
  isKernelOperatorL2_def.1 (isKernelOperatorL2_integralOperatorL2_toLp
    (memLp_equivariantKernel hω f)) v

omit [T2Space G] in
private theorem kernelOperator_mem_hilbertSchmidt (hω : Continuous ω) (f : C_c(G, ℂ)) :
    kernelOperator m hω η f ∈
      ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge _ _).finiteSubmodule := by
  rw [kernelOperator]
  exact integralOperatorL2_mem_finiteSubmodule_hilbertSchmidt _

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
  filter_upwards [coeFn_toLp_integral_smul_rightTranslation (μ := μ) hm (map_continuous f)
    f.hasCompactSupport hu, coeFn_kernelOperator (η := η) hω f (hu.memLp hm).toLp] with x h₁ h₂
  have hK : Continuous (H.equivariantKernel ω η f x) :=
    (Subgroup.continuous_equivariantKernel hω f.continuous f.hasCompactSupport).comp
      (.prodMk_right x)
  rw [h₁, h₂, integral_smul_eq_integral_equivariantKernel_smul hμ f hu x,
    hm.integral_out_eq_of_smul_invariant (f := fun y ↦ H.equivariantKernel ω η f x y • u y)
      (hK.stronglyMeasurable.smul hu.stronglyMeasurable) fun h y ↦
        Subgroup.equivariantKernel_smul_right_smul hu.map_smul h x y]
  exact integral_congr_ae ((hu.memLp hm).coeFn_toLp.mono fun y hy ↦ by
    simp only [hy, smul_eq_mul])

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
  have hK : Continuous fun y ↦ conj (H.equivariantKernel ω η f x y) :=
    Complex.continuous_conj.comp ((Subgroup.continuous_equivariantKernel hω f.continuous
      f.hasCompactSupport).comp (.prodMk_right x))
  have hk : IsEquivariantL2 ω ρ fun y ↦ conj (H.equivariantKernel ω η f x y) :=
    .of_norm_le hK.stronglyMeasurable (fun h y ↦ by
      rw [Subgroup.equivariantKernel_smul_right, map_mul, RCLike.conj_conj, smul_eq_mul])
      (memLp_const C)
      (.of_forall fun q ↦ (RCLike.norm_conj _).trans_le (hC x q.out))
  have key (w : Lp ℂ 2 m) : ∫ y, H.equivariantKernel ω η f x y * w y ∂m =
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
      ∫ x, H.equivariantKernel ω η f x x ∂m := by
  have hcont (f : C_c(G, ℂ)) : Continuous (uncurry (H.equivariantKernel ω η f)) :=
    Subgroup.continuous_equivariantKernel hω f.continuous f.hasCompactSupport
  rw [kernelOperator, kernelOperator]
  refine trace_integralOperatorL2_comp_eq_integral_diag _ _
    (K := uncurry (H.equivariantKernel ω η f)) ?_
  filter_upwards [ae_ae_of_ae_prod (memLp_equivariantKernel (m := m) (η := η) hω f₁).coeFn_toLp,
    ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
      (memLp_equivariantKernel (m := m) (η := η) hω f₂).coeFn_toLp)] with x h₁ h₂
  rw [uncurry_apply_pair, funext hf, Subgroup.equivariantKernel_mconvolution hμ hω
    (map_continuous f₁) f₁.hasCompactSupport (map_continuous f₂) f₂.hasCompactSupport,
    hm.integral_out_eq_of_smul_invariant (f := fun y ↦ H.equivariantKernel ω η f₁ x y *
      H.equivariantKernel ω η f₂ y x)
      (((hcont f₁).comp (.prodMk_right x)).mul
        ((hcont f₂).comp (.prodMk_left x))).stronglyMeasurable fun h y ↦ ?_]
  · refine integral_congr_ae ?_
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    simp only [comp_apply, Prod.swap_prod_mk] at hy₂
    rw [hy₁, hy₂, uncurry_apply_pair, uncurry_apply_pair]
  · simpa only [smul_eq_mul] using Subgroup.equivariantKernel_smul_right_smul (η := η) (f := f₁)
      (u := fun y ↦ H.equivariantKernel ω η f₂ y x)
      (fun h y ↦ (Subgroup.equivariantKernel_smul_left h y x).trans (smul_eq_mul _ _).symm) h x y

end Kernel

/-! ### The trace -/

variable [IsFiniteMeasureOnCompacts ρ] {f f₁ f₂ : C_c(G, ℂ)}

/-- For `H \ G` compact and `f` continuous of compact support, the operator `R(f)` on
`L²(H \ G, ω; ρ)` is Hilbert–Schmidt. -/
theorem integratedOperatorCc_rightTranslation_mem_hilbertSchmidt (f : C_c(G, ℂ)) :
    integratedOperatorCc (rightTranslation G ℂ ω ρ) continuous_rightTranslation_apply_of_isClosed
      μ f ∈ ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge (EquivariantL2 ω ρ ℂ)
        (EquivariantL2 ω ρ ℂ)).finiteSubmodule := by
  obtain ⟨m, _, hm⟩ := H.exists_isFiniteMeasure_measurePreserving_quotient_mk ρ
  obtain ⟨C, hC⟩ := exists_forall_ae_norm_toLp_integral_smul_rightTranslation_le (ω := ω) (E := ℂ)
    (μ := μ) hm (map_continuous f) f.hasCompactSupport
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (EquivariantL2 ω ρ ℂ)
  rw [OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b,
    ← ContinuousLinearMap.hilbertSchmidtEnergy_isometry_comp (toLp hm).toContinuousLinearMap
      (toLp hm).norm_map]
  refine ne_top_of_le_ne_top ?_
    (ContinuousLinearMap.hilbertSchmidtEnergy_le_of_ae_norm_le (C := C) b fun u ↦ ?_)
  · finiteness
  · simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      integratedOperatorCc_apply] using hC u

/-- For `H \ G` compact and `f = f₁ ⋆ f₂` with `f₁`, `f₂` continuous of compact support, the
operator `R(f)` on `L²(H \ G, ω; ρ)` is trace class. -/
theorem integratedOperatorCc_rightTranslation_mem_traceClass
    (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g) :
    integratedOperatorCc (rightTranslation G ℂ ω ρ) continuous_rightTranslation_apply_of_isClosed
      μ f ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge (EquivariantL2 ω ρ ℂ)
        (EquivariantL2 ω ρ ℂ)).finiteSubmodule := by
  rw [integratedOperatorCc_eq_comp_of_mconvolution _ _ μ hf]
  exact OperatorIdealFamily.comp_mem_traceClass
    (integratedOperatorCc_rightTranslation_mem_hilbertSchmidt f₁)
    (integratedOperatorCc_rightTranslation_mem_hilbertSchmidt f₂)

/-- **The trace is the integral over the diagonal.** Let `H \ G` be compact, let `ω` be continuous,
and let `μ` be the left invariant measure on `G` with `∫_G = ∫_{H \ G} ∫_H`. For `f = f₁ ⋆ f₂` with
`f₁`, `f₂` continuous of compact support, the trace of `R(f)` on `L²(H \ G, ω; ρ)` is the integral
over `H \ G` of `K_f (x, x)`, which depends only on the coset `H x`. -/
theorem trace_integratedOperatorCc_rightTranslation (hω : Continuous ω)
    (hμ : η.orbitUnfold ρ = μ) (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g) :
    (integratedOperatorCc (rightTranslation G ℂ ω ρ)
      continuous_rightTranslation_apply_of_isClosed μ f).trace =
      ∫ q : orbitRel.Quotient H G, H.equivariantKernel ω η f q.out q.out ∂ρ := by
  obtain rfl | _ := eq_zero_or_neZero ρ
  · rw [integral_zero_measure, Subsingleton.elim (integratedOperatorCc _ _ _ _) 0,
      ContinuousLinearMap.trace_zero]
  have := H.isMulLeftInvariant_of_orbitUnfold_eq hμ
  obtain ⟨m, _, hm⟩ := H.exists_isFiniteMeasure_measurePreserving_quotient_mk ρ
  have hT : kernelOperator m hω η f₁ ∘L kernelOperator m hω η f₂ ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge _ _).finiteSubmodule :=
    OperatorIdealFamily.comp_mem_traceClass
      (kernelOperator_mem_hilbertSchmidt hω f₁) (kernelOperator_mem_hilbertSchmidt hω f₂)
  set J := (toLp (ω := ω) (E := ℂ) hm).toContinuousLinearMap
  have hR : integratedOperatorCc (rightTranslation G ℂ ω ρ)
      continuous_rightTranslation_apply_of_isClosed μ f =
      J.adjoint ∘L ((kernelOperator m hω η f₁ ∘L kernelOperator m hω η f₂) ∘L J) := by
    -- Both operators are intertwined by `J`, and `J† J = 1`.
    rw [ContinuousLinearMap.comp_assoc, ← toLp_comp_integratedOperatorCc hm hω hμ f₂,
      ← ContinuousLinearMap.comp_assoc (kernelOperator ..),
      ← toLp_comp_integratedOperatorCc hm hω hμ f₁, ContinuousLinearMap.comp_assoc J,
      ← integratedOperatorCc_eq_comp_of_mconvolution _ _ μ hf, ← ContinuousLinearMap.comp_assoc,
      LinearIsometry.adjoint_comp_self, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  rw [hR, ContinuousLinearMap.trace_comp_comm _
      (OperatorIdealFamily.comp_right_mem_finiteSubmodule hT J), ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, kernelOperator_comp_toLp_comp_adjoint,
    hm.integral_out_eq_of_smul_invariant (f := fun x ↦ H.equivariantKernel ω η f x x)
      ((Subgroup.continuous_equivariantKernel hω f.continuous f.hasCompactSupport).comp
        (continuous_id.prodMk continuous_id)).stronglyMeasurable
      fun h x ↦ Subgroup.equivariantKernel_smul_smul h x x]
  exact trace_kernelOperator_comp_kernelOperator hm hω hμ hf

/-- **The diagonal integral as a sum over the spectrum.** Let `H \ G` be compact, let `ω` be
continuous, and let `μ` be the left invariant measure on `G` with `∫_G = ∫_{H \ G} ∫_H`. Let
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
      (∫ q : orbitRel.Quotient H G, H.equivariantKernel ω η f q.out q.out ∂ρ) := by
  rw [← trace_integratedOperatorCc_rightTranslation hω hμ hf]
  exact hasSum_trace_integratedOperatorCc _ μ hsum hW
    (integratedOperatorCc_rightTranslation_mem_traceClass hf)

end TauCeti.EquivariantL2

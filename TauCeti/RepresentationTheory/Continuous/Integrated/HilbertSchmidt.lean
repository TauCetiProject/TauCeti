/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import TauCeti.RepresentationTheory.Continuous.Integrated.LocallyConstant
public import TauCeti.RepresentationTheory.Continuous.Unitary.UnitarilyEquivalent
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.Analysis.OperatorIdeal.Family.Carrier
import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt.Identity
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Examples
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive

/-!
# Hilbert–Schmidt norms of integrated operators

Let `π` be a strongly continuous representation on a Hilbert space, and let `π(f)` be the operator
by which `f ∈ C_c(G, 𝕜)` acts (`ContRepresentation.integratedOperatorCc`). A unitary equivalence
between `π` and `ρ` conjugates `π(f)` into `ρ(f)`, so the two operators are Hilbert–Schmidt
simultaneously and have the same Hilbert–Schmidt norm. If `G` is a group, `π` is unitary and the
measure is left invariant and inversion invariant, then `‖π(f)‖_HS²` is the value of the character
of `π` at `f^* ⋆ f`, that is, the trace of `π(f^* ⋆ f)`.

Let `(πᵢ)` be a family of representations and let `f` be a function with `‖ρ(f)‖_HS ≠ 0`. If
`∑ᵢ cᵢ ‖πᵢ(f)‖_HS²` converges, then the coefficients `cᵢ` of the members equivalent to `ρ` are
summable. In particular only finitely many members are equivalent to `ρ` if `∑ᵢ ‖πᵢ(f)‖_HS²`
converges.

## Main results

* `ContRepresentation.UnitarilyEquivalent.exists_integratedOperatorCc_eq`: a unitary equivalence
  conjugates `π(f)` into `ρ(f)`, for all `f` at once.
* `ContRepresentation.UnitarilyEquivalent.hilbertSchmidtNorm_integratedOperatorCc` and
  `ContRepresentation.UnitarilyEquivalent.integratedOperatorCc_mem_hilbertSchmidt_iff`: invariance
  of the Hilbert–Schmidt norm and of the Hilbert–Schmidt property.
* `ContRepresentation.IsUnitary.trace_integratedOperatorCc_of_mconvolution`, and
  `ContRepresentation.IsUnitary.trace_locallyConstantIntegratedOperator_convolution_involution_self`
  for locally constant `f`: `tr π(f^* ⋆ f) = ‖π(f)‖_HS²`.
* `ContRepresentation.trace_locallyConstantIntegratedOperator_normalizedIndicator`: the trace of
  `π(e_J)` is the dimension of the space of vectors fixed by `J`.
* `ContRepresentation.locallyConstantIntegratedOperator_normalizedIndicator_mem_hilbertSchmidt_iff`:
  `π(e_J)` is Hilbert–Schmidt if and only if the vectors fixed by `J` form a finite-dimensional
  space.
* `ContRepresentation.locallyConstantIntegratedOperator_mem_hilbertSchmidt`: if the vectors fixed by
  each compact open subgroup form a finite-dimensional space, then `π(f)` is Hilbert–Schmidt for
  every locally constant `f`.
* `ContRepresentation.summable_unitarilyEquivalent_of_summable_mul_sq_hilbertSchmidtNorm`:
  summability of the coefficients of an equivalence class.
* `ContRepresentation.finite_setOf_unitarilyEquivalent_of_summable`: finiteness of multiplicities.
-/

public section

open MeasureTheory TauCeti TauCeti.OperatorIdealFamily
open scoped CompactlySupported

namespace ContRepresentation

variable {𝕜 G V W : Type*} [RCLike 𝕜] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

section UnitarilyEquivalent

variable [Monoid G] [OpensMeasurableSpace G] [NormedSpace ℝ W] [CompleteSpace W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}

/-- **Unitary equivalences conjugate integrated operators.** If `π` and `ρ` are unitarily
equivalent, then some linear isometry equivalence `e` satisfies `ρ(f) = e ∘ π(f) ∘ e⁻¹` for every
`f`. -/
theorem UnitarilyEquivalent.exists_integratedOperatorCc_eq (h : π.UnitarilyEquivalent ρ)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w) :
    ∃ e : V ≃ₗᵢ[𝕜] W, ∀ f, integratedOperatorCc ρ hρ μ f =
      (e : V →L[𝕜] W) ∘L integratedOperatorCc π hπ μ f ∘L (e.symm : W →L[𝕜] V) := by
  obtain ⟨e, he⟩ := unitarilyEquivalent_iff.1 h
  refine ⟨e, fun f ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  let T : π →ⁱL ρ := ⟨(e : V →L[𝕜] W), fun g ↦ ContinuousLinearMap.ext fun v ↦ he g v⟩
  simpa [T] using congr($(T.comp_integratedOperatorCc μ hπ hρ f) (e.symm w)).symm

/-- Unitarily equivalent representations have integrated operators of the same Hilbert–Schmidt
norm. -/
theorem UnitarilyEquivalent.hilbertSchmidtNorm_integratedOperatorCc
    (h : π.UnitarilyEquivalent ρ) (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hρ : ∀ w, Continuous fun g ↦ ρ g w) (f : C_c(G, 𝕜)) :
    (integratedOperatorCc ρ hρ μ f).hilbertSchmidtNorm =
      (integratedOperatorCc π hπ μ f).hilbertSchmidtNorm := by
  obtain ⟨e, he⟩ := h.exists_integratedOperatorCc_eq μ hπ hρ
  rw [he, ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp_coisometry _ e.norm_map]
  simp

/-- For unitarily equivalent `π` and `ρ`, the operator `ρ(f)` is Hilbert–Schmidt if and only if
`π(f)` is. -/
theorem UnitarilyEquivalent.integratedOperatorCc_mem_hilbertSchmidt_iff
    (h : π.UnitarilyEquivalent ρ) (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hρ : ∀ w, Continuous fun g ↦ ρ g w) (f : C_c(G, 𝕜)) :
    integratedOperatorCc ρ hρ μ f ∈ ((hilbertSchmidt 𝕜).operatorGauge W W).finiteSubmodule ↔
      integratedOperatorCc π hπ μ f ∈
        ((hilbertSchmidt 𝕜).operatorGauge V V).finiteSubmodule := by
  obtain ⟨e, he⟩ := h.exists_integratedOperatorCc_eq μ hπ hρ
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 V
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 W
  rw [mem_finiteSubmodule_hilbertSchmidt_iff _ b, mem_finiteSubmodule_hilbertSchmidt_iff _ c, he,
    ContinuousLinearMap.hilbertSchmidtEnergy_isometry_comp_coisometry _ e.norm_map _ _ _ _ b]
  simp

end UnitarilyEquivalent

/-- **The character at `f^* ⋆ f`.** Let `π` be a unitary representation and let the measure be
left invariant and inversion invariant. If `F = f' ⋆ f`, where `f' g = conj (f g⁻¹)`, then
`tr π(F) = ‖π(f)‖_HS²`. If `π(f)` is not Hilbert–Schmidt, then `π(F)` is not of trace class, and
both sides take the value `0`. -/
theorem IsUnitary.trace_integratedOperatorCc_of_mconvolution [Group G] [IsTopologicalGroup G]
    [OpensMeasurableSpace G] [MeasurableMul G] [MeasurableInv G] [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] {π : ContRepresentation 𝕜 G V}
    (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v) {f f' F : C_c(G, 𝕜)}
    (hf' : ∀ g, f' g = starRingEnd 𝕜 (f g⁻¹)) (hF : ∀ g, F g = (f' ⋆ₘ[μ] f) g) :
    (integratedOperatorCc π hπ μ F).trace =
      ((integratedOperatorCc π hπ μ f).hilbertSchmidtNorm ^ 2 : ℝ) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 V
  rw [integratedOperatorCc_eq_comp_of_mconvolution π hπ μ hF,
    ← hu.adjoint_integratedOperatorCc μ hπ hf',
    (ContinuousLinearMap.isPositive_adjoint_comp_self _).trace_eq_toReal_positiveTrace,
    ContinuousLinearMap.positiveTrace_adjoint_comp_self _ b,
    ContinuousLinearMap.sq_hilbertSchmidtNorm _ b]

section LocallyConstant

open LocallyConstant

variable [Group G] [IsTopologicalGroup G] [BorelSpace G] [μ.IsMulLeftInvariant]
  {π : ContRepresentation 𝕜 G V}

/-- **The character at `f^* ⋆ f`**, for a locally constant function `f` with compact support and a
unitary representation: `tr π(f^* ⋆ f) = ‖π(f)‖_HS²`, where `f^* g = conj (f g⁻¹)`. -/
theorem IsUnitary.trace_locallyConstantIntegratedOperator_convolution_involution_self [T2Space G]
    [μ.IsInvInvariant] (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v)
    (f : compactlySupported 𝕜 G 𝕜) :
    (locallyConstantIntegratedOperator π hπ μ
      ((HaarMeasureWithValues.ofMeasureRCLike 𝕜 μ).convolution
        (compactlySupported.involution 𝕜 G f) f)).trace =
      ((locallyConstantIntegratedOperator π hπ μ f).hilbertSchmidtNorm ^ 2 : ℝ) := by
  simp only [locallyConstantIntegratedOperator_eq_integratedOperatorCc]
  refine hu.trace_integratedOperatorCc_of_mconvolution μ hπ
    (f' := compactlySupported.toCompactlySupportedContinuousMap 𝕜 G 𝕜
      (compactlySupported.involution 𝕜 G f)) (by simp) fun g ↦ ?_
  simp [HaarMeasureWithValues.convolution_ofMeasureRCLike_apply, mconvolution_def]

/-- The trace of `π(e_J)`, for a compact open subgroup `J`, is the dimension of the space of vectors
fixed by `J`. If this space has infinite dimension, then both sides are `0`. -/
theorem trace_locallyConstantIntegratedOperator_normalizedIndicator
    (hπ : ∀ v, Continuous fun g ↦ π g v) {J : OpenSubgroup G} {hJ : IsCompact (J : Set G)}
    (h : IsUnit (HaarMeasureWithValues.ofMeasureRCLike 𝕜 μ (J.toCompactOpens hJ))) :
    (locallyConstantIntegratedOperator π hπ μ
      (HeckeAlgebra.normalizedIndicator _ J hJ h).toCompactlySupported).trace =
      Module.finrank 𝕜 (π.restrict (J : Subgroup G).subtype).invariants :=
  ContinuousLinearMap.trace_of_isProj
    (isProj_locallyConstantIntegratedOperator_normalizedIndicator π hπ μ h)

/-- The projection `π(e_J)` onto the vectors fixed by a compact open subgroup `J` is
Hilbert–Schmidt if and only if these vectors form a finite-dimensional space. -/
theorem locallyConstantIntegratedOperator_normalizedIndicator_mem_hilbertSchmidt_iff
    (hπ : ∀ v, Continuous fun g ↦ π g v) {J : OpenSubgroup G} {hJ : IsCompact (J : Set G)}
    (h : IsUnit (HaarMeasureWithValues.ofMeasureRCLike 𝕜 μ (J.toCompactOpens hJ))) :
    locallyConstantIntegratedOperator π hπ μ
        (HeckeAlgebra.normalizedIndicator _ J hJ h).toCompactlySupported ∈
        ((hilbertSchmidt 𝕜).operatorGauge V V).finiteSubmodule ↔
      FiniteDimensional 𝕜 (π.restrict (J : Subgroup G).subtype).invariants := by
  have hP := isProj_locallyConstantIntegratedOperator_normalizedIndicator π hπ μ h
  set P := locallyConstantIntegratedOperator π hπ μ
    (HeckeAlgebra.normalizedIndicator _ J hJ h).toCompactlySupported
  refine ⟨fun hHS ↦ (isCompactOperator_of_mem_finiteSubmodule_hilbertSchmidt
    hHS).finiteDimensional_of_isProj hP, fun _ ↦ ?_⟩
  -- `P` factors through the identity of the finite-dimensional space of fixed vectors.
  set W := (π.restrict (J : Subgroup G).subtype).invariants
  have hfac : P = W.subtypeL ∘L (ContinuousLinearMap.id 𝕜 W ∘L P.codRestrict W hP.map_mem) := by
    ext v
    simp
  rw [hfac]
  exact comp_left_mem_finiteSubmodule _
    (comp_right_mem_finiteSubmodule id_mem_finiteSubmodule_hilbertSchmidt _)

/-- If the vectors fixed by each compact open subgroup form a finite-dimensional space, then every
`π(f)` with `f` locally constant of compact support is Hilbert–Schmidt. -/
theorem locallyConstantIntegratedOperator_mem_hilbertSchmidt (m : Measure G) [m.IsHaarMeasure]
    (hπ : ∀ v, Continuous fun g ↦ π g v)
    (h : ∀ J : OpenSubgroup G, IsCompact (J : Set G) →
      FiniteDimensional 𝕜 (π.restrict (J : Subgroup G).subtype).invariants)
    (f : compactlySupported 𝕜 G 𝕜) : locallyConstantIntegratedOperator π hπ m f ∈
      ((hilbertSchmidt 𝕜).operatorGauge V V).finiteSubmodule := by
  by_cases hf0 : f = 0
  · rw [hf0, map_zero]
    exact zero_mem _
  obtain ⟨x, hx⟩ : ∃ x, (f : LocallyConstant G 𝕜) x ≠ 0 := by
    by_contra! h0
    exact hf0 (by ext x; simpa using h0 x)
  -- The stabilizer `J` of `f` is open, and compact because `J x` lies in the support of `f`.
  let J : OpenSubgroup G := ⟨(compactlySupportedRep 𝕜 G G 𝕜).stabilizer f,
    Representation.IsSmooth.isOpen_stabilizer f⟩
  have hf : ∀ u ∈ J, ∀ x, (f : LocallyConstant G 𝕜) (u * x) = (f : LocallyConstant G 𝕜) x :=
    fun u hu x ↦ by
      have h := Representation.mem_stabilizer.1 (inv_mem hu)
      simpa using congr(($h : LocallyConstant G 𝕜) x)
  have hJ : IsCompact (J : Set G) := .of_isClosed_subset
    ((Homeomorph.mulRight x).isCompact_preimage.2 (mem_compactlySupported.1 f.property))
    J.isClosed fun u hu ↦ subset_tsupport _ (by simpa [hf u hu x] using hx)
  have := h J hJ
  rw [← locallyConstantIntegratedOperator_normalizedIndicator_comp π hπ m
    (HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply 𝕜 m J hJ) hf]
  exact comp_right_mem_finiteSubmodule
    ((locallyConstantIntegratedOperator_normalizedIndicator_mem_hilbertSchmidt_iff m hπ _).2 this) _

end LocallyConstant

section Family

variable [Monoid G] [OpensMeasurableSpace G] [NormedSpace ℝ W] [CompleteSpace W]
  {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  [∀ i, NormedSpace ℝ (H i)] [∀ i, CompleteSpace (H i)] {π : ∀ i, ContRepresentation 𝕜 G (H i)}
  {ρ : ContRepresentation 𝕜 G W}

/-- **Summability on equivalence classes.** Let `(πᵢ)` be a family of strongly continuous
representations on Hilbert spaces, `(cᵢ)` a family of scalars and `f` a function for which
`∑ᵢ cᵢ ‖πᵢ(f)‖_HS²` converges. If `‖ρ(f)‖_HS ≠ 0` for a strongly continuous representation `ρ`,
then the `cᵢ` for which `πᵢ` is unitarily equivalent to `ρ` are summable. -/
theorem summable_unitarilyEquivalent_of_summable_mul_sq_hilbertSchmidtNorm
    (hπ : ∀ i v, Continuous fun g ↦ π i g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w) {c : ι → 𝕜}
    {f : C_c(G, 𝕜)} (hs : Summable fun i ↦
      c i * ((integratedOperatorCc (π i) (hπ i) μ f).hilbertSchmidtNorm : 𝕜) ^ 2)
    (hf : (integratedOperatorCc ρ hρ μ f).hilbertSchmidtNorm ≠ 0) :
    Summable fun i : {i // (π i).UnitarilyEquivalent ρ} ↦ c i := by
  -- All members equivalent to `ρ` have the same nonzero factor in the series.
  refine (summable_mul_right_iff (pow_ne_zero 2 (RCLike.ofReal_ne_zero.2 hf))).1
    ((hs.comp_injective Subtype.val_injective).congr fun i ↦ ?_)
  rw [Function.comp_apply, i.property.hilbertSchmidtNorm_integratedOperatorCc μ (hπ i) hρ]

/-- **Finite multiplicities.** Let `(πᵢ)` be a family of strongly continuous representations on
Hilbert spaces and `f` a function for which `∑ᵢ ‖πᵢ(f)‖_HS²` converges. If `‖ρ(f)‖_HS ≠ 0` for a
strongly continuous representation `ρ`, then only finitely many `πᵢ` are unitarily equivalent
to `ρ`. -/
theorem finite_setOf_unitarilyEquivalent_of_summable
    (hπ : ∀ i v, Continuous fun g ↦ π i g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    {f : C_c(G, 𝕜)}
    (hs : Summable fun i ↦ (integratedOperatorCc (π i) (hπ i) μ f).hilbertSchmidtNorm ^ 2)
    (hf : (integratedOperatorCc ρ hρ μ f).hilbertSchmidtNorm ≠ 0) :
    {i | (π i).UnitarilyEquivalent ρ}.Finite := by
  have h := summable_unitarilyEquivalent_of_summable_mul_sq_hilbertSchmidtNorm μ hπ hρ
    (c := fun _ ↦ 1) (by simpa using (RCLike.summable_ofReal 𝕜).2 hs) hf
  by_contra hinf
  have : Infinite {i // (π i).UnitarilyEquivalent ρ} := Set.infinite_coe_iff.2 hinf
  exact one_ne_zero ((summable_const_iff _).1 h)

end Family

end ContRepresentation

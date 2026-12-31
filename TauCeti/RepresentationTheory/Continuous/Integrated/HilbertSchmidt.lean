/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import TauCeti.RepresentationTheory.Continuous.Integrated.CompactSupport
public import TauCeti.RepresentationTheory.Continuous.Unitary.UnitarilyEquivalent
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive

/-!
# Hilbert–Schmidt norms of integrated operators

Let `π` be a strongly continuous representation on a Hilbert space, and let `π(f)` be the operator
by which `f ∈ C_c(G, 𝕜)` acts (`ContRepresentation.integratedOperatorCc`). A unitary equivalence
between `π` and `ρ` conjugates `π(f)` into `ρ(f)`, so the two operators are Hilbert–Schmidt
simultaneously and have the same Hilbert–Schmidt norm. If `π` is unitary, then `‖π(f)‖_HS²` is the
value of the character of `π` at `f^* ⋆ f`, that is, the trace of `π(f^* ⋆ f)`.

If `∑ᵢ ‖πᵢ(f)‖_HS²` converges for every `f`, then the family `(πᵢ)` contains each representation on
a nonzero space only finitely often up to unitary equivalence.

## Main results

* `ContRepresentation.UnitarilyEquivalent.exists_integratedOperatorCc_eq`: a unitary equivalence
  conjugates `π(f)` into `ρ(f)`, for all `f` at once.
* `ContRepresentation.UnitarilyEquivalent.hilbertSchmidtNorm_integratedOperatorCc` and
  `ContRepresentation.UnitarilyEquivalent.integratedOperatorCc_mem_hilbertSchmidt_iff`: invariance
  of the Hilbert–Schmidt norm and of the Hilbert–Schmidt property.
* `ContRepresentation.IsUnitary.trace_integratedOperatorCc_of_mconvolution`:
  `tr π(f^* ⋆ f) = ‖π(f)‖_HS²`.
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
    [BorelSpace G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {π : ContRepresentation 𝕜 G V}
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

/-- **Finite multiplicities.** Let `(πᵢ)` be a family of strongly continuous representations on
Hilbert spaces such that all operators `πᵢ(f)` are Hilbert–Schmidt and `∑ᵢ ‖πᵢ(f)‖_HS²` converges
for every `f`. Then only finitely many `πᵢ` are unitarily equivalent to a given representation `ρ`
on a nonzero space. -/
theorem finite_setOf_unitarilyEquivalent_of_summable [Monoid G] [OpensMeasurableSpace G]
    [RegularSpace G] [LocallyCompactSpace G] [μ.IsOpenPosMeasure] {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)] [∀ i, NormedSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] {π : ∀ i, ContRepresentation 𝕜 G (H i)}
    [Nontrivial W] (ρ : ContRepresentation 𝕜 G W) (hπ : ∀ i v, Continuous fun g ↦ π i g v)
    (hHS : ∀ f i, integratedOperatorCc (π i) (hπ i) μ f ∈
      ((hilbertSchmidt 𝕜).operatorGauge (H i) (H i)).finiteSubmodule)
    (hs : ∀ f, Summable fun i ↦
      (integratedOperatorCc (π i) (hπ i) μ f).hilbertSchmidtNorm ^ 2) :
    {i | (π i).UnitarilyEquivalent ρ}.Finite := by
  obtain h | ⟨i, hi⟩ := {i | (π i).UnitarilyEquivalent ρ}.eq_empty_or_nonempty
  · simp [h]
  obtain ⟨e, -⟩ := unitarilyEquivalent_iff.1 hi
  have := e.toIsometryEquiv.completeSpace_iff.1 inferInstance
  let _ : NormedSpace ℝ W := .restrictScalars ℝ 𝕜 W
  have hρ := hi.continuous_apply (hπ i)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  obtain ⟨f, hf⟩ := exists_integratedOperatorCc_apply_ne_zero ρ hρ μ hv
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 W
  have hmem := (hi.integratedOperatorCc_mem_hilbertSchmidt_iff μ (hπ i) hρ f).2 (hHS f i)
  have hpos : 0 < (integratedOperatorCc ρ hρ μ f).hilbertSchmidtNorm :=
    (norm_pos_iff.2 fun h ↦ hf (by simp [h])).trans_le <|
      ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ b
        ((mem_finiteSubmodule_hilbertSchmidt_iff _ b).1 hmem)
  -- The members equivalent to `ρ` all contribute the same positive term.
  have hconst : Summable fun _ : {i | (π i).UnitarilyEquivalent ρ} ↦
      (integratedOperatorCc ρ hρ μ f).hilbertSchmidtNorm ^ 2 :=
    ((hs f).comp_injective Subtype.val_injective).congr fun j ↦ by
      rw [UnitarilyEquivalent.hilbertSchmidtNorm_integratedOperatorCc μ j.property (hπ j) hρ,
        Function.comp_apply]
  by_contra hinf
  have : Infinite {i | (π i).UnitarilyEquivalent ρ} := Set.infinite_coe_iff.2 hinf
  exact (pow_pos hpos 2).ne' ((summable_const_iff _).1 hconst)

end ContRepresentation

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.Basic
public import TauCeti.RingTheory.Huber.Integers
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Analysis.Normed.Algebra.Completion

/-!
# Integers of the completed algebraic closure at finite separable levels

Let `K` be a complete nontrivially normed ultrametric field, `C` its completed algebraic
closure and `Kˢ` its separable closure inside `SpectralAlgClosure K`. We use the plus rings
of the corresponding Huber pairs, written `powerBoundedSubring`.

* `separableClosureCompletionEquiv` identifies the completion of `Kˢ` isometrically
  with `C`. It carries the closure of the image of the integers of `Kˢ` onto the
  integers of `C` and agrees on this subring with the integral comparison.
* `separableClosurePowerBoundedCompletionEquiv` identifies the completion of the filtered
  colimit of the integer rings of finite subextensions of `Kˢ/K` with the integers of `C`.
  The colimit itself is computed by
  `TauCeti.IntermediateField.isColimitFiniteSubextensionPowerBoundedCocone` with `L = Kˢ`.
* `exists_finiteSubextension_quotient_mk_eq` represents finitely many classes modulo
  any nonzero ideal of the integers of `C` over a common finite separable extension.
* `comap_span_singleton_finiteSubextensionPowerBoundedHom` detects membership in a principal
  ideal at the original finite stage. In particular the precision measured by powers
  of a pseudouniformiser does not change on passing to `C`.

These are the integral comparisons for the presentation of the geometric point over
`K` by finite separable extensions. They use the density of the separable closure
(de Jong and van der Put, *Étale cohomology of rigid analytic spaces*, §3.6) and
`AlgHom.completionAlgEquiv` for the isometric comparison.
-/

public section

noncomputable section

open UniformSpace

namespace TauCeti.CompletedAlgClosure

open Huber TauCeti.IntermediateField

variable (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- The inclusion of the integers of the separable closure into the integers of `C`. -/
def separableClosurePowerBoundedHom :
    powerBoundedSubring (separableClosure K (SpectralAlgClosure K)) →+*
      powerBoundedSubring (CompletedAlgClosure K) :=
  RingHom.powerBoundedRestrict
    (Completion.coeRingHom.comp (separableClosure K (SpectralAlgClosure K)).val.toRingHom)
    (Completion.coe_isometry.comp isometry_subtypeVal)

@[simp]
theorem coe_separableClosurePowerBoundedHom
    (x : powerBoundedSubring (separableClosure K (SpectralAlgClosure K))) :
    (separableClosurePowerBoundedHom K x : CompletedAlgClosure K) =
      ((x.val : SpectralAlgClosure K) : CompletedAlgClosure K) := by
  unfold separableClosurePowerBoundedHom
  exact RingHom.coe_powerBoundedRestrict _ _ x

/-- The inclusion of the separable integers in the completed integers is isometric. -/
theorem isometry_separableClosurePowerBoundedHom :
    Isometry (separableClosurePowerBoundedHom K) := by
  unfold separableClosurePowerBoundedHom
  exact RingHom.isometry_powerBoundedRestrict _ _

/-- The integers of the separable closure are dense in the integers of `C`, including
when `K` is imperfect. -/
theorem denseRange_separableClosurePowerBoundedHom :
    DenseRange (separableClosurePowerBoundedHom K) := by
  unfold separableClosurePowerBoundedHom
  exact RingHom.denseRange_powerBoundedRestrict _ _ (denseRange_separableClosure K)

/-- The completion of the integers of the separable closure is the integer ring of `C`. -/
def separableClosurePowerBoundedCompletionEquiv :
    Completion (powerBoundedSubring (separableClosure K (SpectralAlgClosure K))) ≃+*
      powerBoundedSubring (CompletedAlgClosure K) :=
  ((separableClosurePowerBoundedHom K).toIntAlgHom.completionAlgEquiv
    (isometry_separableClosurePowerBoundedHom K)
    (denseRange_separableClosurePowerBoundedHom K)).toRingEquiv

@[simp]
theorem separableClosurePowerBoundedCompletionEquiv_coe
    (x : powerBoundedSubring (separableClosure K (SpectralAlgClosure K))) :
    separableClosurePowerBoundedCompletionEquiv K x = separableClosurePowerBoundedHom K x :=
  AlgHom.completionAlgEquiv_coe _ _ _ x

@[simp]
theorem separableClosurePowerBoundedCompletionEquiv_symm_separableClosurePowerBoundedHom
    (x : powerBoundedSubring (separableClosure K (SpectralAlgClosure K))) :
    (separableClosurePowerBoundedCompletionEquiv K).symm (separableClosurePowerBoundedHom K x) =
      (x : Completion _) := by
  rw [← separableClosurePowerBoundedCompletionEquiv_coe, RingEquiv.symm_apply_apply]

/-- The comparison of completed integer rings is an isometry. -/
theorem isometry_separableClosurePowerBoundedCompletionEquiv :
    Isometry (separableClosurePowerBoundedCompletionEquiv K) :=
  AlgHom.isometry_completionAlgEquiv _ _ _

/-- Completing the inclusion of the integer ring into the separable closure gives the
inclusion of the integer ring into `C` under the two completion comparisons. -/
theorem separableClosureCompletionEquiv_mapRingHom_subtype
    (x : Completion (powerBoundedSubring (separableClosure K (SpectralAlgClosure K)))) :
    separableClosureCompletionEquiv K (Completion.mapRingHom
      (powerBoundedSubring (separableClosure K (SpectralAlgClosure K))).subtype (by fun_prop) x) =
      (separableClosurePowerBoundedCompletionEquiv K x : CompletedAlgClosure K) := by
  have hc := (powerBoundedSubring (separableClosure K
    (SpectralAlgClosure K))).isUniformEmbedding_mapRingHom_subtype.isEmbedding.continuous
  refine Completion.induction_on x (isClosed_eq
    ((isometry_separableClosureCompletionEquiv K).continuous.comp hc)
    (continuous_subtypeVal.comp
      (isometry_separableClosurePowerBoundedCompletionEquiv K).continuous))
    fun a ↦ ?_
  rw [Completion.mapRingHom_coe, separableClosureCompletionEquiv_coe,
    separableClosurePowerBoundedCompletionEquiv_coe, coe_separableClosurePowerBoundedHom,
    Subring.subtype_apply]

/-- The field comparison carries the closure of the image of the plus ring onto `C°`. -/
theorem map_topologicalClosure_separableClosurePowerBounded :
    (((powerBoundedSubring (separableClosure K (SpectralAlgClosure K))).map
      Completion.coeRingHom).topologicalClosure).map
        (separableClosureCompletionEquiv K).toRingHom =
      powerBoundedSubring (CompletedAlgClosure K) := by
  apply SetLike.coe_injective
  rw [Subring.coe_map, ← Subring.range_mapRingHom_subtype, ← Set.range_comp]
  have he := funext (separableClosureCompletionEquiv_mapRingHom_subtype K)
  exact (congrArg Set.range he).trans
    (((separableClosurePowerBoundedCompletionEquiv K).surjective.range_comp Subtype.val).trans
      Subtype.range_coe)

variable {K}

/-- The canonical map of integer rings from a finite separable stage to `C`. -/
def finiteSubextensionPowerBoundedHom
    (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K))) :
    powerBoundedSubring E.val →+* powerBoundedSubring (CompletedAlgClosure K) :=
  (separableClosurePowerBoundedHom K).comp
    ((algebraMap E.val _).powerBoundedRestrict isometry_subtypeVal)

/-- The finite-stage inclusion factors through the integers of the separable closure. -/
-- Use this explicitly so that simp can first detect divisibility and contract ideals at E.
theorem finiteSubextensionPowerBoundedHom_apply
    (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))
    (x : powerBoundedSubring E.val) :
    finiteSubextensionPowerBoundedHom E x = separableClosurePowerBoundedHom K
      ((algebraMap E.val (separableClosure K (SpectralAlgClosure K))).powerBoundedRestrict
        isometry_subtypeVal x) :=
  (rfl)

/-- The finite-stage map restricts the composite field embedding through the separable
closure to the integer rings. -/
theorem finiteSubextensionPowerBoundedHom_eq_powerBoundedRestrict
    (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K))) :
    finiteSubextensionPowerBoundedHom E =
      ((Completion.coeRingHom.comp (separableClosure K (SpectralAlgClosure K)).val.toRingHom).comp
        (algebraMap E.val (separableClosure K (SpectralAlgClosure K)))).powerBoundedRestrict
          ((Completion.coe_isometry.comp isometry_subtypeVal).comp isometry_subtypeVal) :=
  (RingHom.powerBoundedRestrict_comp _ _ _ _).symm

@[simp]
theorem coe_finiteSubextensionPowerBoundedHom
    (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))
    (x : powerBoundedSubring E.val) :
    (finiteSubextensionPowerBoundedHom E x : CompletedAlgClosure K) =
      ((x.val.val : SpectralAlgClosure K) : CompletedAlgClosure K) := by
  rw [finiteSubextensionPowerBoundedHom_eq_powerBoundedRestrict]
  exact RingHom.coe_powerBoundedRestrict _ _ x

/-- The maps into the integers of `C` are compatible with the transition maps of
`finiteSubextensionPowerBoundedDiagram`. -/
@[simp]
theorem finiteSubextensionPowerBoundedHom_comp_inclusion
    {E F : FiniteSubextension K (separableClosure K (SpectralAlgClosure K))}
    (h : E.val ≤ F.val) :
    (finiteSubextensionPowerBoundedHom F).comp
      ((_root_.IntermediateField.inclusion h : E.val →+* F.val).powerBoundedRestrict
        (_root_.IntermediateField.isometry_inclusion h)) = finiteSubextensionPowerBoundedHom E := by
  refine RingHom.ext fun x ↦ Subtype.ext ?_
  simp [RingHom.coe_powerBoundedRestrict (_root_.IntermediateField.inclusion h : E.val →+* F.val)
    (_root_.IntermediateField.isometry_inclusion h)]

/-- The inclusion into the integers of `C` reflects divisibility at the finite stage. -/
@[simp]
theorem finiteSubextensionPowerBoundedHom_dvd_iff
    (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))
    {a b : powerBoundedSubring E.val} :
    finiteSubextensionPowerBoundedHom E a ∣ finiteSubextensionPowerBoundedHom E b ↔ a ∣ b := by
  rw [finiteSubextensionPowerBoundedHom_eq_powerBoundedRestrict]
  exact RingHom.powerBoundedRestrict_dvd_iff _ _

/-- A principal ideal extended from a finite stage contracts back to that ideal.
Taking the generator to be a power of a pseudouniformiser gives finite-stage detection. -/
@[simp]
theorem comap_span_singleton_finiteSubextensionPowerBoundedHom
    (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))
    (a : powerBoundedSubring E.val) :
    (Ideal.span {finiteSubextensionPowerBoundedHom E a}).comap
      (finiteSubextensionPowerBoundedHom E) = Ideal.span {a} := by
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton, finiteSubextensionPowerBoundedHom_dvd_iff]

variable (K)

/-- Every finite family of residues of integers of `C` modulo a nonzero ideal has
representatives in the integer ring of a common finite separable extension of `K`. -/
theorem exists_finiteSubextension_quotient_mk_eq
    {I : Ideal (powerBoundedSubring (CompletedAlgClosure K))} (hI : I ≠ ⊥)
    {ι : Type*} [Finite ι] (x : ι → powerBoundedSubring (CompletedAlgClosure K) ⧸ I) :
    ∃ (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))
      (y : ι → powerBoundedSubring E.val),
      ∀ i, Ideal.Quotient.mk I (finiteSubextensionPowerBoundedHom E (y i)) = x i := by
  obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  choose z hz using fun i ↦ Ideal.Quotient.mk_surjective (x i)
  obtain ⟨E, y, hy⟩ := exists_finiteSubextension_dvd_sub K
    (Completion.coeRingHom.comp (separableClosure K (SpectralAlgClosure K)).val.toRingHom)
    (Completion.coe_isometry.comp isometry_subtypeVal) (denseRange_separableClosure K) z ha₀
  refine ⟨E, y, fun i ↦ ?_⟩
  rw [← hz i, eq_comm, Ideal.Quotient.eq, finiteSubextensionPowerBoundedHom_apply]
  exact Ideal.mem_of_dvd I (hy i) ha

end TauCeti.CompletedAlgClosure

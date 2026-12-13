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
* `separableClosureIntegerCompletionEquiv` identifies the completion of the filtered
  colimit of the integer rings of finite subextensions of `Kˢ/K` with the integers of `C`.
  The colimit itself is computed by
  `TauCeti.IntermediateField.isColimitFiniteSubextensionIntegerCocone` with `L = Kˢ`.
* `exists_finiteSubextension_quotient_mk_eq` represents finitely many classes modulo
  any nonzero ideal of the integers of `C` over a common finite separable extension.
* `comap_span_singleton_finiteSubextensionIntegerHom` detects membership in a principal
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

/-- Completing the separable closure gives the same normed field as completing the
algebraic closure, via the extension of the inclusion. -/
def separableClosureCompletionEquiv :
    Completion (separableClosure K (SpectralAlgClosure K)) ≃ₐ[K] CompletedAlgClosure K :=
  AlgEquiv.ofBijective (separableClosure K (SpectralAlgClosure K)).completionEmbedding
    ⟨(separableClosure K (SpectralAlgClosure K)).isometry_completionEmbedding.injective,
      by
        rw [← Set.range_eq_univ, _root_.IntermediateField.range_completionEmbedding]
        exact (denseRange_separableClosure K).closure_range⟩

@[simp]
theorem separableClosureCompletionEquiv_apply
    (x : Completion (separableClosure K (SpectralAlgClosure K))) :
    separableClosureCompletionEquiv K x =
      (separableClosure K (SpectralAlgClosure K)).completionEmbedding x := (rfl)

/-- The comparison on fields preserves distances. -/
theorem isometry_separableClosureCompletionEquiv :
    Isometry (separableClosureCompletionEquiv K) :=
  (separableClosure K (SpectralAlgClosure K)).isometry_completionEmbedding

@[simp]
theorem separableClosureCompletionEquiv_symm_coe
    (x : separableClosure K (SpectralAlgClosure K)) :
    (separableClosureCompletionEquiv K).symm ((x : SpectralAlgClosure K) : CompletedAlgClosure K) =
      (x : Completion _) := by
  rw [AlgEquiv.symm_apply_eq, separableClosureCompletionEquiv_apply,
    _root_.IntermediateField.completionEmbedding_coe]

/-- The inclusion of the integers of the separable closure into the integers of `C`. -/
def separableClosureIntegerHom :
    powerBoundedSubring (separableClosure K (SpectralAlgClosure K)) →+*
      powerBoundedSubring (CompletedAlgClosure K) :=
  RingHom.powerBoundedRestrict
    (Completion.coeRingHom.comp (separableClosure K (SpectralAlgClosure K)).val.toRingHom)
    (Completion.coe_isometry.comp isometry_subtypeVal)

@[simp]
theorem coe_separableClosureIntegerHom
    (x : powerBoundedSubring (separableClosure K (SpectralAlgClosure K))) :
    (separableClosureIntegerHom K x : CompletedAlgClosure K) =
      ((x.val : SpectralAlgClosure K) : CompletedAlgClosure K) := by
  unfold separableClosureIntegerHom
  exact RingHom.coe_powerBoundedRestrict _ _ x

/-- The inclusion of the separable integers in the completed integers is isometric. -/
theorem isometry_separableClosureIntegerHom : Isometry (separableClosureIntegerHom K) := by
  unfold separableClosureIntegerHom
  exact RingHom.isometry_powerBoundedRestrict _ _

/-- The integers of the separable closure are dense in the integers of `C`, including
when `K` is imperfect. -/
theorem denseRange_separableClosureIntegerHom : DenseRange (separableClosureIntegerHom K) := by
  unfold separableClosureIntegerHom
  exact RingHom.denseRange_powerBoundedRestrict _ _ (denseRange_separableClosure K)

/-- The completion of the integers of the separable closure is the integer ring of `C`. -/
def separableClosureIntegerCompletionEquiv :
    Completion (powerBoundedSubring (separableClosure K (SpectralAlgClosure K))) ≃+*
      powerBoundedSubring (CompletedAlgClosure K) :=
  ((separableClosureIntegerHom K).toIntAlgHom.completionAlgEquiv
    (isometry_separableClosureIntegerHom K) (denseRange_separableClosureIntegerHom K)).toRingEquiv

@[simp]
theorem separableClosureIntegerCompletionEquiv_coe
    (x : powerBoundedSubring (separableClosure K (SpectralAlgClosure K))) :
    separableClosureIntegerCompletionEquiv K x = separableClosureIntegerHom K x :=
  AlgHom.completionAlgEquiv_coe _ _ _ x

@[simp]
theorem separableClosureIntegerCompletionEquiv_symm_apply
    (x : powerBoundedSubring (separableClosure K (SpectralAlgClosure K))) :
    (separableClosureIntegerCompletionEquiv K).symm (separableClosureIntegerHom K x) =
      (x : Completion _) := by
  rw [← separableClosureIntegerCompletionEquiv_coe, RingEquiv.symm_apply_apply]

/-- The comparison of completed integer rings is an isometry. -/
theorem isometry_separableClosureIntegerCompletionEquiv :
    Isometry (separableClosureIntegerCompletionEquiv K) :=
  AlgHom.isometry_completionAlgEquiv _ _ _

/-- Completing the inclusion of the integer ring into the separable closure gives the
inclusion of the integer ring into `C` under the two completion comparisons. -/
theorem separableClosureCompletionEquiv_mapRingHom_subtype
    (x : Completion (powerBoundedSubring (separableClosure K (SpectralAlgClosure K)))) :
    separableClosureCompletionEquiv K (Completion.mapRingHom
      (powerBoundedSubring (separableClosure K (SpectralAlgClosure K))).subtype (by fun_prop) x) =
      (separableClosureIntegerCompletionEquiv K x : CompletedAlgClosure K) := by
  have hc := (powerBoundedSubring (separableClosure K
    (SpectralAlgClosure K))).isUniformEmbedding_mapRingHom_subtype.isEmbedding.continuous
  refine Completion.induction_on x (isClosed_eq
    ((isometry_separableClosureCompletionEquiv K).continuous.comp hc)
    (continuous_subtypeVal.comp (isometry_separableClosureIntegerCompletionEquiv K).continuous))
    fun a ↦ ?_
  rw [Completion.mapRingHom_coe, separableClosureCompletionEquiv_apply,
    _root_.IntermediateField.completionEmbedding_coe, separableClosureIntegerCompletionEquiv_coe,
    coe_separableClosureIntegerHom, Subring.subtype_apply]

/-- The field comparison carries the closure of the image of the plus ring onto `C°`. -/
theorem map_topologicalClosure_separableClosureInteger :
    (((powerBoundedSubring (separableClosure K (SpectralAlgClosure K))).map
      Completion.coeRingHom).topologicalClosure).map
        (separableClosureCompletionEquiv K).toRingHom =
      powerBoundedSubring (CompletedAlgClosure K) := by
  apply SetLike.coe_injective
  rw [Subring.coe_map, ← Subring.range_mapRingHom_subtype, ← Set.range_comp]
  have he := funext (separableClosureCompletionEquiv_mapRingHom_subtype K)
  exact (congrArg Set.range he).trans
    (((separableClosureIntegerCompletionEquiv K).surjective.range_comp Subtype.val).trans
      Subtype.range_coe)

variable {K}

/-- The canonical map of integer rings from a finite separable stage to `C`. -/
def finiteSubextensionIntegerHom
    (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K))) :
    powerBoundedSubring E.val →+* powerBoundedSubring (CompletedAlgClosure K) :=
  (separableClosureIntegerHom K).comp
    ((algebraMap E.val _).powerBoundedRestrict isometry_subtypeVal)

@[simp]
theorem coe_finiteSubextensionIntegerHom
    (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))
    (x : powerBoundedSubring E.val) :
    (finiteSubextensionIntegerHom E x : CompletedAlgClosure K) =
      ((x.val.val : SpectralAlgClosure K) : CompletedAlgClosure K) := by
  rw [finiteSubextensionIntegerHom, RingHom.comp_apply, coe_separableClosureIntegerHom]
  exact congrArg (fun z : separableClosure K (SpectralAlgClosure K) ↦
    ((z : SpectralAlgClosure K) : CompletedAlgClosure K))
    (RingHom.coe_powerBoundedRestrict _ _ x)

/-- A principal ideal extended from a finite stage contracts back to that ideal.
Taking the generator to be a power of a pseudouniformiser gives finite-stage detection. -/
@[simp]
theorem comap_span_singleton_finiteSubextensionIntegerHom
    (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))
    (a : powerBoundedSubring E.val) :
    (Ideal.span {finiteSubextensionIntegerHom E a}).comap (finiteSubextensionIntegerHom E) =
      Ideal.span {a} := by
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton, finiteSubextensionIntegerHom,
    RingHom.comp_apply, separableClosureIntegerHom]
  exact (RingHom.powerBoundedRestrict_dvd_iff _ _).trans
    (RingHom.powerBoundedRestrict_dvd_iff _ _)

variable (K)

/-- Every finite family of residues of integers of `C` modulo a nonzero ideal has
representatives in the integer ring of a common finite separable extension of `K`. -/
theorem exists_finiteSubextension_quotient_mk_eq
    {I : Ideal (powerBoundedSubring (CompletedAlgClosure K))} (hI : I ≠ ⊥)
    {ι : Type*} [Finite ι] (x : ι → powerBoundedSubring (CompletedAlgClosure K) ⧸ I) :
    ∃ (E : FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))
      (y : ι → powerBoundedSubring E.val),
      ∀ i, Ideal.Quotient.mk I (finiteSubextensionIntegerHom E (y i)) = x i := by
  obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  choose z hz using fun i ↦ Ideal.Quotient.mk_surjective (x i)
  obtain ⟨E, y, hy⟩ := exists_finiteSubextension_dvd_sub K
    (Completion.coeRingHom.comp (separableClosure K (SpectralAlgClosure K)).val.toRingHom)
    (Completion.coe_isometry.comp isometry_subtypeVal) (denseRange_separableClosure K) z ha₀
  refine ⟨E, y, fun i ↦ ?_⟩
  rw [← hz i, eq_comm, Ideal.Quotient.eq]
  rw [finiteSubextensionIntegerHom, RingHom.comp_apply, separableClosureIntegerHom]
  exact Ideal.mem_of_dvd I (hy i) ha

end TauCeti.CompletedAlgClosure

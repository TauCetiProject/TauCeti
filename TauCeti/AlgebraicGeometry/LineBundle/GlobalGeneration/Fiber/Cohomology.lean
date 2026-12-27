/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Fiber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.Topology.Compactness.Compact

/-!
# Global generation from closed residue fibres

Surjectivity of the degree-zero cohomology comparison makes the pulled-back sections span,
by `span_range_pullbackSections_of_surjective_cohomologyBaseChange_zero`. The pointwise
criterion `Scheme.Modules.exists_mem_nonvanishingLocus_pullback_iff_of_span_eq_top` identifies
generation on the fibre with generation by global sections at the points over the prime. A closed
structure map allows this test at maximal ideals alone.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TopologicalSpace

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- If the degree-zero cohomology comparison is surjective at `p`, the line bundle on
the residue fibre at `p` is globally generated exactly when each point above `p` lies in
the nonvanishing locus of a global section of the original line bundle. -/
theorem isGloballyGenerated_residueFiber_iff
    (L : InvertibleSheaf X) (p : PrimeSpectrum R)
    (hbc : let Y := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R p.asIdeal.ResidueField)
      letI : Y.Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
      Function.Surjective (cohomologyBaseChange (R := R) (R' := p.asIdeal.ResidueField)
        (IsPullback.of_hasPullback (X ↘ Spec (.of R))
          (Spec.algebraMap R p.asIdeal.ResidueField)).toCommSq
        L.obj 0)) :
    (L.residueFiber p).IsGloballyGenerated ↔ ∀ x : X, (X ↘ Spec (.of R)) x = p →
      ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s := by
  let K := p.asIdeal.ResidueField
  let f := X ↘ Spec (.of R)
  let a := Spec.algebraMap R K
  let Y := Limits.pullback f a
  let : Y.Over (Spec (.of K)) := ⟨pullback.snd f a⟩
  let j := pullback.fst f a
  let M := (Scheme.Modules.pullback j).obj L.obj
  let := sectionsBaseModule K M (j ⁻¹ᵁ ⊤)
  have hspan : Submodule.span K (Set.range (j.pullbackSections L.obj ⊤)) = ⊤ :=
    span_range_pullbackSections_of_surjective_cohomologyBaseChange_zero
    (IsPullback.of_hasPullback f a).toCommSq L.obj hbc
  have hs := M.span_eq_top_of_sectionsBaseModule K hspan
  have hrange : Set.range j = f ⁻¹' {p} := by
    -- Write the fibre projection as the pullback projection to use the range formula.
    change Set.range (pullback.fst f a) = _
    rw [Scheme.Pullback.range_fst]
    exact congrArg (Set.preimage f) (PrimeSpectrum.residueField_comap p)
  have he (y : Y) := L.obj.exists_mem_nonvanishingLocus_pullback_iff_of_span_eq_top j ⊤ y hs
  rw [j.preimage_top] at he
  let e := eqToIso (residueFiber_obj L p)
  rw [isGloballyGenerated_iff]
  constructor
  · intro hg x hx
    have hj : x ∈ Set.range j := hrange.symm ▸ hx
    obtain ⟨y, rfl⟩ := hj
    obtain ⟨t, ht⟩ := hg y
    refine (he y).mp ⟨e.hom.app ⊤ t, ?_⟩
    rwa [nonvanishingLocus_hom_app e]
  · intro hg y
    have hy : j y ∈ f ⁻¹' {p} := hrange ▸ Set.mem_range_self y
    obtain ⟨t, ht⟩ := (he y).mpr (hg (j y) hy)
    refine ⟨e.symm.hom.app ⊤ t, ?_⟩
    rwa [nonvanishingLocus_hom_app e.symm]

/-- For a universally closed structure map, form the open generation locus from all global
sections of the original line bundle. If the degree-zero cohomology comparison at `p` is
surjective, then `p` is in this locus exactly when the residue fibre line bundle is globally
generated. -/
theorem mem_fiberSectionGenerationLocus_iff_isGloballyGenerated_residueFiber
    [UniversallyClosed (X ↘ Spec (.of R))] (L : InvertibleSheaf X) (p : PrimeSpectrum R)
    (hbc : let Y := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R p.asIdeal.ResidueField)
      letI : Y.Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
      Function.Surjective (cohomologyBaseChange (R := R) (R' := p.asIdeal.ResidueField)
        (IsPullback.of_hasPullback (X ↘ Spec (.of R))
          (Spec.algebraMap R p.asIdeal.ResidueField)).toCommSq
        L.obj 0)) :
    (p : Spec (.of R)) ∈ L.obj.fiberSectionGenerationLocus (fun s ↦ s) (X ↘ Spec (.of R)) ↔
      (L.residueFiber p).IsGloballyGenerated := by
  exact (L.obj.mem_fiberSectionGenerationLocus_iff (fun s ↦ s)
    (X ↘ Spec (.of R)) (p : Spec (.of R))).trans (L.isGloballyGenerated_residueFiber_iff p hbc).symm

/-- Over an affine base with closed structure map, global generation and surjective
degree-zero cohomology comparison on the closed residue fibres imply global generation. -/
theorem isGloballyGenerated_of_residueFibers (L : InvertibleSheaf X)
    (hf : IsClosedMap (X ↘ Spec (.of R)))
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal → (L.residueFiber p).IsGloballyGenerated)
    (hbc : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      let Y := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R p.asIdeal.ResidueField)
      letI : Y.Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
      Function.Surjective (cohomologyBaseChange (R := R) (R' := p.asIdeal.ResidueField)
        (IsPullback.of_hasPullback (X ↘ Spec (.of R))
          (Spec.algebraMap R p.asIdeal.ResidueField)).toCommSq
        L.obj 0)) : L.IsGloballyGenerated := by
  let f := X ↘ Spec (.of R)
  let U : X.Opens := ⨆ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s
  let V := Set.kernImage f U
  have hV : IsOpen V := isClosedMap_iff_kernImage.mp hf U.isOpen
  have hcover : (Set.univ : Set (Spec (.of R))) ⊆ V :=
    isCompact_univ.subset_of_isClosed_of_forall_isClosed_singleton isClosed_univ hV fun p _ hp ↦ by
      have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hp
      have hgen := (L.isGloballyGenerated_residueFiber_iff p (hbc p hm)).mp (hL p hm)
      intro x he
      obtain ⟨s, hs⟩ := hgen x he
      exact Opens.mem_iSup.mpr ⟨s, hs⟩
  rw [isGloballyGenerated_iff]
  intro x
  have hx : x ∈ U := Set.subset_kernImage_iff.mp hcover (Set.mem_univ (f x))
  exact Opens.mem_iSup.mp hx

end TauCeti.AlgebraicGeometry.InvertibleSheaf

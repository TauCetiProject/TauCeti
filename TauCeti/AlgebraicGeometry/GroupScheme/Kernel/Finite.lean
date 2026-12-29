/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair

/-!
# Homomorphisms with locally quasi-finite or finite kernel

A homomorphism of group schemes locally of finite type is locally quasi-finite exactly when its
scheme-theoretic kernel is locally quasi-finite over the base. A proper homomorphism is finite
exactly when its kernel is finite, and so is a flat homomorphism locally of finite presentation when
it is surjective or the base is a field. The criterion for proper homomorphisms is used to
characterize isogenies of abelian varieties.

## References

* J. S. Milne, *Abelian Varieties*, §8, Proposition 8.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory MonObj

universe u

namespace CategoryTheory.Grp

/-- A homomorphism of group schemes locally of finite type is locally quasi-finite exactly when
its scheme-theoretic kernel is locally quasi-finite over the base. -/
theorem locallyQuasiFinite_iff_locallyQuasiFinite_kernel {S : Scheme.{u}} {G H : Grp (Over S)}
    (f : G ⟶ H) [LocallyOfFiniteType f.hom.hom.left] :
    LocallyQuasiFinite f.hom.hom.left ↔ LocallyQuasiFinite (kernel f).X.hom := by
  refine ⟨MorphismProperty.of_isPullback (TauCeti.GroupScheme.isPullback_kernel_left f), ?_⟩
  intro hkernel
  let i : (kernel f).X ⟶ G.X := (kernel.ι f).hom.hom
  let q := snd (kernel f).X G.X
  let p := (fst (kernel f).X G.X ≫ i) * q
  have h : IsPullback p.left q.left f.hom.hom.left f.hom.hom.left :=
    (TauCeti.isPullback_mul_of_isPullback_one f.hom.hom i
      (TauCeti.GroupScheme.isPullback_kernel_hom f)).map (Over.forget S)
  have hq : LocallyQuasiFinite q.left := by
    dsimp only [q, Over.snd_left]
    infer_instance
  apply locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
  intro y
  by_cases hy : y ∈ Set.range f.hom.hom.left
  · obtain ⟨x, rfl⟩ := hy
    -- The fibre over `x` of the second projection is discrete and has the same dimension.
    have hdim_le : topologicalKrullDim (f.hom.hom.left.fiber (f.hom.hom.left x)) ≤ 0 :=
      (TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback h x).symm.trans_le
        (topologicalKrullDim_zero_of_discreteTopology (q.left.fiber x))
    have := f.hom.hom.left.discreteTopology_fiber_of_topologicalKrullDim_le_zero _ hdim_le
    exact ⟨(f.hom.hom.left.fiberHomeo _).discreteTopology⟩
  · rw [Set.preimage_singleton_eq_empty.mpr hy]
    exact Set.subsingleton_empty.isDiscrete

/-- A proper homomorphism of group schemes is finite exactly when its scheme-theoretic kernel
is finite over the base. -/
theorem isFinite_iff_isFinite_kernel {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H)
    [IsProper f.hom.hom.left] : IsFinite f.hom.hom.left ↔ IsFinite (kernel f).X.hom := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have := (locallyQuasiFinite_iff_locallyQuasiFinite_kernel f).mpr inferInstance
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- A faithfully flat homomorphism of group schemes, locally of finite presentation, is finite
exactly when its scheme-theoretic kernel is finite over the base. -/
theorem isFinite_iff_isFinite_kernel_of_flat {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H)
    [Surjective f.hom.hom.left] [Flat f.hom.hom.left]
    [LocallyOfFinitePresentation f.hom.hom.left] :
    IsFinite f.hom.hom.left ↔ IsFinite (kernel f).X.hom := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have h := (TauCeti.isPullback_mul_of_isPullback_one f.hom.hom (kernel.ι f).hom.hom
    (TauCeti.GroupScheme.isPullback_kernel_hom f)).map (Over.forget S)
  have hs : IsFinite (snd (kernel f).X G.X).left := by
    rw [Over.snd_left]
    infer_instance
  have hf : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme)
      f.hom.hom.left := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong h.flip hf hs

/-- A flat homomorphism of group schemes over a field, locally of finite presentation, is finite
exactly when its scheme-theoretic kernel is finite over the field. It need not be surjective: its
image is an open subgroup scheme, which is closed because the base is a field. -/
theorem isFinite_iff_isFinite_kernel_of_flat_of_field {k : Type u} [Field k]
    {G H : Grp (Over (Spec (.of k)))} (f : G ⟶ H)
    [Flat f.hom.hom.left] [LocallyOfFinitePresentation f.hom.hom.left] :
    IsFinite f.hom.hom.left ↔ IsFinite (kernel f).X.hom := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have hU := isOpenSubgroup_range f f.hom.hom.left.isOpenMap.isOpen_range
  let g := H.openSubgroupLift hU f subset_rfl
  let i := H.openSubgroupι hU
  have hgi : g ≫ i = f := H.openSubgroupLift_openSubgroupι hU f subset_rfl
  have hl : g.hom.hom.left ≫ i.hom.hom.left = f.hom.hom.left :=
    congrArg (fun h : G ⟶ H ↦ h.hom.hom.left) hgi
  have hi : Set.range i.hom.hom.left = Set.range f.hom.hom.left := H.range_openSubgroupι hU
  have : IsClosedImmersion i.hom.hom.left :=
    H.isClosedImmersion_openSubgroupι hU (by
      have h := isClosed_range_of_isOpenImmersion i
      rw [hi] at h
      exact h)
  have hp : IsPullback (𝟙 _) g.hom.hom.left f.hom.hom.left i.hom.hom.left :=
    .of_horiz_isIso_mono ⟨by rw [Category.id_comp, hl]⟩
  have : Flat g.hom.hom.left := MorphismProperty.of_isPullback hp ‹_›
  have : LocallyOfFinitePresentation g.hom.hom.left := MorphismProperty.of_isPullback hp ‹_›
  have : Surjective g.hom.hom.left := ⟨fun u ↦ by
    obtain ⟨x, hx⟩ := hi.subset ⟨u, rfl⟩
    refine ⟨x, i.hom.hom.left.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hl, hx]⟩
  have : IsFinite (kernel g).X.hom := by
    let e : kernel f ≅ kernel g := (kernelIsoOfEq hgi).symm ≪≫ kernelCompMono g i
    let j : (kernel g).X.left ⟶ (kernel f).X.left := e.inv.hom.hom.left
    have : IsIso j :=
      inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso e)).inv)
    rw [← show j ≫ (kernel f).X.hom = (kernel g).X.hom from Over.w e.inv.hom.hom]
    infer_instance
  rw [← hl]
  have := (isFinite_iff_isFinite_kernel_of_flat g).2 this
  infer_instance

end CategoryTheory.Grp

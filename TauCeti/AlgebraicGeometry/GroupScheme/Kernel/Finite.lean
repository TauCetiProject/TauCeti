/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.GroupScheme.Torsor.Kernel
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair

/-!
# Homomorphisms with locally quasi-finite or finite kernel

A homomorphism of group schemes locally of finite type is locally quasi-finite exactly when its
scheme-theoretic kernel is locally quasi-finite over the base. A proper homomorphism is finite
exactly when its kernel is finite, and so is a homomorphism which is an fpqc cover. Over a field it
is enough that the homomorphism be flat and universally open, for instance flat and locally of
finite presentation, and the kernel of a homomorphism from a quasi-compact group scheme is finite as
soon as it is locally quasi-finite. The criterion for proper homomorphisms is used to characterize
isogenies of abelian varieties.

## References

* J. S. Milne, *Abelian Varieties*, §8, Proposition 8.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory MonObj
open TauCeti.AlgebraicGeometry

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

/-- A homomorphism of group schemes which is an fpqc cover, for instance one that is surjective,
flat and locally of finite presentation, is finite exactly when its scheme-theoretic kernel is
finite over the base. -/
theorem isFinite_iff_isFinite_kernel_of_isFpqcCover {S : Scheme.{u}} {G H : Grp (Over S)}
    (f : G ⟶ H) [IsFpqcCover f.hom.hom.left] :
    IsFinite f.hom.hom.left ↔ IsFinite (kernel f).X.hom := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  -- `f` is a torsor under its kernel, base changed to `H`.
  let := kernelAction f
  have : IsFinite ((Over.pullback H.X.hom).mapGrp.obj (kernel f)).X.hom :=
    inferInstanceAs (IsFinite (pullback.snd (kernel f).X.hom H.X.hom))
  have := IsFpqcCover.descendsAlong @IsFinite.{u}
  exact MorphismProperty.of_isTorsor_of_le_fpqcTopology @IsFinite.{u} le_rfl ‹_›
    (isTorsor_fpqcTopology_kernel f)

section Field

variable {k : Type u} [Field k] {G H : Grp (Over (Spec (.of k)))} (f : G ⟶ H)

/-- Let `G` be a quasi-compact group scheme over a field. If the kernel of a homomorphism from `G`
is locally quasi-finite, then it is finite: it is closed in `G`, hence quasi-compact. -/
theorem isFinite_kernel_of_locallyQuasiFinite [QuasiCompact G.X.hom]
    [LocallyQuasiFinite (kernel f).X.hom] : IsFinite (kernel f).X.hom := by
  have := TauCeti.GroupScheme.isClosedImmersion_kernel_ι_hom_hom_left f
  have : QuasiCompact (kernel f).X.hom := by
    rw [← Over.w (kernel.ι f).hom.hom]
    infer_instance
  exact .of_locallyQuasiFinite _

/-- A flat and universally open homomorphism of group schemes over a field, for instance one that is
flat and locally of finite presentation, is finite exactly when its scheme-theoretic kernel is
finite over the field. It need not be surjective: its image is an open subgroup scheme, which is
closed because the base is a field. -/
theorem isFinite_iff_isFinite_kernel_of_flat_of_field [Flat f.hom.hom.left]
    [UniversallyOpen f.hom.hom.left] :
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
  have : UniversallyOpen g.hom.hom.left := MorphismProperty.of_isPullback hp ‹_›
  have : Surjective g.hom.hom.left := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_snd_of_isPullback hp,
      Set.preimage_eq_univ_iff]
    exact hi.le
  have : IsFinite (kernel g).X.hom := by
    let e : kernel f ≅ kernel g := (kernelIsoOfEq hgi).symm ≪≫ kernelCompMono g i
    exact (MorphismProperty.over_iso_iff (@IsFinite : MorphismProperty Scheme.{u})
      ((Grp.forget _).mapIso e)).mp ‹_›
  rw [← hl]
  have := (isFinite_iff_isFinite_kernel_of_isFpqcCover g).2 this
  infer_instance

end Field

end CategoryTheory.Grp

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.DiskSphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.AlgebraicTopology.Disk.RadialPush
import TauCeti.AlgebraicTopology.Singular.Attach

/-!
# Relative classes read on an attached disk

Let `X` be a Hausdorff space covered by a closed subspace `A` and an embedded disk `χ : Dⁿ → X`
which meets `A` exactly in its boundary sphere. Then `χ : (Dⁿ, Sⁿ⁻¹) → (X, A)` induces isomorphisms
on relative singular homology (`TopPair.isIso_singularHomologyMap_of_attach_disk`): the radial push
of the disk is the deformation of a collar of the sphere that
`TopPair.isIso_singularHomologyMap_of_attach` asks for.

So a class `ν` of `Hₘ(X, B)`, for a subspace `B ⊆ A`, has an image in `Hₘ(X, A)` that comes from a
unique class `δ` of `Hₘ(Dⁿ, Sⁿ⁻¹)`. If `ν` generates the local homology `Hₘ(X, X ∖ {o})` at the
centre `o = χ 0` of the disk, then `δ` generates `Hₘ(Dⁿ, Sⁿ⁻¹)`
(`TauCeti.exists_span_eq_top_and_singularHomologyMap_eq`). Indeed `χ` identifies the local
homology of the disk at `0` with that of `X` at `o`, and the relative homology of the disk modulo
its sphere is its local homology at `0`. Thus a generator at a single point replaces the
fundamental class of `(X, B)` by the fundamental class of a disk, however complicated `X` is
away from the disk.

## Main results

* `TopPair.isIso_singularHomologyMap_of_attach_disk`: attaching a disk along its boundary sphere
  is an isomorphism `Hₘ(Dⁿ, Sⁿ⁻¹) ≅ Hₘ(X, A)`.
* `TauCeti.isIso_localHomologyMap_diskCenter`: an embedding of the disk which is open off the
  boundary sphere induces isomorphisms on local homology at the centre.
* `TauCeti.exists_span_eq_top_and_singularHomologyMap_eq`: the image in `Hₘ(X, A)` of a class
  generating the local homology at the centre of the disk is the image of a generator of
  `Hₘ(Dⁿ, Sⁿ⁻¹)`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.1,
  Proposition 2.22, and Section 3.3.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **Attaching a disk along its boundary sphere.** Let `X` be a Hausdorff space covered by a closed
subspace `A` and the image of an injective map `χ : Dⁿ → X` sending exactly the boundary sphere
into `A`. Then `χ` induces isomorphisms `Hₘ(Dⁿ, Sⁿ⁻¹) ≅ Hₘ(X, A)` on relative singular homology,
with coefficients in any abelian category with coproducts. -/
theorem isIso_singularHomologyMap_of_attach_disk {n : ℕ} {X : TopCat.{w}} [T2Space X] {A : Set X}
    (hA : IsClosed A) (χ : diskBoundaryPair.{w} n ⟶ ofSubset A)
    (hχ : Function.Injective (Hom.fst χ))
    (hχA : ∀ w, Hom.fst χ w ∈ A → w ∈ range (TopCat.diskBoundaryInclusion.{w} n))
    (hcover : A ∪ range (Hom.fst χ) = univ) (m : ℕ) :
    IsIso (TopPair.singularHomologyMap χ R m) := by
  have h2 : (0 : ℝ) < 2⁻¹ := by norm_num
  have hcont : Continuous fun w : TopCat.disk.{w} n ↦ ‖w.down.val‖ := by fun_prop
  have : CompactSpace (diskBoundaryPair.{w} n).fst := inferInstanceAs (CompactSpace (TopCat.disk n))
  have : T2Space (ofSubset A).fst := ‹T2Space X›
  refine isIso_singularHomologyMap_of_attach R m χ hA
    ((Hom.fst χ).hom.continuous.isClosedEmbedding hχ) hχA hcover
    (O := {w : TopCat.disk.{w} n | 2⁻¹ < ‖w.down.val‖}) (isOpen_lt continuous_const hcont) ?_
    (TopCat.diskRadialPush n h2.le) (TopCat.diskRadialPush_zero h2.le) ?_ fun w hw ↦ ?_
  · rintro _ ⟨s, rfl⟩
    exact (by norm_num : (2⁻¹ : ℝ) < 1).trans_eq (TopCat.norm_diskBoundaryInclusion s).symm
  · rintro t _ ⟨s, rfl⟩
    exact TopCat.diskRadialPush_diskBoundaryInclusion h2 (by norm_num) t s
  · exact (mem_range_diskBoundaryInclusion_iff _).2
      (TopCat.norm_diskRadialPush_one h2 (le_of_lt hw))

end TopPair

namespace TauCeti

open TopPair

/-- **A disk embedded in a space sees the local homology at its centre.** Let `χ : Dⁿ → X` be an
injective map into a Hausdorff space, sending the open disk onto an open set. Then `χ` induces
isomorphisms `Hₘ(Dⁿ, Dⁿ ∖ {0}) ≅ Hₘ(X, X ∖ {χ 0})`. -/
theorem isIso_localHomologyMap_diskCenter {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Abelian C] (R : C) {n : ℕ} {X : Type w} [TopologicalSpace X] [T2Space X]
    (χ : C(TopCat.disk.{w} n, X)) (hχ : Function.Injective χ)
    (hopen : IsOpen (χ '' (range (TopCat.diskBoundaryInclusion.{w} n))ᶜ)) (m : ℕ) :
    IsIso (localHomologyMap R χ (S := {diskCenter.{w} n}) (T := {χ (diskCenter.{w} n)})
      (fun _ hw ↦ hχ hw) m) := by
  have hS : IsOpen (range (TopCat.diskBoundaryInclusion.{w} n))ᶜ :=
    (TopCat.isClosedEmbedding_diskBoundaryInclusion n).isClosed_range.isOpen_compl
  have hemb : IsEmbedding χ := (χ.continuous.isClosedEmbedding hχ).isEmbedding
  exact isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp R
    (j := ContinuousMap.subtypeVal (range (TopCat.diskBoundaryInclusion.{w} n))ᶜ)
    hS.isOpenEmbedding_subtypeVal χ
    ⟨hemb.comp .subtypeVal, by
      rw [range_comp]
      exact (congrArg (χ '' ·) Subtype.range_coe).symm ▸ hopen⟩
    ⟨diskCenter n, diskCenter_notMem_range_diskBoundaryInclusion n⟩ _ m

/-- **A class generating at the centre of an attached disk comes from a generator of the disk.**
Let `X` be a Hausdorff space covered by a closed subspace `A` and the image of an injective map
`χ : Dⁿ → X` sending exactly the boundary sphere into `A`, and let `ν` be a class of
`Hₘ(X, B; k)`, for a subspace `B ⊆ A`, whose image in the local homology `Hₘ(X, X ∖ {χ 0}; k)`
generates it. Then the image of `ν` in `Hₘ(X, A; k)` is the image under `χ` of a generator of
`Hₘ(Dⁿ, Sⁿ⁻¹; k)`. -/
theorem exists_span_eq_top_and_singularHomologyMap_eq {k : Type w} [Ring k] {n : ℕ} {X : TopCat.{w}}
    [T2Space X] {A B : Set X} (hBA : MapsTo (𝟙 X) B A) (hA : IsClosed A)
    (χ : diskBoundaryPair.{w} n ⟶ ofSubset A)
    (hχ : Function.Injective (Hom.fst χ))
    (hχA : ∀ w, Hom.fst χ w ∈ A → w ∈ range (TopCat.diskBoundaryInclusion.{w} n))
    (hcover : A ∪ range (Hom.fst χ) = univ) {m : ℕ}
    (ν : ((ofSubset B).singularHomology (ModuleCat.of k k) m : ModuleCat k))
    (hB : MapsTo (𝟙 X) B {Hom.fst χ (diskCenter n)}ᶜ)
    (hν : (k ∙ (TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hB) (ModuleCat.of k k) m).hom ν) =
      ⊤) :
    ∃ δ : ((diskBoundaryPair.{w} n).singularHomology (ModuleCat.of k k) m : ModuleCat k),
      (k ∙ δ) = ⊤ ∧ (TopPair.singularHomologyMap χ (ModuleCat.of k k) m).hom δ =
        (TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hBA) (ModuleCat.of k k) m).hom ν := by
  have := isIso_singularHomologyMap_of_attach_disk (ModuleCat.of k k) hA χ hχ hχA hcover m
  obtain ⟨δ, hδ⟩ := (ConcreteCategory.bijective_of_isIso
    (TopPair.singularHomologyMap χ (ModuleCat.of k k) m)).2
      ((TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hBA) (ModuleCat.of k k) m).hom ν)
  refine ⟨δ, ?_, hδ⟩
  -- The centre lies off `A`, and the open disk is the complement of `A`.
  have hoA : Hom.fst χ (diskCenter n) ∉ A := fun h ↦
    diskCenter_notMem_range_diskBoundaryInclusion n (hχA _ h)
  have himage : Hom.fst χ '' (range (TopCat.diskBoundaryInclusion.{w} n))ᶜ = Aᶜ := by
    refine Subset.antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨w, hw, rfl⟩ h
      exact hw (hχA w h)
    · obtain ⟨w, rfl⟩ := (hcover.symm ▸ mem_univ x : x ∈ A ∪ _).resolve_left hx
      exact ⟨w, fun hw ↦ hx (mapsTo_range_map_of_hom χ hw), rfl⟩
  have hAo : MapsTo (𝟙 X) A {Hom.fst χ (diskCenter n)}ᶜ := fun x hx h ↦ hoA (h ▸ hx)
  -- Both `(Dⁿ, Sⁿ⁻¹) ⟶ (Dⁿ, Dⁿ ∖ {0})` and `(Dⁿ, Dⁿ ∖ {0}) ⟶ (X, X ∖ {χ 0})` induce isomorphisms.
  have h₁ := isIso_singularHomologyMap_diskBoundaryPairToComplDiskCenter (ModuleCat.of k k) n m
  have hχo : MapsTo (Hom.fst χ) {diskCenter n}ᶜ {Hom.fst χ (diskCenter n)}ᶜ :=
    fun _ hw h ↦ hw (hχ h)
  have h₂ : IsIso (TopPair.singularHomologyMap (ofSubsetMap (Hom.fst χ) hχo)
      (ModuleCat.of k k) m) :=
    localHomologyMap_def (ModuleCat.of k k) (Hom.fst χ).hom _ m ▸
      isIso_localHomologyMap_diskCenter (X := X) (ModuleCat.of k k) (Hom.fst χ).hom hχ
        (himage ▸ hA.isOpen_compl) m
  -- Their composite is `χ` followed by the restriction to the centre.
  have hfac := congrArg (TopPair.singularHomologyMap · (ModuleCat.of k k) m)
    (hom_ext_of_fst (f := χ ≫ ofSubsetMap (𝟙 X) hAo)
      (g := diskBoundaryPairToComplDiskCenter n ≫ ofSubsetMap (Hom.fst χ) hχo) (by
        rw [Hom.fst_comp, Hom.fst_comp, ofSubsetMap_fst, diskBoundaryPairToComplDiskCenter_fst]
        exact (Category.comp_id _).trans ((ofSubsetMap_fst _ hχo).symm.trans
          (Category.id_comp _).symm)))
  simp only [singularHomologyMap_comp] at hfac
  have hν' : (TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hAo) (ModuleCat.of k k) m).hom
      ((TopPair.singularHomologyMap χ (ModuleCat.of k k) m).hom δ) =
        (TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hB) (ModuleCat.of k k) m).hom ν := by
    rw [hδ, ← ModuleCat.comp_apply, ← singularHomologyMap_comp,
      ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hB (Category.id_comp _)]
  rw [← hν', ← ModuleCat.comp_apply, hfac, ModuleCat.comp_apply] at hν
  exact (ModuleCat.span_singleton_apply_eq_top_iff _).1
    ((ModuleCat.span_singleton_apply_eq_top_iff _).1 hν)

end TauCeti

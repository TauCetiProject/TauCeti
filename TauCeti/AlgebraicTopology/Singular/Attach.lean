/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.DiskSphere
public import TauCeti.AlgebraicTopology.Singular.RelativeHomeomorphism
public import TauCeti.Topology.Homotopy.Attach
public import TauCeti.Topology.Maps.IsClosedEmbedding
import TauCeti.AlgebraicTopology.Disk.RadialPush

/-!
# Relative homology of an attachment

Let `P = (A, S)` be a topological pair and let `Z` be obtained from a closed subset `X` by attaching
`A` along `S` through a map of pairs `f : (A, S) ⟶ (Z, X)`: the map `φ : A → Z` underlying `f` is a
closed embedding, it sends a point into `X` only if the point lies in `S`, and `X` together with the
image of `φ` is all of `Z`. Suppose that `S` has an open neighbourhood `O` in `A` and that there is
a deformation `H` of `A`, starting at the identity, which fixes `S` pointwise and pushes `O` into
`S` at time one. Then `f` induces isomorphisms `Hₙ(A, S) ≅ Hₙ(Z, X)` on
relative singular homology, with coefficients in any abelian category with coproducts, in every
degree (`TopPair.isIso_singularHomologyMap_of_attach`).

This is the homology of a relative homeomorphism out of a good pair. Typical instances are the
attachment of a closed disc along its boundary sphere, where `O` is the outer half of the disc and
`H` the radial push onto the sphere (`TopPair.isIso_singularHomologyMap_of_attach_disk`), and of the
disc bundle of a vector bundle along its sphere bundle, where the same push runs in every fibre.

This is the case of a closed embedding of the theorem on relative homeomorphisms
(`TopPair.isIso_singularHomologyMap_ofSubsetMap_of_neighborhoodDeformation`). The deformation `H`
extends by the identity of `X` to `Z` (`Topology.IsClosedEmbedding.attachDeformation`), and the
extension pushes the open set `X ∪ φ(O)` (`Topology.IsClosedEmbedding.isOpen_union_image`) into `X`.

## Main results

* `TopPair.isIso_singularHomologyMap_of_attach`: attaching along a subspace with a deformation
  neighbourhood induces isomorphisms on relative singular homology.
* `TopPair.isIso_singularHomologyMap_of_attach_disk`: attaching a disk along its boundary sphere
  is an isomorphism `Hₘ(Dⁿ, Sⁿ⁻¹) ≅ Hₘ(X, A)`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.1,
  Proposition 2.22 and its proof (good pairs and excision).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti
open scoped unitInterval

universe w v u

namespace TopPair

variable {P : TopPair.{w}} {Z : TopCat.{w}} {X : Set Z} {O : Set P.fst}

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ)

/-- **Attaching along a subspace with a deformation neighbourhood induces isomorphisms on relative
homology.** Let `f : (A, S) ⟶ (Z, X)` be a map of pairs with `X` closed in `Z`, whose map
`φ : A → Z` is a closed embedding sending a point into `X` only if it lies in `S`, and such that
`X` together with the image of `φ` is all of `Z`. Let `O` be an open neighbourhood of `S` in `A`,
and `H : I × A → A` a deformation starting at the identity, fixing `S` pointwise, and pushing `O`
into `S` at time one. Then `f` induces isomorphisms
`Hₙ(A, S) ≅ Hₙ(Z, X)` on relative singular homology, with coefficients in any abelian category with
coproducts, in every degree. -/
theorem isIso_singularHomologyMap_of_attach (f : P ⟶ ofSubset X) (hX : IsClosed X)
    (hf : IsClosedEmbedding (Hom.fst f)) (hfX : ∀ a, Hom.fst f a ∈ X → a ∈ range P.map)
    (hcover : X ∪ range (Hom.fst f) = univ) (hO : IsOpen O) (hSO : range P.map ⊆ O)
    (H : C(I × P.fst, P.fst)) (hH₀ : ∀ a, H (0, a) = a)
    (hHS : ∀ t, ∀ a ∈ range P.map, H (t, a) = a)
    (hH₁ : ∀ a ∈ O, H (1, a) ∈ range P.map) :
    IsIso (TopPair.singularHomologyMap f R n) := by
  have hfS := mapsTo_range_map_of_hom f
  let N : NeighborhoodDeformation X :=
    { deformation := hf.attachDeformation hX hfX hcover H hHS
      deformation_zero := hf.attachDeformation_zero hX hfX hcover H hHS hH₀
      mapsTo_deformation := fun t z hz ↦
        mem_of_eq_of_mem (hf.attachDeformation_apply_of_mem hX hfX hcover H hHS t hz) hz
      preimage_deformation_one_mem_nhdsSet := Filter.mem_of_superset
        ((hf.isOpen_union_image hO (fun a ha ↦ hSO (hfX a ha)) hcover).mem_nhdsSet.2
          subset_union_left)
        fun _ hz ↦ hf.attachDeformation_one_mem hX hfX hcover H hHS hfS hH₁ hz }
  have hhomeo : IsHomeomorph (Xᶜ.restrictPreimage (Hom.fst f)) :=
    isHomeomorph_iff_isEmbedding_surjective.2 ⟨.restrictPreimage _ hf.isEmbedding, fun ⟨z, hz⟩ ↦ by
      obtain ⟨a, rfl⟩ := (hcover.symm ▸ mem_univ z : z ∈ X ∪ _).resolve_left hz
      exact ⟨⟨a, hz⟩, rfl⟩⟩
  have := isIso_singularHomologyMap_ofSubsetMap_of_neighborhoodDeformation R (Y := Z) (Hom.fst f)
    hfS hfX hX hhomeo N H hH₀
    (fun t a ↦ (hf.attachDeformation_apply hX hfX hcover H hHS t a).symm) n
  have := (singularHomologyMapIso R (isoOfSubsetRange P) n).isIso_hom
  rw [← isoOfSubsetRange_hom_comp_ofSubsetMap f, singularHomologyMap_comp]
  exact IsIso.comp_isIso' this ‹_›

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

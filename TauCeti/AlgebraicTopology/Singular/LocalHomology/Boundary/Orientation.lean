/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass

/-!
# The boundary orientation of a compact manifold with collared boundary

Let `X` be a compact Hausdorff space and `ι : M → X` an open embedding of an oriented
`(n + 1)`-manifold `M`, whose complement `∂X = X ∖ ι(M)` is the image of a collared map, as for a
compact topological manifold with boundary or with corners. The connecting morphism of the pair
`(X, ∂X)` sends the relative fundamental class `[X, ∂X]`
(`TauCeti.HomologicalOrientation.fundamentalClassRel`) to a fundamental class of `∂X`
(`TauCeti.HomologicalOrientation.isFundamentalClass_singularHomologyδ_fundamentalClassRel`). When
`∂X` is itself an `n`-manifold, as the boundary of a topological manifold with corners is, its local
images are therefore the local orientations of an orientation of `∂X`, the **boundary
orientation** (`TauCeti.HomologicalOrientation.boundary`): the orientation for which the
fundamental class of the boundary is the boundary of the relative fundamental class,
`[∂X] = ∂[X, ∂X]` (`TauCeti.HomologicalOrientation.fundamentalClass_boundary`). Reversing the
orientation of `M` reverses it (`TauCeti.HomologicalOrientation.boundary_neg`).

The boundary orientation is local. For a collar `c : ∂X × [0, 1) → X` of the boundary, its local
orientation at `z ∈ ∂X` is the image of the local orientation of `M` at the point `c (z, 1 / 2)`
under the collar suspension `Hₙ₊₁(X, X ∖ {c (z, 1 / 2)}) ≅ Hₙ(∂X, ∂X ∖ {z})`
(`TauCeti.IsCollar.localHomologySuccIso`,
`TauCeti.HomologicalOrientation.coe_boundary_apply_eq_localHomologySuccIso`). In particular, on a
connected interior with nonempty boundary, the boundary orientation determines the orientation
(`TauCeti.HomologicalOrientation.boundary_injective`).

So a chain of `X` relative to `∂X` representing `[X, ∂X]` has as boundary a cycle representing
the fundamental class of `∂X` for the boundary orientation. For a compact oriented manifold with
corners, whose faces have interiors open in `∂X`, the boundary orientation restricts to the face
interiors along their open embeddings (`TauCeti.HomologicalOrientation.comap`). Integral fundamental
chains of compactified trajectory spaces compare it there with the product orientation of each
face, which is a product of lower-dimensional trajectory spaces.

## Main definitions

* `TauCeti.HomologicalOrientation.boundary`: the boundary orientation of a compact manifold with
  collared boundary, when the boundary is a manifold.

## Main results

* `TauCeti.HomologicalOrientation.coe_boundary_apply`: its local orientation at `z` is the image of
  `∂[X, ∂X]` in the local homology of `∂X` at `z`.
* `TauCeti.HomologicalOrientation.fundamentalClass_boundary`: the fundamental class of the boundary
  is `∂[X, ∂X]`.
* `TauCeti.HomologicalOrientation.boundary_neg`: reversing the orientation of the interior reverses
  the boundary orientation.
* `TauCeti.HomologicalOrientation.coe_boundary_apply_eq_localHomologySuccIso`: the boundary
  orientation at `z` is the collar suspension of the interior orientation at `c (z, 1 / 2)`.
* `TauCeti.HomologicalOrientation.boundary_injective`: on a connected interior with nonempty
  boundary, the boundary orientation determines the orientation.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3: fundamental
  classes of compact manifolds with boundary, whose boundary map gives the fundamental class of the
  boundary.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 and the
  orientation relation (5.11), where fundamental chains relative to the boundary of oriented
  compactified trajectory spaces have boundary the signed sum of the fundamental chains of the
  faces.
-/

public section

noncomputable section

open CategoryTheory Set Topology Module

namespace TauCeti

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
  (o : HomologicalOrientation M E (n + 1)) (hn : finrank ℝ E = n + 1) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f) {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F ↥((range ι)ᶜ : Set X)]

/-- **The boundary orientation.** Let `X` be a compact Hausdorff space containing an oriented
`(n + 1)`-manifold `M` as an open subset `ι(M)`, whose complement `∂X` is collared and is itself an
`n`-manifold, modelled on `F`. The boundary orientation of `∂X` is the orientation whose local
orientation at each point is the local image of `∂[X, ∂X]`, the image of the relative fundamental
class under the connecting morphism `Hₙ₊₁(X, ∂X; ℤ) ⟶ Hₙ(∂X; ℤ)`. Its fundamental class is
`∂[X, ∂X]` (`TauCeti.HomologicalOrientation.fundamentalClass_boundary`). -/
def boundary : HomologicalOrientation ↥((range ι)ᶜ : Set X) F n :=
  ofIsFundamentalClass (o.isFundamentalClass_singularHomologyδ_fundamentalClassRel hn hι hιf hf)

/-- The local orientation of the boundary orientation at `z` is the image of `∂[X, ∂X]` in the
local homology `Hₙ(∂X, ∂X ∖ {z}; ℤ)`. -/
@[simp]
theorem coe_boundary_apply (z : ↥((range ι)ᶜ : Set X)) :
    (o.boundary (F := F) hn hι hιf hf z).val =
      singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) z n
        ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) n rfl (o.fundamentalClassRel hn hι hιf hf)) :=
  coe_ofIsFundamentalClass_apply _ z

/-- **The fundamental class of the boundary is the boundary of the relative fundamental class**:
for the boundary orientation, `[∂X] = ∂[X, ∂X]` in `Hₙ(∂X; ℤ)`. -/
@[simp]
theorem fundamentalClass_boundary [CompactSpace ↥((range ι)ᶜ : Set X)] (hF : finrank ℝ F = n) :
    (o.boundary (F := F) hn hι hιf hf).fundamentalClass hF =
      (TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) n rfl (o.fundamentalClassRel hn hι hιf hf) :=
  fundamentalClass_ofIsFundamentalClass hF _

/-- **Reversing the orientation of the interior reverses the boundary orientation.** -/
@[simp]
theorem boundary_neg : (-o).boundary (F := F) hn hι hιf hf = -o.boundary hn hι hιf hf :=
  ext fun z ↦ Subtype.ext <| by
    rw [neg_apply, LocalOrientation.coe_neg, coe_boundary_apply, coe_boundary_apply,
      fundamentalClassRel_neg]
    exact (congrArg (singularHomologyToLocalHomology _ z n) (map_neg _ _)).trans (map_neg _ _)

/-- The image of the relative fundamental class in the local homology at a point `p = ι x` of the
interior is the image of the local orientation at `x`. This is
`TauCeti.HomologicalOrientation.localHomologyRestriction_fundamentalClassRel` at a point given
only up to the equation `ι x = p`. -/
private lemma localHomologyRestriction_fundamentalClassRel_of_eq {x : M} {p : X} (hx : ι x = p) :
    localHomologyRestriction (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (mem_range.2 ⟨x, hx⟩)) (n + 1)
        (o.fundamentalClassRel hn hι hιf hf) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩
        (by rintro y (hy : ι y = p); exact hι.injective (hy.trans hx.symm)) (n + 1) (o x).val := by
  subst hx
  rw [o.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x,
    localHomologyIsoOfIsOpenEmbedding_hom]

/-- **The boundary orientation read off a collar.** Let `c` be a collar of the boundary
`∂X = X ∖ ι(M)` and `z ∈ ∂X`, and let `x ∈ M` be the interior point with `ι x = c (z, 1 / 2)`.
The local orientation of the boundary orientation at `z` is the image of the local orientation of
`M` at `x`, first in the local homology of `X` at `c (z, 1 / 2)` and then under the collar
suspension `Hₙ₊₁(X, X ∖ {c (z, 1 / 2)}) ≅ Hₙ(∂X, ∂X ∖ {z})`
(`TauCeti.IsCollar.localHomologySuccIso`). So the boundary orientation near `z` depends only on the
orientation of `M` along the collar. -/
theorem coe_boundary_apply_eq_localHomologySuccIso
    {c : ↥((range ι)ᶜ : Set X) × Ico (0 : ℝ) 1 → X}
    (hc : IsCollar (Subtype.val : ↥((range ι)ᶜ : Set X) → X) c) (z : ↥((range ι)ᶜ : Set X))
    {x : M} (hx : ι x = c (z, ⟨1 / 2, by norm_num, by norm_num⟩)) :
    (o.boundary (F := F) hn hι hιf hf z).val =
      (hc.localHomologySuccIso (ModuleCat.of ℤ (ULift.{0} ℤ)) z n).hom
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩
          (by rintro y (hy : ι y = _); exact hι.injective (hy.trans hx.symm)) (n + 1)
          (o x).val) := by
  rw [coe_boundary_apply, hc.singularHomologyToLocalHomology_singularHomologyδ]
  exact congrArg _ (o.localHomologyRestriction_fundamentalClassRel_of_eq hn hι hιf hf hx)

/-- **The boundary orientation determines the orientation of a connected interior.** If the
interior `M` is connected and the boundary `∂X` is nonempty, two orientations of `M` with the same
boundary orientation are equal: along a collar, the boundary orientation at a point `z` determines
the orientation of `M` at the point `c (z, 1 / 2)`, and an orientation of a connected manifold is
determined by its value at one point. -/
theorem boundary_injective [ConnectedSpace M] [Nonempty ↥((range ι)ᶜ : Set X)] :
    Function.Injective fun o : HomologicalOrientation M E (n + 1) ↦
      o.boundary (F := F) hn hι hιf hf := by
  intro o₁ o₂ h
  obtain ⟨z⟩ := ‹Nonempty ↥((range ι)ᶜ : Set X)›
  obtain ⟨c, hc⟩ := isCollared_iff.1
    ((by rw [hιf, compl_compl] : range f = (range ι)ᶜ) ▸ hf.subtypeVal_range)
  obtain ⟨x, hx⟩ := hc.apply_half_mem z
  have hpre : ι ⁻¹' {c (z, ⟨1 / 2, by norm_num, by norm_num⟩)} = {x} := by
    rw [← hx, ← image_singleton, hι.injective.preimage_image]
  have := isIso_localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩ hι hpre
    isClosed_singleton (singleton_subset_iff.2 ⟨x, hx⟩) (n + 1)
  refine eq_of_apply_eq (x := x) (Subtype.ext ?_)
  have key := congrArg (fun o : HomologicalOrientation _ F n ↦ (o z).val) h
  simp only [o₁.coe_boundary_apply_eq_localHomologySuccIso hn hι hιf hf hc z hx,
    o₂.coe_boundary_apply_eq_localHomologySuccIso hn hι hιf hf hc z hx] at key
  exact ConcreteCategory.injective_of_mono_of_preservesPullback _
    (ConcreteCategory.injective_of_mono_of_preservesPullback _ key)

end HomologicalOrientation

end TauCeti

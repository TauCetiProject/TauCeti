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
`n`-manifold `M`, whose complement `∂X = X ∖ ι(M)` is the image of a collared map, as for a
compact topological manifold with boundary or with corners. The connecting morphism of the pair
`(X, ∂X)` sends the relative fundamental class `[X, ∂X]`
(`TauCeti.HomologicalOrientation.fundamentalClassRel`) to a fundamental class of `∂X`
(`TauCeti.HomologicalOrientation.isFundamentalClass_singularHomologyδ_fundamentalClassRel`). When
`∂X` is itself a manifold of dimension `m`, with `m + 1 = n`, as the boundary of a topological
manifold with corners is, its local images are therefore the local orientations of an orientation
of `∂X`, the **boundary orientation** (`TauCeti.HomologicalOrientation.boundary`): the orientation
for which the fundamental class of the boundary is the boundary of the relative fundamental class,
`[∂X] = ∂[X, ∂X]` (`TauCeti.HomologicalOrientation.fundamentalClass_boundary`). Reversing the
orientation of `M` reverses it (`TauCeti.HomologicalOrientation.boundary_neg`).

The boundary orientation is local. For a collar `c : ∂X × [0, 1) → X` of the boundary, its local
orientation at `z ∈ ∂X` is the image of the local orientation of `M` at the point `c (z, 1 / 2)`
under the collar suspension `Hₘ₊₁(X, X ∖ {c (z, 1 / 2)}) ≅ Hₘ(∂X, ∂X ∖ {z})`
(`TauCeti.IsCollar.localHomologySuccIso`,
`TauCeti.HomologicalOrientation.coe_boundary_apply_eq_localHomologySuccIso`). The collar may be a
local one: for a collar of an open part `D` of `∂X` whose points of positive depth lie outside
`∂X`, the boundary orientation at `z ∈ D` is the collar suspension of the local orientation of `M`
at `c (z, 1 / 2)`, followed by the inclusion of `D` into `∂X`
(`TauCeti.HomologicalOrientation.coe_boundary_apply_eq_localHomologySuccIso_of_subset`). The
boundary orientation at a point of an open face of a manifold with corners can thus be computed in
a chart at that point. In particular, on a connected interior with nonempty boundary, the boundary
orientation determines the orientation (`TauCeti.HomologicalOrientation.boundary_injective`).

So a chain of `X` relative to `∂X` representing `[X, ∂X]` has as boundary a cycle representing
the fundamental class of `∂X` for the boundary orientation. For a compact oriented manifold with
corners, whose faces have interiors open in `∂X`, the boundary orientation restricts to the face
interiors along their open embeddings (`TauCeti.HomologicalOrientation.comap`). Integral fundamental
chains of compactified trajectory spaces compare it there with the product orientation of each
face, which is a product of lower-dimensional trajectory spaces.

Local orientations are integral local homology classes with coefficients `ULift ℤ`, while cubical
chains carry coefficients `ℤ`. Read with coefficients `ℤ` through the change of coefficients
`TopPair.uliftIntSingularHomologyIso`, the local orientation of the boundary orientation at a point
`z` of `∂X` is the image of the boundary of the relative fundamental class in the local homology of
`∂X` at `z` (`TauCeti.HomologicalOrientation.uliftIntSingularHomologyIso_hom_coe_boundary_apply`),
which is the form in which it meets cubical fundamental chains.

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
* `TauCeti.HomologicalOrientation.boundary_congr`: the boundary orientation does not depend on the
  collared map presenting the boundary.
* `TauCeti.HomologicalOrientation.uliftIntSingularHomologyIso_hom_coe_boundary_apply`: the same
  description of the local orientation, read with coefficients `ℤ`.
* `TauCeti.HomologicalOrientation.coe_boundary_apply_eq_localHomologySuccIso`: the boundary
  orientation at `z` is the collar suspension of the interior orientation at `c (z, 1 / 2)`.
* `TauCeti.HomologicalOrientation.coe_boundary_apply_eq_localHomologySuccIso_of_subset`: the same
  for a local collar of an open part of the boundary.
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
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n m : ℕ}

section Boundary

variable (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f) {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F ↥((range ι)ᶜ : Set X)]
  (hnm : m + 1 = n)

/-- **The boundary orientation.** Let `X` be a compact Hausdorff space containing an oriented
`n`-manifold `M` as an open subset `ι(M)`, whose complement `∂X` is collared and is itself a
manifold modelled on `F`, of dimension `m = n - 1` in the cases of interest. The boundary
orientation of `∂X` is the orientation whose local orientation at each point is the local image of
`∂[X, ∂X]`, the image of the relative fundamental class under the connecting morphism
`Hₙ(X, ∂X; ℤ) ⟶ Hₘ(∂X; ℤ)`. Its fundamental class is `∂[X, ∂X]`
(`TauCeti.HomologicalOrientation.fundamentalClass_boundary`). -/
def boundary : HomologicalOrientation ↥((range ι)ᶜ : Set X) F m :=
  ofIsFundamentalClass (μ := (TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n m hnm (o.fundamentalClassRel hn hι hιf hf)) <| by
    subst hnm
    exact o.isFundamentalClass_singularHomologyδ_fundamentalClassRel hn hι hιf hf

/-- The local orientation of the boundary orientation at `z` is the image of `∂[X, ∂X]` in the
local homology `Hₘ(∂X, ∂X ∖ {z}; ℤ)`. -/
@[simp]
theorem coe_boundary_apply (z : ↥((range ι)ᶜ : Set X)) :
    (o.boundary (F := F) hn hι hιf hf hnm z).val =
      singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) z m
        ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) n m hnm (o.fundamentalClassRel hn hι hιf hf)) :=
  coe_ofIsFundamentalClass_apply _ z

/-- **The fundamental class of the boundary is the boundary of the relative fundamental class**:
for the boundary orientation, `[∂X] = ∂[X, ∂X]` in `Hₘ(∂X; ℤ)`. -/
@[simp]
theorem fundamentalClass_boundary [CompactSpace ↥((range ι)ᶜ : Set X)] (hF : finrank ℝ F = m) :
    (o.boundary (F := F) hn hι hιf hf hnm).fundamentalClass hF =
      (TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n m hnm (o.fundamentalClassRel hn hι hιf hf) :=
  fundamentalClass_ofIsFundamentalClass hF _

/-- **Reversing the orientation of the interior reverses the boundary orientation.** -/
@[simp]
theorem boundary_neg : (-o).boundary (F := F) hn hι hιf hf hnm = -o.boundary hn hι hιf hf hnm :=
  ext fun z ↦ Subtype.ext <| by
    rw [neg_apply, LocalOrientation.coe_neg, coe_boundary_apply, coe_boundary_apply,
      fundamentalClassRel_neg]
    exact (congrArg (singularHomologyToLocalHomology _ z m) (map_neg _ _)).trans (map_neg _ _)

/-- The boundary orientation does not depend on the collared map `f` presenting the boundary
`∂X = X ∖ ι(M)`, only on the boundary itself. -/
theorem boundary_congr {N' : Type*} [TopologicalSpace N'] {f' : N' → X}
    (hιf' : range ι = (range f')ᶜ) (hf' : IsCollared f') :
    o.boundary (F := F) hn hι hιf' hf' hnm = o.boundary hn hι hιf hf hnm :=
  ext fun z ↦ Subtype.ext <| by
    rw [coe_boundary_apply, coe_boundary_apply, o.fundamentalClassRel_congr hn hι hιf hf hιf' hf']

/-- **The boundary orientation with coefficients `ℤ`.** Read with coefficients `ℤ`, the local
orientation of the boundary orientation at `z` is the image of the boundary `∂[X, ∂X]` of the
relative fundamental class in the local homology of `∂X` at `z`. -/
theorem uliftIntSingularHomologyIso_hom_coe_boundary_apply (z : ↥((range ι)ᶜ : Set X)) :
    (TopPair.uliftIntSingularHomologyIso
        (TopPair.ofSubset (X := TopCat.of ↥((range ι)ᶜ : Set X)) {z}ᶜ) m).hom
        (o.boundary (F := F) hn hι hιf hf hnm z).val =
      singularHomologyToLocalHomology (ModuleCat.of ℤ ℤ) z m
        ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ (ModuleCat.of ℤ ℤ) n
          m hnm ((TopPair.uliftIntSingularHomologyIso _ n).hom
            (o.fundamentalClassRel hn hι hιf hf))) := by
  -- The change of coefficients commutes with the connecting morphism and with the map to the
  -- local homology at `z`.
  have e₁ := congr(($(TopPair.singularHomologyδ_comp_uliftInt
    (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))) n m hnm)).hom
      (o.fundamentalClassRel hn hι hιf hf))
  have e₂ := congr(($(TopPair.singularHomologyπ_comp_uliftIntSingularHomologyIso_hom
    (TopPair.ofSubset (X := TopCat.of ↥((range ι)ᶜ : Set X)) {z}ᶜ) m)).hom
      ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n m hnm (o.fundamentalClassRel hn hι hιf hf)))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁ e₂
  rw [← e₁, coe_boundary_apply]
  exact (congrArg _ (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _)).trans
    (e₂.trans (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _).symm)

end Boundary

section Collar

variable (o : HomologicalOrientation M E (m + 1)) (hn : finrank ℝ E = m + 1)
  (hι : IsOpenEmbedding ι) (hιf : range ι = (range f)ᶜ) (hf : IsCollared f) {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F ↥((range ι)ᶜ : Set X)]

/-- The image of the relative fundamental class in the local homology at a point `p = ι x` of the
interior is the image of the local orientation at `x`. This is
`TauCeti.HomologicalOrientation.localHomologyRestriction_fundamentalClassRel` at a point given
only up to the equation `ι x = p`. -/
private lemma localHomologyRestriction_fundamentalClassRel_of_eq {x : M} {p : X} (hx : ι x = p) :
    localHomologyRestriction (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (mem_range.2 ⟨x, hx⟩)) (m + 1)
        (o.fundamentalClassRel hn hι hιf hf) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩
        (by rintro y (hy : ι y = p); exact hι.injective (hy.trans hx.symm)) (m + 1) (o x).val := by
  subst hx
  rw [o.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x,
    localHomologyIsoOfIsOpenEmbedding_hom]

/-- **The boundary orientation read off a collar.** Let `c` be a collar of the boundary
`∂X = X ∖ ι(M)` and `z ∈ ∂X`, and let `x ∈ M` be the interior point with `ι x = c (z, 1 / 2)`.
The local orientation of the boundary orientation at `z` is the image of the local orientation of
`M` at `x`, first in the local homology of `X` at `c (z, 1 / 2)` and then under the collar
suspension `Hₘ₊₁(X, X ∖ {c (z, 1 / 2)}) ≅ Hₘ(∂X, ∂X ∖ {z})`
(`TauCeti.IsCollar.localHomologySuccIso`). So the boundary orientation near `z` depends only on the
orientation of `M` along the collar. -/
theorem coe_boundary_apply_eq_localHomologySuccIso
    {c : ↥((range ι)ᶜ : Set X) × Ico (0 : ℝ) 1 → X}
    (hc : IsCollar (Subtype.val : ↥((range ι)ᶜ : Set X) → X) c) (z : ↥((range ι)ᶜ : Set X))
    {x : M} (hx : ι x = c (z, CollarModel.half)) :
    (o.boundary (F := F) hn hι hιf hf rfl z).val =
      (hc.localHomologySuccIso (ModuleCat.of ℤ (ULift.{0} ℤ)) z m).hom
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩
          (by rintro y (hy : ι y = _); exact hι.injective (hy.trans hx.symm)) (m + 1)
          (o x).val) := by
  rw [coe_boundary_apply, hc.singularHomologyToLocalHomology_singularHomologyδ]
  exact congrArg _ (o.localHomologyRestriction_fundamentalClassRel_of_eq hn hι hιf hf hx)

/-- **The boundary orientation read off a local collar.** Let `D` be an open part of the boundary
`∂X = X ∖ ι(M)`, collared in `X` by `c` whose points of positive depth lie outside `∂X`, as for a
local collar in the sense of M. Brown (`TauCeti.IsLocallyCollaredAt`), and let `z ∈ D` and `x ∈ M`
with `ι x = c (z, 1 / 2)`. The local orientation of the boundary orientation at `z` is the image of
the local orientation of `M` at `x`, first in the local homology of `X` at `c (z, 1 / 2)`, then
under the collar suspension `Hₘ₊₁(X, X ∖ {c (z, 1 / 2)}) ≅ Hₘ(D, D ∖ {z})`
(`TauCeti.IsCollar.localHomologySuccIso`), and finally under the inclusion of `D` into `∂X`. So
the boundary orientation at `z` is determined by the orientation of `M` along any local collar
above `z`, which need not extend to a collar of the whole boundary. -/
theorem coe_boundary_apply_eq_localHomologySuccIso_of_subset {D : Set X}
    (hD : D ⊆ (range ι)ᶜ) (hDo : IsOpen ((↑) ⁻¹' D : Set ↥((range ι)ᶜ : Set X)))
    {c : ↥D × Ico (0 : ℝ) 1 → X} (hc : IsCollar (Subtype.val : ↥D → X) c)
    (hcD : ∀ q, c q ∈ (range ι)ᶜ → (q.2 : ℝ) = 0) (z : ↥D) {x : M}
    (hx : ι x = c (z, CollarModel.half)) :
    (o.boundary (F := F) hn hι hιf hf rfl (Set.inclusion hD z)).val =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.inclusion hD)
        (T := {Set.inclusion hD z}) (ContinuousMap.preimage_inclusion_singleton hD z).subset m
        ((hc.localHomologySuccIso (ModuleCat.of ℤ (ULift.{0} ℤ)) z m).hom
          (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩
            (by rintro y (hy : ι y = _); exact hι.injective (hy.trans hx.symm)) (m + 1)
            (o x).val)) := by
  rw [coe_boundary_apply,
    hc.singularHomologyToLocalHomology_singularHomologyδ_of_subset _ z hD hDo hcD]
  exact congrArg _ (congrArg _
    (o.localHomologyRestriction_fundamentalClassRel_of_eq hn hι hιf hf hx))

/-- **The boundary orientation determines the orientation of a connected interior.** If the
interior `M` is connected and the boundary `∂X` is nonempty, two orientations of `M` with the same
boundary orientation are equal: along a collar, the boundary orientation at a point `z` determines
the orientation of `M` at the point `c (z, 1 / 2)`, and an orientation of a connected manifold is
determined by its value at one point. -/
theorem boundary_injective [ConnectedSpace M] [Nonempty ↥((range ι)ᶜ : Set X)] :
    Function.Injective fun o : HomologicalOrientation M E (m + 1) ↦
      o.boundary (F := F) hn hι hιf hf rfl := by
  intro o₁ o₂ h
  obtain ⟨z⟩ := ‹Nonempty ↥((range ι)ᶜ : Set X)›
  obtain ⟨c, hc⟩ := isCollared_iff.1
    ((by rw [hιf, compl_compl] : range f = (range ι)ᶜ) ▸ hf.subtypeVal_range)
  obtain ⟨x, hx⟩ := notMem_compl_iff.1 (hc.apply_half_notMem z)
  have hpre : ι ⁻¹' {c (z, CollarModel.half)} = {x} := by
    rw [← hx, ← image_singleton, hι.injective.preimage_image]
  have := isIso_localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩ hι hpre
    isClosed_singleton (singleton_subset_iff.2 ⟨x, hx⟩) (m + 1)
  refine eq_of_apply_eq (x := x) (Subtype.ext ?_)
  have key := congrArg (fun o : HomologicalOrientation _ F m ↦ (o z).val) h
  simp only [o₁.coe_boundary_apply_eq_localHomologySuccIso hn hι hιf hf hc z hx,
    o₂.coe_boundary_apply_eq_localHomologySuccIso hn hι hιf hf hc z hx] at key
  exact ConcreteCategory.injective_of_mono_of_preservesPullback _
    (ConcreteCategory.injective_of_mono_of_preservesPullback _ key)

end Collar

end HomologicalOrientation

end TauCeti

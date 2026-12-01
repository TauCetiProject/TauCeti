/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass

/-!
# The boundary orientation

Let `X` be a compact Hausdorff space and `ι : M → X` an open embedding of an oriented `n`-manifold
`M`, whose complement `∂X = X ∖ ι(M)` is collared, as for a compact topological manifold with
boundary or with corners. The connecting morphism of the pair `(X, ∂X)` sends the relative
fundamental class `[X, ∂X]` (`TauCeti.HomologicalOrientation.fundamentalClassRel`) to a fundamental
class of `∂X`
(`TauCeti.HomologicalOrientation.isFundamentalClass_singularHomologyδ_fundamentalClassRel`).
When `∂X` is itself a manifold of dimension `m = n - 1`, the local images of this class are the
local orientations of an orientation of `∂X`, the **boundary orientation**
(`TauCeti.HomologicalOrientation.boundary`).

The boundary orientation is what the boundary of a fundamental chain relative to the boundary
is compared with: for compactified trajectory spaces of a Morse function, the boundary
orientation of each face is compared with its product orientation, and the comparison decides
the signs in the boundary formula for integral fundamental chains.

Local orientations are integral local homology classes with coefficients `ULift ℤ`, while cubical
chains carry coefficients `ℤ`. Read with coefficients `ℤ` through the change of coefficients
`TopPair.uliftIntSingularHomologyIso`, the local orientation of the boundary orientation at a point
`a` of `∂X` is the image of the boundary of the relative fundamental class in the local homology of
`∂X` at `a` (`TauCeti.HomologicalOrientation.uliftIntSingularHomologyIso_hom_coe_boundary_apply`),
which is the form in which it meets cubical fundamental chains.

## Main definitions

* `TauCeti.HomologicalOrientation.boundary`: the boundary orientation of `∂X`.

## Main results

* `TauCeti.HomologicalOrientation.coe_boundary_apply`: its local orientation at `a` is the image
  of `∂[X, ∂X]` in the local homology of `∂X` at `a`.
* `TauCeti.HomologicalOrientation.boundary_neg`: reversing the orientation reverses the boundary
  orientation.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3: fundamental
  classes of compact manifolds with boundary and Lefschetz duality.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Section 5.2, the boundary
  orientations of compactified trajectory spaces.
-/

public section

noncomputable section

open CategoryTheory Set Topology Module

namespace TauCeti

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F M] {n m : ℕ}
  (o : HomologicalOrientation M F n) (hn : finrank ℝ F = n) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E ↥(range ι)ᶜ] (hnm : m + 1 = n)

/-- **The boundary orientation.** Let `X` be a compact Hausdorff space containing an oriented
`n`-manifold `M` as an open subset `ι(M)` whose complement `∂X` is collared, and let `∂X` be
modelled on a space `E`, of dimension `m = n - 1` in the cases of interest. The boundary
orientation of `∂X` is the orientation whose local orientation at each point is the image of
`∂[X, ∂X]`, the boundary of the relative fundamental class, in the local homology of `∂X` there
(`TauCeti.HomologicalOrientation.coe_boundary_apply`): `∂[X, ∂X]` is a fundamental class of `∂X`
(`TauCeti.HomologicalOrientation.isFundamentalClass_singularHomologyδ_fundamentalClassRel`). -/
def boundary : HomologicalOrientation ↥(range ι)ᶜ E m :=
  ofIsFundamentalClass (μ := (TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n m hnm (o.fundamentalClassRel hn hι hιf hf)) <| by
    subst hnm
    exact o.isFundamentalClass_singularHomologyδ_fundamentalClassRel hn hι hιf hf

/-- The local orientation of the boundary orientation at `a` is the image of the boundary
`∂[X, ∂X]` of the relative fundamental class in the local homology of `∂X` at `a`. -/
@[simp]
theorem coe_boundary_apply (a : ↥(range ι)ᶜ) :
    (o.boundary hn hι hιf hf hnm (E := E) a).val =
      singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) a m
        ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) n m hnm (o.fundamentalClassRel hn hι hιf hf)) :=
  coe_ofIsFundamentalClass_apply _ a

/-- Reversing the orientation reverses the boundary orientation. -/
@[simp]
theorem boundary_neg : (-o).boundary hn hι hιf hf hnm (E := E) = -o.boundary hn hι hιf hf hnm :=
  ext fun a ↦ Subtype.ext <| by
    rw [neg_apply, LocalOrientation.coe_neg, coe_boundary_apply, coe_boundary_apply,
      fundamentalClassRel_neg, map_neg]
    exact map_neg _ _

/-- **The boundary orientation with coefficients `ℤ`.** Read with coefficients `ℤ`, the local
orientation of the boundary orientation at `a` is the image of the boundary `∂[X, ∂X]` of the
relative fundamental class in the local homology of `∂X` at `a`. -/
theorem uliftIntSingularHomologyIso_hom_coe_boundary_apply (a : ↥(range ι)ᶜ) :
    (TopPair.uliftIntSingularHomologyIso (TopPair.ofSubset (X := TopCat.of ↥(range ι)ᶜ) {a}ᶜ)
        m).hom (o.boundary hn hι hιf hf hnm (E := E) a).val =
      singularHomologyToLocalHomology (ModuleCat.of ℤ ℤ) a m
        ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ (ModuleCat.of ℤ ℤ) n
          m hnm ((TopPair.uliftIntSingularHomologyIso _ n).hom
            (o.fundamentalClassRel hn hι hιf hf))) := by
  -- The change of coefficients commutes with the connecting morphism and with the map to the
  -- local homology at `a`.
  have e₁ := congr(($(TopPair.singularHomologyδ_comp_uliftInt
    (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))) n m hnm)).hom
      (o.fundamentalClassRel hn hι hιf hf))
  have e₂ := congr(($(TopPair.singularHomologyπ_comp_uliftIntSingularHomologyIso_hom
    (TopPair.ofSubset (X := TopCat.of ↥(range ι)ᶜ) {a}ᶜ) m)).hom
      ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n m hnm (o.fundamentalClassRel hn hι hιf hf)))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁ e₂
  rw [← e₁, coe_boundary_apply]
  exact (congrArg _ (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _)).trans
    (e₂.trans (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _).symm)

end HomologicalOrientation

end TauCeti

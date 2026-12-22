/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Blowup.Tower.Valuation
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Factorization
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Defs
import TauCeti.AlgebraicGeometry.Scheme.Normal

/-!
# Modifications of regular surfaces are dominated by point blowups

Let `X` be a regular Noetherian integral scheme of dimension at most two and `p : W ⟶ X` a
modification, a proper birational morphism, from a normal scheme `W` of dimension at most two.
Then a finite sequence of blowups of `X` in closed points, each regular of dimension two, maps to
`W` over `X`: there are a regular point tower `T` over `X` and a morphism `g` from its top to `W`
with `g ≫ p = T.toBase`
(`AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_comp_eq_toBase`). This is the
elimination of the indeterminacy of the inverse rational map from `X` to `W` by quadratic
transformations (Zariski). Applied to the projection to `X` of a normal model dominating a
regular proper model and an arbitrary proper model of a curve over a discrete valuation ring, it
gives their common resolution
(`TauCeti.Model.exists_isProper_isRegular_nonempty_hom`).

## Implementation notes

The modification `p` is an isomorphism away from finitely many closed points of `X`, its centre.
The points `η` of `W` of codimension one over the centre are finitely many, since they lie outside
the nonempty open preimage of the iso locus of `p`
(`TauCeti.AlgebraicGeometry.CodimensionOnePoint.finite_setOfPred_notMem`), and each has a discrete
valuation ring as local ring because `W` is normal. The non-closed ones among them are the generic
points of the curves that `p` contracts. One regular point tower `T : Z ⟶ X` separates all of these
non-closed points: for each of them the canonical morphism `Spec 𝒪_{W,η} ⟶ X` lifts to `Z` with a
centre which is not a closed point
(`AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_forall_lift_not_isClosed_of_specializes`).
A modification of `X` from a normal Noetherian integral scheme which separates the curves
contracted by `p` in this way factors through `p`
(`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_forall_lift_not_isClosed`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_comp_eq_toBase`: a modification of a
  regular Noetherian surface by a normal scheme of dimension at most two is dominated by a regular
  point tower.

## References

* O. Zariski, *The reduction of the singularities of an algebraic surface*, Ann. of Math. (2) 40
  (1939), 639–689.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem V.5.5 (elimination of
  indeterminacy) and Corollary V.5.4.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Chapter 9
  (birational morphisms of regular fibred surfaces and their factorization).
* [The Stacks Project, Lemma 54.17.1](https://stacks.math.columbia.edu/tag/0C5R), factoring a
  modification of regular surfaces by point blowups.
-/

public section

noncomputable section

open CategoryTheory Limits IsLocalRing Order TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- **Modifications of regular surfaces are dominated by point blowups** (Zariski). Let `X` be a
regular Noetherian integral scheme of dimension at most two and `p : W ⟶ X` a modification from a
normal scheme of dimension at most two. Then there are a tower `T` of blowups of `X` at closed
points at which the current scheme is regular of dimension two, and a morphism `g` from the top of
`T` to `W` with `g ≫ p = T.toBase`. -/
theorem Scheme.Hom.exists_isRegularPointTower_comp_eq_toBase {X W : Scheme.{u}} [IsIntegral X]
    [IsNoetherian X] [IsRegular X] (hX : topologicalKrullDim X ≤ 2) [IsNormalScheme W]
    (hW : topologicalKrullDim W ≤ 2) (p : W ⟶ X) [IsModification p] :
    ∃ (n : ℕ) (Z : Scheme.{u}) (T : BlowupTower X n Z) (g : Z ⟶ W),
      BlowupTower.IsRegularPointTower X T ∧ g ≫ p = T.toBase := by
  have := (IsModification.birational p).irreducibleSpace
  have : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced W
  have : IsNoetherian W := isNoetherian_of_finiteType p
  -- The points of codimension one over the centre of `p`, finitely many as the generic point of
  -- `W` lies over the iso locus. The non-closed ones are the generic points of contracted curves.
  have hSfin : {η ∈ p ⁻¹' p.centre | coheight η = 1}.Finite := by
    have : Nonempty p.isoLocus := (IsModification.dense_isoLocus p).nonempty.to_subtype
    have : Nonempty (p ⁻¹ᵁ p.isoLocus) := ⟨⟨genericPoint W, p.mem_preimage.mpr
      (p.genericPoint_eq_of_isDominant ▸ Scheme.genericPoint_mem p.isoLocus)⟩⟩
    exact ((CodimensionOnePoint.finite_setOfPred_notMem (p ⁻¹ᵁ p.isoLocus)).image
      Subtype.val).subset fun η ⟨hη, h1⟩ ↦
        ⟨⟨η, h1⟩, fun h ↦ p.mem_isoLocus_iff_notMem_centre.mp (p.mem_preimage.mp h) hη, rfl⟩
  -- One regular point tower `T` separates the non-closed ones.
  obtain ⟨n, Z, T, hT, hlift⟩ :=
    p.exists_isRegularPointTower_forall_lift_not_isClosed_of_specializes
      (S := {η ∈ p ⁻¹' p.centre | coheight η = 1 ∧ ¬ IsClosed ({η} : Set W)})
      (hSfin.subset fun η hη ↦ ⟨hη.1, hη.2.1⟩)
      (fun η hη ↦ IsNormalScheme.isDiscreteValuationRing_stalk η hη.2.1)
      (fun η hη ↦ by
        obtain ⟨y, hy, hycl⟩ := isClosed_closure.exists_closed_singleton
          ⟨η, subset_closure (Set.mem_singleton η)⟩
        refine ⟨y, specializes_iff_mem_closure.mpr hy, fun h ↦ hη.2.2 (h ▸ hycl), ?_⟩
        exact ((specializes_iff_mem_closure.mpr hy).map p.continuous).mem_closed
          (p.centre_subset_closedPoints hX hη.1) rfl)
      (fun _ _ ↦ inferInstance) (fun η hη ↦ p.ringKrullDim_stalk_eq_two_of_mem_centre hX hη.1)
  have := hT.isRegular
  have := hT.isModification_toBase
  have : IsNoetherian Z := isNoetherian_of_finiteType T.toBase
  obtain ⟨g, hg⟩ := p.exists_comp_eq_of_forall_lift_not_isClosed hW T.toBase
    fun η hη h1 hcl ↦ hlift η ⟨hη, h1, hcl⟩
  exact ⟨n, Z, T, g, hT, hg⟩

end AlgebraicGeometry

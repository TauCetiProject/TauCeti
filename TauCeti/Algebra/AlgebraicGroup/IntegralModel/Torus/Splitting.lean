/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Torus
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.Algebra.Bialgebra.GroupLike.Descent
import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Henselian
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RingTheory.TensorProduct.LocalRing

/-!
# Tori with a reductive model split over an unramified extension

Let `O` be a discrete valuation ring with fraction field `K` and let `T` be a torus over `K` with a
reductive model over `O`. If `O` is henselian with algebraically closed residue field, such as the
ring of integers of the completed maximal unramified extension of a local field, then the model is
diagonalizable over `O`, and so `T` is split. In general `T` splits over the fraction field of every
extension `O → O'` of `O` to such a ring.

The model splits over the local ring `O'` of a finite separable extension of `K`
(`TauCeti.IntegralModel.SmoothModel.IsReductive.groupLikeSetSpan_localRing_eq_top`). If the residue
field is algebraically closed, `O' ⊗[O] O'` is a local ring, so its spectrum is connected and the
characters over `O'` descend to `O`. The extension `O'` may well be ramified.

## Main results

* `TauCeti.IntegralModel.SmoothModel.IsReductive.span_groupLike_eq_top`: a reductive model of a
  torus over a henselian discrete valuation ring with algebraically closed residue field is
  diagonalizable.
* `TauCeti.IntegralModel.SmoothModel.IsReductive.splitsOver`: a torus with a reductive model over
  `O` splits over the fraction field of every such ring that extends `O`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984), 4.6.31.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), §1.10 and §3.8.
* B. Conrad, *Reductive group schemes* (2014), Appendix B.
-/

public section

open CategoryTheory IsLocalRing
open scoped TensorProduct

universe u

namespace TauCeti.IntegralModel.SmoothModel

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {T : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- **A reductive model of a torus is diagonalizable if the residue field is algebraically
closed.** Let `O` be a henselian discrete valuation ring with algebraically closed residue field.
The coordinate ring of a reductive model over `O` of a torus is spanned over `O` by its group-like
elements, the characters. -/
theorem IsReductive.span_groupLike_eq_top [HenselianLocalRing O] [IsAlgClosed (ResidueField O)]
    {𝒢 : SmoothModel O K T} (h𝒢 : 𝒢.IsReductive) (hT : torusCommHopfAlgProperty K T) :
    Submodule.span O (Set.range (GroupLike.val (R := O) (A := 𝒢.coord))) = ⊤ := by
  obtain ⟨E, hE⟩ := hT.exists_finiteDVRExtension_split O
  have hspan := h𝒢.groupLikeSetSpan_localRing_eq_top E hE
  have := E.isIntegral_localRing
  have : IsLocalRing (E.localRing ⊗[O] E.localRing) :=
    Algebra.TensorProduct.isLocalRing_of_algebraMap_residueField_surjective
      E.algebraMap_residueField_surjective
  have : Module.FaithfullyFlat O E.localRing := .of_flat_of_isLocalHom
  exact span_groupLike_eq_top_of_connectedSpace_tensorProduct
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1 hspan)

/-- **A torus with a reductive model over `O` is unramified.** Let `O'` be a henselian discrete
valuation ring over `O` with algebraically closed residue field and fraction field `L`. A torus over
the fraction field `K` of `O` that has a reductive model over `O` splits over `L`. -/
theorem IsReductive.splitsOver {𝒢 : SmoothModel O K T}
    (h𝒢 : 𝒢.IsReductive) (hT : torusCommHopfAlgProperty K T)
    (O' L : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [HenselianLocalRing O']
    [IsAlgClosed (ResidueField O')] [Field L] [Algebra O' L] [IsFractionRing O' L]
    [Algebra O O'] [Algebra K L] [Algebra O L] [IsScalarTower O O' L] [IsScalarTower O K L] :
    MultiplicativeType.SplitsOver K L T := by
  have h := (isReductive_baseChange O' L
    ((isReductive_iff_reductiveCommHopfAlgPropertyOver 𝒢).mp h𝒢)).span_groupLike_eq_top
      (hT.baseChange L)
  have h' := span_one_tmul_eq_top (A := L) h
  let i := CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso (𝒢.baseChange O' L).genericFiberIso)
  refine Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1 <|
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv i.toCoalgEquiv).1 <|
      Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.2 <| eq_top_iff.2 <| h'.ge.trans ?_
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun g ↦
    ⟨groupLikeBaseChange g, val_groupLikeBaseChange g⟩)

end TauCeti.IntegralModel.SmoothModel

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Surjective
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Fiber.Vanishing
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# The first direct image of the structure sheaf of a proper flat family

Let `f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme with `H²(X_s, 𝒪) = 0` on
the fibre at every point `s` of `S`, and suppose that every fibre has only constant global
functions: `dim_{κ(s)} H⁰(X_s, 𝒪) = 1` for every `s`. Then

* `R¹ f_* 𝒪_X` is finite locally free
  (`AlgebraicGeometry.Scheme.Hom.isFiniteLocallyFree_higherDirectImage_one_trivial`);
* its formation commutes with every base change `S' ⟶ S`
  (`AlgebraicGeometry.Scheme.Hom.isIso_higherDirectImageBaseChange_one_trivial`); this does not
  need the hypothesis on global functions;
* its rank at `s` is `dim_{κ(s)} H¹(X_s, 𝒪)`, for a curve the arithmetic genus of the fibre
  (`AlgebraicGeometry.Scheme.Hom.rank_higherDirectImage_one_trivial`), which is therefore a
  locally constant function of `s`
  (`AlgebraicGeometry.Scheme.Hom.isLocallyConstant_fiberCohomologyFinrank_one_trivial`).

For a morphism of relative dimension at most one the hypothesis on `H²` holds by
`AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_fiber_of_two_le_of_relativeDimensionLE_one`,
so the results apply to families of curves.

The base need not be reduced, so this is not a case of Grauert's theorem. The proof is by
descending induction on the degree in the theorem on cohomology and base change. As `H²` vanishes
on the fibres, the base change map in degree one is bijective at every point
(`Scheme.Modules.bijective_cohomologyBaseChange_of_forall_subsingleton_cohomology_succ_fiber`).
The base change map in degree zero is surjective at `s` because its target `H⁰(X_s, 𝒪)` is the line
spanned by the restriction of the unit section
(`CommSq.surjective_cohomologyBaseChange_zero_of_pullbackSections_ne_zero_of_finrank_eq_one`).
Surjectivity in degrees zero and one at the closed points of an affine open of `S` makes
`R¹ f_* 𝒪_X` free near them
(`Scheme.Modules.projective_cohomology_succ_iff_forall_surjective_cohomologyBaseChange`).

## References

* [The Stacks Project, Lemma 109.9.3, Tag 0E1J](https://stacks.math.columbia.edu/tag/0E1J):
  for a family of curves with `H⁰(X_s, 𝒪) = κ(s)`, the sheaf `R¹ f_* 𝒪_X` is finite locally free
  and its formation, like that of `f_* 𝒪_X = 𝒪_S`, commutes with base change. There the base is
  arbitrary and the reduction to the Noetherian case is by a limit argument; here the base is
  locally Noetherian.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.11, for the descending
  induction.
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Module
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S] [Flat f]
  (hvan : ∀ s : S, Subsingleton
    (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj (InvertibleSheaf.trivial X).obj) 2))

include hvan in
/-- **The first direct image of the structure sheaf commutes with base change.** Let `f : X ⟶ S`
be a proper flat morphism to a locally Noetherian scheme, not necessarily reduced, with
`H²(X_s, 𝒪) = 0` on the fibre at every point `s` of `S`. Then for every cartesian square
`g' ≫ f = f' ≫ g` the base change map `g^* R¹ f_* 𝒪_X ⟶ R¹ f'_* g'^* 𝒪_X` is an isomorphism. -/
theorem isIso_higherDirectImageBaseChange_one_trivial {S' X' : Scheme.{u}} {g : S' ⟶ S}
    {f' : X' ⟶ S'} {g' : X' ⟶ X} (H : IsPullback g' f' f g) :
    IsIso ((higherDirectImageBaseChange H.w 1).app (InvertibleSheaf.trivial X).obj) :=
  f.isIso_higherDirectImageBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints_succ _
    (fun U : S.affineOpens ↦ U.val) (fun U ↦ U.property)
    (fun _ x _ ↦ (InvertibleSheaf.trivial X).obj.flat_stalk_over_target f x) 1 (fun _ _ _ ↦ hvan _)
    (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) H

variable (h : ∀ s : S, fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 0 s = 1)

include hvan h in
/-- **The first direct image of the structure sheaf is finite locally free.** Let `f : X ⟶ S` be a
proper flat morphism to a locally Noetherian scheme, not necessarily reduced. If `H²(X_s, 𝒪) = 0`
and `dim_{κ(s)} H⁰(X_s, 𝒪) = 1` on the fibre of `f` at every point `s` of `S`, for instance if the
fibres are geometrically connected and geometrically reduced curves, then `R¹ f_* 𝒪_X` is finite
locally free. -/
theorem isFiniteLocallyFree_higherDirectImage_one_trivial :
    isFiniteLocallyFree S ((f.higherDirectImage 1).obj (InvertibleSheaf.trivial X).obj) := by
  let M := (InvertibleSheaf.trivial X).obj
  refine f.isFiniteLocallyFree_higherDirectImage_of_finite_projective_cohomology M 1
    (fun U : S.affineOpens ↦ U.val) (fun U ↦ U.property) (iSup_affineOpens_eq_top S)
    fun ⟨U, hU⟩ ↦ ?_
  let := f.preimageOverAffineOpen hU
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU fun x _ ↦ (InvertibleSheaf.trivial X).obj.flat_stalk_over_target f x
  -- In degree one the base change map to a closed fibre is bijective, as `H²` vanishes there.
  refine ⟨hfin 1, (projective_cohomology_succ_iff_forall_surjective_cohomologyBaseChange _ hN hfin
    fun I _ ↦ (bijective_cohomologyBaseChange_of_forall_subsingleton_cohomology_succ_fiber _ hN hfin
      (fun I _ ↦
        (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
          M hU 2 I).mp (hvan _)) (IsPullback.of_hasPullback _ _)).surjective).mpr fun I hI ↦ ?_⟩
  -- In degree zero its target is a line. In particular the fibre is nonempty, so the restriction
  -- of the unit section, which vanishes nowhere, pulls back to a nonzero section of it.
  have h₀ := (f.fiberCohomologyFinrank_eq_finrank_cohomology_pullback_preimageOverAffineOpen hU M 0
    ⟨I, hI.isPrime⟩).symm.trans (h _)
  have hnt := nontrivial_of_finrank_eq_succ h₀
  have : Nonempty ↥(pullback ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) I.ResidueField)))) :=
    not_isEmpty_iff.mp fun _ ↦
      not_subsingleton_iff_nontrivial.mpr hnt (subsingleton_cohomology_of_isEmpty _ 0)
  obtain ⟨t, ht⟩ := (InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top
    (InvertibleSheaf.trivial X)).1 LineBundleClass.mk_trivial
  exact CommSq.surjective_cohomologyBaseChange_zero_of_pullbackSections_ne_zero_of_finrank_eq_one
    _ _ (Scheme.Hom.pullbackSections_ne_zero_of_nonvanishingLocus_eq_top _
      (s := (f ⁻¹ᵁ U).ι.pullbackSectionsLE M ⊤ ⊤ (f ⁻¹ᵁ U).ι.preimage_top.ge t)
      (by rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_top, ht, Scheme.Hom.preimage_top]))
    h₀

/-- **The rank of the first direct image of the structure sheaf.** Let `f : X ⟶ S` be a proper
flat morphism to a locally Noetherian scheme with `H²(X_s, 𝒪) = 0` and
`dim_{κ(s)} H⁰(X_s, 𝒪) = 1` on the fibre at every point `s` of `S`. Then the rank of the finite
locally free sheaf `R¹ f_* 𝒪_X` at `s` is `dim_{κ(s)} H¹(X_s, 𝒪)`. -/
theorem rank_higherDirectImage_one_trivial (s : S) :
    FiniteLocallyFreeSheaf.rank ⟨(f.higherDirectImage 1).obj (InvertibleSheaf.trivial X).obj,
      f.isFiniteLocallyFree_higherDirectImage_one_trivial hvan h⟩ s =
        fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 1 s :=
  f.rank_higherDirectImage_eq_fiberCohomologyFinrank _ 1 s _
    (f.isIso_higherDirectImageBaseChange_one_trivial hvan
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)))

include hvan h in
/-- **The dimension of the first cohomology of the structure sheaf of the fibres is locally
constant.** Let `f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme. If
`H²(X_s, 𝒪) = 0` and `dim_{κ(s)} H⁰(X_s, 𝒪) = 1` on the fibre of `f` at every point `s` of `S`,
then `s ↦ dim_{κ(s)} H¹(X_s, 𝒪)` is a locally constant function on `S`; for curves, this dimension
is the arithmetic genus of the fibre. -/
theorem isLocallyConstant_fiberCohomologyFinrank_one_trivial :
    IsLocallyConstant (fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 1) := by
  let E : FiniteLocallyFreeSheaf S := ⟨(f.higherDirectImage 1).obj (InvertibleSheaf.trivial X).obj,
    f.isFiniteLocallyFree_higherDirectImage_one_trivial hvan h⟩
  have hE : fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 1 = E.rank :=
    funext fun s ↦ (f.rank_higherDirectImage_one_trivial hvan h s).symm
  rw [hE]
  exact E.rank.isLocallyConstant

end AlgebraicGeometry.Scheme.Hom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Length

/-!
# The degree of the determinant of a vector bundle on a curve

On a proper scheme `X` of dimension at most one over a field `k`, possibly singular, reducible or
nonreduced, the degree of a vector bundle `E` of constant rank `r` is the degree of its determinant
`det E = ⋀ʳ E`:

  `deg E = deg det E`

(Stacks, Lemma 0DJ5), where `deg E = χ(X, E) - r · χ(X, 𝒪_X)` is
`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree` and the degree of the line bundle `det E` is
`InvertibleSheaf.eulerDegree`.

The determinant commutes with restriction to a closed subscheme
(`FiniteLocallyFreeSheaf.pullbackDeterminantIso`), and degrees on `X` are determined on its integral
closed curves (`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_mul_of_forall_isCurveOver`),
so it suffices to treat a proper integral curve `X`. There the proof compares both sides along
monomorphisms. A monomorphism `φ : E ⟶ F` of vector bundles of
the same rank on a Noetherian integral scheme of dimension at most one is an isomorphism at the
generic point, so its cokernel is supported on finitely many points
(`FiniteLocallyFreeSheaf.finite_setOf_nontrivial_stalk_cokernel`). Its top exterior power
`⋀ʳ φ : det E ⟶ det F` is again a monomorphism, since over a domain the exterior powers of an
injective map out of a free module are injective
(`FiniteLocallyFreeSheaf.mono_determinant_map_hom`), and its cokernel has the same
Euler characteristic as that of `φ` (`Scheme.Modules.eulerCharBelow_cokernel_exteriorPower_top`).
So both `deg` and `deg ∘ det` increase by `χ(X, F ⧸ E)` along `φ`
(`FiniteLocallyFreeSheaf.FixedRank.eulerDegree_determinant_obj_eq_add_eulerCharBelow_cokernel`),
and their difference `deg det E - deg E` is the same for `E` and `F`.

An invariant of vector bundles of constant rank on such a curve that is unchanged along
monomorphisms takes the value of the trivial bundle everywhere
(`FiniteLocallyFreeSheaf.FixedRank.apply_eq_apply_free_of_forall_mono`), and both degrees vanish on
the trivial bundle `𝒪_X^r`.

## Main declarations

* `FiniteLocallyFreeSheaf.FixedRank.eulerDegree_determinant_obj_eq_add_eulerCharBelow_cokernel`:
  on a proper integral curve, `deg det F = deg det E + χ(X, F ⧸ E)` for a monomorphism `E ⟶ F` of
  vector bundles of constant rank `r`;
* `FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_eulerDegree_determinant_obj`:
  `deg E = deg det E` on a proper integral curve;
* `FixedRank.vectorBundleDegree_eq_eulerDegree_determinant_obj_of_topologicalKrullDim_le_one`:
  `deg E = deg det E` on a proper scheme of dimension at most one.

## References

* [The Stacks Project, Lemma 33.44.8, Tag 0DJ5](https://stacks.math.columbia.edu/tag/0DJ5): the
  degree of a vector bundle is the degree of its determinant.
* W. Fulton, *Intersection Theory*, Appendix A.2 (cokernel length and determinant).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Scheme.Modules

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

namespace FiniteLocallyFreeSheaf

variable {X : Scheme.{u}}

namespace FixedRank

variable {r : ℕ}

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- **The degree of the determinant under a modification.** On a proper integral curve over `k`,
possibly singular, let `φ : E ⟶ F` be a monomorphism of vector bundles of constant rank `r`. Then
`deg det F = deg det E + χ(X, F ⧸ E)`: the cokernel of `⋀ʳ φ : det E ⟶ det F` has the same Euler
characteristic as the cokernel of `φ`, which is supported on finitely many points. -/
theorem eulerDegree_determinant_obj_eq_add_eulerCharBelow_cokernel [X.IsCurveOver k]
    {E F : FixedRank X r} (φ : E ⟶ F) [Mono φ.hom.hom] :
    ((determinant X r).obj F).eulerDegree k =
      ((determinant X r).obj E).eulerDegree k + eulerCharBelow k X (cokernel φ.hom.hom) 2 := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  -- Composing with transports along equalities of objects does not change a cokernel.
  have hcongr {A A' B B' : X.Modules} (h₁ : A' = A) (h₂ : B = B') (f : A ⟶ B) :
      eulerCharBelow k X (cokernel (eqToHom h₁ ≫ f ≫ eqToHom h₂)) 2 =
        eulerCharBelow k X (cokernel f) 2 := by
    subst h₁ h₂
    simp
  have := mono_determinant_map_hom φ
  -- The modification `det E ⟶ det F` of vector bundles of rank one.
  have h₁ : ((InvertibleSheaf.toFixedRankOne X).obj ((determinant X r).obj E)).obj.obj =
      ((determinant X r).obj E).obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  have h₂ : ((InvertibleSheaf.toFixedRankOne X).obj ((determinant X r).obj F)).obj.obj =
      ((determinant X r).obj F).obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  have h := vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver k
    (TauCeti.cokernelSequence_shortExact
      (eqToHom h₁ ≫ ((determinant X r).map φ).hom ≫ eqToHom h₂.symm))
  rw [vectorBundleDegree_toFixedRankOne_obj, vectorBundleDegree_toFixedRankOne_obj, hcongr,
    determinant_map_hom] at h
  -- Its cokernel has the same Euler characteristic as that of `φ`.
  have hχ := eulerCharBelow_cokernel_exteriorPower_top k
    (Scheme.IsCurveOver.coheight_le_one (k := k)) φ.hom E.rank_apply F.rank_apply
    (finite_setOf_nontrivial_stalk_cokernel (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
      φ.hom ((E.rank_apply _).trans (F.rank_apply _).symm)) 1
  rw [FiniteLocallyFreeSheaf.exteriorPower_map_hom] at hχ
  rw [h]
  exact congrArg _ ((hcongr _ _ _).trans ((hcongr _ _ _).symm.trans hχ))

/-- Along a monomorphism `φ : E ⟶ F` of vector bundles of constant rank on a proper integral curve,
`deg det` and `deg` both increase by `χ(X, F ⧸ E)`, so their difference is unchanged. -/
private theorem eulerDegree_determinant_obj_sub_vectorBundleDegree_of_mono [X.IsCurveOver k]
    {E F : FixedRank X r} (φ : E ⟶ F) [Mono φ.hom.hom] :
    ((determinant X r).obj F).eulerDegree k - vectorBundleDegree k F =
      ((determinant X r).obj E).eulerDegree k - vectorBundleDegree k E := by
  rw [eulerDegree_determinant_obj_eq_add_eulerCharBelow_cokernel k φ,
    vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver k
      (TauCeti.cokernelSequence_shortExact φ.hom.hom)]
  ring

/-- **The degree of a vector bundle is the degree of its determinant** (Stacks, Lemma 0DJ5). On a
proper integral curve over `k`, possibly singular, a vector bundle `E` of constant rank `r` and its
determinant `det E = ⋀ʳ E` have the same degree. -/
theorem vectorBundleDegree_eq_eulerDegree_determinant_obj [X.IsCurveOver k] (E : FixedRank X r) :
    vectorBundleDegree k E = ((determinant X r).obj E).eulerDegree k := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  -- `deg det - deg` is unchanged along monomorphisms, so it takes its value `0` on `𝒪_X^r`.
  have h := apply_eq_apply_free_of_forall_mono (Scheme.IsCurveOver.coheight_le_one (k := k))
    (fun E ↦ ((determinant X r).obj E).eulerDegree k - vectorBundleDegree k E)
    (fun _ _ φ _ ↦ (eulerDegree_determinant_obj_sub_vectorBundleDegree_of_mono k φ).symm) E
  rw [vectorBundleDegree_free, InvertibleSheaf.eulerDegree_congr k
    ((InvertibleSheaf.toFiniteLocallyFree X ⋙ (Scheme.Modules.isFiniteLocallyFree X).ι).mapIso
      (determinantFreeIso X r)), InvertibleSheaf.eulerDegree_trivial, sub_zero] at h
  linear_combination -h

/-- **The degree of a vector bundle is the degree of its determinant** (Stacks, Lemma 0DJ5). On a
proper scheme `X` of dimension at most one over `k`, possibly reducible or nonreduced, a vector
bundle `E` of constant rank `r` and its determinant `det E = ⋀ʳ E` have the same degree. The
determinant commutes with restriction to an integral closed curve `C ⟶ X`
(`FiniteLocallyFreeSheaf.pullbackDeterminantIso`), where the two degrees agree
(`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_eulerDegree_determinant_obj`), and degrees
on `X` are determined on its integral closed curves
(`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_mul_of_forall_isCurveOver`). -/
theorem vectorBundleDegree_eq_eulerDegree_determinant_obj_of_topologicalKrullDim_le_one
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) (E : FixedRank X r) :
    vectorBundleDegree k E = ((determinant X r).obj E).eulerDegree k := by
  rw [← vectorBundleDegree_toFixedRankOne_obj]
  refine (vectorBundleDegree_eq_mul_of_forall_isCurveOver k hX E _ 1 fun C _ _ i _ _ ↦ ?_).trans
    (one_mul _)
  rw [one_mul, vectorBundleDegree_eq_eulerDegree_determinant_obj k ((pullback i).obj E),
    ← vectorBundleDegree_toFixedRankOne_obj]
  -- `det (i^* E) ≅ i^* (det E)`.
  exact vectorBundleDegree_congr k
    (((SheafOfModules.isInvertible C).ι.mapIso ((pullbackDeterminantIso i r).app E)).symm ≪≫
      eqToIso (by simp))

end FixedRank

end FiniteLocallyFreeSheaf

end AlgebraicGeometry

end TauCeti

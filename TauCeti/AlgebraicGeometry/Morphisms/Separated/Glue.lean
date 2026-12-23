/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Gluing morphisms that agree on a dense family of points

Let `X` be a reduced scheme and `Y` a scheme separated over `Z`. Two morphisms to `Y`, defined
on open subschemes `U` and `V` of `X` and agreeing over `Z` on `U ⊓ V`, agree on `U ⊓ V` as soon
as they agree on a family of points `x j : T j ⟶ X` that lie in `U ⊓ V` and are dense in it. So
morphisms `ψ a : U a ⟶ Y` over `Z` on the members of an open cover of `X`, any two of which agree
on one family of points that lie in every member and are dense in `X`, glue to a morphism
`X ⟶ Y` over `Z`.

This is how a morphism `ψ` known on an open subscheme `U` of a group scheme is extended to all
of it: on the translate `U - q` of `U` by a point `q` there is the conjugate `p ↦ ψ (p + q) - q′`
of `ψ`, for a point `q′` of the target. If the translates cover the group scheme and
`ψ (p + q) = ψ p + q′` for a dense family of points `p` that lie in every translate, the
conjugates agree on these points and glue.

## Main results

* `AlgebraicGeometry.homOfLE_comp_eq_of_dense_iUnion_range_of_isSeparated`: two morphisms on
  opens `U` and `V` of a reduced scheme, to a scheme separated over `Z` by `s`, whose composites
  with `s` agree on `U ⊓ V` and which agree on a family of points of `U ⊓ V` that is dense in
  `U ⊓ V`, agree on `U ⊓ V`.
* `AlgebraicGeometry.exists_hom_of_dense_iUnion_range_of_isSeparated`: morphisms over `Z` to a
  scheme separated over `Z`, on the members of an open cover of a reduced scheme, that pairwise
  agree on a dense family of points lying in every member, glue to a morphism over `Z`.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.4.2, for the equality of two morphisms from a
  reduced scheme to a separated scheme that agree on a dense open subset.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}} [IsReduced X] (s : Y ⟶ Z) [IsSeparated s] (t : X ⟶ Z)
  {J : Type*} {T : J → Scheme.{u}} (x : ∀ j, T j ⟶ X)

/-- **Morphisms on two opens that agree on a dense family of points agree on the intersection.**
Let `X` be reduced, `s : Y ⟶ Z` separated, and `f : U ⟶ Y`, `g : V ⟶ Y` morphisms on opens `U`,
`V` of `X` whose composites with `s` agree on `U ⊓ V`. If `f` and `g` agree on a family of points
`x j : T j ⟶ X` that lie in `U ⊓ V` and whose images together are dense in `U ⊓ V`, then `f` and
`g` agree on `U ⊓ V`. -/
theorem homOfLE_comp_eq_of_dense_iUnion_range_of_isSeparated {U V : X.Opens}
    {f : U.toScheme ⟶ Y} {g : V.toScheme ⟶ Y}
    (h : X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ f ≫ s =
      X.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ g ≫ s)
    (hd : (↑(U ⊓ V) : Set X) ⊆ closure (⋃ j, Set.range (x j)))
    (hxU : ∀ j, Set.range (x j) ⊆ U) (hxV : ∀ j, Set.range (x j) ⊆ V)
    (hfg : ∀ j, IsOpenImmersion.lift U.ι (x j) (by simpa using hxU j) ≫ f =
      IsOpenImmersion.lift V.ι (x j) (by simpa using hxV j) ≫ g) :
    X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ f = X.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ g := by
  have hxW (j : J) : Set.range (x j) ⊆ Set.range (U ⊓ V).ι := by
    simpa using Set.subset_inter (hxU j) (hxV j)
  refine ext_of_dense_iUnion_range_of_isSeparated s ?_
    (fun j ↦ IsOpenImmersion.lift (U ⊓ V).ι (x j) (hxW j)) ?_ fun j ↦ ?_
  · simpa only [Category.assoc] using h
  · -- the points `x j`, as points of `U ⊓ V`, are the preimage of their set under an open map
    have hW : Dense ((U ⊓ V).ι ⁻¹' ⋃ j, Set.range (x j)) := by
      rw [dense_iff_closure_eq, ← (U ⊓ V).ι.isOpenEmbedding.isOpenMap
        |>.preimage_closure_eq_closure_preimage (U ⊓ V).ι.continuous]
      refine Set.eq_univ_of_forall fun z ↦ hd ?_
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self z
    refine hW.mono fun z hz ↦ ?_
    obtain ⟨j, w, hw⟩ := Set.mem_iUnion.1 hz
    refine Set.mem_iUnion.2 ⟨j, w, (U ⊓ V).ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]
    exact hw
  · have h1 : IsOpenImmersion.lift (U ⊓ V).ι (x j) (hxW j) ≫ X.homOfLE inf_le_left =
        IsOpenImmersion.lift U.ι (x j) (by simpa using hxU j) := by
      simp [← cancel_mono U.ι]
    have h2 : IsOpenImmersion.lift (U ⊓ V).ι (x j) (hxW j) ≫ X.homOfLE inf_le_right =
        IsOpenImmersion.lift V.ι (x j) (by simpa using hxV j) := by
      simp [← cancel_mono V.ι]
    rw [reassoc_of% h1, reassoc_of% h2, hfg]

/-- **Gluing morphisms that agree on a dense family of points.** Let `X` be reduced, `s : Y ⟶ Z`
separated, and `ψ a : U a ⟶ Y` morphisms over `Z` on the members of an open cover of `X`. If
there is a family of points `x j : T j ⟶ X` that lie in every `U a`, whose images together are
dense in `X`, and on which any two of the `ψ a` agree, then the `ψ a` are the restrictions of one
morphism `φ : X ⟶ Y` over `Z`. -/
theorem exists_hom_of_dense_iUnion_range_of_isSeparated {ι : Type*} (U : ι → X.Opens)
    (hU : ⨆ a, U a = ⊤) (ψ : ∀ a, (U a).toScheme ⟶ Y) (hψ : ∀ a, ψ a ≫ s = (U a).ι ≫ t)
    (hd : Dense (⋃ j, Set.range (x j))) (hxU : ∀ a j, Set.range (x j) ⊆ U a)
    (hψx : ∀ a b j, IsOpenImmersion.lift (U a).ι (x j) (by simpa using hxU a j) ≫ ψ a =
      IsOpenImmersion.lift (U b).ι (x j) (by simpa using hxU b j) ≫ ψ b) :
    ∃ φ : X ⟶ Y, (∀ a, (U a).ι ≫ φ = ψ a) ∧ φ ≫ s = t := by
  let 𝒰 := X.openCoverOfIsOpenCover U hU
  have compat (a b : ι) :
      pullback.fst (U a).ι (U b).ι ≫ ψ a = pullback.snd (U a).ι (U b).ι ≫ ψ b := by
    have hp := isPullback_opens_inf (U a) (U b)
    rw [← cancel_epi hp.isoPullback.hom, hp.isoPullback_hom_fst_assoc,
      hp.isoPullback_hom_snd_assoc]
    refine homOfLE_comp_eq_of_dense_iUnion_range_of_isSeparated s x ?_ (fun z _ ↦ hd z)
      (hxU a) (hxU b) (hψx a b)
    rw [hψ a, hψ b, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]
  refine ⟨𝒰.glueMorphisms ψ compat, 𝒰.ι_glueMorphisms ψ compat, 𝒰.hom_ext _ _ fun a ↦ ?_⟩
  rw [← Category.assoc, 𝒰.ι_glueMorphisms ψ compat a]
  exact hψ a

end AlgebraicGeometry

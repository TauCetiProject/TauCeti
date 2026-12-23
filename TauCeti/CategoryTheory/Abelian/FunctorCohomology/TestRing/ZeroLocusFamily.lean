/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.ZeroLocusFamily
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing.MayerVietoris
public import TauCeti.CategoryTheory.ConcreteCategory.ChainInduction
public import Mathlib.CategoryTheory.Limits.Preorder

/-!
# Cohomology of functors on rings over a family of zero loci

Let `U` be a zero-locus family in a functor `Y` on rings
(`CategoryTheory.Functor.IsZeroLocusFamily`), indexed by the ideals of a ring `R`, and let `e` be an
idempotent of `R` such that the zero loci of `(e)` and `(1 - e)` together have dense image. Then
the zero loci of `a ⊔ (e)` and `a ⊔ (1 - e)` cover the zero locus `U a` up to a dense subfunctor
and meet only over the zero ring, and Mayer–Vietoris computes the cohomology of `U a` from them.
With Zorn's lemma over the ideals of `R` this gives the local-to-global principle: if cohomology is
continuous along chains of ideals, a map that is a `Λ`-equivalence over `U a` for every proper
ideal `a` containing `e` or `1 - e` for each idempotent `e` is a `Λ`-equivalence.

## Main results

* `TauCeti.TestRingCat.bijective_cohomologyMap_prod_sup_span`: Mayer–Vietoris for the two pieces.
* `TauCeti.TestRingCat.isCohomologyEquiv_of_forall_fromPreimage`: the local-to-global principle,
  for zero loci of idempotents with dense union and cohomology continuous along chains of ideals.

## References

Adapted from `New.Variety.bijective_prod_map_sup_span_of_isCohomDense`,
`New.Variety.bijective_map_fromPreimage_or_exists_isIdempotentElem` and
`New.Variety.IsTestCohomEquiv.of_connected` in
`src/Lib/Cohomology/Etale/ProperFunctors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There `Z` and
`Y` have continuous cohomology (`New.Variety.IsCohomContinuous`), of which only the continuity along
chains of zero loci (`hZ`, `hY`) is used; here that continuity is the hypothesis.
-/

public section

universe t w u

open CategoryTheory Functor Limits

namespace TauCeti.TestRingCat

variable (Λ : Type (max (u + 1) w)) [AddCommGroup Λ]
  [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max (u + 1) w})]
  {Y Z : CommRingCat.{u} ⥤ Type (max (u + 1) w)} {R : CommRingCat.{u}}
  {U : Ideal R → Subfunctor Y}

/-- **Mayer–Vietoris for the pieces an idempotent cuts out of a zero locus.** Let `U` be a
zero-locus family in `Y`, and let `e` be an element of `R` such that the zero loci of `(e)` and
`(1 - e)` together have dense image. Then for every ideal `a`, restriction
`Hⁿ_Λ(U a) ⟶ Hⁿ_Λ(U (a ⊔ (e))) × Hⁿ_Λ(U (a ⊔ (1 - e)))` is bijective: the two pieces cover `U a`
up to a dense subfunctor and meet only over the zero ring. -/
theorem bijective_cohomologyMap_prod_sup_span (hU : IsZeroLocusFamily.{max (u + 1) w} U) {e : R}
    (h_dense : HasDenseImage.{t} Λ (U (Ideal.span {e}) ⊔ U (Ideal.span {1 - e})).ι)
    (a : Ideal R) (n : ℕ) :
    Function.Bijective fun x : cohomology.{t} Λ (U a).toFunctor n ↦
      (cohomologyMap Λ (Subfunctor.homOfLe
          (hU.antitone (le_sup_left : a ≤ a ⊔ Ideal.span {e}))) n x,
        cohomologyMap Λ (Subfunctor.homOfLe
          (hU.antitone (le_sup_left : a ≤ a ⊔ Ideal.span {1 - e}))) n x) := by
  have h₁ : U (a ⊔ Ideal.span {e}) ≤ U a := hU.antitone le_sup_left
  have h₂ : U (a ⊔ Ideal.span {1 - e}) ≤ U a := hU.antitone le_sup_left
  refine bijective_cohomologyMap_prod Λ h₁ h₂ ?_ (fun B z ↦ ?_) n
  · rw [hasDenseImage_iff] at h_dense ⊢
    refine h_dense.of_preimage_le (CommRingCat.isTestRing.ι.whiskerLeft (U a).ι) ?_
    rintro A z ⟨⟨y, hy⟩, hyz : y = z.val⟩
    subst hyz
    exact hy.elim (fun h ↦ ⟨⟨z.val, Or.inl (hU.mem_sup_iff.2 ⟨z.property, h⟩)⟩, rfl⟩)
      fun h ↦ ⟨⟨z.val, Or.inr (hU.mem_sup_iff.2 ⟨z.property, h⟩)⟩, rfl⟩
  · exact hU.subsingleton_of_mem_span_of_mem_span_one_sub (hU.mem_sup_iff.1 z.property.1).2
      (hU.mem_sup_iff.1 z.property.2).2

omit [AddCommGroup Λ] [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max (u + 1) w})] in
/-- Density of the union of two subfunctors pulls back along any map. -/
private lemma hasDenseImage_preimage_sup [AddCommGroup Λ]
    [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max (u + 1) w})] {V₁ V₂ : Subfunctor Y}
    (h : HasDenseImage.{t} Λ (V₁ ⊔ V₂).ι) (u : Z ⟶ Y) :
    HasDenseImage.{t} Λ (V₁.preimage u ⊔ V₂.preimage u).ι := by
  rw [hasDenseImage_iff] at h ⊢
  refine h.of_preimage_le (CommRingCat.isTestRing.ι.whiskerLeft u) ?_
  rintro A z ⟨⟨y, hy⟩, hyz : y = u.app _ z⟩
  subst hyz
  exact ⟨⟨z, hy⟩, rfl⟩

/-- Let `U` be a zero-locus family in `Y` and `v : Z ⟶ Y`, and suppose that pull-back along `v` is a
`Λ`-equivalence over `U a` for every proper ideal `a` that contains `e` or `1 - e` for each
idempotent `e`. Then for every ideal `a`, either pull-back `Hⁿ_Λ(U a) ⟶ Hⁿ_Λ(v⁻¹(U a))` is
bijective, or some idempotent `e` splits `a`: neither `e` nor `1 - e` lies in `a`. -/
private theorem bijective_cohomologyMap_fromPreimage_or_exists_isIdempotentElem
    (hU : IsZeroLocusFamily.{max (u + 1) w} U) (v : Z ⟶ Y)
    (h_conn : ∀ a : Ideal R, a ≠ ⊤ → (∀ e : R, IsIdempotentElem e → e ∈ a ∨ 1 - e ∈ a) →
      IsCohomologyEquiv.{t} Λ ((U a).fromPreimage v))
    (a : Ideal R) (n : ℕ) :
    Function.Bijective (cohomologyMap.{t} Λ ((U a).fromPreimage v) n) ∨
      ∃ e : R, IsIdempotentElem e ∧ e ∉ a ∧ 1 - e ∉ a := by
  refine or_iff_not_imp_right.2 fun h_no_split ↦ ?_
  obtain rfl | ha := eq_or_ne a ⊤
  · -- all points of `U ⊤` and of its preimage lie over the zero ring, so both groups vanish
    have := subsingleton_cohomology_of_subsingleton.{t} Λ (Y := (U ⊤).toFunctor)
      (fun _ y ↦ hU.subsingleton_of_mem_top y.property) n
    have := subsingleton_cohomology_of_subsingleton.{t} Λ (Y := ((U ⊤).preimage v).toFunctor)
      (fun _ z ↦ hU.subsingleton_of_mem_top z.property) n
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · refine (isCohomologyEquiv_iff Λ _).1 (h_conn a ha fun e he ↦ ?_) n
    by_contra h_not
    exact h_no_split ⟨e, he, not_or.1 h_not⟩

/-- Pull-back along `u : Z ⟶ Y` over the members of a zero-locus family, as a natural
transformation `Hⁿ_Λ(U a) ⟶ Hⁿ_Λ(u⁻¹(U a))` of direct systems over the ideals. -/
private noncomputable def cohomologyMapFromPreimage (hU : IsZeroLocusFamily.{max (u + 1) w} U)
    (u : Z ⟶ Y) (n : ℕ) :
    cohomologyFunctorOfAntitone.{t} Λ hU.antitone n ⟶
      cohomologyFunctorOfAntitone.{t} Λ (hU.preimage u).antitone n where
  app a := AddCommGrpCat.ofHom (cohomologyMap Λ ((U a).fromPreimage u) n)
  naturality a b f := by
    -- the maps `u⁻¹(U a) ⟶ U a` commute with the inclusions
    have hsq : (U b).fromPreimage u ≫ Subfunctor.homOfLe (hU.antitone f.le) =
        Subfunctor.homOfLe ((hU.preimage u).antitone f.le) ≫ (U a).fromPreimage u := by
      rw [← cancel_mono (U a).ι, Category.assoc, Category.assoc, Subfunctor.homOfLe_ι,
        Subfunctor.fromPreimage_ι, Subfunctor.fromPreimage_ι, ← Category.assoc,
        Subfunctor.homOfLe_ι]
    rw [cohomologyFunctorOfAntitone_map, cohomologyFunctorOfAntitone_map]
    -- the objects of both direct systems are `AddCommGrpCat.of` of the cohomology groups by
    -- definition, so `AddCommGrpCat.ofHom_comp` applies up to unfolding them
    refine (AddCommGrpCat.ofHom_comp _ _).symm.trans
      ((congrArg AddCommGrpCat.ofHom ?_).trans (AddCommGrpCat.ofHom_comp _ _))
    rw [← cohomologyMap_comp, ← cohomologyMap_comp, hsq]

/-- **The local-to-global principle.** Let `U` be a zero-locus family in `Y`, indexed by the ideals
of `R`, such that the zero loci of `(e)` and `(1 - e)` together have dense image for every
idempotent `e`, and let `u : Z ⟶ Y`. Suppose that cohomology over `U` and over its preimage under
`u` is continuous along chains of ideals: `Hⁿ_Λ(U (sSup c))` is the colimit of the `Hⁿ_Λ(U a)`,
`a ∈ c`, for every nonempty chain `c` (`hY`), and likewise for the preimages (`hZ`). If pull-back
along `u` is a `Λ`-equivalence over `U a` for every proper ideal `a` that contains `e` or `1 - e`
for each idempotent `e`, then `u` is a `Λ`-equivalence. -/
theorem isCohomologyEquiv_of_forall_fromPreimage (hU : IsZeroLocusFamily.{max (u + 1) w} U)
    (u : Z ⟶ Y)
    (hY : ∀ c : Set (Ideal R), IsChain (· ≤ ·) c → c.Nonempty → ∀ n,
      IsColimit ((cohomologyFunctorOfAntitone.{t} Λ hU.antitone n ⋙ forget AddCommGrpCat).mapCocone
        (Preorder.coconeOfUpperBound (Monotone.functor (Subtype.val_monotone (p := (· ∈ c))))
          (x := sSup c) fun _ ⟨a, ha⟩ ↦ ha ▸ le_sSup a.property)))
    (hZ : ∀ c : Set (Ideal R), IsChain (· ≤ ·) c → c.Nonempty → ∀ n,
      IsColimit ((cohomologyFunctorOfAntitone.{t} Λ (hU.preimage u).antitone n ⋙
        forget AddCommGrpCat).mapCocone
          (Preorder.coconeOfUpperBound (Monotone.functor (Subtype.val_monotone (p := (· ∈ c))))
          (x := sSup c) fun _ ⟨a, ha⟩ ↦ ha ▸ le_sSup a.property)))
    (h_dense : ∀ e : R, IsIdempotentElem e →
      HasDenseImage.{t} Λ (U (Ideal.span {e}) ⊔ U (Ideal.span {1 - e})).ι)
    (h_conn : ∀ a : Ideal R, a ≠ ⊤ → (∀ e : R, IsIdempotentElem e → e ∈ a ∨ 1 - e ∈ a) →
      IsCohomologyEquiv.{t} Λ ((U a).fromPreimage u)) :
    IsCohomologyEquiv.{t} Λ u := by
  -- `U ⊥` is all of `Y`, so it is enough to compare `U ⊥` with its preimage.
  refine isCohomologyEquiv_of_fromPreimage Λ (fun _ _ ↦ hU.mem_bot) ?_
  refine (isCohomologyEquiv_iff Λ _).2 fun n ↦ ?_
  let G := cohomologyFunctorOfAntitone.{t} Λ hU.antitone n
  let K := cohomologyFunctorOfAntitone.{t} Λ (hU.preimage u).antitone n
  let π : G ⟶ K := cohomologyMapFromPreimage Λ hU u n
  -- Zorn's lemma over the ideals: pull-back over `U a` is bijective as soon as it is over the
  -- zero locus of every larger ideal; if an idempotent `e` splits `a`, Mayer–Vietoris reduces
  -- `U a` to the zero loci of the two larger ideals `a ⊔ (e)` and `a ⊔ (1 - e)`
  constructor
  · refine π.app_injective_of_isChain (fun c hch hne ↦ ⟨_, _,
      fun z hz x y h ↦ G.exists_map_eq_map_of_isColimit_mapCocone (hY c hch hne n) hch hz x y h⟩)
      (fun a x y hxy h_later ↦ ?_) ⊥
    obtain h_bij | ⟨e, he, hea, hea'⟩ :=
      bijective_cohomologyMap_fromPreimage_or_exists_isIdempotentElem Λ hU u h_conn a n
    · exact h_bij.1 hxy
    · exact (bijective_cohomologyMap_prod_sup_span Λ hU (h_dense e he) a n).1
        (Prod.ext (h_later _ (Submodule.lt_sup_iff_notMem.2 hea))
          (h_later _ (Submodule.lt_sup_iff_notMem.2 hea')))
  · refine π.app_surjective_of_isChain (fun c hch hne ↦ ⟨_, _,
      G.exists_map_eq_of_isColimit_mapCocone (hY c hch hne n),
      fun b hb y y' h ↦ K.exists_map_eq_map_of_isColimit_mapCocone (hZ c hch hne n) hch hb y y' h⟩)
      (fun a y h_later ↦ ?_) ⊥
    obtain h_bij | ⟨e, he, hea, hea'⟩ :=
      bijective_cohomologyMap_fromPreimage_or_exists_isIdempotentElem Λ hU u h_conn a n
    · exact h_bij.2 y
    · have hlt := Submodule.lt_sup_iff_notMem.2 hea
      have hlt' := Submodule.lt_sup_iff_notMem.2 hea'
      obtain ⟨x₁, hx₁⟩ := h_later _ hlt
      obtain ⟨x₂, hx₂⟩ := h_later _ hlt'
      obtain ⟨x, hx⟩ := (bijective_cohomologyMap_prod_sup_span Λ hU (h_dense e he) a n).2 (x₁, x₂)
      refine ⟨x, (bijective_cohomologyMap_prod_sup_span Λ (hU.preimage u)
        (hasDenseImage_preimage_sup Λ (h_dense e he) u) a n).1 ?_⟩
      have h₁ := ConcreteCategory.congr_hom (π.naturality (homOfLE hlt.le)) x
      have h₂ := ConcreteCategory.congr_hom (π.naturality (homOfLE hlt'.le)) x
      exact Prod.ext (h₁.symm.trans ((congr_arg _ congr($(hx).1)).trans hx₁))
        (h₂.symm.trans ((congr_arg _ congr($(hx).2)).trans hx₂))

end TauCeti.TestRingCat

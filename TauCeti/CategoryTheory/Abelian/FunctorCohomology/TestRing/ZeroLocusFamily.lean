/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.ZeroLocusFamily
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing.MayerVietoris
public import TauCeti.CategoryTheory.ConcreteCategory.ChainInduction

/-!
# Cohomology of functors on rings over a family of zero loci

Let `U` be a zero-locus family in a functor `Y` on rings
(`CategoryTheory.Functor.IsZeroLocusFamily`), indexed by the ideals of a ring `R`. An idempotent
`e` of `R` cuts the zero locus `U a` into the zero loci of `a ⊔ (e)` and `a ⊔ (1 - e)`, which meet
only over the zero ring. Mayer–Vietoris for the two pieces and Zorn's lemma over the ideals of `R`
give the local-to-global principle: a map that is a `Λ`-equivalence over the connected pieces of
the zero loci is a `Λ`-equivalence.

## Main results

* `TauCeti.TestRingCat.bijective_cohomologyMap_prod_sup_span`: Mayer–Vietoris for the two pieces.
* `TauCeti.TestRingCat.bijective_cohomologyMap_fromPreimage_or_exists_isIdempotentElem`: pull-back
  over `U a` is bijective unless an idempotent splits `a`.
* `TauCeti.TestRingCat.isCohomologyEquiv_of_connected`: the local-to-global principle, for
  cohomology continuous along chains of zero loci.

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
`(1 - e)` together have dense image. Then for every `p : Z ⟶ Y` and every ideal `a`, restriction
`Hⁿ_Λ(p⁻¹(U a)) ⟶ Hⁿ_Λ(p⁻¹(U (a ⊔ (e)))) × Hⁿ_Λ(p⁻¹(U (a ⊔ (1 - e))))` is bijective: the two
pieces cover `p⁻¹(U a)` up to a dense subfunctor and meet only over the zero ring. -/
theorem bijective_cohomologyMap_prod_sup_span (hU : IsZeroLocusFamily.{max (u + 1) w} U) {e : R}
    (h_dense : HasDenseImage.{t} Λ (U (Ideal.span {e}) ⊔ U (Ideal.span {1 - e})).ι)
    (p : Z ⟶ Y) (a : Ideal R) (n : ℕ) :
    Function.Bijective fun x : cohomology.{t} Λ ((U a).preimage p).toFunctor n ↦
      (cohomologyMap Λ (Subfunctor.homOfLe
          (hU.antitone_preimage p (le_sup_left : a ≤ a ⊔ Ideal.span {e}))) n x,
        cohomologyMap Λ (Subfunctor.homOfLe
          (hU.antitone_preimage p (le_sup_left : a ≤ a ⊔ Ideal.span {1 - e}))) n x) := by
  have h₁ : (U (a ⊔ Ideal.span {e})).preimage p ≤ (U a).preimage p :=
    hU.antitone_preimage p le_sup_left
  have h₂ : (U (a ⊔ Ideal.span {1 - e})).preimage p ≤ (U a).preimage p :=
    hU.antitone_preimage p le_sup_left
  refine bijective_cohomologyMap_prod Λ h₁ h₂ ?_ (fun B z ↦ ?_) n
  · rw [hasDenseImage_iff] at h_dense ⊢
    refine h_dense.of_preimage_le
      (CommRingCat.isTestRing.ι.whiskerLeft (((U a).preimage p).ι ≫ p)) ?_
    rintro A z ⟨⟨y, hy⟩, hyz : y = p.app _ z.val⟩
    subst hyz
    exact hy.elim (fun h ↦ ⟨⟨z.val, Or.inl (hU.mem_sup_iff.2 ⟨z.property, h⟩)⟩, rfl⟩)
      fun h ↦ ⟨⟨z.val, Or.inr (hU.mem_sup_iff.2 ⟨z.property, h⟩)⟩, rfl⟩
  · exact hU.subsingleton_of_mem_span_of_mem_span_one_sub (hU.mem_sup_iff.1 z.property.1).2
      (hU.mem_sup_iff.1 z.property.2).2

/-- Let `U` be a zero-locus family in `Y` and `v : Z ⟶ Y`, and suppose that pull-back along `v` is a
`Λ`-equivalence over `U a` for every proper ideal `a` that contains `e` or `1 - e` for each
idempotent `e`. Then for every ideal `a`, either pull-back `Hⁿ_Λ(U a) ⟶ Hⁿ_Λ(v⁻¹(U a))` is
bijective, or some idempotent `e` splits `a`: neither `e` nor `1 - e` lies in `a`. For `a = ⊤` both
groups vanish, since `U ⊤` has points only over the zero ring. -/
theorem bijective_cohomologyMap_fromPreimage_or_exists_isIdempotentElem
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
/-- If a subfunctor `V ⊆ Y` contains every point of `Y`, a map `u : Z ⟶ Y` is a `Λ`-equivalence as
soon as the induced map `u⁻¹(V) ⟶ V` is. -/
theorem isCohomologyEquiv_of_fromPreimage {V : Subfunctor Y} (hV : ∀ A y, y ∈ V.obj A)
    {u : Z ⟶ Y} (h : IsCohomologyEquiv.{t} Λ (V.fromPreimage u)) : IsCohomologyEquiv.{t} Λ u := by
  have hι : IsCohomologyEquiv.{t} Λ V.ι := isCohomologyEquiv_of_bijective Λ _ fun _ ↦
    ⟨Subtype.val_injective, fun y ↦ ⟨⟨y, hV _ y⟩, rfl⟩⟩
  have hι' : IsCohomologyEquiv.{t} Λ (V.preimage u).ι := isCohomologyEquiv_of_bijective Λ _
    fun _ ↦ ⟨Subtype.val_injective, fun y ↦ ⟨⟨y, hV _ _⟩, rfl⟩⟩
  have := IsCohomologyEquiv.comp Λ h hι
  rw [Subfunctor.fromPreimage_ι] at this
  refine (isCohomologyEquiv_iff Λ u).2 fun n ↦ ?_
  have h := (isCohomologyEquiv_iff Λ _).1 this n
  rw [cohomologyMap_comp, AddMonoidHom.coe_comp] at h
  exact (Function.Bijective.of_comp_iff' ((isCohomologyEquiv_iff Λ _).1 hι' n) _).1 h

/-- **The local-to-global principle.** Let `U` be a zero-locus family in `Y`, indexed by the ideals
of `R`, such that the zero loci of `(e)` and `(1 - e)` together have dense image for every
idempotent `e`, and let `u : Z ⟶ Y`. Suppose that cohomology over `U` and over its preimage under
`u` is continuous along chains of ideals: `Hⁿ_Λ(U (sSup c))` is the colimit of the `Hⁿ_Λ(U a)`,
`a ∈ c`, for every nonempty chain `c` (`hY`), and likewise for the preimages (`hZ`). If pull-back
along `u` is a `Λ`-equivalence over `U a` for every proper ideal `a` that contains `e` or `1 - e`
for each idempotent `e`, then `u` is a `Λ`-equivalence.

By Zorn's lemma (`CategoryTheory.NatTrans.app_injective_of_isChain`), pull-back over `U a` is
bijective as soon as it is over every larger zero locus; if an idempotent splits `a`, Mayer–Vietoris
(`TauCeti.TestRingCat.bijective_cohomologyMap_prod_sup_span`) reduces `U a` to two larger ones. -/
theorem isCohomologyEquiv_of_connected (hU : IsZeroLocusFamily.{max (u + 1) w} U) (u : Z ⟶ Y)
    (hY : ∀ c : Set (Ideal R), IsChain (· ≤ ·) c → c.Nonempty → ∀ n,
      IsColimit ((cohomologyAntitone.{t} Λ hU.antitone n ⋙ forget AddCommGrpCat).mapCocone
        (sSupCocone c)))
    (hZ : ∀ c : Set (Ideal R), IsChain (· ≤ ·) c → c.Nonempty → ∀ n,
      IsColimit ((cohomologyAntitone.{t} Λ (hU.antitone_preimage u) n ⋙
        forget AddCommGrpCat).mapCocone (sSupCocone c)))
    (h_dense : ∀ e : R, IsIdempotentElem e →
      HasDenseImage.{t} Λ (U (Ideal.span {e}) ⊔ U (Ideal.span {1 - e})).ι)
    (h_conn : ∀ a : Ideal R, a ≠ ⊤ → (∀ e : R, IsIdempotentElem e → e ∈ a ∨ 1 - e ∈ a) →
      IsCohomologyEquiv.{t} Λ ((U a).fromPreimage u)) :
    IsCohomologyEquiv.{t} Λ u := by
  -- `U ⊥` is all of `Y`, so it is enough to compare `U ⊥` with its preimage.
  refine isCohomologyEquiv_of_fromPreimage Λ (fun _ _ ↦ hU.mem_bot) ?_
  refine (isCohomologyEquiv_iff Λ _).2 fun n ↦ ?_
  let G := cohomologyAntitone.{t} Λ hU.antitone n
  let K := cohomologyAntitone.{t} Λ (hU.antitone_preimage u) n
  let π : G ⟶ K :=
    { app a := AddCommGrpCat.ofHom (cohomologyMap Λ ((U a).fromPreimage u) n)
      naturality a b f := by
        ext x
        have h₁ := cohomologyMap_comp Λ ((U b).fromPreimage u)
          (Subfunctor.homOfLe (hU.antitone f.le)) n
        have h₂ := cohomologyMap_comp Λ (Subfunctor.homOfLe (hU.antitone_preimage u f.le))
          ((U a).fromPreimage u) n
        exact congr($h₁ x).symm.trans congr($h₂ x) }
  have h_lt {a : Ideal R} {e : R} (he : e ∉ a) : a < a ⊔ Ideal.span {e} :=
    lt_of_le_of_ne le_sup_left fun h ↦
      he (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self e))
  constructor
  · refine π.app_injective_of_isChain (fun c hch hne ↦ ⟨sSup c, fun _ hb ↦ le_sSup hb,
      fun z hz x y h ↦ G.exists_map_eq_of_isColimit_sSupCocone (hY c hch hne n) hch hz x y h⟩)
      (fun a x y hxy h_later ↦ ?_) ⊥
    obtain h_bij | ⟨e, he, hea, hea'⟩ :=
      bijective_cohomologyMap_fromPreimage_or_exists_isIdempotentElem Λ hU u h_conn a n
    · exact h_bij.1 hxy
    · exact (bijective_cohomologyMap_prod_sup_span Λ hU (h_dense e he) (𝟙 Y) a n).1
        (Prod.ext (h_later _ (h_lt hea)) (h_later _ (h_lt hea')))
  · refine π.app_surjective_of_isChain (fun c hch hne ↦ ⟨sSup c, fun _ hb ↦ le_sSup hb,
      G.exists_map_eq_of_isColimit_sSupCocone' (hY c hch hne n),
      fun b hb y y' h ↦ K.exists_map_eq_of_isColimit_sSupCocone (hZ c hch hne n) hch hb y y' h⟩)
      (fun a y h_later ↦ ?_) ⊥
    obtain h_bij | ⟨e, he, hea, hea'⟩ :=
      bijective_cohomologyMap_fromPreimage_or_exists_isIdempotentElem Λ hU u h_conn a n
    · exact h_bij.2 y
    · obtain ⟨x₁, hx₁⟩ := h_later _ (h_lt hea)
      obtain ⟨x₂, hx₂⟩ := h_later _ (h_lt hea')
      obtain ⟨x, hx⟩ :=
        (bijective_cohomologyMap_prod_sup_span Λ hU (h_dense e he) (𝟙 Y) a n).2 (x₁, x₂)
      refine ⟨x, (bijective_cohomologyMap_prod_sup_span Λ hU (h_dense e he) u a n).1 ?_⟩
      have h₁ := ConcreteCategory.congr_hom (π.naturality (homOfLE (h_lt hea).le)) x
      have h₂ := ConcreteCategory.congr_hom (π.naturality (homOfLE (h_lt hea').le)) x
      exact Prod.ext (h₁.symm.trans ((congr_arg _ congr($(hx).1)).trans hx₁))
        (h₂.symm.trans ((congr_arg _ congr($(hx).2)).trans hx₂))

end TauCeti.TestRingCat

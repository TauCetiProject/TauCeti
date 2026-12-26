/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
public import TauCeti.Condensed.Projective
public import TauCeti.Condensed.Quasicompact

/-!
# Quasiseparated condensed sets: colimits, products, equalizers, points and Hausdorff spaces

This file proves properties of quasiseparated condensed sets from Paškūnas–Quast, Appendix A,
on top of the criteria of `TauCeti.Condensed.Quasicompact`.

* A filtered colimit of quasiseparated condensed sets along monomorphisms is quasiseparated
  (`CondensedSet.isQuasiseparated_of_isColimit`). Two inputs from `TauCeti.Condensed.Colimits`
  enter: a morphism from a compact Hausdorff space to a filtered colimit of condensed sets factors
  through some stage (`CondensedSet.exists_comp_ι_app_eq_of_isColimit`), because filtered colimits
  of condensed sets are computed sectionwise; and along monomorphic transition maps the stages are
  subobjects of the colimit (`CondensedSet.mono_ι_app_of_isColimit`), over which fibre products do
  not change.
* A morphism from a compact Hausdorff space `S` to a quasiseparated condensed set is determined by
  its values on the points of `S` (`CondensedSet.hom_ext_of_isQuasiseparated`). For two such
  morphisms `f` and `g`, the fibre product `S ×_X S` of `f` and `g` is quasicompact, so a compact
  Hausdorff space `T` covers it; the two projections are continuous maps `a b : T ⟶ S`, the locus
  where they agree is compact Hausdorff, and agreement of `f` and `g` on points makes `a`
  surjective on that locus, since points lift along epimorphisms
  (`Stonean.projective_toCondensed`). Profinite sets are included, since the condensed set of a
  profinite set is that of its underlying compact Hausdorff space. Consequently, composites with
  continuous maps `α : L ⟶ S` and `β : L ⟶ S'` agree exactly when they agree at every point of `L`
  (`CondensedSet.map_comp_eq_map_comp_iff_of_isQuasiseparated`).
* For morphisms `f` and `g` from compact Hausdorff spaces `S` and `S'` to a quasiseparated
  condensed set, the pairs of points of `S × S'` with the same image form a closed subset
  (`CondensedSet.isClosed_setOf_comp_eq`): it is the image of a compact Hausdorff space covering
  the fibre product `S ×_X S'`.
* If a closed subset `C` of `S × S'` detects when composites of `f : S.toCondensed ⟶ X` and
  `g : S'.toCondensed ⟶ X` with continuous maps agree, then the fibre product of `f` and `g` is
  quasicompact (`CondensedSet.isQuasicompact_pullback_of_isClosed`): the condensed set of `C` maps
  epimorphically onto it, by `CondensedSet.epi_of_forall_exists_comp_eq`.
* A product of quasiseparated condensed sets is quasiseparated
  (`CondensedSet.isQuasiseparated_pi`), with `C` an intersection of agreement loci as above, and
  an equalizer of two morphisms into a quasiseparated condensed set is a quasicompact morphism
  (`CondensedSet.quasicompact_ι_of_isLimit`), by the same argument.
* The condensed set of a Hausdorff topological space is quasiseparated
  (`TopCat.isQuasiseparated_toCondensedSet`), with `C` the pairs of points with the same image.
  In particular so is the condensed set of a compact Hausdorff space, or of a profinite set
  (`CompHaus.isQuasiseparated_toCondensed`, `Profinite.isQuasiseparated_toCondensed`), through
  `CompHaus.toCondensedIsoToCondensedSet`.

Paškūnas and Quast state the colimit result for quasicompact quasiseparated stages with
quasicompact injective transition maps; quasiseparatedness of the stages and injectivity of the
transition maps suffice. Since a subobject of a quasiseparated object is quasiseparated
(`TauCeti.Topos.IsQuasiseparated.of_mono`), the point-detection property passes to subobjects of
quasiseparated condensed sets.

## References

* V. Paškūnas and J. Quast, *On local Galois deformation rings: generalised reductive groups*,
  Appendix A, Lemmas A.5, A.7 and A.8.
-/

public section

universe u

open CategoryTheory Limits Opposite TauCeti.Topos

namespace CondensedSet

section FilteredColimit

variable {J : Type (u + 1)} [SmallCategory J] [IsFiltered J] {F : J ⥤ CondensedSet.{u}}
  {c : Cocone F} (hc : IsColimit c)

include hc

/-- A filtered colimit of quasiseparated condensed sets along monomorphisms is quasiseparated. -/
theorem isQuasiseparated_of_isColimit (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f))
    (hq : ∀ j, IsQuasiseparated (F.obj j)) : IsQuasiseparated c.pt := by
  rw [isQuasiseparated_iff_isQuasicompact_pullback_compHaus]
  intro S T f g
  -- Factor both maps through a common stage `k`.
  obtain ⟨i, f', rfl⟩ := exists_comp_ι_app_eq_of_isColimit hc f
  obtain ⟨j, g', rfl⟩ := exists_comp_ι_app_eq_of_isColimit hc g
  let k := IsFiltered.max i j
  let f'' : S.toCondensed ⟶ F.obj k := f' ≫ F.map (IsFiltered.leftToMax i j)
  let g'' : T.toCondensed ⟶ F.obj k := g' ≫ F.map (IsFiltered.rightToMax i j)
  -- As `F.obj k` is a subobject of the colimit, the fibre product over it is the one over `c.pt`.
  have := mono_ι_app_of_isColimit hc hF k
  have sq : IsPullback (pullback.fst f'' g'') (pullback.snd f'' g'')
      (f' ≫ c.ι.app i) (g' ≫ c.ι.app j) := by
    have hf : f'' ≫ c.ι.app k = f' ≫ c.ι.app i := by simp [f'', k]
    have hg : g'' ≫ c.ι.app k = g' ≫ c.ι.app j := by simp [g'', k]
    have h := (IsPullback.of_hasPullback f'' g'').comp_mono (c.ι.app k)
    rwa [hf, hg] at h
  exact ((isQuasiseparated_iff_isQuasicompact_pullback_compHaus _).1 (hq k) S T f'' g'').of_iso
    sq.isoPullback

end FilteredColimit

/-- Let `p` be an epimorphism from a compact Hausdorff space `T` onto the fibre product of
`f : S.toCondensed ⟶ X` and `g : S'.toCondensed ⟶ X`. If points `s` of `S` and `s'` of `S'` have
the same image in `X`, then some point of `T` lies over `s` and over `s'`. -/
private theorem exists_preimage_eq_of_epi {X : CondensedSet.{u}} {S S' T : CompHaus.{u}}
    {f : S.toCondensed ⟶ X} {g : S'.toCondensed ⟶ X} (p : T.toCondensed ⟶ pullback f g) [Epi p]
    {s : S} {s' : S'}
    (h : compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const s) ≫ f =
      compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const s') ≫ g) :
    ∃ t : T, compHausToCondensed.preimage (p ≫ pullback.fst f g) t = s ∧
      compHausToCondensed.preimage (p ≫ pullback.snd f g) t = s' := by
  -- The pair `(s, s')` is a point of the fibre product, which lifts along `p` because the condensed
  -- set of a point is projective. The condensed set of the extremally disconnected point is by
  -- definition that of the compact Hausdorff point.
  let y : (Stonean.of PUnit.{u + 1}).toCondensed ⟶ pullback f g := pullback.lift _ _ h
  obtain ⟨t', ht⟩ := Projective.factors y p
  let t : CompHaus.of PUnit.{u + 1} ⟶ T := compHausToCondensed.preimage t'
  replace ht : compHausToCondensed.map t ≫ p = y :=
    (congrArg (· ≫ p) (compHausToCondensed.map_preimage t')).trans ht
  -- Both projections send the point `t` of `T` to the given points.
  have hts {Z : CompHaus.{u}} (z : Z) (q : pullback f g ⟶ Z.toCondensed)
      (hq : y ≫ q = compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const z)) :
      compHausToCondensed.preimage (p ≫ q) (t PUnit.unit) = z := by
    have htq : t ≫ compHausToCondensed.preimage (p ≫ q) = (CompHaus.of PUnit.{u + 1}).const z :=
      compHausToCondensed.map_injective (by
        rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, ht]
        exact hq)
    exact (ConcreteCategory.comp_apply t _ _).symm.trans (ConcreteCategory.congr_hom htq _)
  exact ⟨t PUnit.unit, hts s _ (pullback.lift_fst _ _ _), hts s' _ (pullback.lift_snd _ _ _)⟩

/-- A morphism from the condensed set of a compact Hausdorff space `S` to a quasiseparated
condensed set is determined by its values on the points of `S`. -/
theorem hom_ext_of_isQuasiseparated {X : CondensedSet.{u}} (hX : IsQuasiseparated X)
    {S : CompHaus.{u}} {f g : S.toCondensed ⟶ X}
    (h : ∀ x : CompHaus.of PUnit.{u + 1} ⟶ S,
      compHausToCondensed.map x ≫ f = compHausToCondensed.map x ≫ g) : f = g := by
  -- The fibre product of `f` and `g` is quasicompact, so a compact Hausdorff space `T` maps onto
  -- it.
  obtain ⟨T, p, hp⟩ := (isQuasicompact_iff_exists_epi_compHaus _).1
    ((isQuasiseparated_iff_isQuasicompact_pullback_compHaus X).1 hX S S f g)
  -- The two projections come from continuous maps `a b : T ⟶ S`.
  let a : T ⟶ S := compHausToCondensed.preimage (p ≫ pullback.fst f g)
  let b : T ⟶ S := compHausToCondensed.preimage (p ≫ pullback.snd f g)
  -- The locus `E` of `T` where `a` and `b` agree is closed, hence compact Hausdorff.
  have : CompactSpace {t : T // a t = b t} := isCompact_iff_compactSpace.mp
    (isClosed_eq a.hom.hom.continuous b.hom.hom.continuous).isCompact
  let E : CompHaus.{u} := CompHaus.of {t : T // a t = b t}
  let e : E ⟶ T := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtypeVal⟩
  -- Every point `s` of `S` lifts to `E`, since `f` and `g` agree at `s`.
  have hsurj : Function.Surjective (e ≫ a) := by
    intro s
    obtain ⟨t, hta, htb⟩ := exists_preimage_eq_of_epi p (h ((CompHaus.of PUnit.{u + 1}).const s))
    exact ⟨⟨t, hta.trans htb.symm⟩, hta⟩
  have : Epi (e ≫ a) := (CompHaus.epi_iff_surjective _).2 hsurj
  rw [← cancel_epi (compHausToCondensed.map (e ≫ a))]
  have hab : e ≫ a = e ≫ b := by
    ext t
    exact t.property
  calc compHausToCondensed.map (e ≫ a) ≫ f
      = compHausToCondensed.map e ≫ p ≫ pullback.fst f g ≫ f := by simp [a]
    _ = compHausToCondensed.map e ≫ p ≫ pullback.snd f g ≫ g := by rw [pullback.condition]
    _ = compHausToCondensed.map (e ≫ a) ≫ g := by rw [hab]; simp [b]

/-- Let `f` and `g` be morphisms from the condensed sets of compact Hausdorff spaces `S` and `S'` to
a quasiseparated condensed set. For continuous maps `α : L ⟶ S` and `β : L ⟶ S'`, the composites
of `f` with `α` and of `g` with `β` agree exactly when `f` at `α l` agrees with `g` at `β l` for
every point `l` of `L`. -/
theorem map_comp_eq_map_comp_iff_of_isQuasiseparated {X : CondensedSet.{u}}
    (hX : IsQuasiseparated X) {L S S' : CompHaus.{u}} (α : L ⟶ S) (β : L ⟶ S')
    (f : S.toCondensed ⟶ X) (g : S'.toCondensed ⟶ X) :
    compHausToCondensed.map α ≫ f = compHausToCondensed.map β ≫ g ↔
      ∀ l, compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const (α l)) ≫ f =
        compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const (β l)) ≫ g := by
  refine ⟨fun h l ↦ ?_, fun h ↦ hom_ext_of_isQuasiseparated hX fun x ↦ ?_⟩
  · simp only [← CompHausLike.const_comp, Functor.map_comp, Category.assoc, h]
  · -- A morphism out of the point is the constant map at its value.
    have hx : x = (CompHaus.of PUnit.{u + 1}).const (x PUnit.unit) := by
      ext ⟨⟩
      rfl
    rw [hx, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, CompHausLike.const_comp,
      CompHausLike.const_comp]
    exact h (x PUnit.unit)

/-- For morphisms `f` and `g` from the condensed sets of compact Hausdorff spaces `S` and `S'` to a
quasiseparated condensed set, the pairs of points of `S` and `S'` with the same image form a closed
subset of `S × S'`. -/
theorem isClosed_setOf_comp_eq {X : CondensedSet.{u}} (hX : IsQuasiseparated X)
    {S S' : CompHaus.{u}} (f : S.toCondensed ⟶ X) (g : S'.toCondensed ⟶ X) :
    IsClosed {x : S × S' | compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const x.1) ≫ f =
      compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const x.2) ≫ g} := by
  -- The fibre product of `f` and `g` is quasicompact, so a compact Hausdorff space `T` maps onto
  -- it.
  obtain ⟨T, p, hp⟩ := (isQuasicompact_iff_exists_epi_compHaus _).1
    ((isQuasiseparated_iff_isQuasicompact_pullback_compHaus X).1 hX S S' f g)
  let a : T ⟶ S := compHausToCondensed.preimage (p ≫ pullback.fst f g)
  let b : T ⟶ S' := compHausToCondensed.preimage (p ≫ pullback.snd f g)
  -- The subset is the image of the compact space `T` under the two projections.
  convert (isCompact_range (a.hom.hom.continuous.prodMk b.hom.hom.continuous)).isClosed using 1
  ext ⟨s, s'⟩
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨t, hta, htb⟩ := exists_preimage_eq_of_epi p h
    exact ⟨t, Prod.ext hta htb⟩
  · rintro ⟨t, ht⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
    -- The point `(a t, b t)` is the image of the point `t` of `T` under the two projections.
    exact (map_comp_eq_map_comp_iff_of_isQuasiseparated hX a b f g).1
      (by simp [a, b, pullback.condition]) t

/-- Let `F` and `G` be morphisms from the condensed sets of compact Hausdorff spaces `S` and `S'` to
a condensed set `X`. Suppose a closed subset `C` of `S × S'` detects agreement: for continuous maps
`α : L ⟶ S` and `β : L ⟶ S'` from a compact Hausdorff space, the composites of `F` with `α` and of
`G` with `β` agree exactly when every pair of values `(α l, β l)` lies in `C`. Then the fibre
product of `F` and `G` is quasicompact. -/
theorem isQuasicompact_pullback_of_isClosed {X : CondensedSet.{u}} {S S' : CompHaus.{u}}
    (F : S.toCondensed ⟶ X) (G : S'.toCondensed ⟶ X) {C : Set (S × S')} (hC : IsClosed C)
    (key : ∀ (L : CompHaus.{u}) (α : L ⟶ S) (β : L ⟶ S'),
      compHausToCondensed.map α ≫ F = compHausToCondensed.map β ≫ G ↔ ∀ l, (α l, β l) ∈ C) :
    IsQuasicompact (pullback F G) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  let K : CompHaus.{u} := CompHaus.of C
  let c₁ : K ⟶ S := CompHausLike.ofHom _ ⟨fun x ↦ x.val.1, by fun_prop⟩
  let c₂ : K ⟶ S' := CompHausLike.ofHom _ ⟨fun x ↦ x.val.2, by fun_prop⟩
  let ψ : K.toCondensed ⟶ pullback F G := pullback.lift _ _ ((key K c₁ c₂).2 fun x ↦ x.property)
  -- Every morphism from a compact Hausdorff space `L` to the fibre product factors through `C`.
  have : Epi ψ := epi_of_forall_exists_comp_eq ψ fun L z ↦ by
    let α : L ⟶ S := compHausToCondensed.preimage (z ≫ pullback.fst F G)
    let β : L ⟶ S' := compHausToCondensed.preimage (z ≫ pullback.snd F G)
    have hαβ := (key L α β).1 (by simp [α, β, pullback.condition])
    let γ : L ⟶ K := CompHausLike.ofHom _ ⟨fun l ↦ ⟨(α l, β l), hαβ l⟩, by fun_prop⟩
    refine ⟨compHausToCondensed.map γ, pullback.hom_ext ?_ ?_⟩
    · simp only [Category.assoc, ψ, pullback.lift_fst, ← Functor.map_comp]
      exact compHausToCondensed.map_preimage _
    · simp only [Category.assoc, ψ, pullback.lift_snd, ← Functor.map_comp]
      exact compHausToCondensed.map_preimage _
  exact isQuasicompact_of_epi K.isQuasicompact_toCondensed ψ

/-- A product of quasiseparated condensed sets is quasiseparated. -/
theorem isQuasiseparated_pi {ι : Type (u + 1)} (X : ι → CondensedSet.{u})
    (hX : ∀ i, IsQuasiseparated (X i)) : IsQuasiseparated (∏ᶜ X) := by
  rw [isQuasiseparated_iff_isQuasicompact_pullback_compHaus]
  intro S S' F G
  -- The pairs of points with the same image in `∏ᶜ X` form a closed subset `C`: morphisms `α`
  -- and `β` from a compact Hausdorff space agree in `∏ᶜ X` exactly when every pair of their values
  -- lies in `C`, since maps into each factor are determined on points.
  refine isQuasicompact_pullback_of_isClosed F G (C := ⋂ i,
    {x | compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const x.1) ≫ F ≫ Pi.π X i =
      compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const x.2) ≫ G ≫ Pi.π X i})
    (isClosed_iInter fun i ↦ isClosed_setOf_comp_eq (hX i) (F ≫ Pi.π X i) (G ≫ Pi.π X i))
    fun L α β ↦ ⟨fun h l ↦ Set.mem_iInter.2 fun i ↦ ?_, fun h ↦ Pi.hom_ext _ _ fun i ↦ ?_⟩
  · exact (map_comp_eq_map_comp_iff_of_isQuasiseparated (hX i) α β (F ≫ Pi.π X i)
      (G ≫ Pi.π X i)).1 (by simp only [reassoc_of% h]) l
  · simpa only [Category.assoc] using (map_comp_eq_map_comp_iff_of_isQuasiseparated (hX i) α β
      (F ≫ Pi.π X i) (G ≫ Pi.π X i)).2 fun l ↦ Set.mem_iInter.1 (h l) i

/-- An equalizer of two morphisms into a quasiseparated condensed set is a quasicompact
morphism. -/
theorem quasicompact_ι_of_isLimit {Y Z : CondensedSet.{u}} (hZ : IsQuasiseparated Z)
    {f g : Y ⟶ Z} {c : Fork f g} (hc : IsLimit c) : quasicompact c.ι := by
  rw [quasicompact_iff_isQuasicompact_pullback_compHaus]
  intro S h
  -- The points of `S` at which `h ≫ f` and `h ≫ g` agree form a closed, hence compact, subset `C`.
  let C : Set S := {s | compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const s) ≫ h ≫ f =
      compHausToCondensed.map ((CompHaus.of PUnit.{u + 1}).const s) ≫ h ≫ g}
  have : CompactSpace C := isCompact_iff_compactSpace.mp ((isClosed_setOf_comp_eq hZ (h ≫ f)
    (h ≫ g)).preimage (continuous_id.prodMk continuous_id)).isCompact
  let K : CompHaus.{u} := CompHaus.of C
  -- A morphism `α` from a compact Hausdorff space factors through the equalizer exactly when its
  -- values lie in `C`, since maps into `Z` are determined on points.
  have key (L : CompHaus.{u}) (α : L ⟶ S) :
      compHausToCondensed.map α ≫ h ≫ f = compHausToCondensed.map α ≫ h ≫ g ↔
        ∀ l, α l ∈ C :=
    map_comp_eq_map_comp_iff_of_isQuasiseparated hZ α α (h ≫ f) (h ≫ g)
  let c₁ : K ⟶ S := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtypeVal⟩
  let ψ : K.toCondensed ⟶ pullback h c.ι := pullback.lift (compHausToCondensed.map c₁)
    (Fork.IsLimit.lift hc (compHausToCondensed.map c₁ ≫ h)
      (by simpa only [Category.assoc] using (key K c₁).2 fun x ↦ x.property)) (by simp)
  -- Every morphism from a compact Hausdorff space `L` to the fibre product factors through `C`.
  have : Epi ψ := epi_of_forall_exists_comp_eq ψ fun L z ↦ by
    let α : L ⟶ S := compHausToCondensed.preimage (z ≫ pullback.fst h c.ι)
    have hα : compHausToCondensed.map α ≫ h = z ≫ pullback.snd h c.ι ≫ c.ι := by
      simp [α, pullback.condition]
    have hα' := (key L α).1 (by simp only [reassoc_of% hα, c.condition])
    let γ : L ⟶ K := CompHausLike.ofHom _ ⟨fun l ↦ ⟨α l, hα' l⟩, by fun_prop⟩
    -- `γ` sends `l` to `⟨α l, _⟩` and `c₁` is the inclusion of `C`, so `γ ≫ c₁` and `α` agree at
    -- every point by construction.
    have hγ : compHausToCondensed.map γ ≫ compHausToCondensed.map c₁ =
        compHausToCondensed.map α := by
      rw [← Functor.map_comp, ConcreteCategory.hom_ext (γ ≫ c₁) α fun _ ↦ rfl]
    refine ⟨compHausToCondensed.map γ, pullback.hom_ext ?_ (Fork.IsLimit.hom_ext hc ?_)⟩
    · simp only [Category.assoc, ψ, pullback.lift_fst, hγ, α, Functor.map_preimage]
    · simp only [Category.assoc, ψ, pullback.lift_snd, Fork.IsLimit.lift_ι', reassoc_of% hγ, hα]
  exact isQuasicompact_of_epi K.isQuasicompact_toCondensed ψ

end CondensedSet

/-- The condensed set of a Hausdorff topological space is quasiseparated. -/
@[simp]
theorem TopCat.isQuasiseparated_toCondensedSet (X : TopCat.{u + 1}) [T2Space X] :
    IsQuasiseparated X.toCondensedSet := by
  rw [CondensedSet.isQuasiseparated_iff_isQuasicompact_pullback_compHaus]
  intro S S' F G
  -- By Yoneda, `F` and `G` are continuous maps `S → X` and `S' → X`; the fibre product is cut out
  -- by the closed subset of pairs of points with the same image.
  let K := coherentTopology CompHaus.{u}
  refine CondensedSet.isQuasicompact_pullback_of_isClosed F G
    (isClosed_eq ((K.uliftYonedaEquiv.{u + 1} F).continuous.comp continuous_fst)
      ((K.uliftYonedaEquiv.{u + 1} G).continuous.comp continuous_snd)) fun L α β ↦ ?_
  -- Composing with a continuous map composes the corresponding continuous map with it.
  have h {T : CompHaus.{u}} (γ : L ⟶ T) (H : T.toCondensed ⟶ X.toCondensedSet) :
      K.uliftYonedaEquiv.{u + 1} (compHausToCondensed.map γ ≫ H) =
        (K.uliftYonedaEquiv.{u + 1} H).comp γ.hom.hom :=
    (K.uliftYonedaEquiv_naturality H γ).symm
  exact K.uliftYonedaEquiv.{u + 1}.injective.eq_iff.symm.trans
    ((Eq.congr (h α F) (h β G)).trans ContinuousMap.ext_iff)

/-- The condensed set of a compact Hausdorff space is quasiseparated. -/
@[simp]
theorem CompHaus.isQuasiseparated_toCondensed (T : CompHaus.{u}) :
    IsQuasiseparated T.toCondensed :=
  (TopCat.isQuasiseparated_toCondensedSet _).of_mono T.toCondensedIsoToCondensedSet.hom

/-- The condensed set of a profinite set is quasiseparated. -/
@[simp]
theorem Profinite.isQuasiseparated_toCondensed (S : Profinite.{u}) :
    IsQuasiseparated S.toCondensed :=
  -- The condensed set of a profinite set is by definition that of its underlying compact
  -- Hausdorff space.
  (profiniteToCompHaus.obj S).isQuasiseparated_toCondensed

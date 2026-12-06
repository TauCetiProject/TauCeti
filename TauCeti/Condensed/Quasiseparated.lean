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
# Quasiseparated condensed sets: filtered colimits and points

This file proves two properties of quasiseparated condensed sets from Paškūnas–Quast, Appendix A,
on top of the profinite criteria of `TauCeti.Condensed.Quasicompact`.

* A filtered colimit of quasiseparated condensed sets along monomorphisms is quasiseparated
  (`CondensedSet.isQuasiseparated_of_isColimit`). Two inputs enter: a morphism from a compact
  Hausdorff space to a filtered colimit of condensed sets factors through some stage
  (`CondensedSet.exists_comp_ι_app_eq_of_isColimit`), because filtered colimits of condensed sets
  are computed sectionwise; and along monomorphic transition maps the stages are subobjects of the
  colimit (`CondensedSet.mono_ι_app_of_isColimit`), over which fibre products do not change.
* A morphism from a compact Hausdorff space `S` to a quasiseparated condensed set is determined by
  its values on the points of `S` (`CondensedSet.hom_ext_of_isQuasiseparated`). For two such
  morphisms `f` and `g`, the fibre product `S ×_X S` of `f` and `g` is quasicompact, so a profinite
  set `T` covers it; the two projections are continuous maps `a b : T ⟶ S`, the locus where they
  agree is compact Hausdorff, and agreement of `f` and `g` on points makes `a` surjective on that
  locus, since points lift along epimorphisms (`Stonean.projective_toCondensed`). Profinite sets
  are included, since the condensed set of a profinite set is that of its underlying compact
  Hausdorff space.

Paškūnas and Quast state the colimit result for quasicompact quasiseparated stages with
quasicompact injective transition maps; quasiseparatedness of the stages and injectivity of the
transition maps suffice. Since a subobject of a quasiseparated object is quasiseparated
(`TauCeti.Topos.IsQuasiseparated.of_mono`), the point-detection property passes to subobjects of
quasiseparated condensed sets.

## References

* V. Paškūnas and J. Quast, *On local Galois deformation rings: generalised reductive groups*,
  Appendix A, Lemmas A.5 and A.7.
-/

public section

universe u

open CategoryTheory Limits Opposite TauCeti.Topos

namespace CondensedSet

section FilteredColimit

variable {J : Type (u + 1)} [SmallCategory J] [IsFiltered J] {F : J ⥤ CondensedSet.{u}}
  {c : Cocone F} (hc : IsColimit c)

include hc

/-- A morphism from the condensed set of a compact Hausdorff space to a filtered colimit of
condensed sets factors through one of the stages. -/
theorem exists_comp_ι_app_eq_of_isColimit {S : CompHaus.{u}} (f : S.toCondensed ⟶ c.pt) :
    ∃ (j : J) (f' : S.toCondensed ⟶ F.obj j), f' ≫ c.ι.app j = f := by
  let K := coherentTopology CompHaus.{u}
  -- The section of the colimit over `S` given by `f` comes from a section of some stage, since
  -- evaluation at `S` preserves filtered colimits.
  obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op S)) hc)
    (K.uliftYonedaEquiv.{u + 1} f)
  refine ⟨j, K.uliftYonedaEquiv.{u + 1}.symm x, K.uliftYonedaEquiv.{u + 1}.injective ?_⟩
  -- `uliftYonedaEquiv_comp` holds by `rfl`; it is applied as a term because `rw` cannot see
  -- `S.toCondensed` as the lifted representable sheaf.
  exact (K.uliftYonedaEquiv_comp _ _).trans
    ((congrArg ((c.ι.app j).hom.app (op S)) (Equiv.apply_symm_apply _ x)).trans hx)

/-- In a filtered colimit of condensed sets whose transition maps are monomorphisms, the maps from
the stages to the colimit are monomorphisms. -/
theorem mono_ι_app_of_isColimit (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f)) (j : J) :
    Mono (c.ι.app j) := by
  -- Injectivity is checked sectionwise, where the colimit is a filtered colimit of sets.
  have (S : CompHausᵒᵖ) : Mono ((c.ι.app j).hom.app S) := by
    refine (mono_iff_injective _).2 fun x y h ↦ ?_
    obtain ⟨k, f, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj S) hc) x y).1 h
    have := hF f
    exact Sheaf.injective_app_of_mono (F.map f) S hk
  have : Mono (c.ι.app j).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ _).mono_of_mono_map this

/-- A filtered colimit of quasiseparated condensed sets along monomorphisms is quasiseparated. -/
theorem isQuasiseparated_of_isColimit (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f))
    (hq : ∀ j, IsQuasiseparated (F.obj j)) : IsQuasiseparated c.pt := by
  rw [isQuasiseparated_iff_isQuasicompact_pullback]
  intro S T f g
  -- Factor both maps through a common stage `k`.
  obtain ⟨i, f', rfl⟩ := exists_comp_ι_app_eq_of_isColimit hc (S := profiniteToCompHaus.obj S) f
  obtain ⟨j, g', rfl⟩ := exists_comp_ι_app_eq_of_isColimit hc (S := profiniteToCompHaus.obj T) g
  let k := IsFiltered.max i j
  let f'' : (profiniteToCompHaus.obj S).toCondensed ⟶ F.obj k :=
    f' ≫ F.map (IsFiltered.leftToMax i j)
  let g'' : (profiniteToCompHaus.obj T).toCondensed ⟶ F.obj k :=
    g' ≫ F.map (IsFiltered.rightToMax i j)
  -- As `F.obj k` is a subobject of the colimit, the fibre product over it is the one over `c.pt`.
  have := mono_ι_app_of_isColimit hc hF k
  have sq : IsPullback (pullback.fst f'' g'') (pullback.snd f'' g'')
      (f' ≫ c.ι.app i) (g' ≫ c.ι.app j) := by
    have hf : f'' ≫ c.ι.app k = f' ≫ c.ι.app i := by simp [f'', k]
    have hg : g'' ≫ c.ι.app k = g' ≫ c.ι.app j := by simp [g'', k]
    have h := (IsPullback.of_hasPullback f'' g'').comp_mono (c.ι.app k)
    rwa [hf, hg] at h
  exact ((isQuasiseparated_iff _).1 (hq k) f'' g'' _ _ (.of_hasPullback f'' g'')
    (profiniteToCompHaus.obj S).isQuasicompact_toCondensed
    (profiniteToCompHaus.obj T).isQuasicompact_toCondensed).of_iso sq.isoPullback

end FilteredColimit

/-- A morphism from the condensed set of a compact Hausdorff space `S` to a quasiseparated
condensed set is determined by its values on the points of `S`. -/
theorem hom_ext_of_isQuasiseparated {X : CondensedSet.{u}} (hX : IsQuasiseparated X)
    {S : CompHaus.{u}} {f g : S.toCondensed ⟶ X}
    (h : ∀ x : CompHaus.of PUnit.{u + 1} ⟶ S,
      compHausToCondensed.map x ≫ f = compHausToCondensed.map x ≫ g) : f = g := by
  -- The fibre product of `f` and `g` is quasicompact, so a profinite set `T` maps onto it.
  obtain ⟨T, p₀, hp₀⟩ := (isQuasicompact_iff_exists_epi _).1 ((isQuasiseparated_iff _).1 hX f g
    _ _ (.of_hasPullback f g) S.isQuasicompact_toCondensed S.isQuasicompact_toCondensed)
  let T' := profiniteToCompHaus.obj T
  -- The condensed set of `T` is by definition that of its underlying compact Hausdorff space.
  let p : T'.toCondensed ⟶ pullback f g := p₀
  have hp : Epi p := hp₀
  -- The two projections come from continuous maps `a b : T ⟶ S`.
  let a : T' ⟶ S := compHausToCondensed.preimage (p ≫ pullback.fst f g)
  let b : T' ⟶ S := compHausToCondensed.preimage (p ≫ pullback.snd f g)
  -- The locus `E` of `T` where `a` and `b` agree is closed, hence compact Hausdorff.
  have : CompactSpace {t : T' // a t = b t} := isCompact_iff_compactSpace.mp
    (isClosed_eq a.hom.hom.continuous b.hom.hom.continuous).isCompact
  let E : CompHaus.{u} := CompHaus.of {t : T' // a t = b t}
  let e : E ⟶ T' := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtypeVal⟩
  -- Every point `x` of `S` lifts to `E`: the pair `(x, x)` is a point of the fibre product, which
  -- lifts along `p` because the condensed set of a point is projective.
  have hsurj : Function.Surjective (e ≫ a) := by
    intro s
    let x : CompHaus.of PUnit.{u + 1} ⟶ S := CompHausLike.ofHom _ (ContinuousMap.const _ s)
    let y : (Stonean.of PUnit.{u + 1}).toCondensed ⟶ pullback f g :=
      pullback.lift (compHausToCondensed.map x) (compHausToCondensed.map x) (h x)
    obtain ⟨t', ht⟩ := Projective.factors y p
    let t : CompHaus.of PUnit.{u + 1} ⟶ T' := compHausToCondensed.preimage t'
    replace ht : compHausToCondensed.map t ≫ p = y :=
      (congrArg (· ≫ p) (compHausToCondensed.map_preimage t')).trans ht
    have hta : t ≫ a = x := compHausToCondensed.map_injective (by
      rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, ht]
      exact pullback.lift_fst _ _ _)
    have htb : t ≫ b = x := compHausToCondensed.map_injective (by
      rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, ht]
      exact pullback.lift_snd _ _ _)
    -- The point `t` of `T` lies in `E` and maps to `s`.
    have hta' : a (t PUnit.unit) = s :=
      (ConcreteCategory.comp_apply t a _).symm.trans (ConcreteCategory.congr_hom hta _)
    have htb' : b (t PUnit.unit) = s :=
      (ConcreteCategory.comp_apply t b _).symm.trans (ConcreteCategory.congr_hom htb _)
    exact ⟨⟨t PUnit.unit, hta'.trans htb'.symm⟩, hta'⟩
  have : Epi (e ≫ a) := (CompHaus.epi_iff_surjective _).2 hsurj
  rw [← cancel_epi (compHausToCondensed.map (e ≫ a))]
  have hab : e ≫ a = e ≫ b := by
    ext t
    exact t.property
  calc compHausToCondensed.map (e ≫ a) ≫ f
      = compHausToCondensed.map e ≫ p ≫ pullback.fst f g ≫ f := by simp [a]
    _ = compHausToCondensed.map e ≫ p ≫ pullback.snd f g ≫ g := by rw [pullback.condition]
    _ = compHausToCondensed.map (e ≫ a) ≫ g := by rw [hab]; simp [b]

end CondensedSet

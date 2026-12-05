/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.EffectiveEpi
public import Mathlib.Condensed.Epi
public import Mathlib.Topology.Category.Stonean.Basic
public import TauCeti.CategoryTheory.EffectiveEpi.Extensive
public import TauCeti.CategoryTheory.Sites.EpiMono
public import TauCeti.CategoryTheory.Sites.Subcanonical
public import TauCeti.CategoryTheory.Topos.Quasicompact
public import TauCeti.Condensed.Colimits

/-!
# Quasicompact and quasiseparated condensed sets

Condensed sets form a topos, so they carry the notions of `TauCeti.Topos`: an object is
quasicompact if every effective epimorphic family onto it has a finite effective epimorphic
subfamily, and quasiseparated if fibre products of quasicompact objects over it are quasicompact; a
morphism is quasicompact if its base change along every map from a quasicompact object has
quasicompact source. This file computes these notions on condensed sets by testing against
profinite sets, as in Paškūnas–Quast, Appendix A.

* A condensed set `X` is quasicompact if and only if some profinite set `S` maps epimorphically
  onto it (`CondensedSet.isQuasicompact_iff_exists_epi`). In particular every compact Hausdorff
  space, hence every profinite set, gives a quasicompact condensed set
  (`CompHaus.isQuasicompact_toCondensed`, `Profinite.isQuasicompact_toCondensed`), and the image
  of a quasicompact condensed set under an epimorphism is quasicompact
  (`CondensedSet.isQuasicompact_of_epi`).
* A morphism `f : Y ⟶ X` of condensed sets is quasicompact if and only if its pullback along every
  map from a profinite set is quasicompact
  (`CondensedSet.quasicompact_iff_isQuasicompact_pullback`).
* A condensed set `X` is quasiseparated if and only if the fibre product `S ×_X T` is quasicompact
  for all maps from profinite sets `S` and `T`
  (`CondensedSet.isQuasiseparated_iff_isQuasicompact_pullback`).

The covering direction uses the density of representables: `X` is covered by the family of all its
sections over compact Hausdorff spaces
(`CategoryTheory.GrothendieckTopology.effectiveEpiFamily_uliftYonedaEquiv_symm`). A finite
subfamily gives an epimorphism from a finite coproduct of compact Hausdorff spaces, which is again
compact Hausdorff and is covered by a profinite (even extremally disconnected) space. Conversely, if
a profinite set `S` maps epimorphically onto `X`, the section of `X` over `S` lifts, after a
surjective change of `S`, to the coproduct of the members of any cover of `X`; such a section of a
coproduct lies in a finite subcoproduct (`CondensedSet.exists_sigmaDesc_app_eq`), which is then a
finite subcover. The statements about morphisms and fibre products follow, because epimorphisms of
condensed sets are stable under base change.

## References

* V. Paškūnas and J. Quast, *On local Galois deformation rings: generalised reductive groups*,
  Appendix A.
* M. Artin, A. Grothendieck, J.-L. Verdier, *Théorie des topos et cohomologie étale des schémas*
  (SGA 4), Exposé VI.
-/

public section

universe u

open CategoryTheory Limits Opposite TauCeti.Topos

namespace CondensedSet

/-- A condensed set admitting an epimorphism from a compact Hausdorff space is quasicompact. -/
private theorem isQuasicompact_of_epi_toCondensed {X : CondensedSet.{u}} {S : CompHaus.{u}}
    (p : S.toCondensed ⟶ X) [hp : Epi p] : IsQuasicompact X := by
  classical
  rw [isQuasicompact_iff]
  intro ι Y π _
  -- After a surjective change of `S`, the section of `X` given by `p` lifts to `∐ Y`, and from
  -- there to the coproduct of finitely many `Y i`.
  obtain ⟨S', φ, hφ, z, hz⟩ := (epi_iff_locallySurjective_on_compHaus (Sigma.desc π)).1
    inferInstance S ((coherentTopology CompHaus).uliftYonedaEquiv.{u + 1} p)
  obtain ⟨t, w, rfl⟩ := exists_sigmaDesc_app_eq Y S' z
  refine ⟨t, (effectiveEpiFamily_iff_epi_sigmaDesc _ _).2 ?_⟩
  -- The epimorphism `S' ⟶ S ⟶ X` factors through the map out of `∐_{i ∈ t} Y i`.
  have key : compHausToCondensed.map φ ≫ p =
      (coherentTopology CompHaus).uliftYonedaEquiv.{u + 1}.symm w ≫
        Sigma.desc fun i : t ↦ π i := by
    apply (coherentTopology CompHaus).uliftYonedaEquiv.{u + 1}.injective
    refine (GrothendieckTopology.uliftYonedaEquiv_naturality _ p φ).symm.trans (hz.symm.trans ?_)
    have h : (Sigma.desc fun i : t ↦ Sigma.ι Y i) ≫ Sigma.desc π = Sigma.desc fun i : t ↦ π i := by
      ext
      simp
    rw [GrothendieckTopology.uliftYonedaEquiv_comp, Equiv.apply_symm_apply, ← h,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
  have : Epi φ := (CompHaus.epi_iff_surjective φ).2 hφ
  have : Epi (compHausToCondensed.map φ ≫ p) := epi_comp _ _
  -- The instance is passed explicitly: `this` and the right side of `key.symm` agree only up to
  -- unfolding `CompHaus.toCondensed` into the sheaf Yoneda functor, which instance search does
  -- not see through.
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ this key.symm

/-- A quasicompact condensed set receives an epimorphism from a profinite set. -/
private theorem exists_epi_of_isQuasicompact {X : CondensedSet.{u}} (hX : IsQuasicompact X) :
    ∃ (S : Profinite.{u}) (p : S.toCondensed ⟶ X), Epi p := by
  -- A finite subfamily of the cover of `X` by all its sections over compact Hausdorff spaces is
  -- jointly epimorphic.
  obtain ⟨s, hs⟩ := (isQuasicompact_iff X).1 hX _ _
    ((coherentTopology CompHaus.{u}).effectiveEpiFamily_uliftYonedaEquiv_symm.{u + 1} X)
  have hs' := (effectiveEpiFamily_iff_epi_sigmaDesc _ _).1 hs
  -- Its members are indexed by `Fin n`, and their coproduct is the compact Hausdorff space `∐ T`.
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  let T : Fin n → CompHaus.{u} := fun k ↦ (e.symm k).val.fst
  let g : (∐ T).toCondensed ⟶ X := (PreservesCoproduct.iso compHausToCondensed T).hom ≫
    Sigma.desc fun k ↦ (coherentTopology CompHaus).uliftYonedaEquiv.{u + 1}.symm (e.symm k).val.snd
  have : Epi g := by
    have : Epi (Sigma.desc fun k ↦
        (coherentTopology CompHaus).uliftYonedaEquiv.{u + 1}.symm (e.symm k).val.snd) :=
      Sigma.epi_desc_comp_equiv e.symm _ (hπ := hs')
    -- As above, instance search does not match `this`, stated with the sheaf Yoneda functor,
    -- against the summands `(T k).toCondensed`.
    exact @epi_comp _ _ _ _ _ _ inferInstance _ this
  -- Finally `∐ T` is covered by an extremally disconnected, in particular profinite, space. The
  -- instance `this` is passed explicitly: it is stated for `(∐ T).toCondensed`, which instance
  -- search does not match against the target of `compHausToCondensed.map _`.
  exact ⟨Stonean.toProfinite.obj (∐ T).presentation, _,
    @epi_comp _ _ _ _ _ (compHausToCondensed.map (CompHaus.presentation.π (∐ T))) inferInstance g
      this⟩

/-- A condensed set admitting an epimorphism from a profinite set is quasicompact. -/
private theorem isQuasicompact_of_epi_profinite_toCondensed {X : CondensedSet.{u}}
    {S : Profinite.{u}} (p : S.toCondensed ⟶ X) [hp : Epi p] : IsQuasicompact X :=
  -- `S.toCondensed` is by definition the condensed set of the compact Hausdorff space underlying
  -- `S`; the instance is passed explicitly because instance search does not unfold this.
  isQuasicompact_of_epi_toCondensed (S := profiniteToCompHaus.obj S) p (hp := hp)

/-- A condensed set is quasicompact if and only if some profinite set maps epimorphically onto
it. -/
theorem isQuasicompact_iff_exists_epi (X : CondensedSet.{u}) :
    IsQuasicompact X ↔ ∃ (S : Profinite.{u}) (p : S.toCondensed ⟶ X), Epi p :=
  ⟨exists_epi_of_isQuasicompact, fun ⟨_, p, _⟩ ↦ isQuasicompact_of_epi_profinite_toCondensed p⟩

/-- The image of a quasicompact condensed set under an epimorphism is quasicompact. -/
theorem isQuasicompact_of_epi {X Y : CondensedSet.{u}} (hY : IsQuasicompact Y) (f : Y ⟶ X)
    [Epi f] : IsQuasicompact X := by
  obtain ⟨S, p, hp⟩ := exists_epi_of_isQuasicompact hY
  exact isQuasicompact_of_epi_profinite_toCondensed (p ≫ f)

end CondensedSet

/-- The condensed set represented by a compact Hausdorff space is quasicompact. -/
@[simp]
theorem CompHaus.isQuasicompact_toCondensed (S : CompHaus.{u}) : IsQuasicompact S.toCondensed :=
  CondensedSet.isQuasicompact_of_epi_toCondensed (𝟙 _)

/-- The condensed set represented by a profinite set is quasicompact. -/
@[simp]
theorem Profinite.isQuasicompact_toCondensed (S : Profinite.{u}) :
    IsQuasicompact S.toCondensed :=
  CondensedSet.isQuasicompact_of_epi_profinite_toCondensed (𝟙 _)

namespace CondensedSet

/-- If `W = Z ×_X Y` and `p : Z' ⟶ Z` is an epimorphism, then `W` is quasicompact as soon as
`Z' ×_X Y` is: the base change of `p` is an epimorphism onto `W`. -/
private theorem isQuasicompact_of_isPullback_of_epi {W Y Z X Z' : CondensedSet.{u}}
    {fst : W ⟶ Z} {snd : W ⟶ Y} {g : Z ⟶ X} {f : Y ⟶ X} (sq : IsPullback fst snd g f)
    (p : Z' ⟶ Z) [Epi p] (h : IsQuasicompact (pullback (p ≫ g) f)) : IsQuasicompact W := by
  let v : pullback (p ≫ g) f ⟶ W :=
    sq.lift (pullback.fst _ _ ≫ p) (pullback.snd _ _) (by simp [pullback.condition])
  have hv : IsPullback v (pullback.fst _ _) fst p :=
    IsPullback.of_right (by simpa [v] using (IsPullback.of_hasPullback (p ≫ g) f).flip)
      (by simp [v]) sq.flip
  have : Epi v := (MorphismProperty.epimorphisms _).of_isPullback hv.flip (.infer_property p)
  exact isQuasicompact_of_epi h v

/-- A morphism of condensed sets is quasicompact if and only if its pullback along every map from
a profinite set is quasicompact. -/
theorem quasicompact_iff_isQuasicompact_pullback {X Y : CondensedSet.{u}} (f : Y ⟶ X) :
    quasicompact f ↔ ∀ (S : Profinite.{u}) (g : S.toCondensed ⟶ X),
      IsQuasicompact (pullback g f) := by
  rw [quasicompact_iff]
  refine ⟨fun hf S g ↦ hf g _ _ (.of_hasPullback g f) S.isQuasicompact_toCondensed,
    fun h Z W g fst snd sq hZ ↦ ?_⟩
  obtain ⟨S, p, hp⟩ := (isQuasicompact_iff_exists_epi Z).1 hZ
  exact isQuasicompact_of_isPullback_of_epi sq p (h S (p ≫ g))

/-- A condensed set `X` is quasiseparated if and only if the fibre product over `X` of any two
profinite sets is quasicompact. -/
theorem isQuasiseparated_iff_isQuasicompact_pullback (X : CondensedSet.{u}) :
    IsQuasiseparated X ↔ ∀ (S T : Profinite.{u}) (f : S.toCondensed ⟶ X)
      (g : T.toCondensed ⟶ X), IsQuasicompact (pullback f g) := by
  rw [isQuasiseparated_iff]
  refine ⟨fun hX S T f g ↦ hX f g _ _ (.of_hasPullback f g) S.isQuasicompact_toCondensed
    T.isQuasicompact_toCondensed, fun h Y Z W f g fst snd sq hY hZ ↦ ?_⟩
  -- Cover `Y` and `Z` by profinite sets and replace them one at a time.
  obtain ⟨S, p, hp⟩ := (isQuasicompact_iff_exists_epi Y).1 hY
  obtain ⟨T, q, hq⟩ := (isQuasicompact_iff_exists_epi Z).1 hZ
  refine isQuasicompact_of_isPullback_of_epi sq p ?_
  exact isQuasicompact_of_isPullback_of_epi (IsPullback.of_hasPullback (p ≫ f) g).flip q
    (h T S (q ≫ g) (p ≫ f))

end CondensedSet

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Automorphisms
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Scheme.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Rigidity of the rigidified Picard functor

Let `f : X ⟶ S` be a morphism of schemes with a section `x₀`, and let `T` be a scheme over `S`.
The objects of the rigidified Picard functor of `(X, x₀)` at `T` are line bundles on
`X_T = T ×_S X` rigidified along the base-changed section `x₀_T`. A rigidified line bundle has no
automorphisms other than the identity once every global function on `X_T` is pulled back from
`T`. This holds when `f` is quasi-compact and quasi-separated with `f_* 𝒪_X = 𝒪_S` and `T` is flat
over `S`, because `f_* 𝒪_X = 𝒪_S` is stable under flat base change
(`TauCeti.AlgebraicGeometry.isIso_app_pullback_fst_of_flat`).

Over a field every scheme is flat, so for a proper integral scheme `X` over a field `K` with a
`K`-rational point `x₀`, line bundles on `X_T` rigidified along `x₀_T` have no nontrivial
automorphisms for every scheme `T` over `K`. This is the setting of the Jacobian of a curve, where
it means that an isomorphism between two objects of the rigidified Picard functor is unique when
it exists.

Flatness of `T` is not needed when `f` is proper and flat with geometrically reduced and
geometrically connected fibres over a locally Noetherian base: by cohomology and base change in
degree zero, global functions on `X_T` are pulled back from `T` for every scheme `T` over `S`
(`Scheme.Hom.isIso_app_pullback_fst_of_flat_of_geometricallyReduced_of_geometricallyConnected`),
so rigidified line bundles on `X_T` have no automorphisms other than the identity. This covers
abelian schemes over a locally Noetherian base.

## Main results

* `TauCeti.AlgebraicGeometry.RigidifiedLineBundle.autSubgroup_eq_bot_of_flat`: rigidity over a
  flat base change, when `f` is quasi-compact and quasi-separated with `f_* 𝒪_X = 𝒪_S`;
* `TauCeti.AlgebraicGeometry.RigidifiedLineBundle.autSubgroup_eq_bot_of_universallyClosed`:
  rigidity over every base change, for a proper (more generally, universally closed and
  quasi-separated) integral scheme over a field with a rational point.
* `TauCeti.AlgebraicGeometry.RigidifiedLineBundle.autSubgroup_eq_bot_of_isProper`: rigidity over
  every base change, for a proper flat family with geometrically reduced and geometrically
  connected fibres over a locally Noetherian base.
* `HasTrivialRigidifiedAutomorphisms`: every line bundle rigidified along a base-changed
  section has only the identity rigidified automorphism.
* `hasTrivialRigidifiedAutomorphisms_of_surjective_appTop`: universal surjectivity on global
  functions suffices.
* `hasTrivialRigidifiedAutomorphisms_of_universallyClosed`: the rigidity hypothesis for a
  universally closed, quasi-separated integral scheme over a field with a rational point.
* `hasTrivialRigidifiedAutomorphisms_iff_surjective_unitsMap_appTop`: the rigidity hypothesis means
  that the global units of every base change `X_T` come from `T`.
* `HasTrivialRigidifiedAutomorphisms.of_isPullback`: the rigidity hypothesis is stable under base
  change.
* `HasTrivialRigidifiedAutomorphisms.of_flat_of_surjective`: the rigidity hypothesis descends along
  a flat surjective morphism over `S`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 8.1.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

namespace RigidifiedLineBundle

/-- **Rigidity over a flat base change.** Let `f : X ⟶ S` be quasi-compact and quasi-separated
with `f_* 𝒪_X = 𝒪_S`, and let `x₀` be a section of `f`. For every scheme `T` flat over `S`, a line
bundle on `T ×_S X` rigidified along the base-changed section has no automorphisms other than the
identity. -/
theorem autSubgroup_eq_bot_of_flat {S X : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] (hf : ∀ V : S.affineOpens, IsIso (f.app V)) (x₀ : S ⟶ X)
    (hx₀ : x₀ ≫ f = 𝟙 S) (T : Over S) [Flat T.hom]
    (P : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T)) : P.autSubgroup = ⊥ := by
  have := isIso_app_pullback_fst_of_flat f T.hom hf ⊤
  exact P.autSubgroup_eq_bot_of_comp_eq_id (baseChangeSection_fst f x₀ hx₀ T)
    ((ConcreteCategory.isIso_iff_bijective _).mp this).2

/-- **Rigidity for a proper integral scheme with a rational point.** Let `X` be integral,
universally closed and quasi-separated over a field `K` (for instance proper), with a `K`-rational
point `x₀`. For every scheme `T` over `K`, a line bundle on `T ×_K X` rigidified along the
base-changed point has no automorphisms other than the identity. -/
theorem autSubgroup_eq_bot_of_universallyClosed {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsIntegral X] [UniversallyClosed f] [QuasiSeparated f]
    (x₀ : Spec (.of K) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 (Spec (.of K))) (T : Over (Spec (.of K)))
    (P : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T)) : P.autSubgroup = ⊥ := by
  have := isIso_app_pullback_fst_of_section f hx₀ T.hom ⊤
  exact P.autSubgroup_eq_bot_of_comp_eq_id (baseChangeSection_fst f x₀ hx₀ T)
    ((ConcreteCategory.isIso_iff_bijective _).mp this).2

/-- **Rigidity for a proper flat family over a locally Noetherian base.** Let `f : X ⟶ S` be proper
and flat with geometrically reduced and geometrically connected fibres over a locally Noetherian
scheme `S`, with a section `x₀`. For every scheme `T` over `S`, flat or not, a line bundle on
`T ×_S X` rigidified along the base-changed section has no automorphisms other than the
identity. -/
theorem autSubgroup_eq_bot_of_isProper {S X : Scheme.{u}} [IsLocallyNoetherian S] (f : X ⟶ S)
    [IsProper f] [Flat f] [GeometricallyReduced f] [GeometricallyConnected f] (x₀ : S ⟶ X)
    (hx₀ : x₀ ≫ f = 𝟙 S) (T : Over S)
    (P : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T)) : P.autSubgroup = ⊥ := by
  have :=
    Scheme.Hom.isIso_app_pullback_fst_of_flat_of_geometricallyReduced_of_geometricallyConnected
      f T.hom ⊤
  exact P.autSubgroup_eq_bot_of_comp_eq_id (baseChangeSection_fst f x₀ hx₀ T)
    ((ConcreteCategory.isIso_iff_bijective _).mp this).2

end RigidifiedLineBundle

variable {S X : Scheme.{u}} (f : X ⟶ S) (s : S ⟶ X) (hs : s ≫ f = 𝟙 S)

/-- Every rigidified line bundle on every base change along `f` has trivial rigidified
automorphisms. -/
def HasTrivialRigidifiedAutomorphisms : Prop :=
  ∀ (T : Over S) (P : RigidifiedLineBundle (baseChangeSection f s hs T)), P.autSubgroup = ⊥

/-- Trivial automorphisms can be checked on rigidified line bundles over each base change. -/
theorem hasTrivialRigidifiedAutomorphisms_iff :
    HasTrivialRigidifiedAutomorphisms f s hs ↔
      ∀ (T : Over S) (P : RigidifiedLineBundle (baseChangeSection f s hs T)),
        P.autSubgroup = ⊥ :=
  Iff.rfl

/-- Evaluate triviality of the automorphism subgroup on a given base change. -/
theorem HasTrivialRigidifiedAutomorphisms.autSubgroup_eq_bot
    {f : X ⟶ S} {s : S ⟶ X} {hs : s ≫ f = 𝟙 S}
    (h : HasTrivialRigidifiedAutomorphisms f s hs) (T : Over S)
    (P : RigidifiedLineBundle (baseChangeSection f s hs T)) : P.autSubgroup = ⊥ :=
  (hasTrivialRigidifiedAutomorphisms_iff f s hs).mp h T P

/-- Universal surjectivity on global functions implies trivial rigidified automorphisms. -/
theorem hasTrivialRigidifiedAutomorphisms_of_surjective_appTop
    (hΓ : ∀ V : Over S, Function.Surjective (pullback.fst V.hom f).appTop) :
    HasTrivialRigidifiedAutomorphisms f s hs :=
  fun T P ↦ P.autSubgroup_eq_bot_of_comp_eq_id (baseChangeSection_fst f s hs T) (hΓ T)

/-- A universally closed, quasi-separated integral scheme over a field with a rational point
has trivial rigidified automorphisms after every base change. -/
theorem hasTrivialRigidifiedAutomorphisms_of_universallyClosed {K : Type u} [Field K]
    {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) [IsIntegral Y] [UniversallyClosed g]
    [QuasiSeparated g] (t : Spec (.of K) ⟶ Y) (ht : t ≫ g = 𝟙 (Spec (.of K))) :
    HasTrivialRigidifiedAutomorphisms g t ht :=
  (hasTrivialRigidifiedAutomorphisms_iff g t ht).mpr
    (fun T P ↦ P.autSubgroup_eq_bot_of_universallyClosed g t ht T)

/-- Trivial rigidified automorphisms mean that, on every base change, the global units of
`T ×_S X` come from `T`. In particular, the property does not depend on the section. -/
theorem hasTrivialRigidifiedAutomorphisms_iff_surjective_unitsMap_appTop :
    HasTrivialRigidifiedAutomorphisms f s hs ↔ ∀ T : Over S, Function.Surjective
      (Units.map ((pullback.fst T.hom f).appTop.hom : Γ(T.left, ⊤) →* Γ(pullback T.hom f, ⊤))) := by
  -- Restriction of units along the section is a left inverse of pullback from `T`.
  have hleft (T : Over S) :=
    Scheme.Hom.leftInverse_unitsMap_appTop_of_comp_eq_id (baseChangeSection_fst f s hs T)
  rw [hasTrivialRigidifiedAutomorphisms_iff]
  refine forall_congr' fun T ↦ ⟨fun h ↦ ?_, fun h P ↦ ?_⟩
  · exact ((hleft T).rightInverse_of_injective
      ((RigidifiedLineBundle.trivial _).autSubgroup_eq_bot_iff.mp (h _))).surjective
  · exact P.autSubgroup_eq_bot_iff.mpr ((hleft T).rightInverse_of_surjective h).injective

/-- Trivial rigidified automorphisms are stable under base change, for any choice of sections. For
instance, by `hasTrivialRigidifiedAutomorphisms_of_universallyClosed`, they are trivial for a base
change of a universally closed, quasi-separated integral scheme over a field with a rational
point. -/
theorem HasTrivialRigidifiedAutomorphisms.of_isPullback {B S X Y : Scheme.{u}} {p : X ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ B} {q : S ⟶ B} (h : IsPullback p f g q) {t : B ⟶ Y} {ht : t ≫ g = 𝟙 B}
    (hg : HasTrivialRigidifiedAutomorphisms g t ht) (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) :
    HasTrivialRigidifiedAutomorphisms f s hs := by
  rw [hasTrivialRigidifiedAutomorphisms_iff_surjective_unitsMap_appTop] at hg ⊢
  intro T u
  -- `T ×_S X` is the base change `T ×_B Y`.
  have hT : IsPullback (pullback.fst T.hom f) (pullback.snd T.hom f ≫ p) (T.hom ≫ q) g :=
    ((IsPullback.of_hasPullback T.hom f).flip.paste_horiz h).flip
  obtain ⟨v, hv⟩ := hg (Over.mk (T.hom ≫ q)) (Units.map
    (hT.isoPullback.inv.appTop.hom : Γ(pullback T.hom f, ⊤) →* Γ(pullback (T.hom ≫ q) g, ⊤)) u)
  refine ⟨v, Units.ext ?_⟩
  have hv' := congrArg (fun w ↦ hT.isoPullback.hom.appTop w.val) hv
  simp only [Units.coe_map, MonoidHom.coe_ofClass, Over.mk_hom] at hv' ⊢
  rwa [Scheme.Hom.leftInverse_appTop_of_comp_eq_id hT.isoPullback.hom_inv_id,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hT.isoPullback_hom_fst] at hv'

/-- Trivial rigidified automorphisms descend along a flat surjective morphism `p : X ⟶ Y` over `S`,
for any choice of sections of `X` and `Y`. -/
theorem HasTrivialRigidifiedAutomorphisms.of_flat_of_surjective {S X Y : Scheme.{u}} (p : X ⟶ Y)
    [Flat p] [Surjective p] {f : X ⟶ S} {g : Y ⟶ S} (hp : p ≫ g = f) {s : S ⟶ X} {hs : s ≫ f = 𝟙 S}
    (hf : HasTrivialRigidifiedAutomorphisms f s hs) (t : S ⟶ Y) (ht : t ≫ g = 𝟙 S) :
    HasTrivialRigidifiedAutomorphisms g t ht := by
  subst hp
  rw [hasTrivialRigidifiedAutomorphisms_iff_surjective_unitsMap_appTop] at hf ⊢
  intro T u
  -- The base change `q : T ×_S X ⟶ T ×_S Y` of `p` is flat and surjective.
  let q := pullback.mapSnd T.hom g (p ≫ g) p rfl
  have hq := isPullback_mapSnd_snd p g T.hom
  have : Flat q := MorphismProperty.of_isPullback hq.flip ‹_›
  have : Surjective q := MorphismProperty.of_isPullback hq.flip ‹_›
  -- Hence pullback of global functions along `q` is injective.
  have : Epi q := Flat.epi_of_flat_of_surjective q
  obtain ⟨v, hv⟩ := hf T (Units.map (q.appTop.hom : Γ(pullback T.hom g, ⊤) →* _) u)
  refine ⟨v, Units.ext (q.appTop_injective_of_epi ?_)⟩
  have hv' := congrArg Units.val hv
  simp only [Units.coe_map, MonoidHom.coe_ofClass] at hv' ⊢
  rw [← hv', ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.mapSnd_fst]

end AlgebraicGeometry

end TauCeti

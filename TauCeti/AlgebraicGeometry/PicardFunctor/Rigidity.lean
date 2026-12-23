/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Automorphisms
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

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

## Main results

* `TauCeti.AlgebraicGeometry.RigidifiedLineBundle.autSubgroup_eq_bot_of_flat`: rigidity over a
  flat base change, when `f` is quasi-compact and quasi-separated with `f_* 𝒪_X = 𝒪_S`;
* `TauCeti.AlgebraicGeometry.RigidifiedLineBundle.autSubgroup_eq_bot_of_universallyClosed`:
  rigidity over every base change, for a proper (more generally, universally closed and
  quasi-separated) integral scheme over a field with a rational point.
* `HasTrivialRigidifiedAutomorphisms`: every line bundle rigidified along a base-changed
  section has only the identity rigidified automorphism.
* `hasTrivialRigidifiedAutomorphisms_of_surjective_appTop`: universal surjectivity on global
  functions suffices.
* `hasTrivialRigidifiedAutomorphisms_of_universallyClosed`: the rigidity hypothesis for a
  universally closed, quasi-separated integral scheme over a field with a rational point.
* `HasTrivialRigidifiedAutomorphisms.of_isPullback`: the same for a base change of such a scheme.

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

/-- Let `f : X ⟶ S` be the base change along `q : S ⟶ Spec K` of a universally closed,
quasi-separated integral scheme `Y` over a field `K` with a rational point `t`. Then line bundles
rigidified along a section `s` of `f` have trivial rigidified automorphisms after every base
change. -/
theorem HasTrivialRigidifiedAutomorphisms.of_isPullback {K : Type u} [Field K]
    {S X Y : Scheme.{u}} {p : X ⟶ Y} {f : X ⟶ S} {g : Y ⟶ Spec (.of K)} {q : S ⟶ Spec (.of K)}
    (h : IsPullback p f g q) [IsIntegral Y] [UniversallyClosed g] [QuasiSeparated g]
    {t : Spec (.of K) ⟶ Y} (ht : t ≫ g = 𝟙 (Spec (.of K))) (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) :
    HasTrivialRigidifiedAutomorphisms f s hs := by
  refine hasTrivialRigidifiedAutomorphisms_of_surjective_appTop f s hs fun V ↦ ?_
  -- `V ×_S X` is the base change `V ×_K Y`, on which global functions come from `V`.
  have hV : IsPullback (pullback.fst V.hom f) (pullback.snd V.hom f ≫ p) (V.hom ≫ q) g :=
    ((IsPullback.of_hasPullback V.hom f).flip.paste_horiz h).flip
  have : IsIso (pullback.fst (V.hom ≫ q) g).appTop :=
    isIso_app_pullback_fst_of_section g ht (V.hom ≫ q) ⊤
  have : IsIso hV.isoPullback.hom.appTop := Scheme.Γ.map_isIso hV.isoPullback.hom.op
  rw [← hV.isoPullback_hom_fst, Scheme.Hom.comp_appTop]
  intro z
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso hV.isoPullback.hom.appTop).surjective z
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (pullback.fst (V.hom ≫ q) g).appTop).surjective y
  exact ⟨x, CommRingCat.comp_apply _ _ x⟩

end AlgebraicGeometry

end TauCeti

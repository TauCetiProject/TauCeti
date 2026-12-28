/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Finite étale covers equivariant for an endomorphism of the base

Let `φ : S ⟶ S` be an endomorphism of a scheme. A finite étale scheme over `S` *equivariant* for
`φ` is a finite étale scheme `T ⟶ S` with an endomorphism `T ⟶ T` lying over `φ` for which the
square over `φ` is cartesian. The last condition says that the induced morphism from `T` to its
base change along `φ` is an isomorphism, so an equivariant scheme is a finite étale scheme with an
isomorphism `T ≅ φ^* T`. Morphisms are the morphisms over `S` commuting with the endomorphisms.

If `p : S ⟶ X` satisfies `φ ≫ p = p`, the base change along `p` of a finite étale `X`-scheme `Y`
is equivariant, through the endomorphism `id × φ` of `Y ×_X S`
(`CategoryTheory.Limits.pullback.mapSnd`). This gives a functor
`TauCeti.FiniteEtaleScheme.pullbackEquivariant` from finite étale `X`-schemes to equivariant finite
étale `S`-schemes, which plays the role of the pullback from the quotient of `S` by `φ`.

For `S = X ×_k Y` a product of schemes over a finite field `k` and `φ` the partial Frobenius
`id × Frob_Y`, these are the covers with a partial Frobenius of Drinfeld's lemma.

## Main definitions

* `TauCeti.FiniteEtaleScheme.Equivariant φ`: the category of finite étale `S`-schemes equivariant
  for `φ`, with the faithful functor `TauCeti.FiniteEtaleScheme.Equivariant.forget` to finite étale
  `S`-schemes, which reflects isomorphisms.
* `TauCeti.FiniteEtaleScheme.pullbackEquivariant p hp`: base change along `p`, for `φ ≫ p = p`, as
  a functor to equivariant finite étale schemes, with its geometric fibres
  `TauCeti.FiniteEtaleScheme.pullbackEquivariantCompFiberIso`.
* `TauCeti.FiniteEtaleScheme.Equivariant.baseChange q hq`: base change along a morphism `q` which
  commutes with endomorphisms `φ'` and `φ`, as a functor from the finite étale schemes equivariant
  for `φ` to those equivariant for `φ'`.

## Main results

* `TauCeti.FiniteEtaleScheme.Equivariant.isIso_of_isIso_pullback_map_of_forall_exists`: isomorphisms
  of equivariant finite étale schemes are detected on a test scheme which meets every nonempty open
  and closed subset of `S` stable under `φ`.

Suppose that the only open and closed subsets of `S` stable under `φ` are `∅` and `S`.

* `TauCeti.FiniteEtaleScheme.Equivariant.finrank_hom_eq`: an equivariant finite étale scheme has
  constant rank.
* `TauCeti.FiniteEtaleScheme.Equivariant.isIso_of_isIso_pullback_map`: isomorphisms of equivariant
  finite étale schemes are detected at one point.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S X : Scheme.{u}}

/-- A finite étale `S`-scheme equivariant for an endomorphism `φ` of `S`: a finite étale
`S`-scheme with an endomorphism lying over `φ`, such that the square over `φ` is cartesian. -/
structure Equivariant (φ : S ⟶ S) where
  /-- The underlying finite étale `S`-scheme. -/
  cover : FiniteEtaleScheme S
  /-- The endomorphism of the total space lying over `φ`. -/
  act : cover.obj.left ⟶ cover.obj.left
  /-- The square over `φ` is cartesian. -/
  isPullback : IsPullback act cover.obj.hom cover.obj.hom φ

namespace Equivariant

variable {φ : S ⟶ S}

/-- The endomorphism of an equivariant scheme lies over `φ`. -/
@[reassoc (attr := simp)]
theorem act_hom (T : Equivariant φ) : T.act ≫ T.cover.obj.hom = T.cover.obj.hom ≫ φ :=
  T.isPullback.w

/-- The endomorphism of an equivariant scheme is an isomorphism if `φ` is. -/
instance isIso_act (T : Equivariant φ) [IsIso φ] : IsIso T.act :=
  T.isPullback.isIso_fst_of_isIso

/-- The endomorphism of an equivariant scheme is quasi-compact if `φ` is. -/
instance quasiCompact_act (T : Equivariant φ) [QuasiCompact φ] : QuasiCompact T.act :=
  MorphismProperty.of_isPullback T.isPullback.flip ‹_›

/-- The endomorphism of an equivariant scheme is scheme-theoretically dominant if `φ` is
quasi-compact and scheme-theoretically dominant. -/
instance isSchemeTheoreticallyDominant_act (T : Equivariant φ) [IsSchemeTheoreticallyDominant φ]
    [QuasiCompact φ] : IsSchemeTheoreticallyDominant T.act :=
  .of_isPullback T.isPullback.flip

/-- Morphisms of equivariant finite étale schemes: morphisms over `S` commuting with the
endomorphisms. -/
@[ext]
structure Hom (T T' : Equivariant φ) where
  /-- The underlying morphism of finite étale `S`-schemes. -/
  hom : T.cover ⟶ T'.cover
  /-- The morphism commutes with the endomorphisms. -/
  comm : T.act ≫ hom.hom.left = hom.hom.left ≫ T'.act

attribute [reassoc (attr := simp)] Hom.comm

@[simps]
instance : Category (Equivariant φ) where
  Hom := Hom
  id T := { hom := 𝟙 _, comm := by simp }
  comp f g := { hom := f.hom ≫ g.hom, comm := by simp }

/-- Two morphisms of equivariant schemes agree if their underlying morphisms do. -/
@[ext]
theorem hom_ext {T T' : Equivariant φ} {f g : T ⟶ T'} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

variable (φ) in
/-- The functor forgetting the endomorphism of an equivariant finite étale scheme. -/
-- Exposed, since the two sides of `forget_map` have the same type only by unfolding `forget`.
@[expose, simps]
def forget : Equivariant φ ⥤ FiniteEtaleScheme S where
  obj T := T.cover
  map f := f.hom

instance : (forget φ).Faithful where
  map_injective h := hom_ext h

/-- The morphism of schemes underlying an isomorphism of equivariant schemes is an isomorphism. -/
instance isIso_hom_left {T T' : Equivariant φ} (f : T ⟶ T') [IsIso f] : IsIso f.hom.hom.left :=
  -- `(forget φ).map f` is `f.hom` by definition, see `forget_map`.
  have : IsIso f.hom := inferInstanceAs (IsIso ((forget φ).map f))
  inferInstance

/-- The square formed by a morphism of equivariant schemes and the endomorphisms is cartesian. -/
theorem isPullback_hom_left {T T' : Equivariant φ} (α : T ⟶ T') :
    IsPullback T.act α.hom.hom.left α.hom.hom.left T'.act := by
  refine .of_bot ?_ α.comm T'.isPullback
  have h : α.hom.hom.left ≫ T'.cover.obj.hom = T.cover.obj.hom := Over.w α.hom.hom
  rw [h]
  exact T.isPullback

/-- An isomorphism of finite étale schemes commuting with the endomorphisms is an isomorphism of
equivariant schemes. -/
def isoMk {T T' : Equivariant φ} (e : T.cover ≅ T'.cover)
    (h : T.act ≫ e.hom.hom.left = e.hom.hom.left ≫ T'.act) : T ≅ T' where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, (CommSq.vert_inv
    (g := ((finiteEtaleSchemeProperty S).ι ⋙ Over.forget S).mapIso e)
    (h := ((finiteEtaleSchemeProperty S).ι ⋙ Over.forget S).mapIso e) ⟨h⟩).w⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp]
theorem isoMk_hom_hom {T T' : Equivariant φ} (e : T.cover ≅ T'.cover)
    (h : T.act ≫ e.hom.hom.left = e.hom.hom.left ≫ T'.act) : (isoMk e h).hom.hom = e.hom :=
  (rfl)

@[simp]
theorem isoMk_inv_hom {T T' : Equivariant φ} (e : T.cover ≅ T'.cover)
    (h : T.act ≫ e.hom.hom.left = e.hom.hom.left ≫ T'.act) : (isoMk e h).inv.hom = e.inv :=
  (rfl)

instance : (forget φ).ReflectsIsomorphisms where
  reflects f hf := (isoMk (@asIso _ _ _ _ f.hom hf) f.comm).isIso_hom

/-- The rank of an equivariant finite étale scheme is invariant under `φ`. -/
@[simp]
theorem finrank_hom_apply (T : Equivariant φ) (x : S) :
    T.cover.obj.hom.finrank (φ x) = T.cover.obj.hom.finrank x :=
  (Scheme.Hom.finrank_of_isPullback _ _ _ _ T.isPullback x).symm

/-- **Isomorphisms of equivariant finite étale schemes are detected on a test scheme** `x : W ⟶ S`
meeting every nonempty open and closed subset of the base stable under `φ`: a morphism is an
isomorphism if its base change to `W` is. -/
theorem isIso_of_isIso_pullback_map_of_forall_exists {T T' : Equivariant φ} (α : T ⟶ T')
    {W : Scheme.{u}} (x : W ⟶ S) [IsIso ((pullback x).map α.hom)]
    (hx : ∀ C : Set S, IsClopen C → φ ⁻¹' C = C → C.Nonempty → ∃ w, x w ∈ C) : IsIso α := by
  let d := α.hom.hom.left
  -- The set `C` of points of `S` over which `d` is not an isomorphism is open, closed and stable.
  let C : Set S := T'.cover.obj.hom '' {t | d.finrank t ≠ 1}
  have hC : IsClopen C := by
    have hE : IsClopen {t | d.finrank t ≠ 1} :=
      (d.isLocallyConstant_finrank.isClopen_fiber 1).compl
    exact ⟨T'.cover.obj.hom.isClosedMap _ hE.1, T'.cover.obj.hom.isOpenMap _ hE.2⟩
  have hCφ : φ ⁻¹' C = C :=
    (Scheme.image_preimage_eq_of_isPullback T'.isPullback _).symm.trans <| congrArg _ <| by
      ext t
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        ← Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_hom_left α)]
  -- Over a point `x w` the morphism `d` is an isomorphism, so `C` is empty.
  obtain h₀ | h₁ := C.eq_empty_or_nonempty
  · have : IsIso d := d.isIso_iff_finrank_eq.mpr <| funext fun t ↦ by_contra fun ht ↦
      h₀.le ⟨t, ht, rfl⟩
    -- By definition `d` is the image of `(forget φ).map α` under the functor to schemes.
    have : IsIso ((forget φ).map α) :=
      (isIso_iff_of_reflects_iso _ ((finiteEtaleSchemeProperty S).ι ⋙ Over.forget S)).mp this
    exact isIso_of_reflects_iso α (forget _)
  · obtain ⟨w, t, ht, htw⟩ := hx C hC hCφ h₁
    exact absurd (finrank_hom_left_eq_one_of_isIso_pullback_map α.hom x ⟨w, htw.symm⟩) ht

section Stable

variable (hφ : ∀ W : Set S, IsClopen W → φ ⁻¹' W = W → W = ∅ ∨ W = Set.univ)

include hφ

/-- **Equivariant finite étale schemes have constant rank** if the only open and closed subsets of
the base stable under `φ` are the trivial ones. -/
theorem finrank_hom_eq (T : Equivariant φ) (x y : S) :
    T.cover.obj.hom.finrank x = T.cover.obj.hom.finrank y := by
  obtain h₀ | h₁ := hφ {z | T.cover.obj.hom.finrank z = T.cover.obj.hom.finrank y}
    (T.cover.obj.hom.isLocallyConstant_finrank.isClopen_fiber _)
    (by ext z; simp)
  · exact absurd (h₀.le (Set.mem_ofPred.mpr rfl)) (Set.notMem_empty y)
  · exact h₁.ge (Set.mem_univ x)

/-- **Isomorphisms of equivariant finite étale schemes are detected at one point** if the only open
and closed subsets of the base stable under `φ` are the trivial ones: a morphism is an isomorphism
if its base change to some nonempty scheme `W ⟶ S`, for instance a geometric point, is. -/
theorem isIso_of_isIso_pullback_map {T T' : Equivariant φ} (α : T ⟶ T') {W : Scheme.{u}}
    [Nonempty W] (x : W ⟶ S) [IsIso ((pullback x).map α.hom)] : IsIso α :=
  isIso_of_isIso_pullback_map_of_forall_exists α x fun C hC hCφ hne ↦ by
    obtain ⟨w⟩ := ‹Nonempty W›
    rw [(hφ C hC hCφ).resolve_left hne.ne_empty]
    exact ⟨w, Set.mem_univ _⟩

end Stable

section BaseChange

variable {S' : Scheme.{u}} {φ : S ⟶ S} {φ' : S' ⟶ S'} (q : S' ⟶ S) (hq : φ' ≫ q = q ≫ φ)

/-- Base changes of morphisms commute with the endomorphisms of base changes. -/
private theorem map_comp_pullback_map_left {T T' : Equivariant φ} (α : T ⟶ T') :
    pullback.map T.cover.obj.hom q T.cover.obj.hom q T.act φ' φ T.act_hom.symm hq.symm ≫
        ((Over.pullback q).map α.hom.hom).left =
      ((Over.pullback q).map α.hom.hom).left ≫
        pullback.map T'.cover.obj.hom q T'.cover.obj.hom q T'.act φ' φ T'.act_hom.symm hq.symm := by
  apply pullback.hom_ext <;> simp [pullback.map]

/-- **Base change of equivariant finite étale schemes.** For a morphism `q : S' ⟶ S` which commutes
with endomorphisms `φ'` of `S'` and `φ` of `S`, the base change `T ×_S S'` of a finite étale
`S`-scheme `T` equivariant for `φ` is equivariant for `φ'`, through the endomorphism induced by
those of `T` and of `S'`. -/
-- Exposed, since the two sides of `baseChange_map_hom` have the same type only by unfolding
-- `baseChange`.
-- The scheme underlying `(pullback q).obj T.cover`, its structure morphism and the morphism
-- underlying `(pullback q).map α.hom` are `Limits.pullback T.cover.obj.hom q`, `pullback.snd _ q`
-- and `((Over.pullback q).map α.hom.hom).left`, only by unfolding `FiniteEtaleScheme.pullback` (see
-- `pullback_obj_obj` and `pullback_map_hom`). The fields `act`, `isPullback` and `comm` are stated
-- for the latter; `by exact` elaborates the proofs in that form before they are compared.
@[expose, simps]
noncomputable def baseChange : Equivariant φ ⥤ Equivariant φ' where
  obj T :=
    { cover := (pullback q).obj T.cover
      act := pullback.map T.cover.obj.hom q T.cover.obj.hom q T.act φ' φ T.act_hom.symm hq.symm
      isPullback := by exact T.isPullback.flip.pullback_map_snd hq.symm }
  map α :=
    { hom := (pullback q).map α.hom
      comm := by exact map_comp_pullback_map_left q hq α }
  map_id _ := hom_ext ((pullback q).map_id _)
  map_comp _ _ := hom_ext ((pullback q).map_comp _ _)

/-- Forgetting the endomorphism, `baseChange` is base change of finite étale schemes. -/
theorem baseChange_comp_forget : baseChange q hq ⋙ forget φ' = forget φ ⋙ pullback q :=
  (rfl)

end BaseChange

end Equivariant

section Pullback

variable {φ : S ⟶ S} (p : S ⟶ X) (hp : φ ≫ p = p)

/-- **Base change to equivariant finite étale schemes.** For `p : S ⟶ X` with `φ ≫ p = p`, the base
change `Y ×_X S` of a finite étale `X`-scheme `Y` is equivariant for `φ`, through `id × φ`. -/
-- Exposed, since the two sides of `pullbackEquivariant_map_hom` have the same type only by
-- unfolding `pullbackEquivariant`.
@[expose, simps]
noncomputable def pullbackEquivariant : FiniteEtaleScheme X ⥤ Equivariant φ where
  obj Y :=
    { cover := (pullback p).obj Y
      act := pullback.mapSnd Y.obj.hom p p φ hp
      isPullback := isPullback_mapSnd_snd φ p hp Y.obj.hom }
  map f :=
    { hom := (pullback p).map f
      comm := (isPullback_pullbackMap_left_mapSnd φ p hp f.hom).w.symm }
  map_id _ := Equivariant.hom_ext ((pullback p).map_id _)
  map_comp _ _ := Equivariant.hom_ext ((pullback p).map_comp _ _)

/-- Forgetting the endomorphism, `pullbackEquivariant` is base change. -/
theorem pullbackEquivariant_comp_forget :
    pullbackEquivariant p hp ⋙ Equivariant.forget φ = pullback p :=
  (rfl)

/-- The endomorphism of the base change of `Y` does not change the projection to `Y`. -/
@[reassoc]
theorem pullbackEquivariant_obj_act_fst (Y : FiniteEtaleScheme X) :
    ((pullbackEquivariant p hp).obj Y).act ≫ pullbackFst p Y = pullbackFst p Y := by
  rw [pullbackFst_def]
  exact pullback.mapSnd_fst ..

/-- The geometric fibre at `z` of the base change along `p : S ⟶ X` of a finite étale `X`-scheme,
as an equivariant scheme, is its geometric fibre at `z ≫ p`. -/
noncomputable def pullbackEquivariantCompFiberIso {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ S) :
    pullbackEquivariant p hp ⋙ Equivariant.forget φ ⋙ fiber z ≅ fiber (z ≫ p) :=
  -- By definition the left hand side is `pullback p ⋙ fiber z`, see
  -- `pullbackEquivariant_comp_forget`.
  pullbackCompFiberIso p z

/-- The components of `pullbackEquivariantCompFiberIso` are those of `pullbackCompFiberIso`. -/
@[simp]
theorem pullbackEquivariantCompFiberIso_hom_app {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ S) (Y : FiniteEtaleScheme X) :
    (pullbackEquivariantCompFiberIso p hp z).hom.app Y = (pullbackCompFiberIso p z).hom.app Y :=
  (rfl)

/-- The components of the inverse of `pullbackEquivariantCompFiberIso` are those of the inverse of
`pullbackCompFiberIso`. -/
@[simp]
theorem pullbackEquivariantCompFiberIso_inv_app {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ S) (Y : FiniteEtaleScheme X) :
    (pullbackEquivariantCompFiberIso p hp z).inv.app Y = (pullbackCompFiberIso p z).inv.app Y :=
  (rfl)

/-- `pullbackEquivariant` is faithful if base change along `p` is. -/
instance faithful_pullbackEquivariant [(pullback p).Faithful] :
    (pullbackEquivariant p hp).Faithful :=
  .of_comp_eq (pullbackEquivariant_comp_forget p hp)

end Pullback

end TauCeti.FiniteEtaleScheme

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ElementaryModification.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiberDegree

/-!
# Frobenius twists of vector bundles on `S × X`

Let `k` be a finite field with `q` elements and let `S` and `X` be schemes over `k`. The `q`-power
Frobenius `Frob_S` of `S` induces the endomorphism `Frob_S × id_X` of `S × X`. This is
`AlgebraicGeometry.Scheme.partialFrobenius` for `S × X` read as `X × S`. The _Frobenius twist_ of a
vector bundle on `S × X` is its pullback along this endomorphism. It enters the definition of a
shtuka over `S`. The absolute Frobenius of `S × X` is a different morphism.

A morphism `φ : S' ⟶ S` over `k` commutes with the Frobenius morphisms of `S'` and `S`, so the
Frobenius twist commutes with pullback along `φ × id_X`. This comparison is compatible with
identities and composites. A vector bundle pulled back from `X` is its own Frobenius twist: this is
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackCompIsoOfEq` for the triangle
`(Frob_S × id_X) ≫ pr_X = pr_X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusTwist`: the Frobenius twist, as an
  endofunctor of the vector bundles on `S × X`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusBaseChangeIso`: the Frobenius twist
  commutes with base change, compatibly with identities (`frobeniusBaseChangeIso_id`) and
  composites (`frobeniusBaseChangeIso_comp`).
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusBaseChangeIso_id_hom_app_comp_map`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusBaseChangeIso_comp_hom_app_comp_map`:
  base change of a morphism `(Frob_S × id_X)^* E ⟶ F` along identities and composites.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusTwistIso`: the Frobenius twist is the
  base change along the `q`-power Frobenius of `S`, also for morphisms on opens
  (`pullbackOpenHom_comp_map_frobeniusTwistIso_hom_app`).
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isElementaryModification_frobeniusTwist_map`:
  the Frobenius twist moves the leg of an elementary modification by the Frobenius of `S`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.fiberDegree_frobeniusTwist`: the Frobenius
  twist does not change the degree on the fibres over `S`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {S S' S'' : Over (Spec (.of k))}

namespace FiniteLocallyFreeSheaf

variable (S) in
/-- The **Frobenius twist** of vector bundles on `S × X`: the pullback along `Frob_S × id_X`. -/
abbrev frobeniusTwist (ha : Nat.card k = p ^ a) :
    FiniteLocallyFreeSheaf (Limits.pullback S.hom f) ⥤
      FiniteLocallyFreeSheaf (Limits.pullback S.hom f) :=
  pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)

/-- The Frobenius twist commutes with base change: for `φ : S' ⟶ S`, the pullback along
`φ × id_X` followed by the Frobenius twist over `S'` is the Frobenius twist over `S` followed by
that pullback. -/
def frobeniusBaseChangeIso (ha : Nat.card k = p ^ a) (φ : S' ⟶ S) :
    pullback (baseChangeMap f φ) ⋙ frobeniusTwist f S' ha ≅
      frobeniusTwist f S ha ⋙ pullback (baseChangeMap f φ) :=
  pullbackCompIsoOfCommSq ⟨partialFrobenius_comp_baseChangeMap ha φ⟩

variable {f} {ha : Nat.card k = p ^ a}

/-- The comparison of the Frobenius twist with base change is the comparison of pullbacks around the
commutative square of `Frob × id_X` and `φ × id_X`. -/
theorem frobeniusBaseChangeIso_def (φ : S' ⟶ S) :
    frobeniusBaseChangeIso f ha φ =
      pullbackCompIsoOfCommSq ⟨partialFrobenius_comp_baseChangeMap ha φ⟩ :=
  (rfl)

/-- On opens, the Frobenius twist of a morphism commutes with base change, up to the comparison
`frobeniusBaseChangeIso`. -/
theorem pullbackOpenHom_partialFrobenius_pullbackOpenHom_baseChangeMap (φ : S' ⟶ S)
    {E F : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)}
    {U V : (Limits.pullback S.hom f).Opens} {U' V' : (Limits.pullback S'.hom f).Opens}
    (hU : U' ≤ baseChangeMap f φ ⁻¹ᵁ U)
    (hV' : V' ≤ partialFrobenius (IsPullback.of_hasPullback S'.hom f).flip ha ⁻¹ᵁ U')
    (hV : V ≤ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ U)
    (hVV' : V' ≤ baseChangeMap f φ ⁻¹ᵁ V)
    (e : (pullback U.ι).obj E ⟶ (pullback U.ι).obj F) :
    Scheme.Hom.pullbackOpenHom _ hV' (Scheme.Hom.pullbackOpenHom _ hU e) =
      (pullback V'.ι).map ((frobeniusBaseChangeIso f ha φ).hom.app E) ≫
        Scheme.Hom.pullbackOpenHom _ hVV' (Scheme.Hom.pullbackOpenHom _ hV e) ≫
          (pullback V'.ι).map ((frobeniusBaseChangeIso f ha φ).inv.app F) :=
  CommSq.pullbackOpenHom_pullbackOpenHom ⟨(partialFrobenius_comp_baseChangeMap ha φ).symm⟩
    hV hU hV' hVV' e

/-- The comparison of the Frobenius twist with base change along the identity is trivial. -/
@[reassoc]
theorem frobeniusBaseChangeIso_id (E : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)) :
    (frobeniusBaseChangeIso f ha (𝟙 S)).hom.app E ≫
        (pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app
          ((frobeniusTwist f S ha).obj E) =
      (frobeniusTwist f S ha).map ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app E) :=
  pullbackCompIsoOfCommSq_hom_app_of_eq_id _ _ _ E

/-- The comparison of the Frobenius twist with base change along a composite is the composite of the
two comparisons. -/
@[reassoc]
theorem frobeniusBaseChangeIso_comp (ψ : S'' ⟶ S') (φ : S' ⟶ S)
    (E : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)) :
    (frobeniusTwist f S'' ha).map
          ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app E) ≫
        (frobeniusBaseChangeIso f ha (ψ ≫ φ)).hom.app E =
      (frobeniusBaseChangeIso f ha ψ).hom.app ((pullback (baseChangeMap f φ)).obj E) ≫
        (pullback (baseChangeMap f ψ)).map ((frobeniusBaseChangeIso f ha φ).hom.app E) ≫
          (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app
            ((frobeniusTwist f S ha).obj E) :=
  pullbackCompIsoOfCommSq_hom_app_of_comp_eq _ _ _ _ _ E

variable (f S ha) in
/-- The Frobenius twist is the base change along the `q`-power Frobenius `Frob_S : S ⟶ S`. -/
def frobeniusTwistIso :
    frobeniusTwist f S ha ≅ pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S)) :=
  eqToIso (congrArg (fun g ↦ pullback g) (partialFrobenius_eq_baseChangeMap ha S))

variable (f S ha) in
/-- The comparison `frobeniusTwistIso` is the transport along
`Frob_S × id_X = baseChangeMap f Frob_S`. -/
theorem frobeniusTwistIso_def :
    frobeniusTwistIso f S ha =
      eqToIso (congrArg (fun g ↦ pullback g) (partialFrobenius_eq_baseChangeMap ha S)) :=
  (rfl)

/-- On opens, the Frobenius twist of a morphism is its base change along the `q`-power Frobenius of
`S`. -/
@[reassoc]
theorem pullbackOpenHom_comp_map_frobeniusTwistIso_hom_app
    {E F : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)}
    {U V : (Limits.pullback S.hom f).Opens}
    (h : V ≤ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ U)
    (e : (pullback U.ι).obj E ⟶ (pullback U.ι).obj F) :
    Scheme.Hom.pullbackOpenHom _ h e ≫ (pullback V.ι).map ((frobeniusTwistIso f S ha).hom.app F) =
      (pullback V.ι).map ((frobeniusTwistIso f S ha).hom.app E) ≫
        Scheme.Hom.pullbackOpenHom (baseChangeMap f (qPowerFrobeniusOver k a ha S))
          (h.trans (by rw [partialFrobenius_eq_baseChangeMap])) e :=
  Scheme.Hom.pullbackOpenHom_congr (partialFrobenius_eq_baseChangeMap ha S) h e

/-- For the base change along the `q`-power Frobenius of `S`, the comparison of the Frobenius twist
with base change is the identity, once base change along Frobenius is identified with the Frobenius
twist. -/
@[reassoc]
theorem map_frobeniusTwistIso_hom_app_comp_frobeniusBaseChangeIso_hom_app
    (E : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)) :
    (frobeniusTwist f S ha).map ((frobeniusTwistIso f S ha).hom.app E) ≫
        (frobeniusBaseChangeIso f ha (qPowerFrobeniusOver k a ha S)).hom.app E =
      (frobeniusTwistIso f S ha).hom.app ((frobeniusTwist f S ha).obj E) := by
  have h := partialFrobenius_eq_baseChangeMap (f := f) ha S
  rw [frobeniusBaseChangeIso_def, frobeniusTwistIso_def,
    pullbackCompIsoOfCommSq_hom_app_of_eq h h.symm]
  simp [eqToHom_map]

/-- The Frobenius twist of an elementary modification along the graph of `x : S ⟶ X` is one along
the graph of `Frob_S ≫ x`. -/
theorem isElementaryModification_frobeniusTwist_map [IsSeparated f]
    {E E' : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)} {φ : E ⟶ E'} {x x' : S ⟶ Over.mk f}
    (hφ : φ.hom.IsElementaryModification (graphSection x))
    (hx : qPowerFrobeniusOver k a ha S ≫ x = x') :
    ((frobeniusTwist f S ha).map φ).hom.IsElementaryModification (graphSection x') := by
  rw [frobeniusTwist, partialFrobenius_eq_baseChangeMap]
  exact hφ.pullback_baseChangeMap _ hx

/-- **The Frobenius twist preserves the degree on fibres.** For a vector bundle `E` on `S × X`, the
degree of `(Frob_S × id_X)^* E` on `s × X` is that of `E`, since `Frob_S` fixes the point `s` and
the degree does not change under extension of the ground field. -/
@[simp]
theorem fiberDegree_frobeniusTwist [QuasiCompact f] [QuasiSeparated f] {n : ℕ}
    (E : FixedRank (Limits.pullback S.hom f) n) (s : S.left) :
    FixedRank.fiberDegree (Limits.pullback.fst S.hom f) ((FixedRank.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj E) s =
        FixedRank.fiberDegree (Limits.pullback.fst S.hom f) E s := by
  rw [partialFrobenius_eq_baseChangeMap,
    FixedRank.fiberDegree_of_isPullback (isPullback_baseChangeMap f _), qPowerFrobeniusOver_left,
    qPowerFrobenius_eq_iterated, iterateFrobenius_apply]

/-! Base change of a morphism `e : (Frob_S × id_X)^* E ⟶ F` from a Frobenius twist, as in the
definition of a shtuka: the base change along `φ` is
`(frobeniusBaseChangeIso f ha φ).hom.app E ≫ (φ × id_X)^* e`. -/

/-- Base change of morphisms from Frobenius twists is functorial: it preserves commutative squares.
-/
theorem frobeniusBaseChangeIso_hom_app_comp_map_naturality (φ : S' ⟶ S)
    {E E' F F' : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)}
    {e : (frobeniusTwist f S ha).obj E ⟶ F} {e' : (frobeniusTwist f S ha).obj E' ⟶ F'}
    {u : E ⟶ E'} {v : F ⟶ F'}
    (h : e ≫ v = (frobeniusTwist f S ha).map u ≫ e') :
    ((frobeniusBaseChangeIso f ha φ).hom.app E ≫ (pullback (baseChangeMap f φ)).map e) ≫
        (pullback (baseChangeMap f φ)).map v =
      (frobeniusTwist f S' ha).map ((pullback (baseChangeMap f φ)).map u) ≫
        (frobeniusBaseChangeIso f ha φ).hom.app E' ≫ (pullback (baseChangeMap f φ)).map e' := by
  simp only [frobeniusBaseChangeIso_def]
  exact pullbackCompIsoOfCommSq_hom_app_comp_map_naturality _ h

/-- Base change along the `q`-power Frobenius of `S` of a morphism from a Frobenius twist is its
Frobenius twist, up to the comparison `frobeniusTwistIso`. -/
theorem map_frobeniusTwistIso_hom_app_comp_frobeniusBaseChangeIso_hom_app_comp_map
    {E F : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)}
    (e : (frobeniusTwist f S ha).obj E ⟶ F) :
    (frobeniusTwist f S ha).map ((frobeniusTwistIso f S ha).hom.app E) ≫
        (frobeniusBaseChangeIso f ha (qPowerFrobeniusOver k a ha S)).hom.app E ≫
          (pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map e =
      (frobeniusTwist f S ha).map e ≫ (frobeniusTwistIso f S ha).hom.app F := by
  rw [map_frobeniusTwistIso_hom_app_comp_frobeniusBaseChangeIso_hom_app_assoc]
  exact ((frobeniusTwistIso f S ha).hom.naturality e).symm

/-- Base change along the identity of a morphism from a Frobenius twist is that morphism, up to the
comparison of the pullback along the identity. -/
theorem frobeniusBaseChangeIso_id_hom_app_comp_map
    {E F : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)}
    (e : (frobeniusTwist f S ha).obj E ⟶ F) :
    ((frobeniusBaseChangeIso f ha (𝟙 S)).hom.app E ≫
        (pullback (baseChangeMap f (𝟙 S))).map e) ≫
          (pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app F =
      (frobeniusTwist f S ha).map ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app E) ≫ e := by
  rw [← frobeniusBaseChangeIso_id, Category.assoc, Category.assoc]
  exact congrArg _ ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.naturality e)

/-- Base change along a composite of a morphism from a Frobenius twist is the iterated base change,
up to the comparison of the pullbacks. -/
theorem frobeniusBaseChangeIso_comp_hom_app_comp_map (ψ : S'' ⟶ S') (φ : S' ⟶ S)
    {E F : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)}
    (e : (frobeniusTwist f S ha).obj E ⟶ F) :
    ((frobeniusBaseChangeIso f ha ψ).hom.app ((pullback (baseChangeMap f φ)).obj E) ≫
        (pullback (baseChangeMap f ψ)).map
          ((frobeniusBaseChangeIso f ha φ).hom.app E ≫ (pullback (baseChangeMap f φ)).map e)) ≫
          (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app F =
      (frobeniusTwist f S'' ha).map
          ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app E) ≫
        (frobeniusBaseChangeIso f ha (ψ ≫ φ)).hom.app E ≫
          (pullback (baseChangeMap f (ψ ≫ φ))).map e := by
  simp only [frobeniusBaseChangeIso_def]
  exact pullbackCompIsoOfCommSq_hom_app_comp_map_of_comp_eq _ _ _ _ _ e

end FiniteLocallyFreeSheaf

end

end TauCeti.AlgebraicGeometry

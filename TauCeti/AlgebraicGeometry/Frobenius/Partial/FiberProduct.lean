/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.CategoryTheory.Comma.Over.FiberProduct
public import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# The partial Frobenius on fibre products over a base

Let `k` be a finite field with `q` elements and let `X` and `S` be schemes over `k`. For `T` over
`S` the scheme `T ×_S (S ×_k X)` is the product of `T` and `X` over `k`, so it has the partial
Frobenius `Frob_T × id_X`. This endomorphism does not lie over `S`, but it is natural in `T`.

## Main declarations

* `TauCeti.AlgebraicGeometry.fiberProductFrobenius`: the endomorphisms `Frob_T × id_X` of
  `T ×_S (S ×_k X)`, natural in `T` over `S`;
* `TauCeti.AlgebraicGeometry.fiberProductOverFrobenius`: the same endomorphisms as morphisms of
  schemes over `X`;
* `TauCeti.AlgebraicGeometry.partialFrobenius_comp_pullbackFstBaseChangeIso_inv`: their
  compatibility with the identification of `T ×_S (S ×_k X)` with `T ×_k X`;
* `TauCeti.AlgebraicGeometry.fiberProductFrobenius_comp_map`: their compatibility with a morphism
  `N ⟶ X`.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (S : Over (Spec (.of k))) (ha : Nat.card k = p ^ a)

/-- The endomorphisms `Frob_T × id_X` of `T ×_S (S ×_k X) = T ×_k X`, for `T` over `S`, as a natural
transformation. Here `Frob_T` is the `q`-power Frobenius, for the finite field `k` with `q`
elements. -/
def fiberProductFrobenius :
    (Over.fiberProduct S.left).obj (Over.mk (pullback.fst S.hom f)) ⟶
      (Over.fiberProduct S.left).obj (Over.mk (pullback.fst S.hom f)) where
  app T := partialFrobenius (isPullback_fiberProduct_fst f S.hom T) ha
  naturality T T' g := by
    have h := Over.fiberProduct_obj_map_comp_fiberProductSnd (Over.mk (pullback.fst S.hom f)) g
    rw [Over.fiberProductSnd_eq, Over.fiberProductSnd_eq] at h
    have h' : ((Over.fiberProduct S.left).obj (Over.mk (pullback.fst S.hom f))).map g ≫
        pullback.snd T'.hom (pullback.fst S.hom f) ≫ pullback.snd S.hom f =
          (pullback.snd T.hom (pullback.fst S.hom f) ≫ pullback.snd S.hom f) ≫ 𝟙 X :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.snd S.hom f) h).trans (Category.comp_id _).symm)
    exact (partialFrobenius_naturality _ ha _ h' (Over.fiberProduct_obj_map_comp_fst _ g)).symm

/-- The component of `fiberProductFrobenius` at `T` is a partial Frobenius. -/
@[simp]
theorem fiberProductFrobenius_app (T : Over S.left) :
    (fiberProductFrobenius f S ha).app T =
      partialFrobenius (isPullback_fiberProduct_fst f S.hom T) ha := (rfl)

/-- The endomorphisms `Frob_T × id_X` of `T ×_S (S ×_k X)` lie over `X`. -/
@[reassoc]
theorem fiberProductFrobenius_app_comp_fiberProductSnd_comp_snd (T : Over S.left) :
    (fiberProductFrobenius f S ha).app T ≫
        Over.fiberProductSnd (Over.mk (pullback.fst S.hom f)) T ≫ pullback.snd S.hom f =
      Over.fiberProductSnd (Over.mk (pullback.fst S.hom f)) T ≫ pullback.snd S.hom f := by
  rw [fiberProductFrobenius_app, Over.fiberProductSnd_eq]
  exact partialFrobenius_fst (isPullback_fiberProduct_fst f S.hom T) ha

/-- The endomorphisms `Frob_T × id_X` of `T ×_S (S ×_k X)`, for `T` over `S`, as a natural
transformation of functors to schemes over `X`. -/
abbrev fiberProductOverFrobenius :
    Over.fiberProductOver (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f) ⟶
      Over.fiberProductOver (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f) :=
  Over.fiberProductOverHom (fiberProductFrobenius f S ha)
    (fiberProductFrobenius_app_comp_fiberProductSnd_comp_snd f S ha)

variable {S} in
/-- Under the identification of `T ×_S (S ×_k X)` with `T ×_k X`, the component of
`fiberProductFrobenius` at `t : T ⟶ S` is `Frob_T × id_X`. -/
@[reassoc]
theorem partialFrobenius_comp_pullbackFstBaseChangeIso_inv {T : Over (Spec (.of k))} (t : T ⟶ S) :
    partialFrobenius (IsPullback.of_hasPullback T.hom f).flip ha ≫
        (pullbackFstBaseChangeIso f t).inv =
      (pullbackFstBaseChangeIso f t).inv ≫
        (fiberProductFrobenius f S ha).app (Over.mk t.left) := by
  rw [fiberProductFrobenius_app]
  exact partialFrobenius_naturality (isPullback_fiberProduct_fst f S.hom (Over.mk t.left)) ha _
    (u := 𝟙 X) (v := 𝟙 T.left) (by simp) (by simp)

section Map

variable {f} {N : Over (Spec (.of k))} (i : N ⟶ Over.mk f)

/-- The endomorphisms `Frob_T × id_N` and `Frob_T × id_X` commute with `id_T × i`, for a morphism
`i : N ⟶ X` over `k`. -/
@[reassoc]
theorem fiberProductFrobenius_comp_map :
    fiberProductFrobenius N.hom S ha ≫
        (Over.fiberProduct S.left).map (Over.pullbackLeftHom S.hom i) =
      (Over.fiberProduct S.left).map (Over.pullbackLeftHom S.hom i) ≫
        fiberProductFrobenius f S ha := by
  ext1; ext1 T
  rw [NatTrans.comp_app, NatTrans.comp_app, fiberProductFrobenius_app, fiberProductFrobenius_app]
  exact partialFrobenius_naturality (isPullback_fiberProduct_fst f S.hom T) ha
    (isPullback_fiberProduct_fst N.hom S.hom T) (u := i.left) (v := 𝟙 T.left)
    (by simpa using pullback.snd _ _ ≫= Over.pullbackLeftMap_snd S.hom i) (by simp)

end Map

end

end TauCeti.AlgebraicGeometry

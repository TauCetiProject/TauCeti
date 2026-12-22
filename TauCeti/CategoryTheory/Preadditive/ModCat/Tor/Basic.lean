/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.LeftDerived.Additive
public import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic

import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
import TauCeti.CategoryTheory.Abelian.LeftDerived
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction

/-!
# Tor over a preadditive category

For an essentially small preadditive category `C`, `ModCat.tor n` sends a right module `G`
and a left module `F` to the degree-`n` left derived functor of `G ⊗_C -` at `F`. Thus
any projective resolution `P` of `F` computes Tor as the homology of its tensor with `G`, through
Mathlib's `P.isoLeftDerivedObj (tensor.obj G) n`; this is natural in `G`
(`TauCeti.ModCat.tor_map_app_comp_isoLeftDerivedObj_hom`) and, by Mathlib's
`ProjectiveResolution.isoLeftDerivedObj_hom_naturality`, in maps of resolutions of `F`.

The comparison `TauCeti.ModCat.fromTorZero` from degree-zero Tor to the coend tensor product is a
natural isomorphism. Positive-degree Tor vanishes when the left module is projective
(`TauCeti.ModCat.isZero_tor_succ_of_projective`).

For modules in the hom universe `v` over an essentially `v`-small `C`, Tor against a
representable is computed by evaluation, in either variable:

* `TauCeti.ModCat.torZeroYonedaIso`: `Tor_0(G, Hom_C(-, X)) ≅ G(X)`, naturally in `G`;
* `TauCeti.ModCat.yonedaTorZeroIso`: `Tor_0(Hom_C(X, -), F) ≅ F(X)`, naturally in `F`;
* `TauCeti.ModCat.isZero_tor_succ_obj_yoneda_obj`: `Tor_{n+1}(Hom_C(X, -), F)` vanishes. Since
  representables are projective, `Tor_{n+1}(G, Hom_C(-, X))` vanishes by
  `TauCeti.ModCat.isZero_tor_succ_of_projective`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §6: the isomorphism
  `F ⊗ Hom(-, p) ≅ F(p)` (formula (1), p. 26) and the definition of Tor (p. 32).
* J. L. Fisher, *The tensor product of functors, satellites, and derived functors*,
  J. Algebra 8 (1968), 277–294, §2, (2.5.1). Fisher uses covariant functors in the first slot.
* The bifunctor follows the construction of `CategoryTheory.Tor` for monoidal abelian
  categories, with the coend tensor product in place of the monoidal tensor.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- The Tor bifunctor over `C`, obtained by deriving the coend tensor product in the left module.
Its slices reduce to the corresponding left derived functors, so their morphisms can be used
directly with the projective resolution API. -/
@[expose]
def tor (n : ℕ) : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ AddCommGrpCat.{w} :=
  (tensor (C := C)).leftDerivedLeft n

@[simp]
theorem tor_obj (n : ℕ) (G : ModCat.{w} Cᵒᵖ) : (tor n).obj G = (tensor.obj G).leftDerived n :=
  (tensor (C := C)).leftDerivedLeft_obj n G

@[simp]
theorem tor_map (n : ℕ) {G G' : ModCat.{w} Cᵒᵖ} (f : G ⟶ G') :
    (tor n).map f = NatTrans.leftDerived (tensor.map f) n :=
  (tensor (C := C)).leftDerivedLeft_map n f

/-- Tor is additive in the right module. -/
instance (n : ℕ) : (tor (C := C) n).Additive :=
  inferInstanceAs ((tensor (C := C)).leftDerivedLeft n).Additive

/-- For a fixed right module, Tor is additive in the left module. -/
instance (n : ℕ) (G : ModCat.{w} Cᵒᵖ) : ((tor n).obj G).Additive :=
  inferInstanceAs (((tensor (C := C)).leftDerivedLeft n).obj G).Additive

/-- The canonical comparison from degree-zero Tor to the coend tensor product. -/
def fromTorZero : tor (C := C) 0 ⟶ tensor where
  app G := (tensor.obj G).fromLeftDerivedZero
  naturality _ _ f := NatTrans.leftDerived_zero_comp_fromLeftDerivedZero (tensor.map f)

@[simp]
theorem fromTorZero_app (G : ModCat.{w} Cᵒᵖ) :
    fromTorZero.app G = (tensor.obj G).fromLeftDerivedZero :=
  (rfl)

/-- Since the tensor functors are right exact, degree-zero Tor agrees with the coend tensor
product. -/
instance isIso_fromTorZero : IsIso (fromTorZero (C := C)) := by
  have (G : ModCat.{w} Cᵒᵖ) : IsIso (fromTorZero.app G) := by
    rw [fromTorZero_app]
    exact ((tensor.obj G).leftDerivedZeroIsoSelf).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- Positive-degree Tor vanishes when the left module is projective. -/
theorem isZero_tor_succ_of_projective (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)
    [Projective F] (n : ℕ) : IsZero (((tor (n + 1)).obj G).obj F) :=
  (tensor (C := C)).isZero_leftDerivedLeft_succ_of_projective G F n

/-- A morphism of right modules acts on Tor by the induced map on the homology of the
tensor complexes of a fixed projective resolution. -/
@[reassoc]
theorem tor_map_app_comp_isoLeftDerivedObj_hom {G G' : ModCat.{w} Cᵒᵖ}
    (f : G ⟶ G') {F : ModCat.{w} C} (P : ProjectiveResolution F) (n : ℕ) :
    ((tor n).map f).app F ≫ (P.isoLeftDerivedObj (tensor.obj G') n).hom =
      (P.isoLeftDerivedObj (tensor.obj G) n).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (tensor.map f) _).app P.complex) n :=
  -- `(tor n).map f` is `NatTrans.leftDerived (tensor.map f) n` by definition (`tor_map`).
  P.leftDerived_app_comp_isoLeftDerivedObj_hom (tensor.map f) n

section Representable

omit [EssentiallySmall.{w} C]
variable [EssentiallySmall.{v} C]

/-- Positive-degree Tor vanishes when the right module is the standard representable
`Hom_C(X, -)` in the hom universe `v` (with `C` essentially `v`-small), since tensoring with it is
naturally isomorphic to the exact evaluation functor. -/
theorem isZero_tor_succ_obj_yoneda_obj (X : C) (F : ModCat.{v} C) (n : ℕ) :
    IsZero (((tor (n + 1)).obj ((yoneda Cᵒᵖ).obj (op X))).obj F) := by
  let T := tensor.obj ((yoneda Cᵒᵖ).obj (op X))
  have : PreservesFiniteLimits T := preservesFiniteLimits_of_natIso (yonedaTensorIso X).symm
  have : PreservesFiniteColimits T := preservesFiniteColimits_of_natIso (yonedaTensorIso X).symm
  rw [tor_obj]
  exact T.isZero_leftDerived_succ F n

/-- Degree-zero Tor against the representable left module `Hom_C(-, X)` is evaluation at `X`,
naturally in the right module: `Tor_0(G, Hom_C(-, X)) ≅ G(X)`. -/
def torZeroYonedaIso (X : C) :
    (tor 0).flip.obj ((yoneda C).obj X) ≅
      (additiveFunctor _ _).ι ⋙ (CategoryTheory.evaluation _ _).obj (op (op X)) :=
  ((flipFunctor _ _ _).mapIso (asIso fromTorZero)).app ((yoneda C).obj X) ≪≫ tensorYonedaIso X

/-- The comparison `torZeroYonedaIso` is the degree-zero comparison `fromTorZero` followed by
Yoneda evaluation of the tensor product. -/
@[simp]
theorem torZeroYonedaIso_hom_app (X : C) (G : ModCat.{v} Cᵒᵖ) :
    (torZeroYonedaIso X).hom.app G =
      (fromTorZero.app G).app ((yoneda C).obj X) ≫ (tensorObjYonedaIso G X).hom := by
  simp [torZeroYonedaIso, ← tensorYonedaIso_app]

/-- Degree-zero Tor against the representable right module `Hom_C(X, -)` is evaluation at `X`,
naturally in the left module: `Tor_0(Hom_C(X, -), F) ≅ F(X)`. -/
def yonedaTorZeroIso (X : C) :
    (tor 0).obj ((yoneda Cᵒᵖ).obj (op X)) ≅
      (additiveFunctor _ _).ι ⋙ (CategoryTheory.evaluation _ _).obj (op X) :=
  (asIso fromTorZero).app _ ≪≫ yonedaTensorIso X

/-- The comparison `yonedaTorZeroIso` is the degree-zero comparison `fromTorZero` followed by
Yoneda evaluation of the tensor product. -/
@[simp]
theorem yonedaTorZeroIso_hom_app (X : C) (F : ModCat.{v} C) :
    (yonedaTorZeroIso X).hom.app F =
      (fromTorZero.app ((yoneda Cᵒᵖ).obj (op X))).app F ≫ (yonedaTensorObjIso X F).hom := by
  simp [yonedaTorZeroIso, ← yonedaTensorIso_app, -fromTorZero_app]

end Representable

end TauCeti.ModCat

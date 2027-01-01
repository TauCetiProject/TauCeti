/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Scheme
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Restrict
public import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveExactOrder.Basic
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# The moduli problem `[Γ₁(N)]`

Following Katz and Mazur, a `[Γ₁(N)]`-structure on an elliptic curve `E` over a scheme `S` is an
`S`-point `P` of `E` of exact order `N`: the divisor `[P] + [2P] + ⋯ + [NP]` on `E` is a subgroup
scheme (`EllipticCurveGeom.IsOfExactOrder`). This is Drinfeld's notion, which makes sense over
every base, including bases on which `N` is not invertible.

An arrow `(E'/S') ⟶ (E/S)` of `Ell/B` exhibits `E'` as the base change of `E`, so every `S`-point
of `E` has a base change, an `S'`-point of `E'` (`EllipticCurveGeom.pointsPullback`), and points
of exact order `N` pull back to points of exact order `N`
(`EllipticCurveGeom.IsOfExactOrder.pointsPullback`). Base change of points is functorial, so the
`[Γ₁(N)]`-structures form a moduli problem over `Ell/B` (`ModuliProblem.gammaOne`). For `N = 1`
the only point of exact order one is the zero section, so `[Γ₁(1)]` is the trivial moduli problem
`[Γ(1)]` (`ModuliProblem.gammaOneOneIso`).

For a unit `a` of `ℤ/Nℤ`, the diamond operator `⟨a⟩` sends `(E, P)` to `(E, aP)`. The operators
form an action of `(ℤ/Nℤ)ˣ` by automorphisms. The interface follows
`ModuliProblem.multiplicativeLevelDiamond` in `ModularCurve.MultiplicativeLevel`. The group law
on points is written multiplicatively, so `aP` is `P ^ m` for any integer lift `m` of `a`.

The problem `[Γ₁(N)]` is relatively representable (`ModuliProblem.gammaOneRelRepData`): for an
object `(E/S)` and a scheme `T` over `S`, the `[Γ₁(N)]`-structures on the base change `E_T` are the
morphisms from `T` to the exact-order scheme `E.exactOrderScheme N` over `S`
(`ModuliProblem.gammaOneBaseChangeEquiv`), the closed subscheme of `E` on which the universal point
has exact order `N`. It lies in `E[N]`, and it is empty for `N = 0`, so the problem `[Γ₁(N)]` is
finite over `Ell/B` (`ModuliProblem.hasProperty_isFinite_gammaOneRelRepData`). No hypothesis is
placed on `B`. For `N = 1` the representing schemes add no parameter
(`ModuliProblem.isIso_gammaOneRelRepData_one_rep_hom`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOne B N`: the moduli problem `[Γ₁(N)]` over
  `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneEquiv`: the `[Γ₁(N)]`-structures on an object
  `(E/S)` of `Ell/B` are the `S`-points of `E` of exact order `N`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneDiamondHom`: the endomorphism sending a
  marked point `P` to `aP` for a unit `a` modulo `N`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneDiamond B N`: the diamond action on `[Γ₁(N)]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneBaseChangeEquiv`: the `[Γ₁(N)]`-structures on
  the base change `E_T` are the morphisms from `T` to the exact-order scheme of `E`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneRelRepData`: `[Γ₁(N)]` is relatively
  representable, by the exact-order scheme.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneRestrictIso p`: the restriction of `[Γ₁(N)]`
  along `p : B' ⟶ B` is the problem `[Γ₁(N)]` over `Ell/B'`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneEquiv_map`: the pull-back of a
  `[Γ₁(N)]`-structure along an arrow of `Ell/B` is the base change of its point.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneEquiv_gammaOneDiamondHom_app`: the diamond
  operator `⟨a⟩` multiplies the marked point by `a`. The variant
  `gammaOneEquiv_gammaOneDiamondHom_app_of_intCast_eq` accepts any integer lift of `a`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneDiamondHom_app_gammaOneDiamondHom_app`:
  applying `⟨b⟩` then `⟨a⟩` to a marking gives `⟨ab⟩`. The inverse of `⟨a⟩` is `⟨a⁻¹⟩`
  (`inv_gammaOneDiamondHom`).
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOne_map_negIso_hom`: `⟨-1⟩` is the pull-back along
  the negation automorphism of the elliptic curve.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneOneIso`: `[Γ₁(1)]` is the trivial moduli
  problem.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneBaseChangeEquiv_map`: the correspondence with
  morphisms to the exact-order scheme is natural in `T`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaOneRelRepData`: `[Γ₁(N)]` is
  finite over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.natCard_gammaOne_obj`: an elliptic curve over a separably
  closed field in which `N` is invertible has `J₂(N)` structures, for the Jordan totient `J₂`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.4 (points of exact order
  `N`), §3.2 (the moduli problem `[Γ₁(N)]`), 3.6.0 (its relative representability by a finite
  scheme) and Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}}

namespace ModuliProblem

variable (B) (N : ℕ)

/-- **The moduli problem `[Γ₁(N)]`** over `Ell/B` (Katz–Mazur, §3.2). A `[Γ₁(N)]`-structure on an
object `(E/S)` of `Ell/B` is an `S`-point of `E` of exact order `N` (`gammaOneEquiv`), and it pulls
back along an arrow of `Ell/B` by base change of points (`gammaOneEquiv_map`). -/
noncomputable def gammaOne : ModuliProblem B where
  obj X := ULift.{u + 1}
    {P : 𝟙_ (Over X.unop.base) ⟶ Over.mk X.unop.curve.structureMap //
      X.unop.curve.IsOfExactOrder P N}
  map φ := TypeCat.ofHom fun P ↦
    ⟨⟨EllipticCurveGeom.pointsPullback φ.unop.isPullback φ.unop.zero_total P.down.val,
      P.down.property.pointsPullback φ.unop.isPullback φ.unop.zero_total⟩⟩
  map_id X := by
    ext P
    exact congrArg Over.Hom.left ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr
      (by simp)).symm
  map_comp φ ψ := by
    ext P
    exact congrArg Over.Hom.left ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr
      (by simp)).symm

variable {B N}

/-- The `[Γ₁(N)]`-structures on an object `(E/S)` of `Ell/B` are the `S`-points of `E` of exact
order `N`. -/
noncomputable def gammaOneEquiv (X : EllObj B) :
    (gammaOne B N).obj (op X) ≃
      {P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap // X.curve.IsOfExactOrder P N} :=
  Equiv.ulift

/-- The pull-back of a `[Γ₁(N)]`-structure along an arrow `φ` of `Ell/B` is the base change of its
point along `φ`. -/
@[simp]
theorem gammaOneEquiv_map {X Y : EllObj B} (φ : X ⟶ Y) (α : (gammaOne B N).obj (op Y)) :
    (gammaOneEquiv X ((gammaOne B N).map φ.op α)).val =
      EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total (gammaOneEquiv Y α).val :=
  (rfl)

/-- Two morphisms into `[Γ₁(N)]` agree if they give the same marked point on every object. -/
@[ext]
theorem gammaOne_hom_ext {P : ModuliProblem B} {f g : P ⟶ gammaOne B N}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)),
      (gammaOneEquiv X (f.app (op X) α)).val = (gammaOneEquiv X (g.app (op X) α)).val) :
    f = g := by
  ext ⟨X⟩ α
  exact (gammaOneEquiv X).injective (Subtype.ext (h X α))

section Diamond

/-- The diamond operator `⟨a⟩ : (E, P) ↦ (E, aP)` of a unit `a` of `ℤ/Nℤ`, as an endomorphism
of `[Γ₁(N)]`. -/
noncomputable def gammaOneDiamondHom (a : (ZMod N)ˣ) : gammaOne B N ⟶ gammaOne B N where
  app X := TypeCat.ofHom fun α ↦ (gammaOneEquiv X.unop).symm
    ⟨(gammaOneEquiv X.unop α).val ^ (a.val.cast : ℤ),
      (gammaOneEquiv X.unop α).property.zpow (by simp)⟩
  naturality X Y φ := by
    ext α
    apply (gammaOneEquiv Y.unop).injective
    apply Subtype.ext
    have h := gammaOneEquiv_map (N := N) φ.unop
    rw [Quiver.Hom.op_unop] at h
    simp [h]

/-- The diamond operator `⟨a⟩` multiplies the marked point by `a`. -/
@[simp]
theorem gammaOneEquiv_gammaOneDiamondHom_app (a : (ZMod N)ˣ) (X : EllObj B)
    (α : (gammaOne B N).obj (op X)) :
    (gammaOneEquiv X ((gammaOneDiamondHom a).app (op X) α)).val =
      (gammaOneEquiv X α).val ^ (a.val.cast : ℤ) := by
  simp [gammaOneDiamondHom]

/-- Any integer lift of `a` computes the action of `⟨a⟩` on the marked point. -/
theorem gammaOneEquiv_gammaOneDiamondHom_app_of_intCast_eq {a : (ZMod N)ˣ} {m : ℤ}
    (hm : (m : ZMod N) = a.val) (X : EllObj B) (α : (gammaOne B N).obj (op X)) :
    (gammaOneEquiv X ((gammaOneDiamondHom a).app (op X) α)).val =
      (gammaOneEquiv X α).val ^ m := by
  rw [gammaOneEquiv_gammaOneDiamondHom_app, ← hm, ZMod.coe_intCast,
    ← zpow_eq_zpow_emod' m (gammaOneEquiv X α).property.pow_eq_one]

/-- The diamond operators compose by multiplying units: `⟨a⟩ ∘ ⟨b⟩ = ⟨ab⟩`. -/
@[reassoc (attr := simp ←)]
theorem gammaOneDiamondHom_mul (a b : (ZMod N)ˣ) :
    gammaOneDiamondHom (a * b) =
      gammaOneDiamondHom (B := B) b ≫ gammaOneDiamondHom a := by
  refine gammaOne_hom_ext fun X α ↦ ?_
  have h : ((a.val.cast * b.val.cast : ℤ) : ZMod N) = (a * b).val := by
    simp [Units.val_mul]
  rw [gammaOneEquiv_gammaOneDiamondHom_app_of_intCast_eq h, zpow_mul']
  simp

/-- On each object, applying `⟨b⟩` followed by `⟨a⟩` acts by `⟨ab⟩`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem gammaOneDiamondHom_app_gammaOneDiamondHom_app (a b : (ZMod N)ˣ) (Y : (EllObj B)ᵒᵖ) :
    (gammaOneDiamondHom b).app Y ≫ (gammaOneDiamondHom a).app Y =
      (gammaOneDiamondHom (a * b)).app Y := by
  rw [← NatTrans.comp_app, ← gammaOneDiamondHom_mul]

/-- The diamond operator of the unit `1` is the identity. -/
@[simp]
theorem gammaOneDiamondHom_one :
    gammaOneDiamondHom (B := B) (1 : (ZMod N)ˣ) = 𝟙 _ := by
  refine gammaOne_hom_ext fun X α ↦ ?_
  rw [gammaOneEquiv_gammaOneDiamondHom_app_of_intCast_eq (m := 1) (by simp)]
  simp

variable (B N) in
/-- **The diamond operators** `⟨a⟩(E, P) = (E, aP)`, for the units `a` of `ℤ/Nℤ`, as an action
of `(ℤ/Nℤ)ˣ` on `[Γ₁(N)]` by automorphisms. -/
noncomputable def gammaOneDiamond : (ZMod N)ˣ →* Aut (gammaOne B N) where
  toFun a := .of
    { hom := gammaOneDiamondHom a
      inv := gammaOneDiamondHom a⁻¹
      hom_inv_id := by simp
      inv_hom_id := by simp }
  map_one' := Aut.ext (Iso.ext gammaOneDiamondHom_one)
  map_mul' a b := Aut.ext (Iso.ext (gammaOneDiamondHom_mul a b))

/-- The automorphism `⟨a⟩` of `[Γ₁(N)]` acts by `gammaOneDiamondHom a`. -/
@[simp]
theorem gammaOneDiamond_asIso_hom (a : (ZMod N)ˣ) :
    (gammaOneDiamond B N a).asIso.hom = gammaOneDiamondHom a :=
  (rfl)

/-- The inverse of the diamond operator `⟨a⟩` multiplies the marked point by `a⁻¹`. -/
@[simp]
theorem gammaOneDiamond_asIso_inv (a : (ZMod N)ˣ) :
    (gammaOneDiamond B N a).asIso.inv = gammaOneDiamondHom a⁻¹ :=
  (rfl)

/-- Each diamond endomorphism of `[Γ₁(N)]` is an isomorphism. -/
instance isIso_gammaOneDiamondHom (a : (ZMod N)ˣ) :
    IsIso (gammaOneDiamondHom (B := B) a) := by
  rw [← gammaOneDiamond_asIso_hom]
  infer_instance

/-- The inverse endomorphism of `⟨a⟩` is the diamond of the inverse unit. -/
@[simp]
theorem inv_gammaOneDiamondHom (a : (ZMod N)ˣ) :
    inv (gammaOneDiamondHom (B := B) a) = gammaOneDiamondHom a⁻¹ :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

/-- On each object, the inverse of the action of `⟨a⟩` acts by `⟨a⁻¹⟩`. -/
@[simp]
theorem inv_gammaOneDiamondHom_app (a : (ZMod N)ˣ) (Y : (EllObj B)ᵒᵖ) :
    inv ((gammaOneDiamondHom a).app Y) = (gammaOneDiamondHom a⁻¹).app Y := by
  rw [← NatIso.isIso_inv_app, inv_gammaOneDiamondHom]

/-- **The diamond operator `⟨-1⟩` is the action of the negation automorphism**: the pull-back of
`(E, P)` along the negation of `E` is `(E, -P)`. -/
theorem gammaOne_map_negIso_hom (X : EllObj B) (α : (gammaOne B N).obj (op X)) :
    (gammaOne B N).map X.negIso.hom.op α = (gammaOneDiamondHom (-1)).app (op X) α := by
  refine (gammaOneEquiv X).injective (Subtype.ext ?_)
  rw [gammaOneEquiv_gammaOneDiamondHom_app_of_intCast_eq (m := -1) (by simp), gammaOneEquiv_map,
    zpow_neg_one]
  exact ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr (by simp)).symm

end Diamond

/-- **The problem `[Γ₁(N)]` does not depend on the base**: over `Ell/B'` it is the restriction of
the problem `[Γ₁(N)]` over `Ell/B` along `p : B' ⟶ B`. -/
noncomputable def gammaOneRestrictIso {B' : Scheme.{u}} (p : B' ⟶ B) :
    (gammaOne B N).restrict p ≅ gammaOne B' N :=
  NatIso.ofComponents
    (fun X ↦ ((gammaOneEquiv ((EllObj.map p).obj X.unop)).trans (gammaOneEquiv X.unop).symm).toIso)
    -- both sides pull back the same point along the same arrow of elliptic curves
    fun {X Y} f ↦ by ext α; rfl

/-- The comparison `gammaOneRestrictIso` does not change the point. -/
@[simp]
theorem gammaOneEquiv_gammaOneRestrictIso_hom_app {B' : Scheme.{u}} (p : B' ⟶ B) (X : EllObj B')
    (α : ((gammaOne B N).restrict p).obj (op X)) :
    (gammaOneEquiv X ((gammaOneRestrictIso p).hom.app (op X) α)).val =
      (gammaOneEquiv ((EllObj.map p).obj X) α).val :=
  (rfl)

/-- The inverse of `gammaOneRestrictIso` does not change the point. -/
@[simp]
theorem gammaOneEquiv_gammaOneRestrictIso_inv_app {B' : Scheme.{u}} (p : B' ⟶ B) (X : EllObj B')
    (α : (gammaOne B' N).obj (op X)) :
    (gammaOneEquiv ((EllObj.map p).obj X) ((gammaOneRestrictIso p).inv.app (op X) α)).val =
      (gammaOneEquiv X α).val :=
  (rfl)

/-- **The number of `[Γ₁(N)]`-structures** on an elliptic curve over a separably closed field in
which `N` is invertible is `J₂(N) = N² ∏_{p ∣ N} (1 - p⁻²)`, the number of elements of order `N` in
`(ℤ/Nℤ)²`. -/
theorem natCard_gammaOne_obj {K : Type u} [Field K] [IsSepClosed K] (hN : (N : K) ≠ 0)
    (s : Spec (.of K) ⟶ B) (E : EllipticCurveGeom (Spec (.of K))) :
    (Nat.card ((gammaOne B N).obj (op ⟨_, s, E⟩)) : ℤ) =
      ArithmeticFunction.jordanTotient 2 N := by
  rw [← E.natCard_isOfNaiveExactOrder hN, Nat.card_congr (gammaOneEquiv _)]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun P ↦
    E.isOfExactOrder_iff_isOfNaiveExactOrder fun x ↦
      (Spec.natCast_residueField_ne_zero_iff x).mpr hN))

/-- An `S`-point of exact order one is the zero section, so an object of `Ell/B` has exactly one
`[Γ₁(1)]`-structure. -/
noncomputable instance (X : (EllObj B)ᵒᵖ) : Unique ((gammaOne B 1).obj X) where
  default := (gammaOneEquiv X.unop).symm ⟨1, EllipticCurveGeom.isOfExactOrder_one_iff.mpr rfl⟩
  uniq α := (gammaOneEquiv X.unop).injective <| Subtype.ext <| by
    simpa using EllipticCurveGeom.isOfExactOrder_one_iff.mp (gammaOneEquiv X.unop α).property

variable (B) in
/-- **`[Γ₁(1)]` is the trivial moduli problem** `[Γ(1)]`: the only point of exact order one of an
elliptic curve is its zero section. -/
noncomputable def gammaOneOneIso : gammaOne B 1 ≅ 𝟙_ (ModuliProblem B) :=
  isoTensorUnitOfUnique _

/-! ### Relative representability of `[Γ₁(N)]` -/

section RelRep

/-- **`[Γ₁(N)]`-structures on base changes are points of the exact-order scheme.** For an object
`X = (E/S)` of `Ell/B` and a scheme `T` over `S`, the `[Γ₁(N)]`-structures on the base change `E_T`
of `E` correspond to the morphisms `T ⟶ E.exactOrderScheme N` over `S`: a structure, a `T`-point
`P` of `E_T` of exact order `N`, corresponds to the morphism whose image in `E` is `P` followed by
the projection `E_T ⟶ E` (`gammaOneBaseChangeEquiv_apply_left_comp`). -/
noncomputable def gammaOneBaseChangeEquiv (X : EllObj B) (T : Over X.base) :
    (gammaOne B N).obj (op (X.baseChangeFunctor.obj T)) ≃ (T ⟶ X.curve.exactOrderScheme N) :=
  (gammaOneEquiv _).trans <|
    EllipticCurveGeom.exactOrderPointsEquivOfIsPullback (E' := X.curve.baseChange T.hom) N
      (X.curve.isPullback_baseChange T.hom) (by simp)

/-- The morphism `T ⟶ E.exactOrderScheme N` of a `[Γ₁(N)]`-structure on `E_T`, followed by the
inclusion of the exact-order scheme in `E`, is the point of the structure followed by the
projection `E_T ⟶ E`. -/
@[reassoc (attr := simp)]
theorem gammaOneBaseChangeEquiv_apply_left_comp (X : EllObj B) (T : Over X.base)
    (α : (gammaOne B N).obj (op (X.baseChangeFunctor.obj T))) :
    (gammaOneBaseChangeEquiv X T α).left ≫ (X.curve.exactOrderLocus N).subschemeι =
      (gammaOneEquiv _ α).val.left ≫ (X.curve.baseChangeIso T.hom).hom ≫ pullback.fst _ _ :=
  EllipticCurveGeom.exactOrderPointsEquivOfIsPullback_apply_left_comp _ _ _

/-- **Naturality of `gammaOneBaseChangeEquiv`.** Along a morphism `k : T' ⟶ T` of schemes over the
base of `X`, the morphism `T' ⟶ E.exactOrderScheme N` of the pull-back to `E_{T'}` of a
`[Γ₁(N)]`-structure on `E_T` is the composite of `k` with the morphism of the structure. -/
theorem gammaOneBaseChangeEquiv_map (X : EllObj B) {T' T : Over X.base} (k : T' ⟶ T)
    (α : (gammaOne B N).obj (op (X.baseChangeFunctor.obj T))) :
    gammaOneBaseChangeEquiv X T' ((gammaOne B N).map (X.baseChangeFunctor.map k).op α) =
      k ≫ gammaOneBaseChangeEquiv X T α := by
  -- both sides are compared as points of `E` with values in `T'`
  refine (cancel_mono (X.curve.exactOrderSchemeι N)).mp ?_
  ext1
  simp only [Over.comp_left, Category.assoc, Scheme.IdealSheafData.subschemeOverι_left,
    gammaOneBaseChangeEquiv_apply_left_comp, gammaOneEquiv_map]
  -- the morphism `E_{T'} ⟶ E_T` lies over `k` and composes with `E_T ⟶ E` to `E_{T'} ⟶ E`
  have hk := congrArg EllObj.Hom.total (X.baseChangeFunctor_map_baseChangeFunctorHom k)
  simp only [EllObj.comp_total, EllObj.baseChangeFunctorHom_total] at hk
  -- the composites are formed by terms, since the base change `E_{T'}` appears both as
  -- `(X.baseChangeFunctor.obj T').curve` and as `X.curve.baseChange T'.hom`
  exact (congrArg (fun m ↦ (EllipticCurveGeom.pointsPullback (X.baseChangeFunctor.map k).isPullback
    (X.baseChangeFunctor.map k).zero_total (gammaOneEquiv _ α).val).left ≫ m) hk.symm).trans
      (EllipticCurveGeom.pointsPullback_left_comp_assoc _ _ _ _)

/-- Naturality of `gammaOneBaseChangeEquiv`, read backwards: the `[Γ₁(N)]`-structure on `E_{T'}` of
the composite of `k : T' ⟶ T` with a morphism `T ⟶ E.exactOrderScheme N` is the pull-back of the
structure on `E_T` of that morphism. -/
theorem gammaOneBaseChangeEquiv_symm_comp (X : EllObj B) {T' T : Over X.base} (k : T' ⟶ T)
    (a : T ⟶ X.curve.exactOrderScheme N) :
    (gammaOneBaseChangeEquiv X T').symm (k ≫ a) =
      (gammaOne B N).map (X.baseChangeFunctor.map k).op ((gammaOneBaseChangeEquiv X T).symm a) := by
  rw [Equiv.symm_apply_eq, gammaOneBaseChangeEquiv_map, Equiv.apply_symm_apply]

variable (B N) in
/-- **The moduli problem `[Γ₁(N)]` is relatively representable** (Katz–Mazur, 3.6.0). For an
object `X = (E/S)` of `Ell/B`, the functor `T ↦ [Γ₁(N)](E_T/T)` on schemes over `S` is represented
by the exact-order scheme `E.exactOrderScheme N`, the closed subscheme of `E` of points of exact
order `N`, through `gammaOneBaseChangeEquiv`. No hypothesis is placed on `B`, and `N` need not be
invertible on it. -/
noncomputable def gammaOneRelRepData : (gammaOne B N).RelRepData where
  rep X := X.curve.exactOrderScheme N
  representableBy X :=
    { homEquiv := (gammaOneBaseChangeEquiv X _).symm
      homEquiv_comp k a := (gammaOneBaseChangeEquiv_symm_comp X k a).trans
        -- the fibre of `[Γ₁(N)]` over `X` at `T` is `[Γ₁(N)](E_T/T)` after unfolding `fibre`
        rfl }

/-- The scheme representing `[Γ₁(N)]`-structures on base changes of `X = (E/S)` is the exact-order
scheme of `E`. -/
@[simp]
theorem gammaOneRelRepData_rep (X : EllObj B) :
    (gammaOneRelRepData B N).rep X = X.curve.exactOrderScheme N :=
  (rfl)

/-- The `[Γ₁(N)]`-structure on `E_T` of a morphism from `T` to the representing scheme is the one
given by `gammaOneBaseChangeEquiv`, after identifying the representing scheme with the exact-order
scheme through `gammaOneRelRepData_rep`. -/
@[simp]
theorem gammaOneRelRepData_homEquiv (X : EllObj B) {T : Over X.base}
    (a : T ⟶ (gammaOneRelRepData B N).rep X) :
    ((gammaOneRelRepData B N).representableBy X).homEquiv a =
      (gammaOneBaseChangeEquiv X T).symm (a ≫ eqToHom (gammaOneRelRepData_rep X)) :=
  congrArg (gammaOneBaseChangeEquiv X T).symm (Category.comp_id a).symm

variable (B N) in
/-- **The moduli problem `[Γ₁(N)]` is finite over `Ell/B`** (Katz–Mazur, 3.6.0): each
representing scheme, the exact-order scheme of an elliptic curve `E/S`, is finite over `S`
(`EllipticCurveGeom.isFinite_exactOrderScheme_hom`). For `N ≠ 0` it is a closed subscheme of
`E[N]`, and for `N = 0` it is empty. -/
theorem hasProperty_isFinite_gammaOneRelRepData :
    (gammaOneRelRepData B N).HasProperty @IsFinite :=
  (RelRepData.hasProperty_iff _).mpr fun X ↦
    EllipticCurveGeom.isFinite_exactOrderScheme_hom X.curve N

/-- The scheme representing `[Γ₁(N)]`-structures on base changes of an object of `Ell/B` is finite
over its base. -/
instance isFinite_gammaOneRelRepData_rep_hom (X : EllObj B) :
    IsFinite ((gammaOneRelRepData B N).rep X).hom :=
  (RelRepData.hasProperty_iff _).mp (hasProperty_isFinite_gammaOneRelRepData B N) X

variable (B N) in
/-- The moduli problem `[Γ₁(N)]` is affine over `Ell/B`, being finite. -/
theorem hasProperty_isAffineHom_gammaOneRelRepData :
    (gammaOneRelRepData B N).HasProperty @IsAffineHom :=
  (RelRepData.hasProperty_iff _).mpr fun _ ↦ inferInstance

/-- **A level-one generator adds no parameter**: the scheme representing `[Γ₁(1)]`-structures on
base changes of an object `X` of `Ell/B` is the base of `X`. -/
instance isIso_gammaOneRelRepData_one_rep_hom (X : EllObj B) :
    IsIso ((gammaOneRelRepData B 1).rep X).hom :=
  -- `[Γ₁(1)]` is the trivial moduli problem, represented over each object by the base itself
  (RelRepData.hasProperty_iff _).mp
    (((gammaOneRelRepData B 1).hasProperty_iff_of_iso (RelRepData.tensorUnit B) (gammaOneOneIso B)
      (.isomorphisms Scheme.{u})).mpr (RelRepData.hasProperty_tensorUnit _)) X

end RelRep

end ModuliProblem

end TauCeti.AlgebraicGeometry

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BalancedGammaOne
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.One
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Lifts

/-!
# The balanced moduli problem `[bal.Γ₁(N)]`

Let `N ≠ 0`. Following Katz and Mazur, a balanced `Γ₁(N)`-structure on an elliptic curve `E` over a
scheme `S` is a point `P` of `E` of exact order `N` together with a generator `P'` of the kernel
`E[N]/⟨P⟩` of the dual `E/⟨P⟩ ⟶ E` of the quotient isogeny
(`EllipticCurveGeom.BalancedGammaOneStructure`). These structures pull back along the arrows of
`Ell/B` and form a moduli problem `[bal.Γ₁(N)]` (`ModuliProblem.balancedGammaOne`), with a morphism
`(P, P') ↦ P` to `[Γ₁(N)]` (`ModuliProblem.balancedGammaOneToGammaOne`). For `N = 1` it is the
trivial moduli problem (`ModuliProblem.balancedGammaOneOneIso`).

The problem is relatively representable and finite over `Ell/B`, over an arbitrary base scheme `B`,
on which `N` need not be invertible (`ModuliProblem.balancedGammaOneRelRepData`,
`ModuliProblem.hasProperty_isFinite_balancedGammaOneRelRepData`). The representing scheme is built
in two steps. The points `P` on base changes of `E` are represented by the exact-order scheme of
`E`, which is finite over `S`. For a given `P`, the balanced structures `(P, P')` are represented by
the scheme of generators of `E[N]/⟨P⟩`, which is again finite
(`ModuliProblem.balancedGammaOneLiftsEquiv`). Applying this to the universal point `P` over the
exact-order scheme represents `[bal.Γ₁(N)]`, by `ModuliProblem.RelRepData.ofLifts`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.balancedGammaOne B N`: the moduli problem
  `[bal.Γ₁(N)]` over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.balancedGammaOneToGammaOne B N`: the morphism to
  `[Γ₁(N)]` which forgets the second point.
* `TauCeti.AlgebraicGeometry.ModuliProblem.balancedGammaOneRelRepData B N`: `[bal.Γ₁(N)]` is
  relatively representable.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.existsUnique_map_universalBalancedLift`: the scheme of
  generators of `E[N]/⟨P⟩` represents the balanced structures with first point `P`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.balancedGammaOneRelRepData_homEquiv`: every balanced
  structure on a base change is a pull-back of the universal one.
* `TauCeti.AlgebraicGeometry.ModuliProblem.mapRep_balancedGammaOneToGammaOne`: the morphism of
  representing schemes induced by `(P, P') ↦ P` is the structure morphism of the scheme of
  generators over the exact-order scheme.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_balancedGammaOneRelRepData`:
  `[bal.Γ₁(N)]` is finite over `Ell/B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §3.3 (the moduli problem `[bal.Γ₁(N)]`) and 3.6.0 (its
  relative representability by a finite scheme).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u}) (N : ℕ) [NeZero N]

/-- **The moduli problem `[bal.Γ₁(N)]`** over `Ell/B` (Katz–Mazur, §3.3), for `N ≠ 0`. Its value on
an object `(E/S)` of `Ell/B` is the set of balanced `Γ₁(N)`-structures on `E`
(`balancedGammaOneEquiv`), which pull back along arrows of `Ell/B` by base change
(`balancedGammaOneEquiv_map`). -/
noncomputable def balancedGammaOne : ModuliProblem B where
  obj X := ULift.{u + 1} (X.unop.curve.BalancedGammaOneStructure N)
  map φ := TypeCat.ofHom fun α ↦ ⟨α.down.pullback φ.unop.isPullback φ.unop.zero_total⟩
  map_id X := by
    ext α
    exact EllipticCurveGeom.BalancedGammaOneStructure.pullback_id α.down
  map_comp φ ψ := by
    ext α
    exact EllipticCurveGeom.BalancedGammaOneStructure.pullback_comp φ.unop.isPullback
      φ.unop.zero_total ψ.unop.isPullback ψ.unop.zero_total α.down

variable {B N}

/-- The `[bal.Γ₁(N)]`-structures on an object `(E/S)` of `Ell/B` are the balanced `Γ₁(N)`-structures
on `E`. -/
noncomputable def balancedGammaOneEquiv (X : EllObj B) :
    (balancedGammaOne B N).obj (op X) ≃ X.curve.BalancedGammaOneStructure N :=
  Equiv.ulift

/-- The pull-back of a `[bal.Γ₁(N)]`-structure along an arrow `φ` of `Ell/B` is its base change
along `φ`. -/
@[simp]
theorem balancedGammaOneEquiv_map {X Y : EllObj B} (φ : X ⟶ Y)
    (α : (balancedGammaOne B N).obj (op Y)) :
    balancedGammaOneEquiv X ((balancedGammaOne B N).map φ.op α) =
      (balancedGammaOneEquiv Y α).pullback φ.isPullback φ.zero_total :=
  (rfl)

/-- Two morphisms into `[bal.Γ₁(N)]` agree if they give the same balanced structure on every
object. -/
@[ext]
theorem balancedGammaOne_hom_ext {P : ModuliProblem B} {f g : P ⟶ balancedGammaOne B N}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)),
      balancedGammaOneEquiv X (f.app (op X) α) = balancedGammaOneEquiv X (g.app (op X) α)) :
    f = g := by
  ext ⟨X⟩ α
  exact (balancedGammaOneEquiv X).injective (h X α)

/-! ### The first point -/

variable (B N) in
/-- The morphism `[bal.Γ₁(N)] ⟶ [Γ₁(N)]` which forgets the second point `P'` of a balanced structure
`(P, P')`. -/
noncomputable def balancedGammaOneToGammaOne : balancedGammaOne B N ⟶ gammaOne B N where
  app X := TypeCat.ofHom fun α ↦ (gammaOneEquiv X.unop).symm
    ⟨(balancedGammaOneEquiv X.unop α).point, (balancedGammaOneEquiv X.unop α).isOfExactOrder⟩
  naturality X Y φ := by
    ext α
    have h := gammaOneEquiv_map (N := N) φ.unop
    have h' := balancedGammaOneEquiv_map (N := N) φ.unop
    rw [Quiver.Hom.op_unop] at h h'
    exact (gammaOneEquiv Y.unop).injective (Subtype.ext (by simp [h, h']))

/-- The image of a balanced structure `(P, P')` in `[Γ₁(N)]` is the point `P`. -/
@[simp]
theorem gammaOneEquiv_balancedGammaOneToGammaOne_app (X : EllObj B)
    (α : (balancedGammaOne B N).obj (op X)) :
    (gammaOneEquiv X ((balancedGammaOneToGammaOne B N).app (op X) α)).val =
      (balancedGammaOneEquiv X α).point := by
  simp [balancedGammaOneToGammaOne]

/-- A balanced structure on `X` lies over the pull-back of a `[Γ₁(N)]`-structure `β` along an arrow
`φ : X ⟶ Y` exactly when its first point lies over the point `β`. -/
theorem balancedGammaOneToGammaOne_app_eq_map_iff {X Y : EllObj B} (φ : X ⟶ Y)
    (α : (balancedGammaOne B N).obj (op X)) (β : (gammaOne B N).obj (op Y)) :
    (balancedGammaOneToGammaOne B N).app (op X) α = (gammaOne B N).map φ.op β ↔
      (balancedGammaOneEquiv X α).point.left ≫ φ.total =
        φ.base ≫ (gammaOneEquiv Y β).val.left := by
  rw [← (gammaOneEquiv X).injective.eq_iff, Subtype.ext_iff, gammaOneEquiv_map,
    gammaOneEquiv_balancedGammaOneToGammaOne_app, EllipticCurveGeom.eq_pointsPullback_iff]

/-- An elliptic curve has exactly one balanced `Γ₁(1)`-structure. -/
noncomputable instance (X : (EllObj B)ᵒᵖ) : Unique ((balancedGammaOne B 1).obj X) :=
  (balancedGammaOneEquiv X.unop).unique

variable (B) in
/-- **`[bal.Γ₁(1)]` is the trivial moduli problem** `[Γ(1)]`. -/
noncomputable def balancedGammaOneOneIso : balancedGammaOne B 1 ≅ 𝟙_ (ModuliProblem B) :=
  isoTensorUnitOfUnique _

/-! ### Relative representability -/

section RelRep

variable (X : EllObj B) (β : (gammaOne B N).obj (op X))

/-- For a point `β = P` of exact order `N` on `X = (E/S)`, the scheme over `S` of generators of the
kernel `E[N]/⟨P⟩` of the dual isogeny `E/⟨P⟩ ⟶ E`. It represents the balanced structures with first
point `P` (`balancedGammaOneLiftsEquiv`). -/
noncomputable abbrev dualGeneratorScheme : Over X.base :=
  (gammaOneEquiv X β).property.quotient.toEllipticCurveGeom.generatorScheme
    (gammaOneEquiv X β).property.dualKernel N

/-- For a scheme `T` over the base of `X`, the balanced structures on `E_T` with first point the
base change of `P` are the morphisms from `T` to the scheme of generators of `E[N]/⟨P⟩`. -/
noncomputable def balancedGammaOneLiftsEquiv (T : Over X.base) :
    {α : (balancedGammaOne B N).obj (op (X.baseChangeFunctor.obj T)) //
      (balancedGammaOneToGammaOne B N).app _ α =
        (gammaOne B N).map (X.baseChangeFunctorHom T).op β} ≃ (T ⟶ dualGeneratorScheme X β) :=
  ((balancedGammaOneEquiv _).subtypeEquiv fun α ↦ by
    refine Iff.trans ?_ (EllipticCurveGeom.eq_pointsPullback_iff _ _).symm
    rw [balancedGammaOneToGammaOne_app_eq_map_iff, EllObj.baseChangeFunctorHom_base]
    -- the two sides are now the same, up to the base of `X.baseChangeFunctor.obj T`, which is
    -- `T.left` by definition
    rfl).trans
      (EllipticCurveGeom.BalancedGammaOneStructure.liftsEquiv (T := T)
        ((congrArg (IsPullback _ _ _) (EllObj.baseChangeFunctorHom_base T)).mp
          (X.baseChangeFunctorHom T).isPullback)
        ((X.baseChangeFunctorHom T).zero_total.trans
          (congrArg (· ≫ _) (EllObj.baseChangeFunctorHom_base T)))
        (gammaOneEquiv X β).property)

/-- The morphism attached to a balanced structure on `E_T`, followed by the inclusion of the scheme
of generators in `E/⟨P⟩`, is the second point of the structure followed by the morphism `m` between
the quotients compatible with the projection `E_T ⟶ E`. -/
@[reassoc]
theorem balancedGammaOneLiftsEquiv_apply_left_comp (T : Over X.base)
    (α : {α : (balancedGammaOne B N).obj (op (X.baseChangeFunctor.obj T)) //
      (balancedGammaOneToGammaOne B N).app _ α =
        (gammaOne B N).map (X.baseChangeFunctorHom T).op β})
    {m : (balancedGammaOneEquiv _ α.val).isOfExactOrder.quotient.carrier ⟶
      (gammaOneEquiv X β).property.quotient.carrier}
    (hm : (balancedGammaOneEquiv _ α.val).isOfExactOrder.quotient.π ≫ m =
      (X.baseChangeFunctorHom T).total ≫ (gammaOneEquiv X β).property.quotient.π) :
    (balancedGammaOneLiftsEquiv X β T α).left ≫
        ((gammaOneEquiv X β).property.quotient.toEllipticCurveGeom.generatorLocus
          (gammaOneEquiv X β).property.dualKernel N).subschemeι =
      (balancedGammaOneEquiv _ α.val).dualPoint.left ≫ m :=
  -- the value of `balancedGammaOneLiftsEquiv` at `α` is that of `liftsEquiv` at the balanced
  -- structure of `α`, by definition
  EllipticCurveGeom.BalancedGammaOneStructure.liftsEquiv_apply_left_comp _ _ _
    ⟨balancedGammaOneEquiv _ α.val, _⟩ hm

/-- The second point of the balanced structure on `E_T` attached to a morphism `y` from `T` to the
scheme of generators, followed by the morphism `m` between the quotients compatible with the
projection `E_T ⟶ E`, is the image of `y` in `E/⟨P⟩`. -/
@[reassoc]
theorem balancedGammaOneLiftsEquiv_symm_apply_dualPoint_left_comp (T : Over X.base)
    (y : T ⟶ dualGeneratorScheme X β)
    {m : (balancedGammaOneEquiv _
        ((balancedGammaOneLiftsEquiv X β T).symm y).val).isOfExactOrder.quotient.carrier ⟶
      (gammaOneEquiv X β).property.quotient.carrier}
    (hm : (balancedGammaOneEquiv _
        ((balancedGammaOneLiftsEquiv X β T).symm y).val).isOfExactOrder.quotient.π ≫ m =
      (X.baseChangeFunctorHom T).total ≫ (gammaOneEquiv X β).property.quotient.π) :
    (balancedGammaOneEquiv _ ((balancedGammaOneLiftsEquiv X β T).symm y).val).dualPoint.left ≫ m =
      y.left ≫ ((gammaOneEquiv X β).property.quotient.toEllipticCurveGeom.generatorLocus
        (gammaOneEquiv X β).property.dualKernel N).subschemeι := by
  rw [← balancedGammaOneLiftsEquiv_apply_left_comp X β T _ hm, Equiv.apply_symm_apply]

/-- The correspondence `balancedGammaOneLiftsEquiv` is natural in `T`. -/
theorem balancedGammaOneLiftsEquiv_map {T T' : Over X.base} (k : T' ⟶ T)
    (α : {α : (balancedGammaOne B N).obj (op (X.baseChangeFunctor.obj T)) //
      (balancedGammaOneToGammaOne B N).app _ α =
        (gammaOne B N).map (X.baseChangeFunctorHom T).op β})
    (hα : (balancedGammaOneToGammaOne B N).app _
      ((balancedGammaOne B N).map (X.baseChangeFunctor.map k).op α.val) =
        (gammaOne B N).map (X.baseChangeFunctorHom T').op β) :
    balancedGammaOneLiftsEquiv X β T'
        ⟨(balancedGammaOne B N).map (X.baseChangeFunctor.map k).op α.val, hα⟩ =
      k ≫ balancedGammaOneLiftsEquiv X β T α :=
  -- the value of the correspondence at `α` is that of `liftsEquiv` at the balanced structure of
  -- `α`, by definition
  EllipticCurveGeom.BalancedGammaOneStructure.liftsEquiv_pullback
    _ _ (gammaOneEquiv X β).property _ _
    (X.baseChangeFunctor.map k).isPullback (X.baseChangeFunctor.map k).zero_total
    (congrArg EllObj.Hom.total (EllObj.baseChangeFunctor_map_baseChangeFunctorHom k))
    ⟨balancedGammaOneEquiv _ α.val, (EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr
      (((balancedGammaOneToGammaOne_app_eq_map_iff _ _ _).mp α.property).trans
        (congrArg (· ≫ _) (EllObj.baseChangeFunctorHom_base T)))⟩ _

/-- The universal balanced structure with first point `P`, over the scheme of generators of
`E[N]/⟨P⟩`. -/
noncomputable def universalBalancedLift :
    (balancedGammaOne B N).obj (op (X.baseChangeFunctor.obj (dualGeneratorScheme X β))) :=
  ((balancedGammaOneLiftsEquiv X β _).symm (𝟙 _)).val

/-- The first point of the universal balanced structure is the base change of `P`. -/
@[simp]
theorem balancedGammaOneToGammaOne_app_universalBalancedLift :
    (balancedGammaOneToGammaOne B N).app _ (universalBalancedLift X β) =
      (gammaOne B N).map (X.baseChangeFunctorHom _).op β :=
  ((balancedGammaOneLiftsEquiv X β _).symm (𝟙 _)).property

/-- The second point of the universal balanced structure is the tautological generator: followed by
the morphism `m` between the quotients compatible with the projection to `E`, it is the inclusion of
the scheme of generators in `E/⟨P⟩`. -/
@[reassoc]
theorem universalBalancedLift_dualPoint_left_comp
    {m : (balancedGammaOneEquiv _ (universalBalancedLift X β)).isOfExactOrder.quotient.carrier ⟶
      (gammaOneEquiv X β).property.quotient.carrier}
    (hm : (balancedGammaOneEquiv _ (universalBalancedLift X β)).isOfExactOrder.quotient.π ≫ m =
      (X.baseChangeFunctorHom _).total ≫ (gammaOneEquiv X β).property.quotient.π) :
    (balancedGammaOneEquiv _ (universalBalancedLift X β)).dualPoint.left ≫ m =
      ((gammaOneEquiv X β).property.quotient.toEllipticCurveGeom.generatorLocus
        (gammaOneEquiv X β).property.dualKernel N).subschemeι := by
  -- `universalBalancedLift X β` is the structure which corresponds to `𝟙 _`, by definition
  refine (balancedGammaOneLiftsEquiv_symm_apply_dualPoint_left_comp X β _ (𝟙 _) hm).trans ?_
  rw [Over.id_left, Category.id_comp]

/-- The pull-back of the universal balanced structure along a morphism `k` from `T` to the scheme of
generators of `E[N]/⟨P⟩` is the balanced structure on `E_T` which corresponds to `k`. -/
@[simp]
theorem map_universalBalancedLift {T : Over X.base} (k : T ⟶ dualGeneratorScheme X β) :
    (balancedGammaOne B N).map (X.baseChangeFunctor.map k).op (universalBalancedLift X β) =
      ((balancedGammaOneLiftsEquiv X β T).symm k).val := by
  have hl : (balancedGammaOneToGammaOne B N).app _
      ((balancedGammaOne B N).map (X.baseChangeFunctor.map k).op (universalBalancedLift X β)) =
        (gammaOne B N).map (X.baseChangeFunctorHom T).op β := by
    rw [NatTrans.naturality_apply, balancedGammaOneToGammaOne_app_universalBalancedLift,
      ← Functor.map_comp_apply, ← op_comp, EllObj.baseChangeFunctor_map_baseChangeFunctorHom]
  have he := balancedGammaOneLiftsEquiv_map X β k
    ((balancedGammaOneLiftsEquiv X β _).symm (𝟙 _)) hl
  rw [Equiv.apply_symm_apply, Category.comp_id] at he
  exact congrArg Subtype.val ((Equiv.eq_symm_apply _).mpr he)

/-- Every balanced structure on `E_T` with first point the base change of `P` is the pull-back of
the universal one along a unique morphism from `T` to the scheme of generators of `E[N]/⟨P⟩`,
namely the one given by `balancedGammaOneLiftsEquiv` (`map_universalBalancedLift`). -/
theorem existsUnique_map_universalBalancedLift (T : Over X.base)
    (α : (balancedGammaOne B N).obj (op (X.baseChangeFunctor.obj T)))
    (hα : (balancedGammaOneToGammaOne B N).app _ α =
      (gammaOne B N).map (X.baseChangeFunctorHom T).op β) :
    ∃! k : T ⟶ dualGeneratorScheme X β,
      (balancedGammaOne B N).map (X.baseChangeFunctor.map k).op (universalBalancedLift X β) =
        α := by
  simp only [map_universalBalancedLift]
  exact ⟨balancedGammaOneLiftsEquiv X β T ⟨α, hα⟩,
    congrArg Subtype.val (Equiv.symm_apply_apply _ _),
    fun k hk ↦ (Equiv.symm_apply_eq _).mp (Subtype.ext hk)⟩

variable (B N) in
/-- **The moduli problem `[bal.Γ₁(N)]` is relatively representable** (Katz–Mazur, §3.3 and 3.6.0),
for `N ≠ 0`. For an object `X = (E/S)` of `Ell/B`, let `P` be the universal point of exact order
`N`, on the base change of `E` to the exact-order scheme `E.exactOrderScheme N`. The functor
`T ↦ [bal.Γ₁(N)](E_T/T)` on schemes over `S` is represented by the scheme of generators of
`E[N]/⟨P⟩` over `E.exactOrderScheme N`. No hypothesis is placed on `B`, and `N` need not be
invertible on it. -/
noncomputable def balancedGammaOneRelRepData : (balancedGammaOne B N).RelRepData :=
  (gammaOneRelRepData B N).ofLifts (balancedGammaOneToGammaOne B N)
    (fun X ↦ dualGeneratorScheme _ ((gammaOneRelRepData B N).universal X))
    (fun _ ↦ universalBalancedLift _ _)
    (fun _ ↦ balancedGammaOneToGammaOne_app_universalBalancedLift _ _)
    (fun _ T α hα ↦ existsUnique_map_universalBalancedLift _ _ T α hα)

/-- The scheme representing `[bal.Γ₁(N)]`-structures on base changes of `X = (E/S)` is the scheme of
generators of `E[N]/⟨P⟩`, for the universal point `P` of exact order `N`, as a scheme over `S`. -/
@[simp]
theorem balancedGammaOneRelRepData_rep (X : EllObj B) :
    (balancedGammaOneRelRepData B N).rep X =
      Over.mk ((dualGeneratorScheme _ ((gammaOneRelRepData B N).universal X)).hom ≫
        ((gammaOneRelRepData B N).rep X).hom) :=
  RelRepData.ofLifts_rep _ _ _ _ _ _ X

/-- The balanced structure on `E_T` classified by a morphism `t` from `T` to the representing scheme
is the pull-back of the universal balanced structure along the arrow over `X = (E/S)` with morphism
of bases `t`. Here `t` is regarded as a morphism to the scheme of generators through
`balancedGammaOneRelRepData_rep`. -/
theorem balancedGammaOneRelRepData_homEquiv {X : EllObj B} {T : Over X.base}
    (t : T ⟶ (balancedGammaOneRelRepData B N).rep X)
    (f : X.baseChangeFunctor.obj T ⟶
      (X.baseChangeFunctor.obj ((gammaOneRelRepData B N).rep X)).baseChangeFunctor.obj
        (dualGeneratorScheme _ ((gammaOneRelRepData B N).universal X)))
    (hf : f ≫ EllObj.baseChangeFunctorHom _ _ ≫ X.baseChangeFunctorHom _ =
      X.baseChangeFunctorHom T)
    (ht : f.base = (t ≫ eqToHom (balancedGammaOneRelRepData_rep X)).left) :
    ((balancedGammaOneRelRepData B N).representableBy X).homEquiv t =
      (balancedGammaOne B N).map f.op (universalBalancedLift _ _) :=
  RelRepData.ofLifts_homEquiv _ _ _ _ _ _ t f hf ht

/-- **The morphism of representing schemes which forgets the second point.** The morphism from the
scheme representing `[bal.Γ₁(N)]`-structures to the one representing `[Γ₁(N)]`-structures, induced
by `(P, P') ↦ P`, is the structure morphism of the scheme of generators of `E[N]/⟨P⟩` over the
exact-order scheme. The source is identified through `balancedGammaOneRelRepData_rep`. -/
@[simp]
theorem mapRep_balancedGammaOneToGammaOne (X : EllObj B) :
    (balancedGammaOneRelRepData B N).mapRep (gammaOneRelRepData B N)
        (balancedGammaOneToGammaOne B N) X =
      eqToHom (balancedGammaOneRelRepData_rep X) ≫
        Over.homMk (dualGeneratorScheme _ ((gammaOneRelRepData B N).universal X)).hom :=
  RelRepData.mapRep_ofLifts _ _ _ _ _ _ X

variable (B N) in
/-- **The moduli problem `[bal.Γ₁(N)]` is finite over `Ell/B`** (Katz–Mazur, 3.6.0): the scheme of
generators of `E[N]/⟨P⟩` is finite over the exact-order scheme, which is finite over `S`. -/
theorem hasProperty_isFinite_balancedGammaOneRelRepData :
    (balancedGammaOneRelRepData B N).HasProperty @IsFinite :=
  (hasProperty_isFinite_gammaOneRelRepData B N).ofLifts fun _ ↦ inferInstance

/-- The scheme representing `[bal.Γ₁(N)]`-structures on base changes of an object of `Ell/B` is
finite over its base. -/
instance isFinite_balancedGammaOneRelRepData_rep_hom (X : EllObj B) :
    IsFinite ((balancedGammaOneRelRepData B N).rep X).hom :=
  (RelRepData.hasProperty_iff _).mp (hasProperty_isFinite_balancedGammaOneRelRepData B N) X

end RelRep

end TauCeti.AlgebraicGeometry.ModuliProblem

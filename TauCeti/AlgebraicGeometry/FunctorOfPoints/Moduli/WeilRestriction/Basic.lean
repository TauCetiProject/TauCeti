/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import TauCeti.Algebra.DualNumber.TensorProduct
public import TauCeti.Algebra.MvPolynomial.Lift
public import TauCeti.RingTheory.WeilRestriction.Functor

/-!
# Weil restriction of presheaves on algebraic affine sites

Let `B` be an `A`-algebra. A presheaf `F` on the algebraic affine site `(CommAlgCat B)ᵒᵖ` is a
functor `(CommAlgCat B)ᵒᵖᵒᵖ ⥤ Type u`; its **Weil restriction** along `A → B` is the presheaf
on `(CommAlgCat A)ᵒᵖ` sending an `A`-algebra `T` to `F(B ⊗[A] T)`. It is precomposition with
the base-change functor `CommAlgCat.extendScalars A B`, so it is functorial in `F`.

When `B` is finite projective over `A`, the Weil restriction of the representable presheaf
`h_C = yoneda.obj (op C)` of a `B`-algebra `C` is represented by Tau Ceti's algebraic Weil
restriction `TauCeti.Algebra.WeilRestriction A B C`; this is a repackaging of its universal
property `TauCeti.Algebra.WeilRestriction.homEquiv`.

## Main declarations

* `TauCeti.FunctorOfPoints.weilRestrictionFunctor`: Weil restriction as a functor from
  presheaves on `(CommAlgCat B)ᵒᵖ` to presheaves on `(CommAlgCat A)ᵒᵖ`.
* `TauCeti.FunctorOfPoints.weilRestriction`: the Weil restriction of one presheaf.
* `TauCeti.FunctorOfPoints.weilRestrictionRepresentableByOfHomEquiv`: the Weil restriction of
  `h_C` is represented by an `A`-algebra `R` given bijections
  `(R →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T)` natural in `T`.
* `TauCeti.FunctorOfPoints.weilRestrictionYonedaIsoFunctor`: the Weil restriction of `h_C` is
  Tau Ceti's point functor `TauCeti.Algebra.WeilRestriction.functor A B C`.
* `TauCeti.FunctorOfPoints.weilRestrictionCorepresentableIso`: for `B` finite projective over
  `A`, the Weil restriction of `h_C` is represented by `TauCeti.Algebra.WeilRestriction A B C`,
  through `TauCeti.Algebra.WeilRestriction.coyonedaIsoFunctor`.
* `TauCeti.FunctorOfPoints.weilRestrictionBasePointsEquiv`: the `A`-points of the Weil
  restriction of `F` are the `B`-points of `F`.
* `TauCeti.FunctorOfPoints.weilRestrictionDualNumberAffineLineIso`: along `A → A[ε]`, the Weil
  restriction of the affine line `h_{A[ε][X]}` is the affine plane `h_{A[X₀, X₁]}`, a point
  `t = t₀ + t₁ε` corresponding to `(t₀, t₁)`. The coordinates come from Tau Ceti's
  `TauCeti.dualNumberAlgebraTensorAlgEquiv`.

## References

* [Stacks §97.11, 05Y8](https://stacks.math.columbia.edu/tag/05Y8)
* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, §7.6.
-/

public section

open CategoryTheory Opposite
open scoped TensorProduct DualNumber Polynomial

universe u

namespace TauCeti.FunctorOfPoints

section Functor

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- **Weil restriction** of presheaves on algebraic affine sites along `A → B`: precomposition
with the base-change functor `T ↦ B ⊗[A] T`, as a functor from presheaves on `(CommAlgCat B)ᵒᵖ`
to presheaves on `(CommAlgCat A)ᵒᵖ`. Its body is exposed because the values of a Weil
restriction are, definitionally, values of `F` at base-changed algebras. -/
@[expose] noncomputable def weilRestrictionFunctor :
    ((CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u) ⥤ ((CommAlgCat.{u} A)ᵒᵖᵒᵖ ⥤ Type u) :=
  (Functor.whiskeringLeft _ _ _).obj (CommAlgCat.extendScalars.{u, u, u} A B).op.op

/-- The **Weil restriction** of a presheaf `F` on `(CommAlgCat B)ᵒᵖ` along `A → B`: the presheaf
on `(CommAlgCat A)ᵒᵖ` whose value at the `A`-algebra `T` is the value of `F` at `B ⊗[A] T`. -/
noncomputable abbrev weilRestriction (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u) :
    (CommAlgCat.{u} A)ᵒᵖᵒᵖ ⥤ Type u :=
  (weilRestrictionFunctor A B).obj F

variable {A B}

/-- Weil restriction of a presheaf is its precomposition with base change. -/
lemma weilRestrictionFunctor_obj (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u) :
    (weilRestrictionFunctor A B).obj F = (CommAlgCat.extendScalars.{u, u, u} A B).op.op ⋙ F :=
  (rfl)

/-- The value of the Weil restriction of `F` at the `A`-algebra `T` is the value of `F` at
`B ⊗[A] T`. -/
lemma weilRestriction_obj (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u) (T : CommAlgCat.{u} A) :
    (weilRestriction A B F).obj (op (op T)) =
      F.obj (op (op (CommAlgCat.of B (B ⊗[A] T)))) :=
  (rfl)

/-- An `A`-algebra map `g : T ⟶ T'` acts on the Weil restriction of `F` through the base-changed
map `B ⊗[A] T → B ⊗[A] T'`. -/
@[simp]
lemma weilRestriction_map (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u) {T T' : CommAlgCat.{u} A}
    (g : T ⟶ T') :
    (weilRestriction A B F).map g.op.op =
      F.map ((CommAlgCat.extendScalars.{u, u, u} A B).map g).op.op :=
  (rfl)

/-- Weil restriction of a morphism of presheaves is its whiskering by base change. -/
@[simp]
lemma weilRestrictionFunctor_map_app {F G : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u} (α : F ⟶ G)
    (T : (CommAlgCat.{u} A)ᵒᵖᵒᵖ) :
    ((weilRestrictionFunctor A B).map α).app T =
      α.app (op (op ((CommAlgCat.extendScalars.{u, u, u} A B).obj T.unop.unop))) :=
  (rfl)

/-- The `A`-points of the Weil restriction of `F` are the `B`-points of `F`, through
`B ⊗[A] A ≅ B`. For example, the `ℝ`-points of the Weil restriction of a presheaf along
`ℝ → ℂ` are its `ℂ`-points. -/
noncomputable def weilRestrictionBasePointsEquiv (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u) :
    (weilRestriction A B F).obj (op (op (CommAlgCat.of A A))) ≃
      F.obj (op (op (CommAlgCat.of B B))) :=
  (F.mapIso (CommAlgCat.extendScalarsObjSelfIso A B).op.op).toEquiv

/-- `weilRestrictionBasePointsEquiv` acts through `B ⊗[A] A → B`, `b ⊗ a ↦ a • b`. -/
@[simp]
lemma weilRestrictionBasePointsEquiv_apply (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u)
    (x : (weilRestriction A B F).obj (op (op (CommAlgCat.of A A)))) :
    weilRestrictionBasePointsEquiv F x =
      F.map (CommAlgCat.extendScalarsObjSelfIso A B).hom.op.op x :=
  (rfl)

/-- The inverse of `weilRestrictionBasePointsEquiv` acts through `B → B ⊗[A] A`,
`b ↦ b ⊗ 1`. -/
@[simp]
lemma weilRestrictionBasePointsEquiv_symm_apply (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u)
    (y : F.obj (op (op (CommAlgCat.of B B)))) :
    (weilRestrictionBasePointsEquiv F).symm y =
      F.map (CommAlgCat.extendScalarsObjSelfIso A B).inv.op.op y :=
  (rfl)

end Functor

section RepresentableBy

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The Weil restriction of `h_C` is represented by an `A`-algebra `R` as soon as there are
bijections `(R →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T)` natural in the `A`-algebra `T`. -/
noncomputable def weilRestrictionRepresentableByOfHomEquiv {C : CommAlgCat.{u} B}
    {R : Type u} [CommRing R] [Algebra A R]
    (e : ∀ T : CommAlgCat.{u} A, (R →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T))
    (he : ∀ {T T' : CommAlgCat.{u} A} (g : R →ₐ[A] T) (h : T ⟶ T'),
      e T' (h.hom.comp g) = (Algebra.TensorProduct.map (AlgHom.id B B) h.hom).comp (e T g)) :
    (weilRestriction A B (yoneda.obj (op C))).RepresentableBy (op (CommAlgCat.of A R)) where
  homEquiv {T} :=
    ((opEquiv T (op (CommAlgCat.of A R))).trans ConcreteCategory.homEquiv).trans <|
      (e T.unop).trans <| ConcreteCategory.homEquiv.symm.trans
        (opEquiv (op ((CommAlgCat.extendScalars.{u, u, u} A B).obj T.unop)) (op C)).symm
  homEquiv_comp {T T'} f g := by
    apply Quiver.Hom.unop_inj
    ext : 1
    exact he g.unop.hom f.unop

variable {C : CommAlgCat.{u} B} {R : Type u} [CommRing R] [Algebra A R]
  {e : ∀ T : CommAlgCat.{u} A, (R →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T)}
  {he : ∀ {T T' : CommAlgCat.{u} A} (g : R →ₐ[A] T) (h : T ⟶ T'),
    e T' (h.hom.comp g) = (Algebra.TensorProduct.map (AlgHom.id B B) h.hom).comp (e T g)}

/-- The point of the Weil restriction of `h_C` attached to `g : R →ₐ[A] T` is `e T g`. -/
@[simp]
lemma weilRestrictionRepresentableByOfHomEquiv_homEquiv_apply {T : (CommAlgCat.{u} A)ᵒᵖ}
    (g : T ⟶ op (CommAlgCat.of A R)) :
    ((weilRestrictionRepresentableByOfHomEquiv e he).homEquiv g).unop.hom = e T.unop g.unop.hom :=
  (rfl)

/-- The map `R →ₐ[A] T` attached to a point `f` of the Weil restriction of `h_C` is
`(e T).symm f`. -/
@[simp]
lemma weilRestrictionRepresentableByOfHomEquiv_homEquiv_symm_apply {T : (CommAlgCat.{u} A)ᵒᵖ}
    (f : (weilRestriction A B (yoneda.obj (op C))).obj (op T)) :
    ((weilRestrictionRepresentableByOfHomEquiv e he).homEquiv.symm f).unop.hom =
      (e T.unop).symm f.unop.hom :=
  (rfl)

end RepresentableBy

section Representable

open TauCeti.Algebra

section PointFunctor

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The Weil restriction of `h_C` is Tau Ceti's point functor `WeilRestriction.functor A B C`
of the coordinate algebra `C`, after `(CommAlgCat A)ᵒᵖᵒᵖ ≌ CommAlgCat A`: both send `T` to
`C →ₐ[B] B ⊗[A] T`. -/
noncomputable def weilRestrictionYonedaIsoFunctor (C : CommAlgCat.{u} B) :
    weilRestriction A B (yoneda.obj (op C)) ≅
      (opOpEquivalence (CommAlgCat.{u} A)).functor ⋙ WeilRestriction.functor A B C :=
  NatIso.ofComponents
    (fun _ => ((opEquiv _ _).trans
      ((ConcreteCategory.homEquiv).trans (WeilRestriction.functorObjEquiv A B C).symm)).toIso)
    fun f => ConcreteCategory.hom_ext _ _ fun x =>
      (WeilRestriction.functorObjEquiv_symm_map A B C f.unop.unop x.unop.hom).symm

/-- The point of `WeilRestriction.functor A B C` attached to a point `f` of the Weil restriction
of `h_C` is `f` itself, read as a map `C →ₐ[B] B ⊗[A] T`. -/
lemma weilRestrictionYonedaIsoFunctor_hom_app (C : CommAlgCat.{u} B) (T : (CommAlgCat.{u} A)ᵒᵖ)
    (f : (weilRestriction A B (yoneda.obj (op C))).obj (op T)) :
    WeilRestriction.functorObjEquiv A B C (R := T.unop)
      ((weilRestrictionYonedaIsoFunctor A B C).hom.app (op T) f) = f.unop.hom :=
  (WeilRestriction.functorObjEquiv A B C).apply_symm_apply f.unop.hom

/-- Conversely, a point `x` of `WeilRestriction.functor A B C` is the point of the Weil
restriction of `h_C` given by the map `C →ₐ[B] B ⊗[A] T` that `x` is.

Neither this lemma nor `weilRestrictionYonedaIsoFunctor_hom_app` is `@[simp]`: the implicit
types in their left-hand sides contain `(opOpEquivalence _).functor ⋙ _` objects that `simp`
rewrites, so the simp-normal-form linter rejects them. Simp reaches points through the `@[simp]`
lemmas `weilRestrictionCorepresentableIso_hom_app` and `_inv_app`, which use these two. -/
lemma weilRestrictionYonedaIsoFunctor_inv_app (C : CommAlgCat.{u} B) (T : (CommAlgCat.{u} A)ᵒᵖ)
    (x : (WeilRestriction.functor A B C).obj T.unop) :
    CommAlgCat.Hom.hom (A := C) (B := CommAlgCat.of B (B ⊗[A] T.unop))
      ((weilRestrictionYonedaIsoFunctor A B C).inv.app (op T) x).unop =
      WeilRestriction.functorObjEquiv A B C x :=
  (rfl)

end PointFunctor

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B]

/-- For `B` finite projective over `A`, the Weil restriction of `h_C` is isomorphic to the
representable presheaf of the algebraic Weil restriction `WeilRestriction A B C`. It is
`weilRestrictionYonedaIsoFunctor` followed by the corepresentability
`WeilRestriction.coyonedaIsoFunctor` of the point functor. -/
noncomputable def weilRestrictionCorepresentableIso (C : CommAlgCat.{u} B) :
    weilRestriction A B (yoneda.obj (op C)) ≅
      yoneda.obj (op (CommAlgCat.of A (WeilRestriction A B C))) :=
  weilRestrictionYonedaIsoFunctor A B C ≪≫
    Functor.isoWhiskerLeft _ (WeilRestriction.coyonedaIsoFunctor A B C).symm ≪≫
      NatIso.ofComponents (fun _ => (opEquiv _ _).symm.toIso) fun _ => rfl

/-- The forward map of `weilRestrictionCorepresentableIso` is the inverse of
`WeilRestriction.homEquiv`. -/
@[simp]
lemma weilRestrictionCorepresentableIso_hom_app (C : CommAlgCat.{u} B)
    (T : (CommAlgCat.{u} A)ᵒᵖ) (f : (weilRestriction A B (yoneda.obj (op C))).obj (op T)) :
    ((weilRestrictionCorepresentableIso A B C).hom.app (op T) f).unop.hom =
      (WeilRestriction.homEquiv A B C T.unop).symm f.unop.hom := by
  -- `change` unfolds the composite `weilRestrictionCorepresentableIso` and its `opEquiv`/`unop`
  -- wrappers: `simp` cannot reach the inverse of the non-exposed
  -- `WeilRestriction.coyonedaIsoFunctor` inside the `NatIso.ofComponents` of `Equiv.toIso`s,
  -- so its `coyonedaIsoFunctor_inv_app_apply` would not fire
  change ((WeilRestriction.coyonedaIsoFunctor A B C).inv.app T.unop
    ((weilRestrictionYonedaIsoFunctor A B C).hom.app (op T) f)).hom = _
  rw [WeilRestriction.coyonedaIsoFunctor_inv_app_apply, CommAlgCat.hom_ofHom,
    weilRestrictionYonedaIsoFunctor_hom_app]

/-- The inverse map of `weilRestrictionCorepresentableIso` is `WeilRestriction.homEquiv`. -/
@[simp]
lemma weilRestrictionCorepresentableIso_inv_app (C : CommAlgCat.{u} B)
    (T : (CommAlgCat.{u} A)ᵒᵖ) (g : T ⟶ op (CommAlgCat.of A (WeilRestriction A B C))) :
    ((weilRestrictionCorepresentableIso A B C).inv.app (op T) g).unop.hom =
      WeilRestriction.homEquiv A B C T.unop g.unop.hom := by
  -- as in `weilRestrictionCorepresentableIso_hom_app`, `change` unfolds the composite and its
  -- `opEquiv`/`unop` wrappers, since `simp` cannot reach the non-exposed
  -- `WeilRestriction.coyonedaIsoFunctor` inside them
  change WeilRestriction.functorObjEquiv A B C (R := T.unop)
    ((WeilRestriction.coyonedaIsoFunctor A B C).hom.app T.unop g.unop) = _
  exact WeilRestriction.coyonedaIsoFunctor_hom_app_apply A B C

instance weilRestriction_isRepresentable (C : CommAlgCat.{u} B) :
    (weilRestriction A B (yoneda.obj (op C))).IsRepresentable :=
  (Functor.representableByEquiv.symm (weilRestrictionCorepresentableIso A B C).symm).isRepresentable

end Representable

section DualNumber

/-! ### Along `A → A[ε]`, the affine line restricts to the affine plane -/

variable (A : Type u) [CommRing A]

/-- For an `A`-algebra `T`, the `T`-points of the affine plane `h_{A[X₀, X₁]}` are the
`T`-points of the Weil restriction of the affine line `h_{A[ε][X]}` along `A → A[ε]`: the pair
`(t₀, t₁)` corresponds to the point `t = t₀ + t₁ε` of `A[ε] ⊗[A] T`. -/
noncomputable def dualNumberAffineLineHomEquiv (T : Type*) [CommRing T] [Algebra A T] :
    (MvPolynomial (Fin 2) A →ₐ[A] T) ≃ (A[ε][X] →ₐ[A[ε]] A[ε] ⊗[A] T) :=
  (MvPolynomial.aevalEquiv (Fin 2) A T).symm.trans <| (piFinTwoEquiv fun _ => T).trans <|
    ({ toFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
       invFun x := (x.fst, x.snd)
       left_inv p := by simp
       right_inv x := by ext <;> simp } : T × T ≃ T[ε]).trans <|
      ((Algebra.TensorProduct.comm A A[ε] T).trans
        (TauCeti.dualNumberAlgebraTensorAlgEquiv A A T)).symm.toEquiv.trans <|
          Polynomial.aevalEquiv A[ε] (A[ε] ⊗[A] T)

/-- The point of the Weil restriction of the affine line corresponding to `(t₀, t₁)` is
`t = t₀ + t₁ε`. -/
@[simp]
lemma dualNumberAffineLineHomEquiv_apply_X (T : Type*) [CommRing T] [Algebra A T]
    (g : MvPolynomial (Fin 2) A →ₐ[A] T) :
    dualNumberAffineLineHomEquiv A T g Polynomial.X =
      (1 : A[ε]) ⊗ₜ g (MvPolynomial.X 0) + ε ⊗ₜ g (MvPolynomial.X 1) := by
  refine (Polynomial.aeval_X (R := A[ε]) _).trans ((AlgEquiv.symm_apply_eq _).2 ?_)
  ext <;> simp

/-- Conversely, the first coordinate `t₀` of the pair attached to a point `f` of the Weil
restriction of the affine line is the constant term of `f X` under `A[ε] ⊗[A] T ≃ T[ε]`. -/
@[simp]
lemma dualNumberAffineLineHomEquiv_symm_apply_X_zero (T : Type*) [CommRing T] [Algebra A T]
    (f : A[ε][X] →ₐ[A[ε]] A[ε] ⊗[A] T) :
    (dualNumberAffineLineHomEquiv A T).symm f (MvPolynomial.X 0) =
      (TauCeti.dualNumberAlgebraTensorAlgEquiv A A T
        (Algebra.TensorProduct.comm A A[ε] T (f Polynomial.X))).fst := by
  simp [dualNumberAffineLineHomEquiv]

/-- Conversely, the second coordinate `t₁` of the pair attached to a point `f` of the Weil
restriction of the affine line is the `ε`-coefficient of `f X` under `A[ε] ⊗[A] T ≃ T[ε]`. -/
@[simp]
lemma dualNumberAffineLineHomEquiv_symm_apply_X_one (T : Type*) [CommRing T] [Algebra A T]
    (f : A[ε][X] →ₐ[A[ε]] A[ε] ⊗[A] T) :
    (dualNumberAffineLineHomEquiv A T).symm f (MvPolynomial.X 1) =
      (TauCeti.dualNumberAlgebraTensorAlgEquiv A A T
        (Algebra.TensorProduct.comm A A[ε] T (f Polynomial.X))).snd := by
  simp [dualNumberAffineLineHomEquiv]

/-- A point `t = t₀ + t₁ε` of the Weil restriction of the affine line is a unit exactly when
`t₀` is. -/
lemma isUnit_dualNumberAffineLineHomEquiv_apply_X_iff (T : Type*) [CommRing T] [Algebra A T]
    (g : MvPolynomial (Fin 2) A →ₐ[A] T) :
    IsUnit (dualNumberAffineLineHomEquiv A T g Polynomial.X) ↔
      IsUnit (g (MvPolynomial.X 0)) := by
  rw [dualNumberAffineLineHomEquiv_apply_X, ← (MulEquiv.isUnit_map
    ((Algebra.TensorProduct.comm A A[ε] T).trans
      (TauCeti.dualNumberAlgebraTensorAlgEquiv A A T)).toMulEquiv),
    TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp

variable {A} in
/-- `dualNumberAffineLineHomEquiv` is natural in the `A`-algebra `T`. -/
lemma dualNumberAffineLineHomEquiv_comp {T T' : Type*} [CommRing T] [Algebra A T]
    [CommRing T'] [Algebra A T'] (g : MvPolynomial (Fin 2) A →ₐ[A] T) (h : T →ₐ[A] T') :
    dualNumberAffineLineHomEquiv A T' (h.comp g) =
      (Algebra.TensorProduct.map (AlgHom.id A[ε] A[ε]) h).comp
        (dualNumberAffineLineHomEquiv A T g) := by
  ext : 1
  simp

/-- Along `A → A[ε]`, the Weil restriction of the affine line `𝔸¹ = h_{A[ε][X]}` is the affine
plane `𝔸² = h_{A[X₀, X₁]}`, writing `t = t₀ + t₁ε`. -/
noncomputable def weilRestrictionDualNumberAffineLineIso :
    weilRestriction A A[ε] (yoneda.obj (op (CommAlgCat.of A[ε] A[ε][X]))) ≅
      yoneda.obj (op (CommAlgCat.of A (MvPolynomial (Fin 2) A))) :=
  (weilRestrictionRepresentableByOfHomEquiv (fun T => dualNumberAffineLineHomEquiv A T)
    fun g h => dualNumberAffineLineHomEquiv_comp g h.hom).toIso.symm

/-- The forward map of `weilRestrictionDualNumberAffineLineIso` is the inverse of
`dualNumberAffineLineHomEquiv`. -/
@[simp]
lemma weilRestrictionDualNumberAffineLineIso_hom_app (T : (CommAlgCat.{u} A)ᵒᵖ)
    (f : (weilRestriction A A[ε] (yoneda.obj (op (CommAlgCat.of A[ε] A[ε][X])))).obj (op T)) :
    ((weilRestrictionDualNumberAffineLineIso A).hom.app (op T) f).unop.hom =
      (dualNumberAffineLineHomEquiv A T.unop).symm f.unop.hom :=
  (rfl)

/-- The inverse map of `weilRestrictionDualNumberAffineLineIso` is
`dualNumberAffineLineHomEquiv`. -/
@[simp]
lemma weilRestrictionDualNumberAffineLineIso_inv_app (T : (CommAlgCat.{u} A)ᵒᵖ)
    (g : T ⟶ op (CommAlgCat.of A (MvPolynomial (Fin 2) A))) :
    ((weilRestrictionDualNumberAffineLineIso A).inv.app (op T) g).unop.hom =
      dualNumberAffineLineHomEquiv A T.unop g.unop.hom :=
  (rfl)

end DualNumber

end TauCeti.FunctorOfPoints

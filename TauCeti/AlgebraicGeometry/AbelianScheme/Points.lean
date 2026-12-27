/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Product
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Abelian schemes as presheaves of groups of points

An abelian scheme `A` over `S` determines the presheaf of groups `T ↦ A(T) = Hom_S(T, A)` on
`S`-schemes, written additively, and a homomorphism of abelian schemes acts on points by
postcomposition. This gives a fully faithful functor `yonedaAddGrp` from abelian schemes over `S`
to presheaves of additive groups on `S`-schemes, so an abelian scheme is determined up to unique
isomorphism by its presheaf of points.

The presheaf `T ↦ A(T)ⁿ` of `n`-tuples of points is represented by the `n`-fold fibre power `Aⁿ`
of `A`, built from `A` and the identity abelian scheme `S` by iterated products: a point of `Aⁿ`
goes to the tuple of its projections (`powPointsIso`).

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.yonedaAddGrp`: the functor sending an abelian scheme to
  its presheaf of additive groups of points, with `yonedaAddGrpFullyFaithful` its full
  faithfulness.
* `TauCeti.AlgebraicGeometry.AbelianScheme.powPoints`: the presheaf `T ↦ A(T)ⁿ` of `n`-tuples of
  points.
* `TauCeti.AlgebraicGeometry.AbelianScheme.powPointsIso`: the points of the fibre power `Aⁿ` are
  the `n`-tuples of points of `A`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.powLift`: the point of `Aⁿ` with given projections, which
  determine it by `TauCeti.AlgebraicGeometry.AbelianScheme.pow_hom_ext`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.powPoints_mem_essImage`: the presheaf of `n`-tuples of
  points of `A` is represented by an abelian scheme, the `n`-fold fibre power of `A`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}}

/-! ### Abelian schemes as presheaves of groups -/

/-- The points of abelian schemes over `S`: an abelian scheme `A` goes to the presheaf of
additive groups `T ↦ Hom_S(T, A)` on `S`-schemes, the group of points written additively, and a
homomorphism acts by postcomposition. -/
-- Exposed so that consumers see that the values are the groups of points.
@[expose] noncomputable def yonedaAddGrp : AbelianScheme S ⥤ (Over S)ᵒᵖ ⥤ AddGrpCat.{u} :=
  toGrpFunctor ⋙ yonedaGrp ⋙ (Functor.whiskeringRight _ _ _).obj GrpCat.toAddGrp

/-- The points functor `yonedaAddGrp` is fully faithful: homomorphisms of abelian schemes are the
natural additive maps between their groups of points. -/
noncomputable def yonedaAddGrpFullyFaithful : (yonedaAddGrp (S := S)).FullyFaithful :=
  (fullyFaithfulInducedFunctor _).comp
    (yonedaGrpFullyFaithful.comp
      (groupAddGroupEquivalence.fullyFaithfulFunctor.whiskeringRight _))

instance : (yonedaAddGrp (S := S)).Full := yonedaAddGrpFullyFaithful.full

instance : (yonedaAddGrp (S := S)).Faithful := yonedaAddGrpFullyFaithful.faithful

/-- The points of `A` with values in `T` form the group `Hom_S(T, A)`, written additively. -/
theorem yonedaAddGrp_obj_obj (A : AbelianScheme S) (T : (Over S)ᵒᵖ) :
    (yonedaAddGrp.obj A).obj T = AddGrpCat.of (Additive (T.unop ⟶ A.toOver)) :=
  (rfl)

/-- A morphism of `S`-schemes acts on points by precomposition. -/
@[simp]
theorem toMul_yonedaAddGrp_obj_map_apply (A : AbelianScheme S) {T T' : (Over S)ᵒᵖ} (f : T ⟶ T')
    (x : (yonedaAddGrp.obj A).obj T) :
    Additive.toMul ((yonedaAddGrp.obj A).map f x) = f.unop ≫ Additive.toMul x :=
  (rfl)

/-- A homomorphism of abelian schemes acts on points by postcomposition. -/
@[simp]
theorem toMul_yonedaAddGrp_map_app_apply {A B : AbelianScheme S} (φ : A ⟶ B) (T : (Over S)ᵒᵖ)
    (x : (yonedaAddGrp.obj A).obj T) :
    Additive.toMul ((yonedaAddGrp.map φ).app T x) = Additive.toMul x ≫ toOverHom φ :=
  (rfl)

/-! ### Tuples of points -/

/-- The presheaf of `n`-tuples of points of `A`, `T ↦ Hom_S(T, A)ⁿ`, on which a morphism of
`S`-schemes acts entrywise by precomposition. -/
-- Exposed so that consumers see that the values are the groups of `n`-tuples of points.
@[expose] noncomputable def powPoints (A : AbelianScheme S) (n : ℕ) :
    (Over S)ᵒᵖ ⥤ AddGrpCat.{u} where
  obj T := AddGrpCat.of (Fin n → (yonedaAddGrp.obj A).obj T)
  map f := AddGrpCat.ofHom (((yonedaAddGrp.obj A).map f).hom.compLeft (Fin n))

/-- The value of `powPoints A n` at `T` is the group of `n`-tuples of points with values in
`T`. -/
theorem powPoints_obj (A : AbelianScheme S) (n : ℕ) (T : (Over S)ᵒᵖ) :
    (powPoints A n).obj T = AddGrpCat.of (Fin n → (yonedaAddGrp.obj A).obj T) :=
  (rfl)

/-- A morphism of `S`-schemes acts on `n`-tuples of points entrywise. -/
@[simp]
theorem powPoints_map_apply (A : AbelianScheme S) (n : ℕ) {T T' : (Over S)ᵒᵖ}
    (f : T ⟶ T') (v : Fin n → (yonedaAddGrp.obj A).obj T) (i : Fin n) :
    ((powPoints A n).map f).hom v i = ((yonedaAddGrp.obj A).map f).hom (v i) :=
  (rfl)

/-- The points of `A ×_S B` are the `(n + 1)`-tuples of points of `A`, when those of `B` are the
`n`-tuples: the first entry is the first projection, and the others come from the second. -/
private noncomputable def powSuccAddEquiv (A B : AbelianScheme S) {n : ℕ}
    (e : yonedaAddGrp.obj B ≅ powPoints A n) (T : (Over S)ᵒᵖ) :
    (yonedaAddGrp.obj (A.prod B)).obj T ≃+ (powPoints A (n + 1)).obj T :=
  (prodPointsAddEquiv A B T.unop).trans
    (((AddEquiv.refl _).prodCongr (e.app T).addGroupIsoToAddEquiv).trans
      { Fin.consEquiv fun _ : Fin (n + 1) ↦ (yonedaAddGrp.obj A).obj T with
        map_add' := fun _ _ ↦ (Matrix.cons_add_cons _ _ _ _).symm })

/-- The identification `powSuccAddEquiv` sends a point of `A ×_S B` to the tuple whose first entry
is the first projection and whose other entries are the image under `e` of the second. -/
private theorem powSuccAddEquiv_apply (A B : AbelianScheme S) {n : ℕ}
    (e : yonedaAddGrp.obj B ≅ powPoints A n) (T : (Over S)ᵒᵖ)
    (x : (yonedaAddGrp.obj (A.prod B)).obj T) :
    powSuccAddEquiv A B e T x = Fin.cons (α := fun _ ↦ (yonedaAddGrp.obj A).obj T)
      (.ofMul (Additive.toMul x ≫ fst A.toOver B.toOver))
      ((e.hom.app T).hom (.ofMul (Additive.toMul x ≫ snd A.toOver B.toOver))) :=
  -- `powSuccAddEquiv` is a composite of `AddEquiv`s whose last factor is a structure built from
  -- `Fin.consEquiv`, so its value is `Fin.cons` of the two components of `prodPointsAddEquiv` by
  -- unfolding; `simp [powSuccAddEquiv]` does not see through that structure.
  congrArg (fun p : Additive (T.unop ⟶ A.toOver) × Additive (T.unop ⟶ B.toOver) ↦
      Fin.cons (α := fun _ ↦ (yonedaAddGrp.obj A).obj T) p.1 ((e.hom.app T).hom p.2))
    (prodPointsAddEquiv_apply A B T.unop x)

/-- The identification `powSuccAddEquiv` is natural in `T`. -/
private theorem powSuccAddEquiv_naturality (A B : AbelianScheme S) {n : ℕ}
    (e : yonedaAddGrp.obj B ≅ powPoints A n) {T T' : (Over S)ᵒᵖ} (f : T ⟶ T')
    (x : (yonedaAddGrp.obj (A.prod B)).obj T) :
    powSuccAddEquiv A B e T' (((yonedaAddGrp.obj (A.prod B)).map f).hom x) =
      ((powPoints A (n + 1)).map f).hom (powSuccAddEquiv A B e T x) := by
  rw [powSuccAddEquiv_apply, powSuccAddEquiv_apply]
  -- Both entries are compared through the precomposition action of `f` on points, which holds
  -- by associativity of composition and, for the last `n` entries, by naturality of `e`.
  -- The entries are terms of `Additive (T ⟶ A)` read in the carriers of `yonedaAddGrp`, which agree
  -- only after unfolding `yonedaAddGrp`; the goal is not type-correct at reducible transparency, so
  -- `rw`/`simp` with `Fin.cons_zero`, `Fin.cons_succ` cannot match and the branches are closed by
  -- terms checked up to that unfolding.
  refine funext (Fin.cases ?_ fun j ↦ ?_)
  · exact congrArg Additive.ofMul (Category.assoc f.unop (Additive.toMul x) (fst A.toOver B.toOver))
  · exact (congrArg (fun y ↦ (e.hom.app T').hom y j) (congrArg Additive.ofMul
      (Category.assoc f.unop (Additive.toMul x) (snd A.toOver B.toOver)))).trans <|
        congr_fun congr($(e.hom.naturality f) (.ofMul (Additive.toMul x ≫ snd A.toOver B.toOver))) j

/-- **The `n`-tuples of points of `A` are the points of the fibre power `Aⁿ`**: a point of `Aⁿ`
goes to the tuple of its projections (`toMul_powPointsIso_hom_app_apply`). -/
noncomputable def powPointsIso (A : AbelianScheme S) :
    (n : ℕ) → (yonedaAddGrp.obj (A.pow n) ≅ powPoints A n)
  | 0 =>
    -- Both presheaves have trivial values.
    have (T : (Over S)ᵒᵖ) : Subsingleton ((yonedaAddGrp.obj (A.pow 0)).obj T) :=
      inferInstanceAs (Subsingleton (Additive (T.unop ⟶ (identity S).toOver)))
    have (T : (Over S)ᵒᵖ) : Subsingleton ((powPoints A 0).obj T) :=
      inferInstanceAs (Subsingleton (Fin 0 → _))
    NatIso.ofComponents
      (fun _ ↦ AddEquiv.toAddGrpIso
        { toFun := 0, invFun := 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
          right_inv := fun _ ↦ Subsingleton.elim _ _, map_add' := fun _ _ ↦ (add_zero 0).symm })
      (fun _ ↦ AddGrpCat.ext fun _ ↦ Subsingleton.elim _ _)
  | n + 1 =>
    NatIso.ofComponents (fun T ↦ (powSuccAddEquiv A (A.pow n) (powPointsIso A n) T).toAddGrpIso)
      fun f ↦ AddGrpCat.ext (powSuccAddEquiv_naturality A (A.pow n) (powPointsIso A n) f)

/-- The `i`-th entry of the tuple attached to a point of `Aⁿ` is its `i`-th projection. -/
@[simp]
theorem toMul_powPointsIso_hom_app_apply (A : AbelianScheme S) {n : ℕ} (T : (Over S)ᵒᵖ)
    (x : (yonedaAddGrp.obj (A.pow n)).obj T) (i : Fin n) :
    Additive.toMul (((powPointsIso A n).hom.app T).hom x i) =
      Additive.toMul x ≫ toOverHom (A.powProj i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    -- The entries of `powSuccAddEquiv` are terms of `Additive (T ⟶ A)` read in the carriers of
    -- `yonedaAddGrp`, so the goals are not type-correct at reducible transparency and `rw` cannot
    -- act on them; the entries are compared by terms.
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (congrArg Additive.toMul
        (congr_fun (powSuccAddEquiv_apply A (A.pow n) (powPointsIso A n) T x) 0)).trans
          (congrArg (Additive.toMul x ≫ ·) (toOverHom_powProj_zero A n).symm)
    · exact (congrArg Additive.toMul
        (congr_fun (powSuccAddEquiv_apply A (A.pow n) (powPointsIso A n) T x) j.succ)).trans
          ((ih (.ofMul (Additive.toMul x ≫ snd A.toOver (A.pow n).toOver)) j).trans
            ((Category.assoc _ _ _).trans
              (congrArg (Additive.toMul x ≫ ·) (toOverHom_powProj_succ A j).symm)))

section PowLift

variable {A : AbelianScheme S} {n : ℕ}

/-- Points of `Aⁿ` are determined by their projections. -/
theorem pow_hom_ext {T : Over S} {x y : T ⟶ (A.pow n).toOver}
    (h : ∀ i, x ≫ toOverHom (A.powProj i) = y ≫ toOverHom (A.powProj i)) : x = y := by
  refine Additive.ofMul.injective (((powPointsIso A n).app (op T)).addGroupIsoToAddEquiv.injective
    (funext fun i ↦ Additive.toMul.injective ?_))
  exact (toMul_powPointsIso_hom_app_apply A (op T) (.ofMul x) i).trans
    ((h i).trans (toMul_powPointsIso_hom_app_apply A (op T) (.ofMul y) i).symm)

/-- The point of `Aⁿ` with the given `n` projections. -/
noncomputable def powLift {T : Over S} (x : Fin n → (T ⟶ A.toOver)) : T ⟶ (A.pow n).toOver :=
  Additive.toMul (((powPointsIso A n).app (op T)).addGroupIsoToAddEquiv.symm
    fun i ↦ Additive.ofMul (x i))

@[reassoc (attr := simp)]
theorem powLift_powProj {T : Over S} (x : Fin n → (T ⟶ A.toOver)) (i : Fin n) :
    powLift x ≫ toOverHom (A.powProj i) = x i :=
  (toMul_powPointsIso_hom_app_apply A (op T) (.ofMul (powLift x)) i).symm.trans
    (congrArg Additive.toMul (congrFun
      (((powPointsIso A n).app (op T)).addGroupIsoToAddEquiv.apply_symm_apply
        fun i ↦ Additive.ofMul (x i)) i))

/-- A tuple of homomorphisms from a monoid scheme gives a homomorphism to `Aⁿ`. -/
instance isMonHom_powLift {G : Over S} [MonObj G] (x : Fin n → (G ⟶ A.toOver))
    [∀ i, IsMonHom (x i)] : IsMonHom (powLift x) :=
  (isMonHom_iff_forall_one_comp_mul_comp _).2 fun T ↦
    ⟨pow_hom_ext fun i ↦ by simp [MonObj.one_comp],
      fun y z ↦ pow_hom_ext fun i ↦ by simp [MonObj.mul_comp]⟩

/-- The powers of a commutative abelian scheme are commutative. -/
instance isCommMonObj_pow [IsCommMonObj A.toOver] : IsCommMonObj (A.pow n).toOver :=
  (isCommMonObj_iff_isMulCommutative _).2 fun T ↦ ⟨⟨fun x y ↦ pow_hom_ext fun i ↦ by
    simp [MonObj.mul_comp, mul_comm]⟩⟩

end PowLift

/-- **The `n`-tuples of points of an abelian scheme are represented by an abelian scheme**, the
`n`-fold fibre power. -/
theorem powPoints_mem_essImage (A : AbelianScheme S) (n : ℕ) :
    yonedaAddGrp.essImage (powPoints A n) :=
  ⟨A.pow n, ⟨powPointsIso A n⟩⟩

end TauCeti.AlgebraicGeometry.AbelianScheme

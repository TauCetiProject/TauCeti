/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic

/-!
# Arrows between the points of a comodule algebra

Let `H` be a bialgebra and let `A` be a commutative right `H`-comodule algebra. For commutative `H`,
the affine monoid scheme `G = Spec H` acts on `X = Spec A`. Let `S` and `T` be commutative
`A`-algebras, that is, points of `X`. A `PointHom R H A S T` is an `R`-algebra morphism `φ : S → T`
with a point `g : H → T` of `G`, such that

`φ (a) = ∑ a₀ * g (a₁)` for all `a` in `A`.

So `g` moves the point of `T` to the composite of the point of `S` with `φ`. These are the arrows of
the action category over varying rings. If `H` is a Hopf algebra, then an arrow with a bijective `φ`
is invertible, so the arrows with `φ = id` form the action groupoid. Such an arrow is a point of `G`
that moves one `T`-valued point of `X` to another one. For `S = T` with the same point
`q : A → T`, the arrows with `φ = id` are the elements of the stabilizer of `q`. An arrow with a
general endomorphism `φ` of `T` is a point `g` that moves `q` to `φ ∘ q`.

## Main definitions

* `TauCeti.ComoduleAlgebra.PointHom`: an arrow between two points.
* `TauCeti.ComoduleAlgebra.PointHom.refl`, `TauCeti.ComoduleAlgebra.PointHom.trans`: the identity
  and the composition `(φ, g) ≫ (ψ, k) = (ψ ∘ φ, k * (ψ ∘ g))`.
* `TauCeti.ComoduleAlgebra.PointHom.symm`: for a Hopf algebra `H` and a bijective `φ`, the inverse
  arrow.
* `TauCeti.ComoduleAlgebra.PointHom.universal`: the arrow from `A` to `A ⊗[R] H` given by the
  coaction.
* `TauCeti.ComoduleAlgebra.PointHom.ofAlgHom`: the arrow of a morphism of `A`-algebras, with the
  unit point of `G`. It is the change of the ring of a point, for example to a geometric point.
* `TauCeti.ComoduleAlgebra.stabilizer`: the stabilizer of a point `A → T`, a submonoid of the points
  of `H` with values in `T`, and `TauCeti.ComoduleAlgebra.PointHom.ofStabilizer`: its arrows.
* `TauCeti.ComoduleAlgebra.orbitAlgHom`: the orbit map `A → H` of a point `A → R`. It is equivariant
  by `TauCeti.ComoduleAlgebra.coact_orbitAlgHom`.

## References

* P. Deligne, *Catégories tannakiennes*, The Grothendieck Festschrift II, 1990, §1.6, for groupoids
  that act on a scheme.
-/

public section

open scoped TensorProduct
open WithConv Algebra.TensorProduct

namespace TauCeti.ComoduleAlgebra

open Comodule (coact)

variable {R H A S T U : Type*} [CommSemiring R]

section Eval

variable [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommSemiring T] [Algebra R T]

/-- The action on points is associative: `∑ (a₀₀ * g (a₀₁)) * k (a₁) = ∑ a₀ * (g * k) (a₁)`. -/
theorem productMap_productMap_comp_coact (q : A →ₐ[R] T) (g k : H →ₐ[R] T) (a : A) :
    productMap ((productMap q g).comp (coactAlgHom R H A)) k (coact (R := R) (C := H) a) =
      productMap q (toConv g * toConv k).ofConv (coact (R := R) (C := H) a) := by
  have h₁ (z : A ⊗[R] H) :
      productMap ((productMap q g).comp (coactAlgHom R H A)) k z =
        productMap q (Algebra.TensorProduct.lift g k fun _ _ ↦ .all _ _)
          (TensorProduct.assoc R A H H ((coact (R := R) (C := H)).rTensor H z)) := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a h =>
      simp only [productMap_apply_tmul, AlgHom.comp_apply, coactAlgHom_apply,
        LinearMap.rTensor_tmul]
      induction coact (R := R) (C := H) a with
      | add x y hx hy => simp only [map_add, add_mul, TensorProduct.add_tmul, hx, hy]
      | tmul a' h' => simp [mul_assoc]
  have h₂ (z : A ⊗[R] H) :
      productMap q (Algebra.TensorProduct.lift g k fun _ _ ↦ .all _ _)
          ((Coalgebra.comul (R := R) (A := H)).lTensor A z) =
        productMap q (toConv g * toConv k).ofConv z := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a h =>
      rw [LinearMap.lTensor_tmul, productMap_apply_tmul, productMap_apply_tmul,
        AlgHom.convMul_apply, ofConv_toConv, ofConv_toConv]
  rw [h₁, ← h₂]
  exact congrArg (productMap q (Algebra.TensorProduct.lift g k fun _ _ ↦ .all _ _))
    (LinearMap.congr_fun (Comodule.coassoc (R := R) (C := H) (M := A)) a)

/-- The unit of the monoid of points fixes each point: `∑ a₀ * ε (a₁) = a`. -/
theorem productMap_one_coact (q : A →ₐ[R] T) (a : A) :
    productMap q (1 : WithConv (H →ₐ[R] T)).ofConv (coact (R := R) (C := H) a) = q a := by
  have h (z : A ⊗[R] H) : productMap q (1 : WithConv (H →ₐ[R] T)).ofConv z =
      q (TensorProduct.rid R A ((Coalgebra.counit (R := R) (A := H)).lTensor A z)) := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a h =>
      have h₁ : (1 : WithConv (H →ₐ[R] T)).ofConv h = algebraMap R T (Coalgebra.counit h) :=
        AlgHom.convOne_apply h
      rw [productMap_apply_tmul, h₁, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, map_smul, Algebra.smul_def, mul_comm]
  have hc := LinearMap.congr_fun
    (Comodule.lTensor_counit_comp_coact (R := R) (C := H) (M := A)) a
  rw [LinearMap.comp_apply] at hc
  rw [h, hc]
  simp

end Eval

section Orbit

variable (H) [CommSemiring H] [Bialgebra R H] [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The **orbit map** of a point `q : A → R` of a comodule algebra: the algebra map `A → H` with
`a ↦ ∑ q (a₀) • a₁`. For commutative `A` and `H`, it is the morphism `g ↦ q · g` from `G = Spec H`
to `X = Spec A` on functions. -/
noncomputable def orbitAlgHom (q : A →ₐ[R] R) : A →ₐ[R] H :=
  (productMap ((Algebra.ofId R H).comp q) (.id R H)).comp (coactAlgHom R H A)

variable {H}

theorem orbitAlgHom_def (q : A →ₐ[R] R) : orbitAlgHom H q =
    (productMap ((Algebra.ofId R H).comp q) (.id R H)).comp (coactAlgHom R H A) :=
  (rfl)

theorem orbitAlgHom_apply (q : A →ₐ[R] R) (a : A) :
    orbitAlgHom H q a =
      productMap ((Algebra.ofId R H).comp q) (.id R H) (coact (R := R) (C := H) a) := by
  rw [orbitAlgHom_def, AlgHom.comp_apply, coactAlgHom_apply]

/-- **The orbit map is equivariant** for right translation on `H`. -/
theorem coact_orbitAlgHom (q : A →ₐ[R] R) (a : A) :
    coact (R := R) (C := H) (orbitAlgHom H q a) =
      Algebra.TensorProduct.map (orbitAlgHom H q) (.id R H) (coact (R := R) (C := H) a) := by
  rw [orbitAlgHom_def]
  let i : H →ₐ[R] H ⊗[R] H := includeLeft
  let j : H →ₐ[R] H ⊗[R] H := includeRight
  have hmul : (WithConv.toConv i * WithConv.toConv j).ofConv = Bialgebra.comulAlgHom R H := by
    ext b
    rw [AlgHom.convMul_apply]
    simp [i, j]
  have hmap (f : A →ₐ[R] H) : Algebra.TensorProduct.map f (.id R H) = productMap (i.comp f) j := by
    ext <;> simp [i, j]
  have hunit : (Bialgebra.comulAlgHom R H).comp (Algebra.ofId R H) =
      i.comp (Algebra.ofId R H) := Subsingleton.elim _ _
  -- The comultiplication after the product map of the constant map and the identity.
  have hcomul : (Bialgebra.comulAlgHom R H).comp
      (productMap ((Algebra.ofId R H).comp q) (.id R H)) =
      productMap (i.comp ((Algebra.ofId R H).comp q)) (Bialgebra.comulAlgHom R H) := by
    rw [Algebra.TensorProduct.comp_productMap, AlgHom.comp_id, ← AlgHom.comp_assoc, hunit,
      AlgHom.comp_assoc]
  -- The first inclusion after the orbit map.
  have hincl : i.comp ((productMap ((Algebra.ofId R H).comp q) (.id R H)).comp
      (coactAlgHom R H A)) =
      (productMap (i.comp ((Algebra.ofId R H).comp q)) i).comp (coactAlgHom R H A) := by
    rw [← AlgHom.comp_assoc, Algebra.TensorProduct.comp_productMap, AlgHom.comp_id]
  calc
    _ = (Bialgebra.comulAlgHom R H).comp (productMap ((Algebra.ofId R H).comp q) (.id R H))
          (coact (R := R) (C := H) a) := by
      simp only [Comodule.instSelf_coact, AlgHom.comp_apply, coactAlgHom_apply,
        Bialgebra.comulAlgHom_apply]
    _ = productMap (i.comp ((Algebra.ofId R H).comp q))
          (WithConv.toConv i * WithConv.toConv j).ofConv (coact (R := R) (C := H) a) := by
      rw [hcomul, hmul]
    _ = _ := by rw [hmap, hincl, productMap_productMap_comp_coact]

end Orbit

section Stabilizer

variable {R H A T : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A] [CommSemiring T] [Algebra R T]

variable (R H A T) in
/-- The stabilizer of the point `A → T` of a comodule algebra: the points `g` of `H` with values in
`T` such that `∑ a₀ * g (a₁) = a` in `T` for all `a` in `A`. -/
noncomputable def stabilizer [Algebra A T] [IsScalarTower R A T] :
    Submonoid (WithConv (H →ₐ[R] T)) where
  carrier := {g | ∀ a, productMap (IsScalarTower.toAlgHom R A T) g.ofConv
    (coact (R := R) (C := H) a) = algebraMap A T a}
  one_mem' a := productMap_one_coact (IsScalarTower.toAlgHom R A T) a
  mul_mem' {g k} hg hk a := by
    have h : (productMap (IsScalarTower.toAlgHom R A T) g.ofConv).comp (coactAlgHom R H A) =
        IsScalarTower.toAlgHom R A T :=
      AlgHom.ext fun b ↦ by
        rw [AlgHom.comp_apply, coactAlgHom_apply, hg b, IsScalarTower.toAlgHom_apply]
    have h' := productMap_productMap_comp_coact (IsScalarTower.toAlgHom R A T) g.ofConv k.ofConv a
    rw [h, toConv_ofConv, toConv_ofConv] at h'
    exact h'.symm.trans (hk a)

@[simp]
theorem mem_stabilizer [Algebra A T] [IsScalarTower R A T] {g : WithConv (H →ₐ[R] T)} :
    g ∈ stabilizer R H A T ↔ ∀ a, productMap (IsScalarTower.toAlgHom R A T) g.ofConv
      (coact (R := R) (C := H) a) = algebraMap A T a :=
  Iff.rfl

end Stabilizer

variable (R H A S T) in
/-- An arrow from the point `A → S` to the point `A → T` of a comodule algebra `A`: an algebra
morphism `φ : S → T` and a point `g : H → T` with `φ (a) = ∑ a₀ * g (a₁)` for all `a` in `A`. -/
@[ext]
structure PointHom [Semiring H] [Bialgebra R H] [CommSemiring A] [Algebra R A]
    [ComoduleAlgebra R H A] [CommSemiring S] [Algebra R S] [Algebra A S]
    [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T] where
  /-- The morphism of the rings of the two points. -/
  toAlgHom : S →ₐ[R] T
  /-- The `T`-valued point of `G = Spec H`. -/
  point : H →ₐ[R] T
  /-- The point of `G` moves the point of `T` to the image of the point of `S`. -/
  toAlgHom_algebraMap (a : A) : toAlgHom (algebraMap A S a) =
    productMap (IsScalarTower.toAlgHom R A T) point (coact (R := R) (C := H) a)

namespace PointHom

attribute [simp] toAlgHom_algebraMap

section Bialgebra

variable [Semiring H] [Bialgebra R H] [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommSemiring S] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
  [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
  [CommSemiring U] [Algebra R U] [Algebra A U] [IsScalarTower R A U]

variable (R H A S) in
/-- The identity arrow of a point: the identity of `S` and the unit of the monoid of points. -/
noncomputable def refl : PointHom R H A S S where
  toAlgHom := AlgHom.id R S
  point := (1 : WithConv (H →ₐ[R] S)).ofConv
  toAlgHom_algebraMap a := (productMap_one_coact (IsScalarTower.toAlgHom R A S) a).symm

@[simp]
theorem refl_toAlgHom : (refl R H A S).toAlgHom = AlgHom.id R S :=
  (rfl)

@[simp]
theorem refl_point : (refl R H A S).point = (1 : WithConv (H →ₐ[R] S)).ofConv :=
  (rfl)

/-- The composite of two arrows: `(φ, g)` followed by `(ψ, k)` is `(ψ ∘ φ, k * (ψ ∘ g))`. -/
noncomputable def trans (x : PointHom R H A S T) (y : PointHom R H A T U) : PointHom R H A S U where
  toAlgHom := y.toAlgHom.comp x.toAlgHom
  point := (toConv y.point * toConv (y.toAlgHom.comp x.point)).ofConv
  toAlgHom_algebraMap a := by
    rw [AlgHom.comp_apply, toAlgHom_algebraMap, ← productMap_productMap_comp_coact]
    have h : y.toAlgHom.comp (IsScalarTower.toAlgHom R A T) =
        (productMap (IsScalarTower.toAlgHom R A U) y.point).comp (coactAlgHom R H A) :=
      AlgHom.ext fun a ↦ by simp
    rw [← h, ← AlgHom.comp_apply]
    exact DFunLike.congr_fun (Algebra.TensorProduct.ext' fun a h ↦ by simp) _

omit [IsScalarTower R A S] in
@[simp]
theorem trans_toAlgHom (x : PointHom R H A S T) (y : PointHom R H A T U) :
    (x.trans y).toAlgHom = y.toAlgHom.comp x.toAlgHom :=
  (rfl)

omit [IsScalarTower R A S] in
@[simp]
theorem trans_point (x : PointHom R H A S T) (y : PointHom R H A T U) :
    (x.trans y).point = (toConv y.point * toConv (y.toAlgHom.comp x.point)).ofConv :=
  (rfl)

/-- The identity is a left unit for the composition of arrows. -/
@[simp]
theorem refl_trans (x : PointHom R H A S T) : (refl R H A S).trans x = x := by
  refine PointHom.ext (AlgHom.comp_id _) ?_
  have h : toConv (x.toAlgHom.comp (1 : WithConv (H →ₐ[R] S)).ofConv) = 1 := by
    rw [← AlgHom.mapValue_apply, map_one]
  rw [trans_point, refl_point, h, mul_one]

omit [IsScalarTower R A S] in
/-- The identity is a right unit for the composition of arrows. -/
@[simp]
theorem trans_refl (x : PointHom R H A S T) : x.trans (refl R H A T) = x := by
  refine PointHom.ext (AlgHom.id_comp _) ?_
  rw [trans_point, refl_point, refl_toAlgHom, AlgHom.id_comp, toConv_ofConv, one_mul]

omit [IsScalarTower R A S] in
/-- The composition of arrows is associative. -/
theorem trans_assoc {V : Type*} [CommSemiring V] [Algebra R V] [Algebra A V] [IsScalarTower R A V]
    (x : PointHom R H A S T) (y : PointHom R H A T U) (z : PointHom R H A U V) :
    (x.trans y).trans z = x.trans (y.trans z) := by
  refine PointHom.ext (AlgHom.comp_assoc _ _ _) ?_
  simp only [trans_point, trans_toAlgHom, toConv_ofConv]
  rw [AlgHom.comp_convMul_distrib, toConv_ofConv, mul_assoc, AlgHom.comp_assoc]

variable (R H) in
/-- The arrow of a morphism `ψ : S → T` of `A`-algebras, with the unit of the monoid of points. -/
noncomputable def ofAlgHom (ψ : S →ₐ[A] T) : PointHom R H A S T where
  toAlgHom := ψ.restrictScalars R
  point := (1 : WithConv (H →ₐ[R] T)).ofConv
  toAlgHom_algebraMap a := by
    rw [productMap_one_coact, AlgHom.restrictScalars_apply, ψ.commutes,
      IsScalarTower.toAlgHom_apply]

@[simp]
theorem ofAlgHom_toAlgHom (ψ : S →ₐ[A] T) : (ofAlgHom R H ψ).toAlgHom = ψ.restrictScalars R :=
  (rfl)

@[simp]
theorem ofAlgHom_point (ψ : S →ₐ[A] T) :
    (ofAlgHom R H ψ).point = (1 : WithConv (H →ₐ[R] T)).ofConv :=
  (rfl)

/-- The arrow from a point to itself that is given by an element of its stabilizer. -/
noncomputable def ofStabilizer (g : stabilizer R H A T) : PointHom R H A T T where
  toAlgHom := AlgHom.id R T
  point := g.val.ofConv
  toAlgHom_algebraMap a := (mem_stabilizer.1 g.property a).symm

@[simp]
theorem ofStabilizer_toAlgHom (g : stabilizer R H A T) :
    (ofStabilizer g).toAlgHom = AlgHom.id R T :=
  (rfl)

@[simp]
theorem ofStabilizer_point (g : stabilizer R H A T) : (ofStabilizer g).point = g.val.ofConv :=
  (rfl)

/-- The unit of the stabilizer gives the identity arrow. -/
@[simp]
theorem ofStabilizer_one : ofStabilizer (1 : stabilizer R H A T) = refl R H A T :=
  PointHom.ext rfl rfl

/-- The arrow of a product `g * k` is the arrow of `k` followed by the arrow of `g`. -/
theorem ofStabilizer_mul (g k : stabilizer R H A T) :
    ofStabilizer (g * k) = (ofStabilizer k).trans (ofStabilizer g) := by
  refine PointHom.ext (AlgHom.id_comp _).symm ?_
  rw [trans_point, ofStabilizer_toAlgHom, AlgHom.id_comp, ofStabilizer_point, ofStabilizer_point,
    ofStabilizer_point, toConv_ofConv, toConv_ofConv, Submonoid.coe_mul]

variable (R H A) in
/-- The universal arrow, from the point `id : A → A` to the point `a ↦ a ⊗ 1` of `A ⊗[R] H`. Its
algebra morphism is the coaction, and its point of `G` is `h ↦ 1 ⊗ h`. -/
noncomputable def universal {H : Type*} [CommSemiring H] [Bialgebra R H] [ComoduleAlgebra R H A] :
    PointHom R H A A (A ⊗[R] H) where
  toAlgHom := coactAlgHom R H A
  point := includeRight
  toAlgHom_algebraMap a := by
    have h : productMap (IsScalarTower.toAlgHom R A (A ⊗[R] H)) includeRight =
        AlgHom.id R (A ⊗[R] H) := Algebra.TensorProduct.ext' fun a h ↦ by simp
    simp [h]

@[simp]
theorem universal_toAlgHom {H : Type*} [CommSemiring H] [Bialgebra R H] [ComoduleAlgebra R H A] :
    (universal R A (H := H)).toAlgHom = coactAlgHom R H A :=
  (rfl)

@[simp]
theorem universal_point {H : Type*} [CommSemiring H] [Bialgebra R H] [ComoduleAlgebra R H A] :
    (universal R A (H := H)).point = includeRight :=
  (rfl)

end Bialgebra

section Hopf

variable [Semiring H] [HopfAlgebra R H] [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommSemiring S] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
  [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T]

/-- The inverse of an arrow `(φ, g)` with a bijective `φ`: it is `(φ⁻¹, φ⁻¹ ∘ g⁻¹)` for the inverse
`g⁻¹ = g ∘ antipode` of `g` in the group of points of `H`. -/
noncomputable def symm (x : PointHom R H A S T) (hx : Function.Bijective x.toAlgHom) :
    PointHom R H A T S where
  toAlgHom := (AlgEquiv.ofBijective x.toAlgHom hx).symm
  point := ((AlgEquiv.ofBijective x.toAlgHom hx).symm : T →ₐ[R] S).comp (toConv x.point)⁻¹.ofConv
  toAlgHom_algebraMap a := by
    have h : x.toAlgHom.comp (productMap (IsScalarTower.toAlgHom R A S)
        (((AlgEquiv.ofBijective x.toAlgHom hx).symm : T →ₐ[R] S).comp
          (toConv x.point)⁻¹.ofConv)) =
        productMap ((productMap (IsScalarTower.toAlgHom R A T) x.point).comp (coactAlgHom R H A))
          (toConv x.point)⁻¹.ofConv :=
      Algebra.TensorProduct.ext' fun a h ↦ by
        simp only [AlgHom.comp_apply, productMap_apply_tmul, map_mul, IsScalarTower.coe_toAlgHom',
          toAlgHom_algebraMap, coactAlgHom_apply]
        exact congrArg (_ * ·) ((AlgEquiv.ofBijective x.toAlgHom hx).apply_symm_apply _)
    refine hx.injective (((AlgEquiv.ofBijective x.toAlgHom hx).apply_symm_apply _).trans ?_)
    rw [← AlgHom.comp_apply, h, productMap_productMap_comp_coact, toConv_ofConv, mul_inv_cancel,
      productMap_one_coact, IsScalarTower.toAlgHom_apply]

@[simp]
theorem symm_toAlgHom (x : PointHom R H A S T) (hx : Function.Bijective x.toAlgHom) :
    (x.symm hx).toAlgHom = (AlgEquiv.ofBijective x.toAlgHom hx).symm :=
  (rfl)

@[simp]
theorem symm_point (x : PointHom R H A S T) (hx : Function.Bijective x.toAlgHom) :
    (x.symm hx).point = ((AlgEquiv.ofBijective x.toAlgHom hx).symm : T →ₐ[R] S).comp
      (toConv x.point)⁻¹.ofConv :=
  (rfl)

/-- An arrow followed by its inverse is the identity. -/
@[simp]
theorem trans_symm (x : PointHom R H A S T) (hx : Function.Bijective x.toAlgHom) :
    x.trans (x.symm hx) = refl R H A S := by
  refine PointHom.ext (AlgHom.ext (AlgEquiv.ofBijective x.toAlgHom hx).symm_apply_apply) ?_
  have h := map_mul (AlgHom.mapValue ((AlgEquiv.ofBijective x.toAlgHom hx).symm : T →ₐ[R] S))
    (toConv x.point)⁻¹ (toConv x.point)
  rw [inv_mul_cancel, map_one, AlgHom.mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv] at h
  exact congrArg ofConv h.symm

/-- The inverse of an arrow followed by the arrow is the identity. -/
@[simp]
theorem symm_trans (x : PointHom R H A S T) (hx : Function.Bijective x.toAlgHom) :
    (x.symm hx).trans x = refl R H A T := by
  refine PointHom.ext (AlgHom.ext (AlgEquiv.ofBijective x.toAlgHom hx).apply_symm_apply) ?_
  have h : x.toAlgHom.comp (((AlgEquiv.ofBijective x.toAlgHom hx).symm : T →ₐ[R] S).comp
      (toConv x.point)⁻¹.ofConv) = (toConv x.point)⁻¹.ofConv :=
    AlgHom.ext fun h ↦ (AlgEquiv.ofBijective x.toAlgHom hx).apply_symm_apply _
  rw [trans_point, symm_point, h, toConv_ofConv, mul_inv_cancel, refl_point]

end Hopf

end PointHom

end TauCeti.ComoduleAlgebra

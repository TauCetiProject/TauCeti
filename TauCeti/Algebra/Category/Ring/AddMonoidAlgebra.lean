/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Monoid algebras, polynomials and Laurent polynomials as functors on rings

For an additive monoid `M`, the monoid algebra `R[M]` is functorial in the ring `R`, which need not
be commutative, and in `M`. For `M = ℕ` and `M = ℤ` it is the ring of polynomials `R[X]` and the
ring of Laurent polynomials `R[T;T⁻¹]`. The inclusion of the constants and the two charts `X ↦ T`
and `X ↦ T⁻¹` are natural maps

`R → R[X] ⇉ R[T;T⁻¹]`.

Two monoid algebra extensions can be exchanged: `R[M][N] ≅ R[N][M]`. This is natural in `R` and in
the inner monoid `M`, and compatible with the inclusions of the constants. So adjoining a central
variable commutes with the formation of monoid algebras, compatibly with the maps above.

## Main definitions

* `RingCat.addMonoidAlgebraFunctor M`: the functor `R ↦ R[M]`.
* `RingCat.addMonoidAlgebraMap g`: the natural map `R[M] → R[N]` of a homomorphism `g : M →+ N`.
* `RingCat.addMonoidAlgebraC M`: the inclusion `R → R[M]` of the constants.
* `RingCat.addMonoidAlgebraComm M N`: the natural isomorphism `R[M][N] ≅ R[N][M]`.
* `RingCat.polynomialFunctor`, `RingCat.laurentPolynomialFunctor`: the functors `R ↦ R[X]` and
  `R ↦ R[T;T⁻¹]`.
* `RingCat.polynomialConstantCoeff`: the evaluation `R[X] → R` at zero.
* `RingCat.polynomialToLaurent`, `RingCat.polynomialToLaurentInv`: the natural maps
  `R[X] → R[T;T⁻¹]` with `X ↦ T` and `X ↦ T⁻¹`.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace RingCat

/-! ### Monoid algebras -/

section AddMonoidAlgebra

variable (M N : Type) [AddMonoid M] [AddMonoid N]

/-- The functor `R ↦ R[M]` on rings, for an additive monoid `M`. Here `M` is in `Type`, so that
`R[M]` is in the universe of `R` and the functor can be iterated. -/
-- The body is exposed because elements of its value at `R` are elements of `R[M]` only after
-- unfolding.
@[expose, simps -isSimp map]
def addMonoidAlgebraFunctor : RingCat.{u} ⥤ RingCat.{u} where
  obj R := .of (AddMonoidAlgebra R M)
  map f := ofHom (AddMonoidAlgebra.mapRingHom M f.hom)

-- This is stated apart from `simps`, and proved by `rfl`, so that `simp` can use it in the source
-- and the target of a morphism.
/-- The value of `addMonoidAlgebraFunctor M` at `R` is `R[M]`. -/
theorem addMonoidAlgebraFunctor_obj (R : RingCat.{u}) :
    (addMonoidAlgebraFunctor M).obj R = .of (AddMonoidAlgebra R M) :=
  rfl

variable {M} in
/-- The map `R[M] → S[M]` of a ring homomorphism `f : R → S` is `f` on the coefficients. -/
@[simp]
theorem addMonoidAlgebraFunctor_map_single {R S : RingCat.{u}} (f : R ⟶ S) (m : M) (r : R) :
    (addMonoidAlgebraFunctor M).map f (AddMonoidAlgebra.single m r : AddMonoidAlgebra R M) =
      (AddMonoidAlgebra.single m (f r) : AddMonoidAlgebra S M) := by
  -- `+instances`, because the values of the functors also occur in the coercion to functions.
  simp +instances only [addMonoidAlgebraFunctor_map, addMonoidAlgebraFunctor_obj]
  simp

/-- The inclusion `R → R[M]` of the constants, as a natural transformation. -/
def addMonoidAlgebraC : 𝟭 RingCat.{u} ⟶ addMonoidAlgebraFunctor M where
  app _ := ofHom AddMonoidAlgebra.singleZeroRingHom
  naturality _ _ f := by
    ext : 1
    simp only [addMonoidAlgebraFunctor_obj, addMonoidAlgebraFunctor_map, Functor.id_obj,
      Functor.id_map, hom_comp, hom_ofHom]
    ext; simp

theorem addMonoidAlgebraC_app (R : RingCat.{u}) :
    (addMonoidAlgebraC M).app R = ofHom AddMonoidAlgebra.singleZeroRingHom :=
  (rfl)

/-- The inclusion of the constants sends `r` to the element `r` of `R[M]` supported at zero. -/
@[simp]
theorem addMonoidAlgebraC_app_apply (R : RingCat.{u}) (r : R) :
    dsimp% (addMonoidAlgebraC M).app R r =
      (AddMonoidAlgebra.single 0 r : AddMonoidAlgebra R M) := by
  -- In the statement, `dsimp%` simplifies the values of identity and composite functors, so that
  -- the left side is in simp normal form.
  simp +instances only [addMonoidAlgebraC_app, addMonoidAlgebraFunctor_obj, Functor.id_obj]
  simp

variable {M N} in
/-- The map `R[M] → R[N]` of an additive homomorphism `M → N`, as a natural transformation. -/
def addMonoidAlgebraMap (g : M →+ N) :
    addMonoidAlgebraFunctor.{u} M ⟶ addMonoidAlgebraFunctor N where
  app R := ofHom (AddMonoidAlgebra.mapDomainRingHom R g)
  naturality _ _ f := hom_ext (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom f.hom g).symm

variable {M N} in
theorem addMonoidAlgebraMap_app (g : M →+ N) (R : RingCat.{u}) :
    (addMonoidAlgebraMap g).app R = ofHom (AddMonoidAlgebra.mapDomainRingHom R g) :=
  (rfl)

variable {M N} in
/-- The map `R[M] → R[N]` of a homomorphism `g : M → N` is `g` on the exponents. -/
@[simp]
theorem addMonoidAlgebraMap_app_single (g : M →+ N) (R : RingCat.{u}) (m : M) (r : R) :
    (addMonoidAlgebraMap g).app R (AddMonoidAlgebra.single m r : AddMonoidAlgebra R M) =
      (AddMonoidAlgebra.single (g m) r : AddMonoidAlgebra R N) := by
  simp +instances only [addMonoidAlgebraMap_app, addMonoidAlgebraFunctor_obj]
  simp

/-- The identity of `M` induces the identity of `R[M]`. -/
@[simp]
theorem addMonoidAlgebraMap_id : addMonoidAlgebraMap.{u} (.id M) = 𝟙 _ := by
  ext R : 3
  simp only [addMonoidAlgebraMap_app, addMonoidAlgebraFunctor_obj, NatTrans.id_app, hom_ofHom,
    hom_id]
  rw [AddMonoidAlgebra.mapDomainRingHom_id]

variable {M N} in
/-- The map of a composite `M → N → P` is the composite `R[M] → R[N] → R[P]`. -/
@[reassoc (attr := simp)]
theorem addMonoidAlgebraMap_comp_addMonoidAlgebraMap {P : Type} [AddMonoid P] (g : M →+ N)
    (h : N →+ P) :
    addMonoidAlgebraMap.{u} g ≫ addMonoidAlgebraMap h = addMonoidAlgebraMap (h.comp g) := by
  ext R : 3
  simp only [NatTrans.comp_app, addMonoidAlgebraMap_app, addMonoidAlgebraFunctor_obj, hom_comp,
    hom_ofHom]
  rw [AddMonoidAlgebra.mapDomainRingHom_comp]

variable {M N} in
/-- The map `R[M] → R[N]` of a homomorphism `M → N` fixes the constants. -/
@[reassoc (attr := simp)]
theorem addMonoidAlgebraC_comp_addMonoidAlgebraMap (g : M →+ N) :
    addMonoidAlgebraC.{u} M ≫ addMonoidAlgebraMap g = addMonoidAlgebraC N := by
  ext R : 3
  simp only [NatTrans.comp_app, addMonoidAlgebraC_app, addMonoidAlgebraMap_app, Functor.id_obj,
    addMonoidAlgebraFunctor_obj, hom_comp, hom_ofHom]
  ext; simp

variable {M N} in
/-- At each ring, the map `R[M] → R[N]` of a homomorphism `M → N` fixes the constants. -/
@[reassoc (attr := simp)]
theorem addMonoidAlgebraC_app_comp_addMonoidAlgebraMap_app (g : M →+ N) (R : RingCat.{u}) :
    dsimp% (addMonoidAlgebraC M).app R ≫ (addMonoidAlgebraMap g).app R =
      (addMonoidAlgebraC N).app R :=
  congr_app (addMonoidAlgebraC_comp_addMonoidAlgebraMap g) R

/-- The natural isomorphism `R[M][N] ≅ R[N][M]` exchanging two monoid algebra extensions. -/
def addMonoidAlgebraComm :
    addMonoidAlgebraFunctor.{u} M ⋙ addMonoidAlgebraFunctor N ≅
      addMonoidAlgebraFunctor N ⋙ addMonoidAlgebraFunctor M :=
  NatIso.ofComponents
    (fun R ↦ (AddMonoidAlgebra.commRingEquiv (R := R) (M := M) (N := N)).toRingCatIso)
    fun f ↦ by
      ext : 1
      simp only [Functor.comp_obj, Functor.comp_map, addMonoidAlgebraFunctor_obj,
        addMonoidAlgebraFunctor_map, RingEquiv.toRingCatIso_hom, hom_comp, hom_ofHom]
      refine AddMonoidAlgebra.ringHom_ext' (AddMonoidAlgebra.ringHom_ext' ?_ ?_) ?_ <;>
        ext <;> simp

theorem addMonoidAlgebraComm_hom_app (R : RingCat.{u}) : (addMonoidAlgebraComm M N).hom.app R =
    ofHom (AddMonoidAlgebra.commRingEquiv (R := R) (M := M) (N := N)).toRingHom :=
  (rfl)

theorem addMonoidAlgebraComm_inv_app (R : RingCat.{u}) : (addMonoidAlgebraComm M N).inv.app R =
    ofHom (AddMonoidAlgebra.commRingEquiv (R := R) (M := M) (N := N)).symm.toRingHom :=
  (rfl)

/-- The inverse of an exchange of monoid algebra extensions is the exchange in the other order. -/
theorem addMonoidAlgebraComm_symm :
    (addMonoidAlgebraComm.{u} M N).symm = addMonoidAlgebraComm N M := by
  ext R : 3
  rw [Iso.symm_hom, addMonoidAlgebraComm_inv_app, addMonoidAlgebraComm_hom_app,
    AddMonoidAlgebra.symm_commRingEquiv]

variable {M N} in
/-- The exchange `R[M][N] ≅ R[N][M]` exchanges the two exponents. -/
@[simp]
theorem addMonoidAlgebraComm_hom_app_single_single (R : RingCat.{u}) (m : M) (n : N) (r : R) :
    dsimp% (addMonoidAlgebraComm M N).hom.app R
        (AddMonoidAlgebra.single n (AddMonoidAlgebra.single m r) :
          AddMonoidAlgebra (AddMonoidAlgebra R M) N) =
      (AddMonoidAlgebra.single m (AddMonoidAlgebra.single n r) :
        AddMonoidAlgebra (AddMonoidAlgebra R N) M) := by
  simp +instances only [addMonoidAlgebraComm_hom_app, addMonoidAlgebraFunctor_obj,
    Functor.comp_obj]
  simp

variable {M N} in
/-- The inverse of the exchange `R[M][N] ≅ R[N][M]` exchanges the two exponents. -/
@[simp]
theorem addMonoidAlgebraComm_inv_app_single_single (R : RingCat.{u}) (m : M) (n : N) (r : R) :
    dsimp% (addMonoidAlgebraComm M N).inv.app R
        (AddMonoidAlgebra.single m (AddMonoidAlgebra.single n r) :
          AddMonoidAlgebra (AddMonoidAlgebra R N) M) =
      (AddMonoidAlgebra.single n (AddMonoidAlgebra.single m r) :
        AddMonoidAlgebra (AddMonoidAlgebra R M) N) := by
  rw [← Iso.symm_hom, addMonoidAlgebraComm_symm]
  exact addMonoidAlgebraComm_hom_app_single_single R n m r

/-- Exchanging two monoid algebra extensions carries the constants of the inner extension, taken
coefficientwise, to those of the outer one: `R[M] → R[N][M] ≅ R[M][N]` is the inclusion of the
constants. -/
@[reassoc]
theorem map_addMonoidAlgebraC_app_comp_addMonoidAlgebraComm_hom_app (R : RingCat.{u}) :
    (addMonoidAlgebraFunctor M).map ((addMonoidAlgebraC N).app R) ≫
        (addMonoidAlgebraComm N M).hom.app R =
      (addMonoidAlgebraC N).app ((addMonoidAlgebraFunctor M).obj R) := by
  ext : 1
  simp only [addMonoidAlgebraC_app, addMonoidAlgebraFunctor_obj, addMonoidAlgebraFunctor_map,
    addMonoidAlgebraComm_hom_app, Functor.comp_obj, Functor.id_obj, hom_comp, hom_ofHom]
  refine AddMonoidAlgebra.ringHom_ext' ?_ ?_ <;> ext <;> simp

variable {N} in
/-- The exchange `R[N][M] ≅ R[M][N]` of two monoid algebra extensions is natural in the inner
monoid `N`. -/
@[reassoc]
theorem map_addMonoidAlgebraMap_app_comp_addMonoidAlgebraComm_hom_app {N' : Type}
    [AddMonoid N'] (g : N →+ N') (R : RingCat.{u}) :
    (addMonoidAlgebraFunctor M).map ((addMonoidAlgebraMap g).app R) ≫
        (addMonoidAlgebraComm N' M).hom.app R =
      (addMonoidAlgebraComm N M).hom.app R ≫
        (addMonoidAlgebraMap g).app ((addMonoidAlgebraFunctor M).obj R) := by
  ext : 1
  simp only [addMonoidAlgebraMap_app, addMonoidAlgebraFunctor_obj, addMonoidAlgebraFunctor_map,
    addMonoidAlgebraComm_hom_app, Functor.comp_obj, hom_comp, hom_ofHom]
  refine AddMonoidAlgebra.ringHom_ext' (AddMonoidAlgebra.ringHom_ext' ?_ ?_) ?_ <;>
    ext <;> simp

end AddMonoidAlgebra

/-! ### Polynomials and Laurent polynomials -/

/-- The functor `R ↦ R[X]` on rings. Mathlib defines `R[X]` as the monoid algebra of `ℕ`. -/
abbrev polynomialFunctor : RingCat.{u} ⥤ RingCat.{u} :=
  addMonoidAlgebraFunctor ℕ

/-- The functor `R ↦ R[T;T⁻¹]` on rings. Mathlib defines `R[T;T⁻¹]` as the monoid algebra of
`ℤ`. -/
abbrev laurentPolynomialFunctor : RingCat.{u} ⥤ RingCat.{u} :=
  addMonoidAlgebraFunctor ℤ

/-- For `M = ℕ`, the inclusion of the constants is Mathlib's map `Polynomial.C`. -/
theorem addMonoidAlgebraC_app_nat (R : RingCat.{u}) :
    (addMonoidAlgebraC ℕ).app R = ofHom Polynomial.C :=
  (rfl)

/-- Evaluation `R[X] → R` at zero, as a natural transformation. -/
def polynomialConstantCoeff : polynomialFunctor ⟶ 𝟭 RingCat.{u} where
  app _ := ofHom Polynomial.constantCoeff
  naturality _ _ f := by
    ext : 1
    simp only [addMonoidAlgebraFunctor_obj, addMonoidAlgebraFunctor_map, Functor.id_obj,
      Functor.id_map, hom_comp, hom_ofHom]
    ext <;> simp

theorem polynomialConstantCoeff_app (R : RingCat.{u}) :
    polynomialConstantCoeff.app R = ofHom Polynomial.constantCoeff :=
  (rfl)

/-- Evaluation at zero sends a polynomial to its constant coefficient. -/
@[simp]
theorem polynomialConstantCoeff_app_apply (R : RingCat.{u}) (p : Polynomial R) :
    dsimp% polynomialConstantCoeff.app R p = p.coeff 0 := by
  simp +instances only [polynomialConstantCoeff_app, addMonoidAlgebraFunctor_obj, Functor.id_obj]
  simp

/-- Evaluation at zero fixes the constants. -/
@[reassoc (attr := simp)]
theorem addMonoidAlgebraC_comp_polynomialConstantCoeff :
    addMonoidAlgebraC.{u} ℕ ≫ polynomialConstantCoeff = 𝟙 _ := by
  ext R : 3
  simp only [NatTrans.comp_app, addMonoidAlgebraC_app, polynomialConstantCoeff_app,
    addMonoidAlgebraFunctor_obj, Functor.id_obj, hom_comp, hom_ofHom, NatTrans.id_app, hom_id]
  ext; simp

/-- At each ring, evaluation at zero fixes the constants. -/
@[reassoc (attr := simp)]
theorem addMonoidAlgebraC_app_comp_polynomialConstantCoeff_app (R : RingCat.{u}) :
    dsimp% (addMonoidAlgebraC ℕ).app R ≫ polynomialConstantCoeff.app R = 𝟙 R :=
  congr_app addMonoidAlgebraC_comp_polynomialConstantCoeff R

/-- Exchanging two monoid algebra extensions carries evaluation at zero of the outer variable to
evaluation at zero in each coefficient. -/
@[reassoc]
theorem addMonoidAlgebraComm_hom_app_comp_polynomialConstantCoeff_app (M : Type) [AddMonoid M]
    (R : RingCat.{u}) :
    (addMonoidAlgebraComm ℕ M).hom.app R ≫
        polynomialConstantCoeff.app ((addMonoidAlgebraFunctor M).obj R) =
      (addMonoidAlgebraFunctor M).map (polynomialConstantCoeff.app R) := by
  ext : 1
  simp only [addMonoidAlgebraComm_hom_app, polynomialConstantCoeff_app, Functor.comp_obj,
    Functor.id_obj, addMonoidAlgebraFunctor_obj, addMonoidAlgebraFunctor_map, hom_comp, hom_ofHom]
  refine AddMonoidAlgebra.ringHom_ext' (AddMonoidAlgebra.ringHom_ext' ?_ ?_) ?_ <;>
    ext <;> simp

/-- The chart `R[X] → R[T;T⁻¹]`, `X ↦ T`, as a natural transformation. -/
abbrev polynomialToLaurent : polynomialFunctor.{u} ⟶ laurentPolynomialFunctor :=
  addMonoidAlgebraMap Int.ofNatHom

/-- At a ring `R`, the chart `X ↦ T` is Mathlib's map `Polynomial.toLaurent`. -/
theorem polynomialToLaurent_app (R : RingCat.{u}) :
    polynomialToLaurent.app R = ofHom Polynomial.toLaurent :=
  (rfl)

/-- The chart `X ↦ T` fixes the constants. -/
@[simp]
theorem polynomialToLaurent_app_C (R : RingCat.{u}) (r : R) :
    polynomialToLaurent.app R (Polynomial.C r) = LaurentPolynomial.C r := by
  simp +instances only [polynomialToLaurent_app, addMonoidAlgebraFunctor_obj]
  simp

/-- The chart `X ↦ T` sends `X` to `T`. -/
@[simp]
theorem polynomialToLaurent_app_X (R : RingCat.{u}) :
    polynomialToLaurent.app R (Polynomial.X : Polynomial R) =
      (LaurentPolynomial.T 1 : LaurentPolynomial R) := by
  simp +instances only [polynomialToLaurent_app, addMonoidAlgebraFunctor_obj]
  simp

/-- The chart `R[X] → R[T;T⁻¹]`, `X ↦ T⁻¹`, as a natural transformation. -/
abbrev polynomialToLaurentInv : polynomialFunctor.{u} ⟶ laurentPolynomialFunctor :=
  addMonoidAlgebraMap (-Int.ofNatHom)

/-- The chart `X ↦ T⁻¹` fixes the constants. -/
@[simp]
theorem polynomialToLaurentInv_app_C (R : RingCat.{u}) (r : R) :
    polynomialToLaurentInv.app R (Polynomial.C r) = LaurentPolynomial.C r := by
  simp +instances only [addMonoidAlgebraMap_app, addMonoidAlgebraFunctor_obj]
  simp [← Polynomial.monomial_zero_left, ← Polynomial.single_eq_monomial]

/-- The chart `X ↦ T⁻¹` sends `X` to `T⁻¹`. -/
@[simp]
theorem polynomialToLaurentInv_app_X (R : RingCat.{u}) :
    polynomialToLaurentInv.app R (Polynomial.X : Polynomial R) =
      (LaurentPolynomial.T (-1) : LaurentPolynomial R) := by
  simp +instances only [addMonoidAlgebraMap_app, addMonoidAlgebraFunctor_obj]
  simp [Polynomial.X_eq_single]

/-- At a commutative ring `R`, the chart `X ↦ T⁻¹` is the chart `X ↦ T` followed by Mathlib's
involution `LaurentPolynomial.invert`, which is defined only over commutative rings. -/
theorem polynomialToLaurentInv_app_of (R : Type u) [CommRing R] :
    polynomialToLaurentInv.app (.of R) =
      ofHom ((LaurentPolynomial.invert (R := R)).toRingHom.comp Polynomial.toLaurent) := by
  ext : 1
  simp only [addMonoidAlgebraMap_app, addMonoidAlgebraFunctor_obj, hom_ofHom]
  refine AddMonoidAlgebra.ringHom_ext' ?_ ?_ <;> ext <;>
    simp [Finsupp.single_apply, neg_eq_iff_eq_neg]

end RingCat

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

For an additive commutative monoid `M`, the monoid algebra `R[M]` is functorial in the ring `R`,
which need not be commutative, and in `M`. For `M = ℕ` and `M = ℤ` it is the ring of polynomials
`R[X]` and the ring of Laurent polynomials `R[T;T⁻¹]`. The inclusion of the constants and the two
charts `X ↦ T` and `X ↦ T⁻¹` are natural maps

`R → R[X] ⇉ R[T;T⁻¹]`.

Two monoid algebra extensions can be exchanged: `R[M][N] ≅ R[N][M]`. This is natural in `R` and in
the monoids, and compatible with the inclusions of the constants. So adjoining a central variable
commutes with the formation of monoid algebras, compatibly with the maps above.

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

## Implementation notes

A morphism of `RingCat` built by `RingCat.ofHom` unfolds to its ring homomorphism. The proofs below
use `show` and `change` for this step only: they restate an equation of morphisms as one of ring
homomorphisms, which the extensionality lemmas for monoid algebras then reduce to generators.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace RingCat

/-! ### Monoid algebras -/

section AddMonoidAlgebra

variable (M N : Type) [AddCommMonoid M] [AddCommMonoid N]

/-- The functor `R ↦ R[M]` on rings, for an additive commutative monoid `M`. Here `M` is in
`Type`, so that `R[M]` is in the universe of `R` and the functor can be iterated.

The body is exposed because elements of its value at `R` are elements of `R[M]` only after
unfolding. -/
@[expose, simps -isSimp]
def addMonoidAlgebraFunctor : RingCat.{u} ⥤ RingCat.{u} where
  obj R := .of (AddMonoidAlgebra R M)
  map f := ofHom (AddMonoidAlgebra.mapRingHom M f.hom)

/-- The inclusion `R → R[M]` of the constants, as a natural transformation. -/
def addMonoidAlgebraC : 𝟭 RingCat.{u} ⟶ addMonoidAlgebraFunctor M where
  app _ := ofHom AddMonoidAlgebra.singleZeroRingHom
  naturality R S f := hom_ext <|
    show AddMonoidAlgebra.singleZeroRingHom.comp f.hom =
      (AddMonoidAlgebra.mapRingHom M f.hom).comp AddMonoidAlgebra.singleZeroRingHom by
      ext; simp

theorem addMonoidAlgebraC_app (R : RingCat.{u}) :
    (addMonoidAlgebraC M).app R = ofHom AddMonoidAlgebra.singleZeroRingHom :=
  (rfl)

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

/-- The identity of `M` induces the identity of `R[M]`. -/
@[simp]
theorem addMonoidAlgebraMap_id : addMonoidAlgebraMap.{u} (.id M) = 𝟙 _ := by
  ext R : 3
  change AddMonoidAlgebra.mapDomainRingHom R (.id M) = .id _
  exact AddMonoidAlgebra.mapDomainRingHom_id

variable {M N} in
/-- The map of a composite `M → N → P` is the composite `R[M] → R[N] → R[P]`. -/
@[reassoc (attr := simp)]
theorem addMonoidAlgebraMap_comp_addMonoidAlgebraMap {P : Type} [AddCommMonoid P] (g : M →+ N)
    (h : N →+ P) :
    addMonoidAlgebraMap.{u} g ≫ addMonoidAlgebraMap h = addMonoidAlgebraMap (h.comp g) := by
  ext R : 3
  change (AddMonoidAlgebra.mapDomainRingHom R h).comp (AddMonoidAlgebra.mapDomainRingHom R g) =
    AddMonoidAlgebra.mapDomainRingHom R (h.comp g)
  exact (AddMonoidAlgebra.mapDomainRingHom_comp h g).symm

variable {M N} in
/-- The map `R[M] → R[N]` of a homomorphism `M → N` fixes the constants. -/
@[reassoc (attr := simp)]
theorem addMonoidAlgebraC_comp_addMonoidAlgebraMap (g : M →+ N) :
    addMonoidAlgebraC.{u} M ≫ addMonoidAlgebraMap g = addMonoidAlgebraC N := by
  ext R : 3
  change (AddMonoidAlgebra.mapDomainRingHom R g).comp AddMonoidAlgebra.singleZeroRingHom =
    AddMonoidAlgebra.singleZeroRingHom
  ext; simp

/-- The natural isomorphism `R[M][N] ≅ R[N][M]` exchanging two monoid algebra extensions. -/
def addMonoidAlgebraComm :
    addMonoidAlgebraFunctor.{u} M ⋙ addMonoidAlgebraFunctor N ≅
      addMonoidAlgebraFunctor N ⋙ addMonoidAlgebraFunctor M :=
  NatIso.ofComponents
    (fun R ↦ (AddMonoidAlgebra.commRingEquiv (R := R) (M := M) (N := N)).toRingCatIso)
    fun {R S} f ↦ hom_ext <|
    show (AddMonoidAlgebra.commRingEquiv (R := S) (M := M) (N := N)).toRingHom.comp
        (AddMonoidAlgebra.mapRingHom N (AddMonoidAlgebra.mapRingHom M f.hom)) =
      (AddMonoidAlgebra.mapRingHom M (AddMonoidAlgebra.mapRingHom N f.hom)).comp
        (AddMonoidAlgebra.commRingEquiv (R := R) (M := M) (N := N)).toRingHom by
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

/-- Exchanging two monoid algebra extensions carries the constants of the inner extension, taken
coefficientwise, to those of the outer one: `R[M] → R[N][M] ≅ R[M][N]` is the inclusion of the
constants. -/
@[reassoc]
theorem map_addMonoidAlgebraC_app_comp_addMonoidAlgebraComm_hom_app (R : RingCat.{u}) :
    (addMonoidAlgebraFunctor M).map ((addMonoidAlgebraC N).app R) ≫
        (addMonoidAlgebraComm N M).hom.app R =
      (addMonoidAlgebraC N).app ((addMonoidAlgebraFunctor M).obj R) := by
  ext : 1
  change (AddMonoidAlgebra.commRingEquiv (R := R) (M := N) (N := M)).toRingHom.comp
      (AddMonoidAlgebra.mapRingHom M AddMonoidAlgebra.singleZeroRingHom) =
    AddMonoidAlgebra.singleZeroRingHom
  refine AddMonoidAlgebra.ringHom_ext' ?_ ?_ <;> ext <;> simp

variable {N} in
/-- Exchanging two monoid algebra extensions is natural in the monoids. -/
@[reassoc]
theorem map_addMonoidAlgebraMap_app_comp_addMonoidAlgebraComm_hom_app {N' : Type}
    [AddCommMonoid N'] (g : N →+ N') (R : RingCat.{u}) :
    (addMonoidAlgebraFunctor M).map ((addMonoidAlgebraMap g).app R) ≫
        (addMonoidAlgebraComm N' M).hom.app R =
      (addMonoidAlgebraComm N M).hom.app R ≫
        (addMonoidAlgebraMap g).app ((addMonoidAlgebraFunctor M).obj R) := by
  ext : 1
  change (AddMonoidAlgebra.commRingEquiv (R := R) (M := N') (N := M)).toRingHom.comp
      (AddMonoidAlgebra.mapRingHom M (AddMonoidAlgebra.mapDomainRingHom R g)) =
    (AddMonoidAlgebra.mapDomainRingHom (AddMonoidAlgebra R M) g).comp
      (AddMonoidAlgebra.commRingEquiv (R := R) (M := N) (N := M)).toRingHom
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

/-- Evaluation `R[X] → R` at zero, as a natural transformation. -/
def polynomialConstantCoeff : polynomialFunctor ⟶ 𝟭 RingCat.{u} where
  app _ := ofHom Polynomial.constantCoeff
  naturality _ _ f := hom_ext <|
    show Polynomial.constantCoeff.comp (AddMonoidAlgebra.mapRingHom ℕ f.hom) =
      f.hom.comp Polynomial.constantCoeff by ext <;> simp

theorem polynomialConstantCoeff_app (R : RingCat.{u}) :
    polynomialConstantCoeff.app R = ofHom Polynomial.constantCoeff :=
  (rfl)

/-- Evaluation at zero fixes the constants. -/
@[reassoc (attr := simp)]
theorem addMonoidAlgebraC_comp_polynomialConstantCoeff :
    addMonoidAlgebraC.{u} ℕ ≫ polynomialConstantCoeff = 𝟙 _ := by
  ext R : 3
  change Polynomial.constantCoeff.comp AddMonoidAlgebra.singleZeroRingHom = RingHom.id R
  ext; simp

/-- Exchanging two monoid algebra extensions carries evaluation at zero of the outer variable to
evaluation at zero in each coefficient. -/
@[reassoc]
theorem addMonoidAlgebraComm_hom_app_comp_polynomialConstantCoeff_app (M : Type) [AddCommMonoid M]
    (R : RingCat.{u}) :
    (addMonoidAlgebraComm ℕ M).hom.app R ≫
        polynomialConstantCoeff.app ((addMonoidAlgebraFunctor M).obj R) =
      (addMonoidAlgebraFunctor M).map (polynomialConstantCoeff.app R) := by
  ext : 1
  change Polynomial.constantCoeff.comp
      (AddMonoidAlgebra.commRingEquiv (R := R) (M := ℕ) (N := M)).toRingHom =
    AddMonoidAlgebra.mapRingHom M Polynomial.constantCoeff
  refine AddMonoidAlgebra.ringHom_ext' (AddMonoidAlgebra.ringHom_ext' ?_ ?_) ?_ <;>
    ext <;> simp

/-- The chart `R[X] → R[T;T⁻¹]`, `X ↦ T`, as a natural transformation. -/
abbrev polynomialToLaurent : polynomialFunctor.{u} ⟶ laurentPolynomialFunctor :=
  addMonoidAlgebraMap Int.ofNatHom

/-- The chart `R[X] → R[T;T⁻¹]`, `X ↦ T⁻¹`, as a natural transformation. -/
abbrev polynomialToLaurentInv : polynomialFunctor.{u} ⟶ laurentPolynomialFunctor :=
  addMonoidAlgebraMap (-Int.ofNatHom)

end RingCat

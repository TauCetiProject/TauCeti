/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
public import TauCeti.CategoryTheory.Monoidal.Preadditive
public import Mathlib.LinearAlgebra.Multilinear.Basic
import TauCeti.CategoryTheory.Linear.Int

/-!
# The integral cup product

Write `Hⁿ(X; ℤ)` for the singular cohomology of a space `X` with integral coefficients in the
convention of `TauCeti.HomologicalOrientation.evalFundamentalClass`, which pairs it with
fundamental classes: singular chains with coefficients in `ULift ℤ` and cochains with values in
`ℤ`. The singular cup product
`TopCat.singularCup` needs a diagonal of the chain coefficients and a pairing of the cochain
values. Taking the diagonal `n ↦ n (1 ⊗ 1)` of `ULift ℤ` and the multiplication of `ℤ` gives the
**integral cup product** `TopCat.integralCup : Hᵖ(X; ℤ) × H^q(X; ℤ) → Hⁿ(X; ℤ)`, `p + q = n`.

The diagonal is coassociative and cocommutative and the multiplication associative and
commutative, so the general laws of the singular cup product specialize: the integral cup product
is associative and graded commutative, `b ⌣ a = (-1)^(p q) a ⌣ b`, with unit the class
`1 ∈ H⁰(X; ℤ)` of the constant cocycle. Consequently the cup square of a class of odd degree has
order at most two, and so does the cup square `(a ⌣ c) ⌣ (a ⌣ c)` of a product whose first factor
has odd degree. Degree-one classes anticommute in iterated products,
`a ⌣ (b ⌣ c) = -(b ⌣ (a ⌣ c))`.

For degree-one classes `a₁, …, a_r ∈ H¹(X; ℤ)` the iterated cup product
`a₁ ⌣ ⋯ ⌣ a_r ∈ Hʳ(X; ℤ)` (`TopCat.integralCupProd`, nested to the right, and the unit class for
`r = 0`) is multilinear in the `aᵢ`. Since degree-one classes anticommute, an iterated product with
a repeated factor has order at most two (`TopCat.integralCupProd_add_self_eq_zero`). Such a product
in fact vanishes, since an integral degree-one class has square zero, but graded commutativity
alone gives only this weaker statement.

Integral cohomology classes are compared with the cohomology of products with spheres and
circles, which is computed with chain coefficients and cochain values the unit object `ℤ` of
`ModuleCat ℤ`, through the isomorphism of chain coefficients `ULift ℤ ≅ ℤ` and the uniqueness of
the `ℤ`-linear structure of `ModuleCat ℤ` (`CategoryTheory.Linear.subsingletonInt`): this is the
equivalence `TopCat.integralCohomologyEquiv`, natural in the space, compatible with Kronecker
pairings, and carrying the integral cup product to the cup product along the left unitor of `ℤ`.
A basis or a cup product computed with unit coefficients can thus be read in integral cohomology.

## Main definitions

* `TopCat.integralCohomology`: integral singular cohomology `Hⁿ(X; ℤ)`.
* `TopCat.integralCup`: the integral cup product `Hᵖ(X; ℤ) × H^q(X; ℤ) → Hⁿ(X; ℤ)`.
* `TopCat.integralCohomologyOne`: the unit class `1 ∈ H⁰(X; ℤ)`.
* `TopCat.integralCupProd`: the iterated cup product `a₁ ⌣ ⋯ ⌣ a_r` of degree-one classes, as a
  multilinear map `H¹(X; ℤ)ʳ → Hʳ(X; ℤ)`.
* `TauCeti.integralCoeffComul`, `TauCeti.integralCoeffMul`: the coefficient maps, the diagonal of
  `ULift ℤ` and the multiplication of `ℤ`.
* `TopCat.integralCohomologyEquiv`: `Hⁿ(X; ℤ)` is the cohomology with chain coefficients and
  cochain values the unit object `ℤ` of `ModuleCat ℤ`, the convention of the cohomology of
  products with spheres and circles, with `TopCat.integralCohomologyEquiv_naturality` its
  naturality, `TopCat.singularKronecker_integralCohomologyEquiv` its Kronecker pairings,
  `TopCat.integralCohomologyEquiv_integralCup` its cup products and
  `TopCat.integralCohomologyEquiv_integralCohomologyOne` its value on the unit class.
* `TauCeti.integralCoeffIso`: the isomorphism `ULift ℤ ≅ ℤ` of chain coefficients, through which
  the diagonal and the multiplication are the inverse left unitor and the left unitor of `ℤ`
  (`TauCeti.integralCoeffComul_comp_tensorHom`, `TauCeti.integralCoeffMul_eq_leftUnitor_hom`).
  On homology it undoes the coefficient change `TauCeti.uliftIntIso`
  (`TauCeti.singularHomologyFunctor_map_integralCoeffIso_inv_uliftIntIso_hom_apply`).

## Main results

* `TopCat.integralCup_naturality`: `f^* a ⌣ f^* b = f^* (a ⌣ b)`.
* `TopCat.integralCup_singularCohomologyChainCoefficientMap`: through `TauCeti.integralCoeffIso`,
  the integral cup product is the cup product with chain coefficients `ℤ` along the left unitor.
* `TopCat.integralCup_assoc`: `(a ⌣ b) ⌣ c = a ⌣ (b ⌣ c)`.
* `TopCat.integralCup_gradedComm`: `b ⌣ a = (-1)^(p q) a ⌣ b`.
* `TopCat.integralCup_integralCohomologyOne`: `1 ⌣ b = b`, and
  `TopCat.integralCup_integralCohomologyOne_right`: `a ⌣ 1 = a`.
* `TopCat.integralCup_self_add_self_eq_zero`: `a ⌣ a + a ⌣ a = 0` for `a` of odd degree.
* `TopCat.integralCup_integralCup_add_self_eq_zero_of_odd`:
  `(a ⌣ c) ⌣ (a ⌣ c) + (a ⌣ c) ⌣ (a ⌣ c) = 0` for `a` of odd degree.
* `TopCat.integralCup_left_anticomm`: `a ⌣ (b ⌣ c) = -(b ⌣ (a ⌣ c))` for `a`, `b` of degree
  one.
* `TopCat.integralCupProd_add_self_eq_zero`: an iterated product of degree-one classes with a
  repeated factor has order at most two.
* `TopCat.integralCohomologyEquiv_integralCup`: in unit coefficients, the integral cup product is
  the cup product along the inverse left unitor and the left unitor of `ℤ`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TauCeti

/-- The diagonal `n ↦ n (1 ⊗ 1)` of the integral chain coefficients `ULift ℤ`. -/
def integralCoeffComul : ModuleCat.of ℤ (ULift.{0} ℤ) ⟶
    ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ _ ((⟨1⟩ : ULift ℤ) ⊗ₜ (⟨1⟩ : ULift ℤ))).comp
    ULift.moduleEquiv.toLinearMap)

/-- The multiplication `ℤ ⊗ ℤ → ℤ` of the integral cochain values. -/
def integralCoeffMul : ModuleCat.of ℤ ℤ ⊗ ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom (LinearMap.mul' ℤ ℤ)

/-- The diagonal of the chain coefficients sends `n` to `n (1 ⊗ 1)`. -/
theorem integralCoeffComul_apply (n : ModuleCat.of ℤ (ULift.{0} ℤ)) :
    integralCoeffComul.hom n = n.down • ((⟨1⟩ : ULift ℤ) ⊗ₜ (⟨1⟩ : ULift ℤ)) :=
  (rfl)

/-- The multiplication of the cochain values on pure tensors. -/
theorem integralCoeffMul_apply (a b : ModuleCat.of ℤ ℤ) :
    integralCoeffMul.hom (a ⊗ₜ b) = (a * b : ℤ) :=
  (rfl)

/-- The diagonal of the chain coefficients is cocommutative. -/
theorem integralCoeffComul_comm :
    integralCoeffComul ≫ (β_ _ _).hom = integralCoeffComul := by
  ext n
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, integralCoeffComul_apply, map_smul,
    ModuleCat.MonoidalCategory.braiding_hom_apply]

/-- The diagonal `n ↦ n (1 ⊗ 1)` of the chain coefficients is the diagonal `n ↦ 1 ⊗ n`, the inverse
of the multiplication `ModuleCat.uliftTensorSelfIso` of `ULift ℤ`. -/
theorem uliftTensorSelfIso_inv_eq_integralCoeffComul :
    (ModuleCat.uliftTensorSelfIso ℤ).inv = integralCoeffComul := by
  ext n
  rw [ModuleCat.uliftTensorSelfIso_inv_apply, integralCoeffComul_apply, ← TensorProduct.tmul_smul]
  congr 1
  ext
  simp

/-- The diagonal of the chain coefficients is coassociative. -/
theorem integralCoeffComul_coassoc :
    integralCoeffComul ≫ integralCoeffComul ▷ _ ≫ (α_ _ _ _).hom =
      integralCoeffComul ≫ _ ◁ integralCoeffComul := by
  rw [← uliftTensorSelfIso_inv_eq_integralCoeffComul]
  exact ModuleCat.uliftTensorSelfIso_inv_coassoc ℤ

/-- The multiplication of the cochain values is commutative. -/
theorem integralCoeffMul_comm : (β_ _ _).hom ≫ integralCoeffMul = integralCoeffMul := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
    integralCoeffMul_apply, integralCoeffMul_apply, mul_comm]

/-- The multiplication of the cochain values is associative. -/
theorem integralCoeffMul_assoc :
    integralCoeffMul ▷ _ ≫ integralCoeffMul =
      (α_ _ _ _).hom ≫ _ ◁ integralCoeffMul ≫ integralCoeffMul := by
  refine ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c ↦ ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply]
  -- Both sides are `integralCoeffMul` on pure tensors, that is products (`integralCoeffMul_apply`).
  exact mul_assoc a b c

/-- The isomorphism `ULift ℤ ≅ ℤ` from the integral chain coefficients to the unit object `ℤ` of
`ModuleCat ℤ`, the chain coefficients of `TopCat.singularCup` along the left unitor. -/
def integralCoeffIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ 𝟙_ (ModuleCat.{0} ℤ) :=
  ULift.moduleEquiv.toModuleIso

@[simp]
theorem integralCoeffIso_hom_apply (n : ModuleCat.of ℤ (ULift.{0} ℤ)) :
    integralCoeffIso.hom n = n.down :=
  (rfl)

@[simp]
theorem integralCoeffIso_inv_apply (n : 𝟙_ (ModuleCat.{0} ℤ)) :
    integralCoeffIso.inv n = (⟨n⟩ : ULift ℤ) :=
  (rfl)

/-- The coefficient change `TauCeti.integralCoeffIso` to the unit object forgets the lift, like
`TauCeti.uliftIntIso`, the coefficient change of singular homology from `ULift ℤ` to `ℤ`. -/
theorem uliftIntIso_hom_eq_integralCoeffIso_hom : uliftIntIso.hom = integralCoeffIso.hom := by
  ext n
  rw [uliftIntIso_hom_apply, integralCoeffIso_hom_apply]

/-- On singular homology, the coefficient change `TauCeti.integralCoeffIso` back to `ULift ℤ` undoes
the coefficient change `TauCeti.uliftIntIso` from `ULift ℤ` to `ℤ`. -/
@[simp]
theorem singularHomologyFunctor_map_integralCoeffIso_inv_uliftIntIso_hom_apply
    (X : TopCat.{0}) (n : ℕ)
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
      integralCoeffIso.inv).app X).hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
          uliftIntIso.hom).app X).hom z) = z := by
  rw [uliftIntIso_hom_eq_integralCoeffIso_hom]
  exact Iso.hom_inv_id_apply
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso integralCoeffIso).app
      X) z

/-- Through `integralCoeffIso`, the diagonal `n ↦ n (1 ⊗ 1)` of `ULift ℤ` is the inverse of the left
unitor of `ℤ`. -/
theorem integralCoeffComul_comp_tensorHom :
    integralCoeffComul ≫ (integralCoeffIso.hom ⊗ₘ integralCoeffIso.hom) =
      integralCoeffIso.hom ≫ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv := by
  ext n
  simp only [ConcreteCategory.comp_apply]
  rw [integralCoeffComul_apply, map_smul, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply, integralCoeffIso_hom_apply,
    integralCoeffIso_hom_apply, ← TensorProduct.tmul_smul]
  simp

/-- The multiplication of the integral cochain values is the left unitor of `ℤ`. -/
theorem integralCoeffMul_eq_leftUnitor_hom :
    integralCoeffMul = (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  exact (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := 𝟙_ (ModuleCat.{0} ℤ)) a b).symm

end TauCeti

namespace TopCat

open TauCeti

/-- **Integral singular cohomology** `Hⁿ(X; ℤ)`, with singular chain coefficients `ULift ℤ` and
cochain values `ℤ`, as paired with fundamental classes by
`TauCeti.HomologicalOrientation.evalFundamentalClass`. -/
abbrev integralCohomology (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℤ :=
  X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ) n

variable (X : TopCat.{0})

/-- **The integral cup product** `Hᵖ(X; ℤ) × H^q(X; ℤ) → Hⁿ(X; ℤ)` for `p + q = n`: the singular
cup product along the diagonal `n ↦ n (1 ⊗ 1)` of the chain coefficients `ULift ℤ` and the
multiplication of the cochain values `ℤ`. -/
-- The type is left to elaboration: written out, instance search would equip the inner space of
-- linear maps with the `ℤ`-module structure of an additive group rather than `LinearMap.module`.
def integralCup (p q n : ℕ) (h : p + q = n) :=
  X.singularCup ℤ integralCoeffComul integralCoeffMul p q n h

/-- The integral cup product is the singular cup product along the integral coefficient maps. -/
theorem integralCup_def (p q n : ℕ) (h : p + q = n) :
    X.integralCup p q n h = X.singularCup ℤ integralCoeffComul integralCoeffMul p q n h :=
  (rfl)

/-- **Naturality of the integral cup product**: pulling back along `f : X ⟶ Y` commutes with
the cup product. -/
theorem integralCup_naturality {Y : TopCat.{0}} (f : X ⟶ Y) (p q n : ℕ) (h : p + q = n)
    (a : Y.integralCohomology p) (b : Y.integralCohomology q) :
    X.integralCup p q n h (TopCat.singularCohomologyMap f p a)
        (TopCat.singularCohomologyMap f q b) =
      TopCat.singularCohomologyMap f n (Y.integralCup p q n h a b) :=
  singularCup_naturality f ℤ integralCoeffComul integralCoeffMul p q n h a b

/-- **The integral cup product is the cup product with coefficients in `ℤ`**: through the
isomorphism `TauCeti.integralCoeffIso` of chain coefficients `ULift ℤ ≅ ℤ`, the integral cup product
is the singular cup product along the inverse left unitor and the left unitor of `ℤ`, the cup
product of Hatcher's convention. -/
theorem integralCup_singularCohomologyChainCoefficientMap (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ) q) :
    X.integralCup p q n h
        (X.singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) integralCoeffIso.hom p a)
        (X.singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) integralCoeffIso.hom q b) =
      X.singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) integralCoeffIso.hom n
        (X.singularCup ℤ (λ_ _).inv (λ_ _).hom p q n h a b) := by
  rw [integralCup_def, ← singularCup_comp_tensorHom, integralCoeffComul_comp_tensorHom,
    singularCup_precomp, integralCoeffMul_eq_leftUnitor_hom]
  -- The two sides differ only in writing the cochain values as `ModuleCat.of ℤ ℤ` or as the unit
  -- object `𝟙_ (ModuleCat ℤ)`, which Mathlib defines to be `ModuleCat.of ℤ ℤ`.
  rfl

/-- **Associativity of the integral cup product**, `(a ⌣ b) ⌣ c = a ⌣ (b ⌣ c)`. -/
theorem integralCup_assoc {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n)
    (h₂₃ : q + r = m') (h' : p + m' = n) (a : X.integralCohomology p)
    (b : X.integralCohomology q) (c : X.integralCohomology r) :
    X.integralCup m r n h (X.integralCup p q m h₁₂ a b) c =
      X.integralCup p m' n h' a (X.integralCup q r m' h₂₃ b c) :=
  X.singularCup_assoc ℤ integralCoeffComul_coassoc integralCoeffMul_assoc h₁₂ h h₂₃ h' a b c

/-- **Graded commutativity of the integral cup product**, `b ⌣ a = (-1)^(p q) a ⌣ b`. -/
theorem integralCup_gradedComm {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (a : X.integralCohomology p) (b : X.integralCohomology q) :
    X.integralCup q p n h' b a = ((-1 : ℤ) ^ (p * q)) • X.integralCup p q n h a b :=
  X.singularCup_gradedComm ℤ integralCoeffComul_comm integralCoeffMul_comm h a b

/-- The cup square of a class of odd degree has order at most two, `a ⌣ a + a ⌣ a = 0`. -/
theorem integralCup_self_add_self_eq_zero {p n : ℕ} (hp : Odd p) (h : p + p = n)
    (a : X.integralCohomology p) :
    X.integralCup p p n h a a + X.integralCup p p n h a a = 0 := by
  have hc := X.integralCup_gradedComm h h a a
  rw [(hp.mul hp).neg_one_pow] at hc
  rw [neg_one_zsmul] at hc
  nth_rw 1 [hc]
  exact neg_add_cancel _

/-- **Degree-one classes anticommute**: `a ⌣ (b ⌣ c) = -(b ⌣ (a ⌣ c))` for `a` and `b` of
degree one. -/
theorem integralCup_left_anticomm {q m n : ℕ} (hm : 1 + q = m) (hn : 1 + m = n)
    (a b : X.integralCohomology 1) (c : X.integralCohomology q) :
    X.integralCup 1 m n hn a (X.integralCup 1 q m hm b c) =
      -X.integralCup 1 m n hn b (X.integralCup 1 q m hm a c) := by
  rw [← X.integralCup_assoc rfl (by omega) hm hn, ← X.integralCup_assoc rfl (by omega) hm hn,
    X.integralCup_gradedComm rfl rfl b a]
  simp

/-- For `a` of degree one, `a ⌣ (a ⌣ c)` has order at most two. -/
theorem integralCup_integralCup_self_add_self_eq_zero {q m n : ℕ} (hm : 1 + q = m)
    (hn : 1 + m = n) (a : X.integralCohomology 1) (c : X.integralCohomology q) :
    X.integralCup 1 m n hn a (X.integralCup 1 q m hm a c) +
      X.integralCup 1 m n hn a (X.integralCup 1 q m hm a c) = 0 := by
  rw [← X.integralCup_assoc rfl (by omega) hm hn, ← LinearMap.add_apply, ← map_add,
    X.integralCup_self_add_self_eq_zero odd_one rfl, map_zero, LinearMap.zero_apply]

/-- **The cup square of a product with an odd factor has order at most two**: if `a` has odd
degree, then `(a ⌣ c) ⌣ (a ⌣ c) + (a ⌣ c) ⌣ (a ⌣ c) = 0`. -/
theorem integralCup_integralCup_add_self_eq_zero_of_odd {p q k n : ℕ} (hp : Odd p)
    (hk : p + q = k) (hn : k + k = n) (a : X.integralCohomology p) (c : X.integralCohomology q) :
    X.integralCup k k n hn (X.integralCup p q k hk a c) (X.integralCup p q k hk a c) +
      X.integralCup k k n hn (X.integralCup p q k hk a c) (X.integralCup p q k hk a c) = 0 := by
  set W := X.integralCup (p + p) (q + q) n (by omega) (X.integralCup p p (p + p) rfl a a)
    (X.integralCup q q (q + q) rfl c c)
  -- `a ⌣ a` has order at most two, hence so has `W = (a ⌣ a) ⌣ (c ⌣ c)`.
  have hW : W + W = 0 := by
    rw [← LinearMap.add_apply, ← map_add, X.integralCup_self_add_self_eq_zero hp rfl, map_zero,
      LinearMap.zero_apply]
  -- Moving the second `a` past `c` gives `(a ⌣ c) ⌣ (a ⌣ c) = ±W`.
  have key : X.integralCup k k n hn (X.integralCup p q k hk a c) (X.integralCup p q k hk a c) =
      W ∨ X.integralCup k k n hn (X.integralCup p q k hk a c) (X.integralCup p q k hk a c) =
      -W := by
    rw [X.integralCup_assoc hk hn rfl (by omega),
      ← X.integralCup_assoc (p := q) (q := p) rfl (by omega) hk rfl,
      X.integralCup_gradedComm (n := q + p) (by omega) rfl a c]
    rcases neg_one_pow_eq_or ℤ (p * q) with hε | hε <;> rw [hε] <;>
      simp only [one_zsmul, neg_one_zsmul, map_neg, LinearMap.neg_apply] <;>
      rw [X.integralCup_assoc (m := q + p) (m' := q + q) (by omega) (by omega) rfl (by omega),
        ← X.integralCup_assoc (m := p + p) (m' := q + k) rfl (by omega) (by omega) (by omega)]
    · exact .inl rfl
    · exact .inr rfl
  rcases key with h | h <;> rw [h]
  · exact hW
  · rw [← neg_add, hW, neg_zero]

/-- The unit class `1 ∈ H⁰(X; ℤ)`, the class of the constant `0`-cocycle with value `1`. -/
def integralCohomologyOne : X.integralCohomology 0 :=
  (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ)).homologyπ 0
    (X.constSingularCocycle ℤ (ModuleCat.ofHom ULift.moduleEquiv.toLinearMap))

/-- The unit class is a left unit for the integral cup product, `1 ⌣ b = b`. -/
@[simp]
theorem integralCup_integralCohomologyOne (q : ℕ) (b : X.integralCohomology q) :
    X.integralCup 0 q q (zero_add q) X.integralCohomologyOne b = b := by
  refine X.singularCup_constSingularCocycle_left ℤ (η := 𝟙 _) ?_ ?_ (zero_add q) b
  · rw [id_whiskerRight, Category.comp_id]
    ext n
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, integralCoeffComul_apply, map_smul,
      ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.leftUnitor_inv_apply, ← TensorProduct.tmul_smul]
    congr 1
    ext
    simp
  · rw [id_whiskerRight, Category.id_comp]
    refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
    rw [integralCoeffMul_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul]

/-- The unit class is a right unit for the integral cup product, `a ⌣ 1 = a`. -/
@[simp]
theorem integralCup_integralCohomologyOne_right (p : ℕ) (a : X.integralCohomology p) :
    X.integralCup p 0 p (add_zero p) a X.integralCohomologyOne = a := by
  rw [X.integralCup_gradedComm (zero_add p), zero_mul, pow_zero, one_smul,
    integralCup_integralCohomologyOne]

/-- **The iterated cup product of degree-one classes**, `(a₁, …, a_r) ↦ a₁ ⌣ (a₂ ⌣ ⋯ a_r)`, as
a multilinear map `H¹(X; ℤ)ʳ → Hʳ(X; ℤ)`; for `r = 0` it is the unit class. -/
def integralCupProd :
    (r : ℕ) → MultilinearMap (RingHom.id ℤ) (fun _ : Fin r ↦ X.integralCohomology
        1) (X.integralCohomology r)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id ℤ) _ X.integralCohomologyOne
  | r + 1 => MultilinearMap.mk'
    (fun v ↦ X.integralCup 1 r (r + 1) (by omega) (v 0) (integralCupProd r (Fin.tail v)))
    (fun v i x y ↦ by cases i using Fin.cases <;> simp [Ne.symm])
    (fun v i c x ↦ by cases i using Fin.cases <;> simp [Ne.symm])

/-- The empty iterated product is the unit class. -/
@[simp]
theorem integralCupProd_zero (v : Fin 0 → X.integralCohomology 1) :
    X.integralCupProd 0 v = X.integralCohomologyOne :=
  (rfl)

/-- The iterated product of `r + 1` classes is `v₀ ⌣ (v₁ ⌣ ⋯ ⌣ v_r)`. -/
theorem integralCupProd_succ (r : ℕ) (v : Fin (r + 1) → X.integralCohomology 1) :
    X.integralCupProd (r + 1) v =
      X.integralCup 1 r (r + 1) (by omega) (v 0) (X.integralCupProd r (Fin.tail v)) :=
  (rfl)

/-- If `a` occurs among `w₁, …, w_r`, then `a ⌣ w₁ ⌣ ⋯ ⌣ w_r` has order at most two. -/
theorem integralCup_integralCupProd_add_self_eq_zero (r : ℕ) {n : ℕ} (hn : 1 + r = n)
    (a : X.integralCohomology 1) (w : Fin r → X.integralCohomology 1) {k : Fin r}
    (hk : w k = a) :
    X.integralCup 1 r n hn a (X.integralCupProd r w) +
      X.integralCup 1 r n hn a (X.integralCupProd r w) = 0 := by
  induction r generalizing n with
  | zero => exact k.elim0
  | succ r ih =>
    rw [integralCupProd_succ]
    cases k using Fin.cases with
    | zero =>
      rw [← hk]
      exact X.integralCup_integralCup_self_add_self_eq_zero _ hn _ _
    | succ k =>
      rw [X.integralCup_left_anticomm, ← neg_add, ← map_add, ih (by omega) (Fin.tail w) hk,
        map_zero, neg_zero]

/-- **An iterated product with a repeated factor has order at most two**: if `v i = v j` for
`i ≠ j`, then `v₁ ⌣ ⋯ ⌣ v_r + v₁ ⌣ ⋯ ⌣ v_r = 0`. -/
theorem integralCupProd_add_self_eq_zero (r : ℕ) (v : Fin r → X.integralCohomology 1)
    {i j : Fin r}
    (hv : v i = v j) (hij : i ≠ j) : X.integralCupProd r v + X.integralCupProd r v = 0 := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    rw [integralCupProd_succ]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact X.integralCup_integralCupProd_add_self_eq_zero r _ _ _ hv.symm
    | succ i =>
      cases j using Fin.cases with
      | zero => exact X.integralCup_integralCupProd_add_self_eq_zero r _ _ _ hv
      | succ j =>
        rw [← map_add, ih (Fin.tail v) hv (fun h ↦ hij (congrArg Fin.succ h)), map_zero]

section UnitCoefficients

/- The cohomology of products with spheres and circles, such as
`TopCat.singularCohomologyAddCircleProdSlantEquiv`, is computed with chain coefficients and cochain
values the unit object `ℤ` of `ModuleCat ℤ`, and with the `ℤ`-linear structure
`ModuleCat.instLinear` of a category of modules; instance search would otherwise find the
structure `Linear.preadditiveIntLinear` of a preadditive category, which `integralCohomology`
carries. -/
attribute [local instance 1100] ModuleCat.instLinear

/-- **Integral cohomology with unit coefficients**: the integral singular cohomology
`Hⁿ(X; ℤ) = X.integralCohomology n`, computed from singular chains with coefficients in `ULift ℤ`,
is the cohomology with chain coefficients and cochain values the unit object `ℤ` of `ModuleCat ℤ`,
taken with the `ℤ`-linear structure of a category of modules. This is the convention of the
Künneth decompositions of products with spheres and circles, such as
`TopCat.singularCohomologyAddCircleProdSlantEquiv`. The equivalence changes the chain coefficients
along `TauCeti.integralCoeffIso` and the `ℤ`-linear structure along its uniqueness. -/
def integralCohomologyEquiv (n : ℕ) :
    X.integralCohomology n ≃ₗ[ℤ]
      X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n :=
  (eqToIso (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
      @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
        (ModuleCat.of ℤ ℤ) X n) (Subsingleton.elim _ _)) ≪≫
    (X.singularCohomologyChainCoefficientIso ℤ (𝟙_ (ModuleCat.{0} ℤ)) integralCoeffIso n).symm
    ).toLinearEquiv

/-- `TopCat.integralCohomologyEquiv` changes the `ℤ`-linear structure along its uniqueness
(`eqToHom`) and then the chain coefficients along `TauCeti.integralCoeffIso`. -/
theorem integralCohomologyEquiv_apply (n : ℕ) (a : X.integralCohomology n) :
    X.integralCohomologyEquiv n a =
      X.singularCohomologyChainCoefficientMap ℤ (𝟙_ (ModuleCat.{0} ℤ)) integralCoeffIso.inv n
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ ℤ) X n) (Subsingleton.elim Linear.preadditiveIntLinear
              ModuleCat.instLinear)) a) := by
  simp only [integralCohomologyEquiv, Iso.toLinearEquiv_apply, Iso.trans_hom, Iso.symm_hom,
    singularCohomologyChainCoefficientIso_inv, ConcreteCategory.comp_apply, eqToIso.hom]

/-- **Naturality of `TopCat.integralCohomologyEquiv`**: the comparison of integral cohomology with
the cohomology with unit coefficients commutes with the maps induced by continuous maps. -/
theorem integralCohomologyEquiv_naturality {Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (a : Y.integralCohomology n) :
    X.integralCohomologyEquiv n (@TopCat.singularCohomologyMap _ _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ Linear.preadditiveIntLinear (ModuleCat.of ℤ ℤ) X Y f
        n a) =
      TopCat.singularCohomologyMap f n (Y.integralCohomologyEquiv n a) := by
  have h₁ := singularCohomologyMap_comp_eqToHom_apply
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ ℤ) Linear.preadditiveIntLinear
    ModuleCat.instLinear (Subsingleton.elim _ _) f n a
  have h₂ := ConcreteCategory.congr_hom (singularCohomologyChainCoefficientMap_naturality f ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) integralCoeffIso.inv n)
  simp only [ConcreteCategory.comp_apply] at h₂
  simp only [integralCohomologyEquiv, Iso.toLinearEquiv_apply, Iso.trans_hom, Iso.symm_hom,
    singularCohomologyChainCoefficientIso_inv, ConcreteCategory.comp_apply, eqToIso.hom]
  rw [h₁]
  -- `h₂` writes the cochain values `ModuleCat.of ℤ ℤ` as the unit object `𝟙_ (ModuleCat ℤ)`
  exact h₂ _

/-- **Kronecker pairings through `TopCat.integralCohomologyEquiv`**: evaluating the image of an
integral class `a` on `Hₙ(X; ℤ)` is evaluating `a` after the isomorphism `Hₙ(X; ℤ) ≅ Hₙ(X; ULift ℤ)`
of coefficients. -/
theorem singularKronecker_integralCohomologyEquiv (n : ℕ) (a : X.integralCohomology n) :
    X.singularKronecker ℤ n (X.integralCohomologyEquiv n a) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
          integralCoeffIso.inv).app X ≫
        @TopCat.singularKronecker _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ ℤ) X ℤ _
          Linear.preadditiveIntLinear n a := by
  simp only [integralCohomologyEquiv, Iso.toLinearEquiv_apply, Iso.trans_hom, Iso.symm_hom,
    singularCohomologyChainCoefficientIso_inv, ConcreteCategory.comp_apply, eqToIso.hom]
  rw [singularKronecker_singularCohomologyChainCoefficientMap]
  -- the Kronecker map on the right takes cochain values in `ModuleCat.of ℤ ℤ`, which Mathlib
  -- defines to be the unit object `𝟙_ (ModuleCat ℤ)`
  exact congrArg _ (singularKronecker_eqToHom (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ ℤ)
    Linear.preadditiveIntLinear ModuleCat.instLinear (Subsingleton.elim _ _) X n a)

/-- **Cup products through `TopCat.integralCohomologyEquiv`**: the comparison of integral
cohomology with the cohomology with unit coefficients carries the integral cup product to the cup
product along the inverse left unitor and the left unitor of `ℤ`. -/
theorem integralCohomologyEquiv_integralCup (p q n : ℕ) (h : p + q = n)
    (a : X.integralCohomology p) (b : X.integralCohomology q) :
    X.integralCohomologyEquiv n (X.integralCup p q n h a b) =
      X.singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom p q n h
        (X.integralCohomologyEquiv p a) (X.integralCohomologyEquiv q b) := by
  -- Write `a` and `b` as images of classes with chain coefficients `ℤ`, where the integral cup
  -- product is the cup product along the left unitor.
  have hsurj : ∀ m (x : X.integralCohomology m), ∃ x₀, x =
      @singularCohomologyChainCoefficientMap _ _ _ _ _ _ X ℤ _ Linear.preadditiveIntLinear
        (ModuleCat.of ℤ ℤ) integralCoeffIso.hom m x₀ := by
    intro m x
    refine ⟨@singularCohomologyChainCoefficientMap _ _ _ _ _ _ X ℤ _ Linear.preadditiveIntLinear
      (ModuleCat.of ℤ ℤ) integralCoeffIso.inv m x, ?_⟩
    simpa only [singularCohomologyChainCoefficientIso_hom,
      singularCohomologyChainCoefficientIso_inv] using (Iso.inv_hom_id_apply
        (@singularCohomologyChainCoefficientIso _ _ _ _ _ _ X ℤ _ Linear.preadditiveIntLinear
          (ModuleCat.of ℤ ℤ) integralCoeffIso m) x).symm
  have hinv : ∀ m (x : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) m),
      X.singularCohomologyChainCoefficientMap ℤ (𝟙_ (ModuleCat.{0} ℤ)) integralCoeffIso.inv m
          (X.singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) integralCoeffIso.hom m x) =
        x :=
    fun m x ↦ by
      have hx := Iso.hom_inv_id_apply
        (X.singularCohomologyChainCoefficientIso ℤ (𝟙_ (ModuleCat.{0} ℤ)) integralCoeffIso m) x
      simp only [singularCohomologyChainCoefficientIso_hom,
        singularCohomologyChainCoefficientIso_inv] at hx
      -- `hx` writes the inner cochain values as the unit object `𝟙_ (ModuleCat ℤ)`, which Mathlib
      -- defines to be `ModuleCat.of ℤ ℤ`
      exact hx
  obtain ⟨a, rfl⟩ := hsurj p a
  obtain ⟨b, rfl⟩ := hsurj q b
  simp only [integralCohomologyEquiv, Iso.toLinearEquiv_apply, Iso.trans_hom, Iso.symm_hom,
    singularCohomologyChainCoefficientIso_inv, ConcreteCategory.comp_apply, eqToIso.hom]
  rw [integralCup_singularCohomologyChainCoefficientMap]
  -- Move the changes of `ℤ`-linear structure past the changes of chain coefficients, which then
  -- cancel, and past the cup product.
  have hcoeff := fun m ↦ ConcreteCategory.congr_hom
    (singularCohomologyChainCoefficientMap_comp_eqToHom X ℤ Linear.preadditiveIntLinear
      ModuleCat.instLinear (Subsingleton.elim _ _) (ModuleCat.of ℤ ℤ) integralCoeffIso.hom m)
  simp only [ConcreteCategory.comp_apply] at hcoeff
  rw [hcoeff, hcoeff, hcoeff, hinv, hinv, hinv]
  -- the cup product on the left pairs cochain values written as `ModuleCat.of ℤ ℤ`, which Mathlib
  -- defines to be the unit object `𝟙_ (ModuleCat ℤ)` of the cup product on the right
  exact singularCup_eqToHom X ℤ Linear.preadditiveIntLinear ModuleCat.instLinear
    (Subsingleton.elim _ _) _ _ p q n h _ _

/-- In unit coefficients, the unit class of integral cohomology is the unit class: both are units
for the cup product, which `TopCat.integralCohomologyEquiv` preserves. -/
@[simp]
theorem integralCohomologyEquiv_integralCohomologyOne :
    X.integralCohomologyEquiv 0 X.integralCohomologyOne = X.singularCohomologyZeroOne := by
  obtain ⟨b, hb⟩ := (X.integralCohomologyEquiv 0).surjective X.singularCohomologyZeroOne
  calc X.integralCohomologyEquiv 0 X.integralCohomologyOne
      = X.singularCup ℤ (λ_ _).inv (λ_ _).hom 0 0 0 rfl
          (X.integralCohomologyEquiv 0 X.integralCohomologyOne) X.singularCohomologyZeroOne :=
        (X.singularCup_singularCohomologyZeroOne_right _ _).symm
    _ = X.integralCohomologyEquiv 0 (X.integralCup 0 0 0 rfl X.integralCohomologyOne b) := by
        rw [integralCohomologyEquiv_integralCup, hb]
    _ = X.singularCohomologyZeroOne := by rw [integralCup_integralCohomologyOne, hb]

end UnitCoefficients

end TopCat

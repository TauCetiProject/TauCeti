/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Module.TransferInstance
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.Algebra.DualNumber.Convolution
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# The tangent space at the identity point

For a bialgebra `A` over `R`, the identity `B`-point of the functor of points is the
counit followed by the structure map — the unit of the convolution
monoid whenever the latter exists. This file packages `B` as an `A`-algebra through that point
(`Bialgebra.CounitAlgebra`), so that the derivation dictionary
`TauCeti.derivationToTrivSqZeroExtEquivLift` applies verbatim at
`DualNumber B = TrivSqZeroExt B B`: derivations of `A` at the identity point are the
dual-number points lying over the identity (the dictionary applied at `Bialgebra.CounitAlgebra`).

For `A` a Hopf algebra and `B` commutative, the dual-number points form a convolution
group, reduction of the infinitesimal part is a group homomorphism
(`dualNumberReduction`) with the section `dualNumberConstantPoint`,
and its kernel `tangentKer` is multiplicatively equivalent to
the additive monoid of derivations at the identity
(`derivationMulEquivTangentKer`); in particular the kernel is a commutative group
(the `CommGroup (tangentKer R A B)` instance).
The two coefficients of the product `(1 + ε d) * g` of a tangent point and a constant point are `g`
and `d ⋆ g` (`Derivation.fstHom_comp_tangentPoint_mul`, `Derivation.sndHom_comp_tangentPoint_mul`).

This identifies counit-valued derivations with the first-order infinitesimal kernel.
The additive wrapper of the kernel inherits its natural `B`-module structure through this
identification, and `derivationLinearEquivTangentKer` records the resulting linear equivalence.
No Lie bracket or functoriality in `B` is constructed here — first-order commutativity of the
kernel says nothing about the Lie bracket, which appears at second order.

The synonym `CounitAlgebra` is a fresh scope for the point-induced algebra structure,
as the dictionary requires; it does not install instances on `B` itself, and
`Bialgebra.CounitAlgebra.algEquivSelf` transports back to `B` as an `R`-algebra.
An algebra homomorphism between coefficient algebras transports these synonyms via
`Bialgebra.CounitAlgebra.mapAlgHom`; `Bialgebra.CounitAlgebra.map` records that this
transport is linear for the actions induced by the counit. More generally, any `R`-linear map of
coefficients is linear for these actions (`Bialgebra.CounitAlgebra.mapLinear`).

## The exterior convolution product

This file *applies* the exterior convolution product `WithConv.mulTensor` — two
convolution linear maps applied legwise on `A ⊗[R] A` and multiplied in the coefficients
— to counit-valued derivations. The product itself, together with its normalization rules
(zero, addition, scalars) and its multiplicativity for convolution, is defined generically
in `TauCeti/Algebra/Coalgebra/Convolution.lean`. Composing with the multiplication of `A` lands in
this product's image: an algebra-map point satisfies `g ∘ mul = g ⊠ g`
(`AlgHom.toConv_toLinearMap_comp_mul'`), and a counit-valued derivation satisfies the
Leibniz rule `d ∘ mul = 1 ⊠ d + d ⊠ 1` (`Derivation.toConv_coe_comp_mul'`). For commutative `B`,
read in `B` as the linear map `δ = algEquivSelf ∘ d`, the Leibniz rule is
`δ ∘ mul = 1 ⊠ δ + δ ⊠ 1` (`Derivation.toConv_algEquivSelf_comp_comp_mul'`); `d` is determined by
`δ` (`Derivation.toConv_algEquivSelf_comp_injective`), and conversely every linear map `A → B`
satisfying this identity is a counit-valued derivation (`Derivation.ofConvLeibniz`; over a
commutative semiring `B`, given also `δ 1 = 0`, `Derivation.ofConvLeibnizOfApplyOneEqZero`). This
calculus lives here, at the tangent level, because every later structure on the tangent
space — the Lie bracket and the adjoint action alike — is a composition-level
consequence of these three identities.

-/

public section

open TauCeti.Bialgebra _root_.Bialgebra _root_.Coalgebra WithConv

namespace TauCeti

section BialgebraPoint

variable (R A B : Type*) [CommSemiring R] [Semiring B] [Algebra R B]

/-- Type synonym: `B` as an `A`-algebra through the identity point of the functor of
points — the counit followed by the structure map, which is the convolution unit
whenever `B` is commutative (`toAlgHom_eq_one_ofConv`); at semiring `B` the
convolution monoid does not exist and the composite is its generalization.
Derivations of `A` valued in `Bialgebra.CounitAlgebra R A B` are the tangent vectors
at the identity. -/
-- `@[expose]` is mandated by the compiler for a type synonym carrying instances under
-- the module system (locally inferred compilation type differs from type that would
-- be inferred in other modules ... may need to be `@[expose]`d); removing it fails
-- the build. Consumers should still prefer `algEquivSelf` for transport.
@[expose]
def Bialgebra.CounitAlgebra (_R _A : Type*) (B : Type*) : Type _ := B

namespace Bialgebra.CounitAlgebra

instance : Semiring (CounitAlgebra R A B) := inferInstanceAs (Semiring B)

instance : Algebra R (CounitAlgebra R A B) := inferInstanceAs (Algebra R B)

/-- The base `R`-algebra map of the coefficient synonym agrees with that of `B` itself:
the synonym changes only the `A`-algebra structure. -/
@[simp]
lemma algebraMap_base (r : R) :
    algebraMap R (CounitAlgebra R A B) r = algebraMap R B r := rfl

/-- The canonical `R`-algebra identification of the counit-point coefficient algebra
with `B` itself. -/
def algEquivSelf : CounitAlgebra R A B ≃ₐ[R] B := AlgEquiv.refl

@[simp]
lemma algEquivSelf_apply (x : CounitAlgebra R A B) : algEquivSelf R A B x = x := by
  -- A direct `rfl` is rejected by the module system's exported-`rfl` validation (the
  -- synonym's body is involved); the `change` performs the definitional identification
  -- of `CounitAlgebra R A B` with `B` once, explicitly, and the proof term is opaque.
  change (AlgEquiv.refl (R := R) (A₁ := B)) x = x
  simp only [AlgEquiv.coe_refl]
  rfl

@[simp]
lemma algEquivSelf_symm_apply (b : B) : (algEquivSelf R A B).symm b = b := by
  -- Same documented definitional identification as in `algEquivSelf_apply`.
  change (AlgEquiv.refl (R := R) (A₁ := B)).symm b = b
  simp only [AlgEquiv.refl_symm, AlgEquiv.coe_refl]
  rfl

variable {R A B} in
/-- Reading linear maps with values in the coefficient synonym in `B` itself is multiplicative
for convolution: the identification `algEquivSelf` distributes over the convolution product of
linear maps on a coalgebra. -/
theorem _root_.WithConv.algEquivSelf_comp_convMul {C : Type*} [AddCommMonoid C] [Module R C]
    [CoalgebraStruct R C] (f g : WithConv (C →ₗ[R] CounitAlgebra R A B)) :
    (algEquivSelf R A B).toLinearMap ∘ₗ (f * g).ofConv =
      (toConv ((algEquivSelf R A B).toLinearMap ∘ₗ f.ofConv) *
        toConv ((algEquivSelf R A B).toLinearMap ∘ₗ g.ofConv)).ofConv := by
  simpa only [AlgEquiv.toAlgHom_toLinearMap] using
    LinearMap.algHom_comp_convMul_distrib (algEquivSelf R A B).toAlgHom f g

end Bialgebra.CounitAlgebra

section SynonymScalars

variable {R A B : Type*}

namespace Bialgebra.CounitAlgebra

/-- The coefficient synonym is a module over the coefficients, inherited from `B`.
Its lower priority lets `Algebra.toModule` remain canonical when the coefficient and base rings
coincide. -/
instance (priority := 100) [Semiring B] : Module B (CounitAlgebra R A B) :=
  inferInstanceAs (Module B B)

/-- Base and coefficient scalars commute on the synonym, inherited from `B`. -/
instance [CommSemiring R] [Semiring B] [Algebra R B] :
    SMulCommClass R B (CounitAlgebra R A B) :=
  inferInstanceAs (SMulCommClass R B B)

/-- Base scalars act through the coefficient algebra on the coefficient synonym. -/
instance [CommSemiring R] [Semiring B] [Algebra R B] :
    IsScalarTower R B (CounitAlgebra R A B) :=
  inferInstanceAs (IsScalarTower R B B)

/-- Coefficient scalars associate with the synonym's multiplication, inherited from
`B`. -/
instance instIsScalarTowerSemiring [Semiring B] :
    IsScalarTower B (CounitAlgebra R A B) (CounitAlgebra R A B) :=
  inferInstanceAs (IsScalarTower B B B)

end Bialgebra.CounitAlgebra

end SynonymScalars

end BialgebraPoint

section RingTarget

namespace Bialgebra.CounitAlgebra

variable {R A B : Type*}

/-- The counit-point coefficient synonym is a ring whenever `B` is. -/
instance [Ring B] : Ring (CounitAlgebra R A B) := inferInstanceAs (Ring B)

/-- The counit-point coefficient synonym is a commutative ring whenever `B` is. -/
instance [CommRing B] : CommRing (CounitAlgebra R A B) := inferInstanceAs (CommRing B)

end Bialgebra.CounitAlgebra

end RingTarget

section BialgebraPointScalar

variable (R A B : Type*) [CommSemiring R] [CommSemiring A] [Bialgebra R A]
  [Semiring B] [Algebra R B]

namespace Bialgebra.CounitAlgebra

noncomputable instance : Algebra A (CounitAlgebra R A B) :=
  ((Algebra.ofId R B).comp (counitAlgHom R A)).toRingHom.toAlgebra' fun a x => by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp,
      Function.comp_apply, counitAlgHom_apply, Algebra.ofId_apply]
    exact Algebra.commutes (counit a) x

noncomputable instance : IsScalarTower R A (CounitAlgebra R A B) :=
  IsScalarTower.of_algebraMap_eq fun r => by
    -- `change` performs the definitional unfolding of the synonym's `toAlgebra'`
    -- instance once, explicitly; the goal is then about `B` itself.
    change algebraMap R B r =
      ((Algebra.ofId R B).comp (counitAlgHom R A)) (algebraMap R A r)
    simp

/-- Scalars of the coefficient algebra commute with the bialgebra scalar action, because
the latter multiplies by a central element — the image of the counit in `B`. -/
instance : SMulCommClass B A (CounitAlgebra R A B) where
  smul_comm b a x := by
    -- The bialgebra scalar action multiplies by a central element, so it commutes
    -- with the `B`-action: move the central factor across the product.
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.commutes a (b • x), smul_mul_assoc,
      Algebra.commutes a x]

@[simp]
lemma algebraMap_apply (a : A) :
    algebraMap A (CounitAlgebra R A B) a = algebraMap R B (counit a) := by
  -- `change` performs the definitional unfolding of the synonym's `toAlgebra'`
  -- instance once, explicitly; the goal is then about `B` itself.
  change ((Algebra.ofId R B).comp (counitAlgHom R A)) a = _
  simp [Algebra.ofId_apply]

/-- The coordinate algebra acts on the coefficient ring through the counit. -/
lemma algEquivSelf_smul (a : A)
    (z : Bialgebra.CounitAlgebra R A B) :
    algEquivSelf R A B (a • z) =
      algebraMap R B (counit a) *
        algEquivSelf R A B z := by
  rw [Algebra.smul_def, map_mul, algebraMap_apply,
    algEquivSelf_apply]
  congr 1

end Bialgebra.CounitAlgebra

end BialgebraPointScalar

section DerivationCoefficients

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [Bialgebra R A]
  [Semiring B] [Algebra R B]

/-- Counit-valued derivations carry their pointwise `B`-module structure through the
coefficient type synonym. This keeps the coefficient action compatible with the base action
when the two rings coincide. -/
noncomputable instance : Module B
    (Derivation R A (Bialgebra.CounitAlgebra R A B)) := by
  letI : Algebra A B :=
    inferInstanceAs (Algebra A (Bialgebra.CounitAlgebra R A B))
  exact inferInstanceAs (Module B (Derivation R A B))

/-- Scalar multiplication of counit-valued derivations agrees with multiplication after
identifying the coefficient type synonym with the original coefficient algebra. -/
lemma algEquivSelf_derivation_smul_apply
    (b : B) (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A B ((b • d) a) =
      b * Bialgebra.CounitAlgebra.algEquivSelf R A B (d a) := by
  -- Pointwise scalar multiplication reduces to the inherited `B`-action on the
  -- coefficient synonym.
  rfl

/-- The Leibniz rule of a counit-valued derivation, read in the coefficient algebra. -/
lemma Bialgebra.CounitAlgebra.algEquivSelf_apply_mul
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a b : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A B (d (a * b)) =
      algebraMap R B (Coalgebra.counit a) * Bialgebra.CounitAlgebra.algEquivSelf R A B (d b) +
        algebraMap R B (Coalgebra.counit b) * Bialgebra.CounitAlgebra.algEquivSelf R A B (d a) := by
  simp only [d.leibniz, map_add, Bialgebra.CounitAlgebra.algEquivSelf_smul]

/-- The Leibniz rule of a counit-valued derivation with coefficients in the base ring, for the
linear functional `δ = algEquivSelf ∘ d`: `δ (a * b) = δ a * ε b + ε a * δ b`. This is the
splitting hypothesis of the contraction lemmas for tensor products and products. -/
lemma Bialgebra.CounitAlgebra.algEquivSelf_comp_apply_mul
    (d : Derivation R A (Bialgebra.CounitAlgebra R A R)) (a b : A) :
    ((Bialgebra.CounitAlgebra.algEquivSelf R A R).toLinearMap ∘ₗ d.toLinearMap) (a * b) =
      ((Bialgebra.CounitAlgebra.algEquivSelf R A R).toLinearMap ∘ₗ d.toLinearMap) a *
          Coalgebra.counit (R := R) b +
        Coalgebra.counit (R := R) a *
          ((Bialgebra.CounitAlgebra.algEquivSelf R A R).toLinearMap ∘ₗ d.toLinearMap) b := by
  simp only [LinearMap.comp_apply, Derivation.coeFn_coe, AlgEquiv.toLinearMap_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_apply_mul, Algebra.algebraMap_self, RingHom.id_apply]
  ring

end DerivationCoefficients

namespace Bialgebra.CounitAlgebra

section CounitAlgebraMapAlgHom

variable {R A B C : Type*} [CommSemiring R]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]

/-- An algebra homomorphism of coefficients, transported to the counit coefficient
algebras. -/
noncomputable def mapAlgHom (phi : B →ₐ[R] C) :
    CounitAlgebra R A B →ₐ[R] CounitAlgebra R A C :=
  (algEquivSelf R A C).symm.toAlgHom.comp (phi.comp (algEquivSelf R A B).toAlgHom)

/-- Identifying counit coefficient algebras with their coefficient rings commutes with
an algebra homomorphism of coefficients. -/
@[simp]
lemma algEquivSelf_map (phi : B →ₐ[R] C) (b : CounitAlgebra R A B) :
    algEquivSelf R A C (phi b) = phi (algEquivSelf R A B b) := by
  exact (algEquivSelf_apply R A C _).trans
    (congrArg phi (algEquivSelf_apply R A B b).symm)

/-- Transport of counit coefficient algebras acts pointwise by the original
coefficient homomorphism. -/
@[simp]
lemma mapAlgHom_apply (phi : B →ₐ[R] C) (b : CounitAlgebra R A B) :
    mapAlgHom (A := A) phi b = phi b := by
  -- This is the first application theorem for `mapAlgHom`, so there is no
  -- pointwise public lemma to rewrite with yet. Unfolding the composite through
  -- its two public equivalences exposes exactly their application lemmas.
  change (algEquivSelf R A C).symm (phi (algEquivSelf R A B b)) = phi b
  rw [algEquivSelf_apply, algEquivSelf_symm_apply]

/-- The identity coefficient homomorphism induces the identity homomorphism of
counit coefficient algebras. -/
@[simp]
lemma mapAlgHom_id :
    mapAlgHom (A := A) (AlgHom.id R B) =
      AlgHom.id R (CounitAlgebra R A B) := by
  ext b
  apply (algEquivSelf R A B).injective
  rw [mapAlgHom_apply]
  -- The two identity homomorphisms have definitionally equal carriers but
  -- distinct exported synonym types. `algEquivSelf_apply` cannot rewrite the
  -- temporarily ill-typed coercion, so cross that boundary explicitly once.
  change (AlgHom.id R B) (algEquivSelf R A B b) = algEquivSelf R A B b
  rw [AlgHom.id_apply]

/-- Homomorphisms of counit coefficient algebras preserve composition. -/
@[simp]
lemma mapAlgHom_comp {D : Type*} [Semiring D] [Algebra R D]
    (psi : C →ₐ[R] D) (phi : B →ₐ[R] C) :
    mapAlgHom (A := A) (psi.comp phi) =
      (mapAlgHom (A := A) psi).comp (mapAlgHom (A := A) phi) := by
  ext b
  apply (algEquivSelf R A D).injective
  rw [mapAlgHom_apply]
  -- As in `mapAlgHom_id`, the synonym boundary prevents further rewriting
  -- even though all remaining maps are exposed by `mapAlgHom_apply`.
  change (psi.comp phi) (algEquivSelf R A B b) =
    psi (phi (algEquivSelf R A B b))
  rw [AlgHom.comp_apply]

end CounitAlgebraMapAlgHom

section CounitAlgebraMap

variable {R A B C : Type*} [CommSemiring R] [CommSemiring A] [Bialgebra R A]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]

/-- An `R`-linear map of coefficient algebras, regarded as a linear map for the `A`-module
structures induced by the counit. The map need not be multiplicative, because `A` acts on the
coefficients through the counit, which takes values in `R`. -/
noncomputable def mapLinear (f : B →ₗ[R] C) :
    CounitAlgebra R A B →ₗ[A] CounitAlgebra R A C where
  toFun b := (algEquivSelf R A C).symm (f (algEquivSelf R A B b))
  map_add' b b' := by rw [map_add, map_add, map_add]
  map_smul' a b := by
    apply (algEquivSelf R A C).injective
    simp only [RingHom.id_apply, algEquivSelf_smul, AlgEquiv.apply_symm_apply]
    rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]

/-- The coefficient map `mapLinear f` is `f` after identifying the counit coefficient modules
with the coefficient algebras.

This is not a `simp` lemma: `CounitAlgebra.algEquivSelf_apply` already rewrites its left-hand
side, and `mapLinear_apply` is the `simp` form. -/
theorem algEquivSelf_mapLinear (f : B →ₗ[R] C) (b : CounitAlgebra R A B) :
    algEquivSelf R A C (mapLinear (A := A) f b) = f (algEquivSelf R A B b) :=
  (algEquivSelf R A C).apply_symm_apply _

/-- The coefficient map `mapLinear f` acts by `f` on the underlying coefficients. -/
@[simp]
theorem mapLinear_apply (f : B →ₗ[R] C) (b : CounitAlgebra R A B) :
    mapLinear (A := A) f b = f b := by
  -- `mapLinear` has no generated application lemma; unfolding its `toFun` field exposes `f`
  -- between the two identifications `algEquivSelf`, which act as the identity.
  change (algEquivSelf R A C).symm (f (algEquivSelf R A B b)) = f b
  rw [algEquivSelf_apply, algEquivSelf_symm_apply]

/-- The identity linear map induces the identity coefficient map. -/
@[simp]
lemma mapLinear_id :
    mapLinear (A := A) (LinearMap.id (R := R) (M := B)) =
      LinearMap.id (R := A) (M := CounitAlgebra R A B) := by
  ext b
  apply (algEquivSelf R A B).injective
  rw [algEquivSelf_mapLinear, LinearMap.id_apply, LinearMap.id_apply]

/-- Linear coefficient maps preserve composition. -/
@[simp]
lemma mapLinear_comp {D : Type*} [Semiring D] [Algebra R D]
    (g : C →ₗ[R] D) (f : B →ₗ[R] C) :
    mapLinear (A := A) (g ∘ₗ f) = mapLinear g ∘ₗ mapLinear f := by
  ext b
  apply (algEquivSelf R A D).injective
  rw [algEquivSelf_mapLinear, LinearMap.comp_apply, LinearMap.comp_apply,
    algEquivSelf_mapLinear, algEquivSelf_mapLinear]

/-- An algebra map between coefficient algebras, regarded as a linear map for the
`A`-module structures induced by the counit: the coefficient map `mapLinear` of its
underlying linear map. -/
noncomputable def map (phi : B →ₐ[R] C) :
    CounitAlgebra R A B →ₗ[A] CounitAlgebra R A C :=
  mapLinear phi.toLinearMap

/-- The coefficient map of an algebra homomorphism is that of its underlying linear map. -/
@[simp]
lemma mapLinear_toLinearMap (phi : B →ₐ[R] C) :
    mapLinear (A := A) phi.toLinearMap = map phi :=
  (rfl)

/-- The linear coefficient map has the same underlying function as the coefficient
algebra map. -/
@[simp]
lemma map_apply (phi : B →ₐ[R] C) (b : CounitAlgebra R A B) :
    map (A := A) phi b = phi b :=
  mapLinear_apply phi.toLinearMap b

/-- The identity algebra homomorphism induces the identity coefficient map. -/
@[simp]
lemma map_id :
    map (A := A) (AlgHom.id R B) =
      LinearMap.id (R := A) (M := CounitAlgebra R A B) := by
  rw [← mapLinear_toLinearMap, AlgHom.toLinearMap_id, mapLinear_id]

/-- Coefficient maps preserve composition. -/
@[simp]
lemma map_comp {D : Type*} [Semiring D] [Algebra R D]
    (psi : C →ₐ[R] D) (phi : B →ₐ[R] C) :
    map (A := A) (psi.comp phi) =
      (map (A := A) psi).comp (map (A := A) phi) := by
  rw [← mapLinear_toLinearMap, AlgHom.comp_toLinearMap, mapLinear_comp,
    mapLinear_toLinearMap, mapLinear_toLinearMap]

end CounitAlgebraMap

end Bialgebra.CounitAlgebra

section CommPointScalar

-- The synonym's carrier is `B`, so this instance is inherited from the coefficient semiring
-- alone; `R` and `A` are phantom parameters here and need no structure.
variable (R A B : Type*) [CommSemiring B]

/-- Coefficient scalars commute with multiplication in the coefficient synonym. -/
instance : SMulCommClass B (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B) :=
  inferInstanceAs (SMulCommClass B B B)

end CommPointScalar

section InclusionComponents

variable {R A C : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [CommSemiring C]
  [Algebra R C]

/-- The first component of the inclusion of a point `g` into the dual-number points is `g`. -/
lemma _root_.WithConv.fstHom_comp_mapValue_inlAlgHom (g : WithConv (A →ₐ[R] C)) :
    (TrivSqZeroExt.fstHom R C C).toLinearMap ∘ₗ
        (AlgHom.mapValue (H := A) (TrivSqZeroExt.inlAlgHom R C C) g).ofConv.toLinearMap =
      g.ofConv.toLinearMap := by
  ext x
  simp [AlgHom.mapValue_apply]

/-- The second component of the inclusion of a point into the dual-number points is `0`. -/
lemma _root_.WithConv.sndHom_comp_mapValue_inlAlgHom (g : WithConv (A →ₐ[R] C)) :
    (TrivSqZeroExt.sndHom C C).restrictScalars R ∘ₗ
        (AlgHom.mapValue (H := A) (TrivSqZeroExt.inlAlgHom R C C) g).ofConv.toLinearMap = 0 := by
  ext x
  simp [AlgHom.mapValue_apply]

end InclusionComponents

section BialgebraCommTarget

variable (R A B : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A]
  [CommSemiring B] [Algebra R B]

instance : CommSemiring (Bialgebra.CounitAlgebra R A B) :=
  inferInstanceAs (CommSemiring B)

/-- Reduction of dual-number points to their classical part, as a homomorphism of
convolution monoids: postcomposition with the infinitesimal augmentation `B[ε] → B`.
For a Hopf algebra its kernel is the tangent space at the identity. -/
noncomputable def dualNumberReduction :
    WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B)) →*
      WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B) :=
  AlgHom.mapValue (TrivSqZeroExt.fstHom R (Bialgebra.CounitAlgebra R A B)
    (Bialgebra.CounitAlgebra R A B))

/-- `dualNumberReduction` is postcomposition with the classical-part projection. -/
theorem dualNumberReduction_def :
    dualNumberReduction R A B =
      AlgHom.mapValue (TrivSqZeroExt.fstHom R (Bialgebra.CounitAlgebra R A B)
        (Bialgebra.CounitAlgebra R A B)) := by
  -- `dualNumberReduction` has no equation lemma to rewrite with; `change` spells out its
  -- definitional unfolding once, explicitly.
  change AlgHom.mapValue (TrivSqZeroExt.fstHom R (Bialgebra.CounitAlgebra R A B)
    (Bialgebra.CounitAlgebra R A B)) = _
  rfl

@[simp]
lemma dualNumberReduction_apply
    (ψ : WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B))) (x : A) :
    (dualNumberReduction R A B ψ).ofConv x =
      TrivSqZeroExt.fstHom R (Bialgebra.CounitAlgebra R A B)
        (Bialgebra.CounitAlgebra R A B) (ψ.ofConv x) := by
  simp [dualNumberReduction, AlgHom.mapValue_apply]

/-- The inclusion of the points into the dual-number points, as a homomorphism of convolution
monoids: postcomposition with `B → B[ε]`. It is a section of `dualNumberReduction`. -/
noncomputable def dualNumberConstantPoint :
    WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B) →*
      WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B)) :=
  AlgHom.mapValue (TrivSqZeroExt.inlAlgHom R (Bialgebra.CounitAlgebra R A B)
    (Bialgebra.CounitAlgebra R A B))

/-- The constant point is postcomposition with the inclusion into the dual numbers. -/
lemma dualNumberConstantPoint_def (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    dualNumberConstantPoint R A B g = AlgHom.mapValue
      (TrivSqZeroExt.inlAlgHom R (Bialgebra.CounitAlgebra R A B)
        (Bialgebra.CounitAlgebra R A B)) g := by
  unfold dualNumberConstantPoint
  rfl

/-- The constant point of `g` takes the constant values `g x`. -/
@[simp]
lemma dualNumberConstantPoint_apply (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
    (x : A) :
    (dualNumberConstantPoint R A B g).ofConv x = TrivSqZeroExt.inl (g.ofConv x) := by
  simp [dualNumberConstantPoint, AlgHom.mapValue_apply]

/-- The classical component of the constant point of `g` is `g`. -/
@[simp]
lemma fstHom_comp_dualNumberConstantPoint
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    (TrivSqZeroExt.fstHom R (Bialgebra.CounitAlgebra R A B)
        (Bialgebra.CounitAlgebra R A B)).toLinearMap ∘ₗ
      (dualNumberConstantPoint R A B g).ofConv.toLinearMap = g.ofConv.toLinearMap := by
  rw [dualNumberConstantPoint_def]
  exact WithConv.fstHom_comp_mapValue_inlAlgHom g

/-- The infinitesimal component of a constant point is `0`. -/
@[simp]
lemma sndHom_comp_dualNumberConstantPoint
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    (TrivSqZeroExt.sndHom (Bialgebra.CounitAlgebra R A B)
        (Bialgebra.CounitAlgebra R A B)).restrictScalars R ∘ₗ
      (dualNumberConstantPoint R A B g).ofConv.toLinearMap = 0 := by
  rw [dualNumberConstantPoint_def]
  exact WithConv.sndHom_comp_mapValue_inlAlgHom g

/-- The reduction of the constant point of `g` is `g`. -/
@[simp]
lemma dualNumberReduction_dualNumberConstantPoint
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    dualNumberReduction R A B (dualNumberConstantPoint R A B g) = g := by
  apply WithConv.ofConv_injective
  ext x
  simp

/-- The constant point map is a section of the reduction. -/
@[simp]
lemma dualNumberReduction_comp_dualNumberConstantPoint :
    (dualNumberReduction R A B).comp (dualNumberConstantPoint R A B) = MonoidHom.id _ :=
  MonoidHom.ext (dualNumberReduction_dualNumberConstantPoint R A B)

end BialgebraCommTarget

section BialgebraCommTargetPoint

variable (R A B : Type*) [CommSemiring R] [CommSemiring A] [Bialgebra R A]
  [CommSemiring B] [Algebra R B]

/-- Where the convolution monoid exists — commutative `B` — the identity point through
which `CounitAlgebra` is built is the convolution unit. -/
lemma Bialgebra.CounitAlgebra.toAlgHom_eq_one_ofConv :
    IsScalarTower.toAlgHom R A (Bialgebra.CounitAlgebra R A B) =
      (1 : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)).ofConv := by
  ext a
  exact (Bialgebra.CounitAlgebra.algebraMap_apply R A B a).trans
    (AlgHom.convOne_apply a).symm

end BialgebraCommTargetPoint

section Hopf

open TrivSqZeroExt WithConv _root_.Bialgebra Bialgebra.CounitAlgebra

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [HopfAlgebra R A]
  [CommSemiring B] [Algebra R B]

variable (R A B) in
/-- The tangent subgroup: dual-number points of `A` lying over the identity point, as
the kernel of the reduction inside the convolution group. Over commutative rings this
is the additive group of the tangent space at the identity of the corresponding affine
group scheme; the Lie bracket is second-order data and is not carried by this
subgroup. -/
noncomputable def tangentKer :
    Subgroup (WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B))) :=
  (dualNumberReduction R A B).ker

variable (R A B) in
/-- `tangentKer` is the kernel of the dual-number reduction. -/
theorem tangentKer_def :
    tangentKer R A B =
      ((dualNumberReduction R A B).ker :
        Subgroup (WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B)))) := by
  -- `tangentKer` has no equation lemma to rewrite with; `change` spells out its
  -- definitional unfolding once, explicitly.
  change ((dualNumberReduction R A B).ker :
    Subgroup (WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B)))) = _
  rfl

instance : (tangentKer R A B).Normal := by
  rw [tangentKer_def]
  infer_instance

/-- A point of the tangent subgroup reduces to the identity point. -/
@[simp]
theorem dualNumberReduction_tangentKer (t : tangentKer R A B) :
    dualNumberReduction R A B t.val = 1 :=
  MonoidHom.mem_ker.1 (tangentKer_def R A B ▸ t.property)

/-- The classical part of any tangent-kernel point is the identity point: pointwise, the
first component of its value at `x` is `algebraMap R _ (counit x)`. -/
@[simp]
lemma fst_apply_of_mem_tangentKer
    {ψ : WithConv (A →ₐ[R] DualNumber (CounitAlgebra R A B))}
    (h : ψ ∈ tangentKer R A B) (x : A) :
    fst (R := CounitAlgebra R A B) (ψ.ofConv x) =
      algebraMap R (Bialgebra.CounitAlgebra R A B) (counit x) := by
  rw [tangentKer, MonoidHom.mem_ker] at h
  have := congr($(h).ofConv x)
  simpa [dualNumberReduction_apply, AlgHom.convOne_apply] using this

/-- On kernel elements, convolution multiplication adds infinitesimal components: the
group law of the tangent space is addition of derivations. -/
private lemma snd_convMul_apply
    {ψ₁ ψ₂ : WithConv (A →ₐ[R] DualNumber (CounitAlgebra R A B))}
    (h₁ : ψ₁ ∈ tangentKer R A B)
    (h₂ : ψ₂ ∈ tangentKer R A B) (a : A) :
    snd (R := CounitAlgebra R A B) ((ψ₁ * ψ₂).ofConv a) =
      snd (R := CounitAlgebra R A B) (ψ₁.ofConv a) +
        snd (R := CounitAlgebra R A B) (ψ₂.ofConv a) := by
  have hfst {ψ : WithConv (A →ₐ[R] DualNumber (CounitAlgebra R A B))}
      (h : ψ ∈ tangentKer R A B) :
      (fstHom R _ _).toLinearMap ∘ₗ ψ.ofConv.toLinearMap =
        (1 : WithConv (A →ₗ[R] CounitAlgebra R A B)).ofConv := by
    ext x
    exact fst_apply_of_mem_tangentKer h x
  have hprod := WithConv.snd_comp_convMul
    (toConv ψ₁.ofConv.toLinearMap) (toConv ψ₂.ofConv.toLinearMap)
  rw [hfst h₁, hfst h₂] at hprod
  rw [← AlgHom.toLinearMap_convMul] at hprod
  simpa only [toConv_ofConv, one_mul, mul_one, ofConv_add, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, sndHom_apply,
    AlgHom.toLinearMap_apply, add_comm] using DFunLike.congr_fun hprod a

private lemma toConv_mem_ker_iff
    {ψ₀ : A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B)} :
    toConv ψ₀ ∈ tangentKer R A B ↔
      (fstHom R _ _).comp ψ₀ =
        IsScalarTower.toAlgHom R A (Bialgebra.CounitAlgebra R A B) := by
  rw [tangentKer, MonoidHom.mem_ker, dualNumberReduction_def, AlgHom.mapValue_apply,
    ofConv_toConv, toAlgHom_eq_one_ofConv, toConv_injective.eq_iff]

variable (R A B) in
/-- The group of the tangent space at the identity: the kernel of the dual-number
reduction is, additively, the derivations at the identity point. Convolution of
dual-number points over the identity corresponds to addition of derivations. -/
noncomputable def derivationMulEquivTangentKer :
    Multiplicative (Derivation R A (Bialgebra.CounitAlgebra R A B)) ≃*
      tangentKer R A B where
  toFun d := ⟨toConv
      (derivationToTrivSqZeroExtEquivLift R A (Bialgebra.CounitAlgebra R A B) d.toAdd).val,
    toConv_mem_ker_iff.mpr
      (derivationToTrivSqZeroExtEquivLift R A (Bialgebra.CounitAlgebra R A B) d.toAdd).property⟩
  invFun ψ := .ofAdd <|
    (derivationToTrivSqZeroExtEquivLift R A (Bialgebra.CounitAlgebra R A B)).symm
      ⟨ψ.val.ofConv, toConv_mem_ker_iff.mp ψ.property⟩
  left_inv d :=
    congrArg Multiplicative.ofAdd <|
      (derivationToTrivSqZeroExtEquivLift R A
        (Bialgebra.CounitAlgebra R A B)).symm_apply_apply d.toAdd
  right_inv ψ := by
    have h :=
      (derivationToTrivSqZeroExtEquivLift R A (Bialgebra.CounitAlgebra R A B)).apply_symm_apply
        ⟨ψ.val.ofConv, toConv_mem_ker_iff.mp ψ.property⟩
    rw [Subtype.ext_iff] at h
    exact Subtype.ext ((congrArg toConv h).trans (toConv_ofConv ψ.val))
  map_mul' d₁ d₂ := by
    have h₁ := toConv_mem_ker_iff.mpr
      (derivationToTrivSqZeroExtEquivLift R A (Bialgebra.CounitAlgebra R A B) d₁.toAdd).property
    have h₂ := toConv_mem_ker_iff.mpr
      (derivationToTrivSqZeroExtEquivLift R A (Bialgebra.CounitAlgebra R A B) d₂.toAdd).property
    have hprod := toConv_mem_ker_iff.mpr
      (derivationToTrivSqZeroExtEquivLift R A (Bialgebra.CounitAlgebra R A B)
        (d₁.toAdd + d₂.toAdd)).property
    refine Subtype.ext (ofConv_injective (AlgHom.ext fun a => TrivSqZeroExt.ext ?_ ?_))
    · exact (fst_apply_of_mem_tangentKer hprod a).trans
        (fst_apply_of_mem_tangentKer (mul_mem h₁ h₂) a).symm
    · simp only [MulMemClass.mk_mul_mk]
      rw [snd_convMul_apply h₁ h₂ a]
      simp

/-- The tangent vector of a point with fixed constant component is uniquely determined. -/
theorem _root_.WithConv.tangentPoint_mul_dualNumberConstantPoint_injective
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    Function.Injective (fun x : Derivation R A (Bialgebra.CounitAlgebra R A B) ↦
      (derivationMulEquivTangentKer R A B (.ofAdd x)).val * dualNumberConstantPoint R A B g) := by
  intro x y h
  exact Multiplicative.ofAdd.injective ((derivationMulEquivTangentKer R A B).injective
    (Subtype.ext (mul_right_cancel h)))

variable (R A B) in
/-- Membership in the tangent subgroup: a dual-number point lies in `tangentKer` iff
its classical part is the identity point of the tower. -/
@[simp]
lemma mem_tangentKer_iff {ψ : WithConv (A →ₐ[R] DualNumber (CounitAlgebra R A B))} :
    ψ ∈ tangentKer R A B ↔
      (fstHom R _ _).comp ψ.ofConv =
        IsScalarTower.toAlgHom R A (Bialgebra.CounitAlgebra R A B) := by
  simpa using toConv_mem_ker_iff (ψ₀ := ψ.ofConv)

/-- The tangent point of a derivation is its dual-number algebra-homomorphism lift.
This is a named rewriting lemma; the component evaluation lemmas supply simp normal forms. -/
lemma derivationMulEquivTangentKer_apply_ofConv
    (d : Multiplicative (Derivation R A (Bialgebra.CounitAlgebra R A B))) :
    ((derivationMulEquivTangentKer R A B d).val).ofConv =
      (derivationToTrivSqZeroExtEquivLift R A (Bialgebra.CounitAlgebra R A B) d.toAdd).val := (rfl)

/- Not a `simp` lemma: the general `fst_apply_of_mem_tangentKer` (with `SetLike.coe_mem`)
already rewrites this left-hand side. -/
lemma derivationMulEquivTangentKer_apply_fst
    (d : Multiplicative (Derivation R A (Bialgebra.CounitAlgebra R A B))) (a : A) :
    fst (R := CounitAlgebra R A B)
        ((derivationMulEquivTangentKer R A B d).val.ofConv a) =
      algebraMap A (CounitAlgebra R A B) a := by
  simp only [derivationMulEquivTangentKer, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    WithConv.ofConv_toConv, derivationToTrivSqZeroExtEquivLift_apply_fst]

@[simp]
lemma derivationMulEquivTangentKer_apply_snd
    (d : Multiplicative (Derivation R A (Bialgebra.CounitAlgebra R A B))) (a : A) :
    snd (R := CounitAlgebra R A B)
        ((derivationMulEquivTangentKer R A B d).val.ofConv a) = d.toAdd a := by
  simp [derivationMulEquivTangentKer,
    derivationToTrivSqZeroExtEquivLift_apply_snd]

@[simp]
lemma derivationMulEquivTangentKer_symm_apply
    (ψ : tangentKer R A B) (a : A) :
    ((derivationMulEquivTangentKer R A B).symm ψ).toAdd a = snd (ψ.val.ofConv a) := by
  simp [derivationMulEquivTangentKer,
    derivationToTrivSqZeroExtEquivLift_symm_apply]

/-- The counit coefficient of the dual-number point of a tangent vector `d` is the counit. -/
@[simp]
theorem _root_.Derivation.fstHom_comp_derivationMulEquivTangentKer
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    (fstHom R (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B)).toLinearMap ∘ₗ
        (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val.ofConv.toLinearMap =
      (1 : WithConv (A →ₗ[R] Bialgebra.CounitAlgebra R A B)).ofConv := by
  ext x
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, fstHom_apply,
    LinearMap.convOne_apply, Bialgebra.CounitAlgebra.algebraMap_apply,
    Bialgebra.CounitAlgebra.algebraMap_base] using
      derivationMulEquivTangentKer_apply_fst (Multiplicative.ofAdd d) x

/-- The infinitesimal coefficient of the dual-number point of a tangent vector `d` is `d`. -/
@[simp]
theorem _root_.Derivation.sndHom_comp_derivationMulEquivTangentKer
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    ((sndHom (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B)).restrictScalars
        R) ∘ₗ
        (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val.ofConv.toLinearMap =
      d.toLinearMap := by
  ext x
  dsimp
  exact derivationMulEquivTangentKer_apply_snd (Multiplicative.ofAdd d) x

/-- The constant coefficient of the product `(1 + ε d) * g` is the point `g`. -/
theorem _root_.Derivation.fstHom_comp_tangentPoint_mul
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    (fstHom R (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B)).toLinearMap ∘ₗ
      ((derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val *
        dualNumberConstantPoint R A B g).ofConv.toLinearMap =
      g.ofConv.toLinearMap := by
  let q := dualNumberConstantPoint R A B g
  let p := (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val
  let F := (fstHom R (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B)).toLinearMap
  have hqF : F ∘ₗ q.ofConv.toLinearMap = g.ofConv.toLinearMap :=
    fstHom_comp_dualNumberConstantPoint R A B g
  have hpF := Derivation.fstHom_comp_derivationMulEquivTangentKer (R := R) (A := A) (B := B) d
  -- State the goal with the names `p`, `q` and `F`. The linear map of the point `p * q` is the
  -- convolution product of the linear maps of `p` and `q`, and `F` is multiplicative.
  change F ∘ₗ (p * q).ofConv.toLinearMap = _
  rw [← ofConv_toConv ((p * q).ofConv.toLinearMap), AlgHom.toLinearMap_convMul]
  dsimp only [F]
  rw [LinearMap.algHom_comp_convMul_distrib, hpF, hqF]
  simp only [toConv_ofConv, one_mul, ofConv_toConv]

/-- The infinitesimal coefficient of the product `(1 + ε d) * g` is the convolution product of
the tangent vector `d` and the point `g`. -/
theorem _root_.Derivation.sndHom_comp_tangentPoint_mul
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    (sndHom (Bialgebra.CounitAlgebra R A B)
        (Bialgebra.CounitAlgebra R A B)).restrictScalars R ∘ₗ
      ((derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val *
        dualNumberConstantPoint R A B g).ofConv.toLinearMap =
      (toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
        toConv g.ofConv.toLinearMap).ofConv := by
  let q := dualNumberConstantPoint R A B g
  let p := (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val
  let F := (fstHom R (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B)).toLinearMap
  let S := (sndHom (Bialgebra.CounitAlgebra R A B)
    (Bialgebra.CounitAlgebra R A B)).restrictScalars R
  let D := toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B)
  let G := toConv g.ofConv.toLinearMap
  have hqF : F ∘ₗ q.ofConv.toLinearMap = g.ofConv.toLinearMap :=
    fstHom_comp_dualNumberConstantPoint R A B g
  have hqS : S ∘ₗ q.ofConv.toLinearMap = 0 :=
    sndHom_comp_dualNumberConstantPoint R A B g
  have hpF := Derivation.fstHom_comp_derivationMulEquivTangentKer (R := R) (A := A) (B := B) d
  have hpS := Derivation.sndHom_comp_derivationMulEquivTangentKer (R := R) (A := A) (B := B) d
  change S ∘ₗ (p * q).ofConv.toLinearMap = (D * G).ofConv
  rw [← ofConv_toConv ((p * q).ofConv.toLinearMap), AlgHom.toLinearMap_convMul]
  dsimp only [S]
  rw [WithConv.snd_comp_convMul, hpF, hqS, hpS, hqF]
  simp only [toConv_ofConv, toConv_zero, mul_zero, zero_add]
  rfl

/-- The tangent subgroup is abelian: first-order infinitesimal points commute, because
multiplication corresponds to addition of derivations under
`derivationMulEquivTangentKer`. -/
noncomputable instance : CommGroup (tangentKer R A B) :=
  { (tangentKer R A B).toGroup with
    mul_comm x y := by
      refine (derivationMulEquivTangentKer R A B).symm.injective ?_
      rw [map_mul, map_mul, mul_comm] }

/-- The natural `B`-module structure on the tangent kernel, written additively and
transported from counit-valued derivations. -/
noncomputable instance : Module B (Additive (tangentKer R A B)) :=
  ((AddEquiv.additiveMultiplicative _).symm.trans
    (derivationMulEquivTangentKer R A B).toAdditive).symm.module B

variable (R A B) in
/-- The tangent kernel at the identity is linearly equivalent to the module of derivations
at the counit point. -/
noncomputable def derivationLinearEquivTangentKer :
    Derivation R A (Bialgebra.CounitAlgebra R A B) ≃ₗ[B]
      Additive (tangentKer R A B) :=
  (((AddEquiv.additiveMultiplicative _).symm.trans
    (derivationMulEquivTangentKer R A B).toAdditive).symm.linearEquiv B).symm

/-- Applying `derivationLinearEquivTangentKer` and removing the additive type tag
recovers `derivationMulEquivTangentKer`. -/
@[simp]
lemma derivationLinearEquivTangentKer_apply_toMul
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    (derivationLinearEquivTangentKer R A B d).toMul =
      derivationMulEquivTangentKer R A B (.ofAdd d) := by
  rw [derivationLinearEquivTangentKer, AddEquiv.linearEquiv_symm_apply]
  -- The remaining reduction only removes the generated additive/multiplicative type tags.
  rfl

/-- Applying the inverse of `derivationLinearEquivTangentKer` recovers the derivation
underlying the inverse of `derivationMulEquivTangentKer`. -/
@[simp]
lemma derivationLinearEquivTangentKer_symm_apply_toAdd
    (ψ : Additive (tangentKer R A B)) :
    (derivationLinearEquivTangentKer R A B).symm ψ =
      ((derivationMulEquivTangentKer R A B).symm ψ.toMul).toAdd := by
  rw [derivationLinearEquivTangentKer, LinearEquiv.symm_symm,
    AddEquiv.linearEquiv_apply]
  -- `MulEquiv.toAdditive` has no application lemma, so the final step only removes its
  -- generated additive/multiplicative type tags.
  exact (AddEquiv.symm_trans_apply (AddEquiv.additiveMultiplicative _).symm
    (derivationMulEquivTangentKer R A B).toAdditive ψ).trans rfl

/-- The second component of the tangent point associated to a derivation is the value
of that derivation. -/
lemma derivationLinearEquivTangentKer_apply_snd
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a : A) :
    snd (R := CounitAlgebra R A B)
        ((derivationLinearEquivTangentKer R A B d).toMul.val.ofConv a) = d a := by
  rw [derivationLinearEquivTangentKer_apply_toMul]
  simpa only [toAdd_ofAdd] using derivationMulEquivTangentKer_apply_snd (.ofAdd d) a

/-- The inverse linear equivalence evaluates a tangent point at `a` by taking its
second component at `a`. -/
lemma derivationLinearEquivTangentKer_symm_apply
    (ψ : Additive (tangentKer R A B)) (a : A) :
    (derivationLinearEquivTangentKer R A B).symm ψ a =
      TrivSqZeroExt.snd (ψ.toMul.val.ofConv a) := by
  rw [derivationLinearEquivTangentKer_symm_apply_toAdd]
  exact derivationMulEquivTangentKer_symm_apply ψ.toMul a

/-- Scalar multiplication on the additive tangent kernel multiplies its second component,
viewed in `B` through `Bialgebra.CounitAlgebra.algEquivSelf`. -/
@[simp]
lemma tangentKer_smul_apply_snd
    (b : B) (ψ : Additive (tangentKer R A B)) (a : A) :
    snd (R := CounitAlgebra R A B) ((b • ψ).toMul.val.ofConv a) =
      (Bialgebra.CounitAlgebra.algEquivSelf R A B).symm
        (b * Bialgebra.CounitAlgebra.algEquivSelf R A B
          (snd (R := CounitAlgebra R A B) (ψ.toMul.val.ofConv a))) := by
  have h := congrArg (fun d : Derivation R A (Bialgebra.CounitAlgebra R A B) =>
      Bialgebra.CounitAlgebra.algEquivSelf R A B (d a))
    ((derivationLinearEquivTangentKer R A B).symm.map_smul b ψ)
  apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
  calc
    _ = b * Bialgebra.CounitAlgebra.algEquivSelf R A B
          (snd (R := CounitAlgebra R A B) (ψ.toMul.val.ofConv a)) := by
      simpa only [derivationLinearEquivTangentKer_symm_apply,
        algEquivSelf_derivation_smul_apply] using h
    _ = _ := (Bialgebra.CounitAlgebra.algEquivSelf R A B).apply_symm_apply _ |>.symm

end Hopf

section HopfRing

open WithConv

variable {R A B : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing B]
  [Algebra R B]

/-- The inverse of the dual-number point of `d` is the dual-number point of `-d`. -/
theorem _root_.Derivation.derivationMulEquivTangentKer_val_inv
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val⁻¹ =
      (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd (-d))).val := by
  simpa only [← Subgroup.coe_inv, ← ofAdd_neg] using congrArg Subtype.val
    (map_inv (derivationMulEquivTangentKer R A B) (Multiplicative.ofAdd d)).symm

end HopfRing

end TauCeti

section DerivationLeibniz

open WithConv TensorProduct

-- Only `Semiring B` is needed: the statement preserves multiplication order, and the
-- centrality it relies on comes from the `Algebra A (CounitAlgebra R A B)` structure.
-- Commutativity is required later, by `mulTensor_convMul` and the adjoint representation.
variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [Bialgebra R A]
  [Semiring B] [Algebra R B]

namespace Derivation

open TauCeti

/-- The Leibniz rule in convolution form: composing a counit-valued derivation with
the multiplication of `A` is the exterior product against the convolution unit, on
either side. -/
@[simp]
lemma toConv_coe_comp_mul'
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    toConv ((d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) ∘ₗ LinearMap.mul' R A) =
      mulTensor 1 (toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B)) +
        mulTensor (toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B)) 1 := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp only [ofConv_add, LinearMap.add_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mul'_apply, mulTensor_apply_tmul,
    Derivation.coeFn_coe, LinearMap.convOne_apply, Bialgebra.CounitAlgebra.algebraMap_base]
  rw [← Bialgebra.CounitAlgebra.algebraMap_apply R A B x,
    ← Bialgebra.CounitAlgebra.algebraMap_apply R A B y, ← Algebra.commutes,
    ← Algebra.smul_def, ← Algebra.smul_def]
  exact d.leibniz x y

/-- A counit-valued derivation is determined by its convolution element
`algEquivSelf ∘ d : A → B`. -/
theorem toConv_algEquivSelf_comp_injective :
    Function.Injective fun d : Derivation R A (Bialgebra.CounitAlgebra R A B) =>
      toConv ((Bialgebra.CounitAlgebra.algEquivSelf R A B).toLinearMap ∘ₗ
        (d : A →ₗ[R] Bialgebra.CounitAlgebra R A B)) := fun _ _ h =>
  Derivation.ext fun a => (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
    (LinearMap.congr_fun (congrArg ofConv h) a)

end Derivation

end DerivationLeibniz

section DerivationLeibnizCoefficients

open WithConv TensorProduct TauCeti

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [Bialgebra R A]

namespace Derivation

/-- **The Leibniz rule in plain coefficients.** A tangent vector `d` with values in `B`, read in
`B` as the linear map `δ = algEquivSelf ∘ d`, satisfies `δ ∘ mul = 1 ⊠ δ + δ ⊠ 1` in the
convolution algebra. It is stated with `δ.ofConv ∘ mul`, the form of the Leibniz hypothesis of
`Derivation.ofConvLeibniz`. -/
theorem toConv_algEquivSelf_comp_comp_mul' [CommSemiring B] [Algebra R B]
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    toConv ((toConv ((Bialgebra.CounitAlgebra.algEquivSelf R A B).toLinearMap ∘ₗ
        (d : A →ₗ[R] Bialgebra.CounitAlgebra R A B))).ofConv ∘ₗ LinearMap.mul' R A) =
      mulTensor 1 (toConv ((Bialgebra.CounitAlgebra.algEquivSelf R A B).toLinearMap ∘ₗ
          (d : A →ₗ[R] Bialgebra.CounitAlgebra R A B))) +
        mulTensor (toConv ((Bialgebra.CounitAlgebra.algEquivSelf R A B).toLinearMap ∘ₗ
          (d : A →ₗ[R] Bialgebra.CounitAlgebra R A B))) 1 := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp only [LinearMap.comp_apply, LinearMap.mul'_apply, ofConv_add,
    LinearMap.add_apply, mulTensor_apply_tmul, LinearMap.convOne_apply,
    AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe,
    Bialgebra.CounitAlgebra.algEquivSelf_apply_mul]
  ring

/-- **A tangent vector from the Leibniz rule in plain coefficients**, over a commutative semiring.
A linear map `δ : A → B` with `δ 1 = 0` and `δ ∘ mul = 1 ⊠ δ + δ ⊠ 1` in the convolution algebra,
read in the counit algebra, is a counit-valued derivation. Over a ring the condition `δ 1 = 0`
follows from the Leibniz rule (`Derivation.ofConvLeibniz`). -/
noncomputable def ofConvLeibnizOfApplyOneEqZero [CommSemiring B] [Algebra R B]
    (δ : WithConv (A →ₗ[R] B)) (h1 : δ.ofConv 1 = 0)
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) where
  toLinearMap := (Bialgebra.CounitAlgebra.algEquivSelf R A B).symm.toLinearMap ∘ₗ δ.ofConv
  map_one_eq_zero' := by
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, EmbeddingLike.map_eq_zero_iff]
    exact h1
  leibniz' a b := by
    have h := congrArg (fun F => F.ofConv (a ⊗ₜ[R] b)) hδ
    simp only [LinearMap.comp_apply, LinearMap.mul'_apply, ofConv_add, LinearMap.add_apply,
      mulTensor_apply_tmul, LinearMap.convOne_apply] at h
    apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, map_add,
      Bialgebra.CounitAlgebra.algEquivSelf_smul, AlgEquiv.apply_symm_apply, h]
    ring

/-- `Derivation.ofConvLeibnizOfApplyOneEqZero δ` is `δ`, transported into the counit algebra. -/
@[simp]
theorem ofConvLeibnizOfApplyOneEqZero_apply [CommSemiring B] [Algebra R B]
    (δ : WithConv (A →ₗ[R] B)) (h1 : δ.ofConv 1 = 0)
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) (a : A) :
    ofConvLeibnizOfApplyOneEqZero δ h1 hδ a =
      (Bialgebra.CounitAlgebra.algEquivSelf R A B).symm (δ.ofConv a) :=
  (rfl)

/-- The convolution element of `Derivation.ofConvLeibnizOfApplyOneEqZero δ` is `δ`. -/
@[simp]
theorem toConv_algEquivSelf_comp_ofConvLeibnizOfApplyOneEqZero [CommSemiring B] [Algebra R B]
    (δ : WithConv (A →ₗ[R] B)) (h1 : δ.ofConv 1 = 0)
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R A B).toLinearMap ∘ₗ
      (ofConvLeibnizOfApplyOneEqZero δ h1 hδ : A →ₗ[R] Bialgebra.CounitAlgebra R A B)) = δ := by
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  simp only [ofConvLeibnizOfApplyOneEqZero, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply]

end Derivation

namespace WithConv

variable [CommRing B] [Algebra R B]

/-- A linear map `δ : A → B` satisfying the Leibniz rule `δ ∘ mul = 1 ⊠ δ + δ ⊠ 1` vanishes at `1`:
at `1 ⊗ 1` the rule reads `δ 1 = 2 δ 1`. -/
theorem ofConv_apply_one_eq_zero_of_comp_mul' {δ : WithConv (A →ₗ[R] B)}
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) :
    δ.ofConv 1 = 0 := by
  have h := congrArg (fun F => F.ofConv ((1 : A) ⊗ₜ[R] (1 : A))) hδ
  simp only [LinearMap.comp_apply, LinearMap.mul'_apply, mul_one, ofConv_add,
    LinearMap.add_apply, mulTensor_apply_tmul, LinearMap.convOne_apply, Bialgebra.counit_one,
    map_one, one_mul] at h
  exact left_eq_add.1 h

end WithConv

namespace Derivation

variable [CommRing B] [Algebra R B]

/-- **A tangent vector from the Leibniz rule in plain coefficients.** A linear map `δ : A → B`
with `δ ∘ mul = 1 ⊠ δ + δ ⊠ 1` in the convolution algebra, read in the counit algebra, is a
counit-valued derivation; this is the converse of `Derivation.toConv_algEquivSelf_comp_comp_mul'`.
-/
noncomputable def ofConvLeibniz (δ : WithConv (A →ₗ[R] B))
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) :=
  ofConvLeibnizOfApplyOneEqZero δ (WithConv.ofConv_apply_one_eq_zero_of_comp_mul' hδ) hδ

/-- `Derivation.ofConvLeibniz δ` is `δ`, transported into the counit algebra. -/
@[simp]
theorem ofConvLeibniz_apply (δ : WithConv (A →ₗ[R] B))
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) (a : A) :
    ofConvLeibniz δ hδ a = (Bialgebra.CounitAlgebra.algEquivSelf R A B).symm (δ.ofConv a) :=
  (rfl)

/-- The convolution element of `Derivation.ofConvLeibniz δ` is `δ`. -/
@[simp]
theorem toConv_algEquivSelf_comp_ofConvLeibniz (δ : WithConv (A →ₗ[R] B))
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R A B).toLinearMap ∘ₗ
      (ofConvLeibniz δ hδ : A →ₗ[R] Bialgebra.CounitAlgebra R A B)) = δ :=
  toConv_algEquivSelf_comp_ofConvLeibnizOfApplyOneEqZero _ _ hδ

end Derivation

end DerivationLeibnizCoefficients

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The cotangent space at the identity

For a commutative bialgebra `A` over `R`, the cotangent space at the identity is
the augmentation ideal modulo its square. Its `R`-linear dual represents
counit-valued derivations, hence the tangent space at the identity.

When this cotangent space is finite projective, the usual tensor–Hom
comparison identifies `B ⊗[R] Module.Dual R (CotangentSpace R A)` with the
`B`-valued tangent space. For a group scheme, this dual is `Lie(G)(R)`.
The coefficient algebra `B` may be noncommutative: the image of `R` is central in `B`.
On pure tensors the comparison sends `b ⊗ f` to the derivation
`a ↦ b * algebraMap R B (f (cotangentMap R A a))`. This is the scalar-extension comparison needed
to turn the coefficient-natural adjoint action into an action on one fixed finite module.

## Main declarations

* `TauCeti.Bialgebra.CotangentSpace`: the augmentation ideal modulo its square.
* `TauCeti.Bialgebra.cotangentMap`: the universal first-order displacement from
  the identity.
* `Derivation.cotangentLinearEquiv`: the duality between the cotangent
  space and counit-valued derivations.
* `Derivation.tangentScalarExtensionEquiv`: scalar extension of the
  cotangent dual when the cotangent space is finite projective.
* `TauCeti.Bialgebra.mapCotangent_cotangentMap`: evaluation of `Ideal.mapCotangent` for any
  counit-preserving algebra homomorphism on the first-order displacement.
* `TauCeti.Bialgebra.cotangentSpaceMap` and `Derivation.dualCotangentMap`: a bialgebra morphism
  `φ : A →ₐc[R] A'` maps cotangent spaces covariantly, hence their duals contravariantly; the
  dual map is the differential of `Spec A' → Spec A` and agrees with precomposition of
  derivations (`Derivation.cotangentLinearEquiv_comp_cotangentSpaceMap`,
  `Derivation.cotangentLinearEquiv_dualCotangentMap`), and vanishes when `TauCeti.derivationComp`
  does (`TauCeti.Bialgebra.cotangentSpaceMap_eq_zero_of_derivationComp_eq_zero`).
* `AlgHom.augmentationIdeal_le_comap_of_counitAlgHom_comp` and
  `AlgHom.quotient_mk_augmentationIdeal_comp_of_counitAlgHom_comp`: counit-preserving algebra
  morphisms preserve the augmentation ideal and induce the identity modulo it.
* `Derivation.dualCotangentEquiv`: the differential of a bialgebra equivalence.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12 and §14.

The construction uses `Ideal.Cotangent.lift` to descend through the square of the
augmentation ideal and `dualTensorHomEquiv` for the finite projective tensor–Hom comparison.
-/

public section

namespace TauCeti

open _root_.Coalgebra TensorProduct

namespace Bialgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Bialgebra R A]

/-- The augmentation ideal of a commutative bialgebra, the kernel of its counit. -/
abbrev AugmentationIdeal :=
  RingHom.ker (_root_.Bialgebra.counitAlgHom R A : A →+* R)

/-- The cotangent space at the identity of the affine monoid represented by `A`:
the augmentation ideal `ker ε` modulo its square. -/
abbrev CotangentSpace := (AugmentationIdeal R A).Cotangent

/-- The linear displacement of an element from the scalar selected by the counit. -/
private noncomputable def counitDisplacement : A →ₗ[R] A :=
  LinearMap.id - (Algebra.linearMap R A).comp (counit (R := R))

/-- The counit displacement regarded as an element of the augmentation ideal. -/
private noncomputable def augmentationProjection : A →ₗ[R] AugmentationIdeal R A :=
  (counitDisplacement R A).codRestrict ((AugmentationIdeal R A).restrictScalars R)
    fun a => by simp [AugmentationIdeal, counitDisplacement]

/-- The first-order displacement from the identity, sending `a` to the class of
`a - ε(a)` in the augmentation ideal modulo its square. -/
noncomputable def cotangentMap : A →ₗ[R] CotangentSpace R A where
  __ := ((AugmentationIdeal R A).toCotangent.restrictScalars R).comp
    (augmentationProjection R A)

/-- The cotangent map is the class of the displacement from the counit. -/
lemma cotangentMap_apply (a : A) :
    cotangentMap R A a =
      (AugmentationIdeal R A).toCotangent
        ⟨a - algebraMap R A (counit (R := R) a), by simp⟩ := by
  rw [cotangentMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  apply (AugmentationIdeal R A).toCotangent.congr_arg
  apply Subtype.ext
  calc
    ((augmentationProjection R A a : AugmentationIdeal R A) : A) =
        counitDisplacement R A a := LinearMap.codRestrict_apply _ _ a
    _ = _ := by
      rw [counitDisplacement, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, Algebra.linearMap_apply]

/-- The cotangent map vanishes on the unit of the coordinate algebra. -/
@[simp]
lemma cotangentMap_one : cotangentMap R A 1 = 0 := by
  rw [cotangentMap_apply]
  apply ((AugmentationIdeal R A).toCotangent_eq_zero _).mpr
  simp

/-- On the augmentation ideal, the cotangent map is the quotient map. -/
@[simp]
lemma cotangentMap_augmentation (x : AugmentationIdeal R A) :
    cotangentMap R A (x : A) = (AugmentationIdeal R A).toCotangent x := by
  rw [cotangentMap_apply]
  have hx : counit (R := R) (x : A) = 0 := by
    exact x.prop
  apply (AugmentationIdeal R A).toCotangent.congr_arg
  ext
  simp [hx]

/-- Every element of the cotangent space is the cotangent class of some element. -/
lemma cotangentMap_surjective : Function.Surjective (cotangentMap R A) := fun c ↦ by
  obtain ⟨a, rfl⟩ := (AugmentationIdeal R A).toCotangent_surjective c
  exact ⟨a, cotangentMap_augmentation R A a⟩

/-- The cotangent displacement of a product satisfies the Leibniz rule for the
action through the counit. -/
lemma cotangentMap_mul (a b : A) :
    cotangentMap R A (a * b) =
      counit (R := R) a • cotangentMap R A b +
        counit (R := R) b • cotangentMap R A a := by
  rw [cotangentMap_apply, cotangentMap_apply, cotangentMap_apply]
  apply (AugmentationIdeal R A).toCotangent_eq.mpr
  rw [pow_two]
  let x : AugmentationIdeal R A :=
    ⟨a - algebraMap R A (counit (R := R) a), by simp⟩
  let y : AugmentationIdeal R A :=
    ⟨b - algebraMap R A (counit (R := R) b), by simp⟩
  have hxy : (x : A) * (y : A) ∈
      AugmentationIdeal R A * AugmentationIdeal R A :=
    Ideal.mul_mem_mul x.prop y.prop
  convert hxy using 1
  · dsimp [x, y]
    simp only [_root_.Bialgebra.counit_mul, Algebra.smul_def, map_mul]
    ring

/-- The preimage of the augmentation ideal of `K` under a bialgebra map `f : H → K` is the
augmentation ideal of `H`, because `f` commutes with the counits. -/
@[simp]
theorem _root_.BialgHom.comap_augmentationIdeal {k H K : Type*} [CommRing k] [CommRing H]
    [CommRing K] [Bialgebra k H] [Bialgebra k K] (f : H →ₐc[k] K) :
    (TauCeti.Bialgebra.AugmentationIdeal k K).comap f =
      TauCeti.Bialgebra.AugmentationIdeal k H := by
  ext x
  simp only [Ideal.mem_comap, TauCeti.Bialgebra.AugmentationIdeal, RingHom.mem_ker]
  exact ⟨fun hx ↦ (CoalgHomClass.counit_comp_apply f x).symm.trans hx,
    fun hx ↦ (CoalgHomClass.counit_comp_apply f x).trans hx⟩

/-- An algebra homomorphism intertwining the counits maps the source augmentation ideal into the
target augmentation ideal. -/
theorem _root_.AlgHom.augmentationIdeal_le_comap_of_counitAlgHom_comp
    {k H K : Type*} [CommRing k] [CommRing H] [CommRing K] [Bialgebra k H] [Bialgebra k K]
    (f : H →ₐ[k] K)
    (hf : (_root_.Bialgebra.counitAlgHom k K).comp f = _root_.Bialgebra.counitAlgHom k H) :
    TauCeti.Bialgebra.AugmentationIdeal k H ≤
      (TauCeti.Bialgebra.AugmentationIdeal k K).comap f := by
  intro x hx
  simp only [Ideal.mem_comap, TauCeti.Bialgebra.AugmentationIdeal, RingHom.mem_ker,
    AlgHom.coe_toRingHom] at hx ⊢
  rw [← AlgHom.comp_apply, hf]
  exact hx

/-- An algebra endomorphism preserving the counit induces the identity on the quotient by the
augmentation ideal. -/
theorem _root_.AlgHom.quotient_mk_augmentationIdeal_comp_of_counitAlgHom_comp
    {k H : Type*} [CommRing k] [CommRing H] [Bialgebra k H] (f : H →ₐ[k] H)
    (hf : (_root_.Bialgebra.counitAlgHom k H).comp f = _root_.Bialgebra.counitAlgHom k H) :
    Ideal.Quotient.mk (TauCeti.Bialgebra.AugmentationIdeal k H) ∘ f =
      Ideal.Quotient.mk (TauCeti.Bialgebra.AugmentationIdeal k H) := by
  ext x
  simp only [Function.comp_apply, Ideal.Quotient.eq, TauCeti.Bialgebra.AugmentationIdeal,
    RingHom.mem_ker, AlgHom.coe_toRingHom, map_sub]
  rw [← AlgHom.comp_apply, hf, sub_self]

section Map

variable {R A} {A' : Type*} [CommRing A'] [Bialgebra R A']

/-- An algebra homomorphism preserving the counit induces a map on augmentation cotangent
spaces sending the first-order displacement of `a` to that of `g a`. -/
lemma mapCotangent_cotangentMap (g : A →ₐ[R] A')
    (hgI : AugmentationIdeal R A ≤ (AugmentationIdeal R A').comap g)
    (hg : ∀ a, counit (R := R) (g a) = counit (R := R) a) (a : A) :
    Ideal.mapCotangent (AugmentationIdeal R A) (AugmentationIdeal R A') g hgI
        (cotangentMap R A a) =
      cotangentMap R A' (g a) := by
  rw [cotangentMap_apply, cotangentMap_apply, Ideal.mapCotangent_toCotangent]
  congr 1
  ext
  simp [hg, AlgHomClass.commutes]

/-- The cotangent map of a bialgebra morphism: `φ : A →ₐc[R] A'` sends the augmentation ideal of
`A` into that of `A'`, hence the cotangent space of `A` to that of `A'`. -/
noncomputable def cotangentSpaceMap (φ : A →ₐc[R] A') :
    CotangentSpace R A →ₗ[R] CotangentSpace R A' :=
  -- `show` gives the containment proof the type `Ideal.mapCotangent` expects (comap along the
  -- algebra map `↑φ`, not along `φ`), so rewriting with `Ideal.mapCotangent_toCotangent` applies.
  Ideal.mapCotangent _ _ (φ : A →ₐ[R] A') fun x hx ↦
    show x ∈ (AugmentationIdeal R A').comap (φ : A →ₐ[R] A') from
      (BialgHom.comap_augmentationIdeal φ).ge hx

/-- The cotangent map sends the displacement of `a` from the identity to that of `φ a`. -/
@[simp]
lemma cotangentSpaceMap_cotangentMap (φ : A →ₐc[R] A') (a : A) :
    cotangentSpaceMap φ (cotangentMap R A a) = cotangentMap R A' (φ a) :=
  mapCotangent_cotangentMap (φ : A →ₐ[R] A') _ (CoalgHomClass.counit_comp_apply φ) a

end Map

end Bialgebra

end TauCeti

namespace Derivation

open TauCeti _root_.Coalgebra TensorProduct

variable {R A B : Type*} [CommRing R] [CommRing A] [Bialgebra R A]

section Ring

variable [Ring B] [Algebra R B]

/-- Construct a counit-valued derivation from a linear map out of the cotangent space. -/
private noncomputable def ofCotangentLinearMap
    (f : Bialgebra.CotangentSpace R A →ₗ[R] B) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) :=
  Derivation.mk'
    ((Bialgebra.CounitAlgebra.algEquivSelf R A B).symm.toLinearMap.comp
      (f.comp (Bialgebra.cotangentMap R A)))
    fun a b => by
      apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        Bialgebra.cotangentMap_mul, map_add, _root_.map_smul,
        AlgEquiv.apply_symm_apply]
      rw [Bialgebra.CounitAlgebra.algEquivSelf_smul,
        Bialgebra.CounitAlgebra.algEquivSelf_smul]
      simp only [AlgEquiv.apply_symm_apply, Algebra.smul_def]

private lemma algEquivSelf_ofCotangentLinearMap_apply
    (f : Bialgebra.CotangentSpace R A →ₗ[R] B) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A B (ofCotangentLinearMap f a) =
      f (Bialgebra.cotangentMap R A a) := by
  simp only [ofCotangentLinearMap, Derivation.coe_mk', LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply]

/-- Factor a counit-valued derivation through the cotangent space. -/
private noncomputable def toCotangentLinearMap
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    Bialgebra.CotangentSpace R A →ₗ[R] B :=
  Ideal.Cotangent.lift
    ((Bialgebra.CounitAlgebra.algEquivSelf R A B).toLinearMap.comp
      ((d : A →ₗ[R] Bialgebra.CounitAlgebra R A B).comp
        ((Bialgebra.AugmentationIdeal R A).subtype.restrictScalars R)))
    fun x y => by
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        LinearMap.restrictScalars_apply, Submodule.coe_subtype, Derivation.coeFn_coe,
        MulMemClass.coe_mul]
      have hx : counit (R := R) (x : A) = 0 := by
        exact x.prop
      have hy : counit (R := R) (y : A) = 0 := by
        exact y.prop
      rw [Bialgebra.CounitAlgebra.algEquivSelf_apply_mul]
      simp only [hx, hy, map_zero, zero_mul, zero_add]

@[simp]
private lemma toCotangentLinearMap_toCotangent
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (x : Bialgebra.AugmentationIdeal R A) :
    toCotangentLinearMap d ((Bialgebra.AugmentationIdeal R A).toCotangent x) =
      Bialgebra.CounitAlgebra.algEquivSelf R A B (d x) := by
  simp only [toCotangentLinearMap, Ideal.Cotangent.lift_toCotangent,
    LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.restrictScalars_apply, Submodule.coe_subtype, Derivation.coeFn_coe]

/-- Linear functionals on the cotangent space are naturally equivalent to
counit-valued derivations, i.e. tangent vectors at the identity. The equivalence
is linear over the coefficient ring, which may be noncommutative. -/
noncomputable def cotangentLinearEquiv :
    (Bialgebra.CotangentSpace R A →ₗ[R] B) ≃ₗ[B]
      Derivation R A (Bialgebra.CounitAlgebra R A B) where
  toFun := ofCotangentLinearMap
  invFun := toCotangentLinearMap
  left_inv f := by
    ext x
    obtain ⟨x, rfl⟩ :=
      (Bialgebra.AugmentationIdeal R A).toCotangent_surjective x
    rw [toCotangentLinearMap_toCotangent,
      algEquivSelf_ofCotangentLinearMap_apply,
      Bialgebra.cotangentMap_augmentation]
  right_inv d := by
    ext a
    apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
    rw [algEquivSelf_ofCotangentLinearMap_apply, Bialgebra.cotangentMap_apply,
      toCotangentLinearMap_toCotangent]
    simp only [map_sub, d.map_algebraMap, sub_zero]
  map_add' f g := by
    ext a
    apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
    simp only [algEquivSelf_ofCotangentLinearMap_apply, LinearMap.add_apply,
      _root_.add_apply, map_add]
  map_smul' b f := by
    ext a
    apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
    simp only [algEquivSelf_ofCotangentLinearMap_apply, LinearMap.smul_apply,
      RingHom.id_apply, TauCeti.algEquivSelf_derivation_smul_apply, smul_eq_mul]

private lemma cotangentLinearEquiv_apply
    (f : Bialgebra.CotangentSpace R A →ₗ[R] B) :
    cotangentLinearEquiv (R := R) (A := A) (B := B) f =
      ofCotangentLinearMap f := rfl

/-- The cotangent-duality equivalence sends a functional to its value on the
first-order displacement. -/
@[simp]
lemma cotangentLinearEquiv_apply_apply
    (f : Bialgebra.CotangentSpace R A →ₗ[R] B) (a : A) :
    cotangentLinearEquiv f a = f (Bialgebra.cotangentMap R A a) := by
  rw [cotangentLinearEquiv_apply]
  apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
  rw [algEquivSelf_ofCotangentLinearMap_apply]
  -- The functional's `B`-value is transported back to the coefficient synonym.
  exact (Bialgebra.CounitAlgebra.algEquivSelf_apply
    (R := R) (A := A) (B := B)
    (f (Bialgebra.cotangentMap R A a) : Bialgebra.CounitAlgebra R A B)).symm

/-- Cotangent duality evaluates a functional on the first-order displacement, after the
canonical identification of counit-valued coefficients with the coefficient ring. -/
-- Apply before the inner cotangent evaluation introduces a coefficient-synonym coercion.
@[simp↓]
lemma algEquivSelf_cotangentLinearEquiv_apply
    (f : Bialgebra.CotangentSpace R A →ₗ[R] B) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A B (cotangentLinearEquiv f a) =
      f (Bialgebra.cotangentMap R A a) := by
  rw [cotangentLinearEquiv_apply, algEquivSelf_ofCotangentLinearMap_apply]

/-- The inverse cotangent-duality equivalence evaluates a derivation on a
representative in the augmentation ideal. -/
@[simp]
lemma cotangentLinearEquiv_symm_toCotangent
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (x : Bialgebra.AugmentationIdeal R A) :
    (cotangentLinearEquiv (R := R) (A := A) (B := B)).symm d
        ((Bialgebra.AugmentationIdeal R A).toCotangent x) =
      Bialgebra.CounitAlgebra.algEquivSelf R A B (d x) := by
  exact toCotangentLinearMap_toCotangent d x

end Ring

section Functoriality

variable {A' A'' : Type*} [CommRing A'] [Bialgebra R A'] [CommRing A''] [Bialgebra R A'']

/-- The differential of a bialgebra morphism `φ : A →ₐc[R] A'`, that is, of the morphism
`Spec A' → Spec A`, on Lie algebras written as duals of augmentation cotangent spaces. -/
noncomputable def dualCotangentMap (φ : A →ₐc[R] A') :
    Module.Dual R (Bialgebra.CotangentSpace R A') →ₗ[R]
      Module.Dual R (Bialgebra.CotangentSpace R A) :=
  (Bialgebra.cotangentSpaceMap φ).dualMap

/-- The differential of `φ` evaluates a functional on the cotangent class of `φ a`. -/
@[simp]
lemma dualCotangentMap_apply_cotangentMap (φ : A →ₐc[R] A')
    (y : Module.Dual R (Bialgebra.CotangentSpace R A')) (a : A) :
    dualCotangentMap φ y (Bialgebra.cotangentMap R A a) =
      y (Bialgebra.cotangentMap R A' (φ a)) := by
  rw [dualCotangentMap, LinearMap.dualMap_apply, Bialgebra.cotangentSpaceMap_cotangentMap]

/-- Under cotangent duality, precomposition with the cotangent map of `φ` is precomposition of
derivations along `φ`. -/
lemma cotangentLinearEquiv_comp_cotangentSpaceMap [Ring B] [Algebra R B] (φ : A →ₐc[R] A')
    (f : Bialgebra.CotangentSpace R A' →ₗ[R] B) :
    cotangentLinearEquiv (R := R) (A := A) (B := B) (f ∘ₗ Bialgebra.cotangentSpaceMap φ) =
      derivationComp (B := B) φ (cotangentLinearEquiv (R := R) (A := A') (B := B) f) := by
  ext a
  rw [cotangentLinearEquiv_apply_apply, derivationComp_apply, cotangentLinearEquiv_apply_apply,
    LinearMap.comp_apply, Bialgebra.cotangentSpaceMap_cotangentMap]
  -- Both sides are the same value of `B`, read in the two counit coefficient synonyms.
  rfl


/-- The differential on cotangent duals is precomposition of derivations along `φ`. -/
@[simp]
lemma cotangentLinearEquiv_dualCotangentMap (φ : A →ₐc[R] A')
    (y : Module.Dual R (Bialgebra.CotangentSpace R A')) :
    cotangentLinearEquiv (R := R) (A := A) (B := R) (dualCotangentMap φ y) =
      derivationComp (B := R) φ (cotangentLinearEquiv (R := R) (A := A') (B := R) y) := by
  rw [dualCotangentMap, LinearMap.dualMap_apply']
  exact cotangentLinearEquiv_comp_cotangentSpaceMap φ y

/-- **The differential of a section.** If `φ ∘ χ` is the identity and pulling the tangent vector
`w` back along `φ` gives `y`, then the differential of `χ` sends `y` to `w`. -/
lemma dualCotangentMap_eq_of_derivationComp_cotangentLinearEquiv (φ : A →ₐc[R] A')
    (χ : A' →ₐc[R] A) (h : φ.comp χ = BialgHom.id R A')
    {y : Module.Dual R (Bialgebra.CotangentSpace R A)}
    {w : Module.Dual R (Bialgebra.CotangentSpace R A')}
    (hw : derivationComp (B := R) φ (cotangentLinearEquiv (R := R) (A := A') (B := R) w) =
      cotangentLinearEquiv (R := R) (A := A) (B := R) y) :
    dualCotangentMap χ y = w := by
  apply (cotangentLinearEquiv (R := R) (A := A') (B := R)).injective
  rw [cotangentLinearEquiv_dualCotangentMap, ← hw,
    derivationComp_derivationComp_eq_self_of_comp_eq_id φ χ h]

/-- A surjective coordinate map induces an injective differential on cotangent duals. -/
lemma _root_.BialgHom.dualCotangentMap_injective_of_surjective (φ : A →ₐc[R] A')
    (hφ : Function.Surjective φ) : Function.Injective (dualCotangentMap φ) := by
  intro x y hxy
  apply (cotangentLinearEquiv (R := R) (A := A') (B := R)).injective
  apply derivationComp_injective_of_surjective φ hφ
  simpa only [← cotangentLinearEquiv_dualCotangentMap] using
    congrArg (cotangentLinearEquiv (R := R) (A := A) (B := R)) hxy

/-- The differential on cotangent duals of a derivation is its precomposition along `φ`. -/
lemma dualCotangentMap_cotangentLinearEquiv_symm (φ : A →ₐc[R] A')
    (d : Derivation R A' (Bialgebra.CounitAlgebra R A' R)) :
    dualCotangentMap φ ((cotangentLinearEquiv (R := R) (A := A') (B := R)).symm d) =
      (cotangentLinearEquiv (R := R) (A := A) (B := R)).symm (derivationComp (B := R) φ d) := by
  rw [LinearEquiv.eq_symm_apply, cotangentLinearEquiv_dualCotangentMap,
    LinearEquiv.apply_symm_apply]

/-- The differential of the identity is the identity. -/
@[simp]
lemma dualCotangentMap_id : dualCotangentMap (BialgHom.id R A) = LinearMap.id := by
  ext y : 1
  apply (cotangentLinearEquiv (R := R) (A := A) (B := R)).injective
  rw [cotangentLinearEquiv_dualCotangentMap, derivationComp_id, LinearMap.id_apply,
    LinearMap.id_apply]

/-- The differential is contravariantly functorial. -/
lemma dualCotangentMap_comp (ψ : A' →ₐc[R] A'') (φ : A →ₐc[R] A') :
    dualCotangentMap (ψ.comp φ) = dualCotangentMap φ ∘ₗ dualCotangentMap ψ := by
  ext y : 1
  apply (cotangentLinearEquiv (R := R) (A := A) (B := R)).injective
  rw [LinearMap.comp_apply, cotangentLinearEquiv_dualCotangentMap,
    cotangentLinearEquiv_dualCotangentMap, cotangentLinearEquiv_dualCotangentMap,
    derivationComp_comp, LinearMap.comp_apply]

/-- The differential of a bialgebra equivalence, as a linear equivalence of Lie algebras written
as duals of augmentation cotangent spaces. -/
noncomputable def dualCotangentEquiv (e : A ≃ₐc[R] A') :
    Module.Dual R (Bialgebra.CotangentSpace R A') ≃ₗ[R]
      Module.Dual R (Bialgebra.CotangentSpace R A) :=
  LinearEquiv.ofLinearMap (dualCotangentMap (e : A →ₐc[R] A'))
    (dualCotangentMap (e.symm : A' →ₐc[R] A))
    (by rw [← dualCotangentMap_comp, BialgEquiv.symm_comp, dualCotangentMap_id])
    (by rw [← dualCotangentMap_comp, BialgEquiv.comp_symm, dualCotangentMap_id])

@[simp]
lemma dualCotangentEquiv_apply (e : A ≃ₐc[R] A')
    (y : Module.Dual R (Bialgebra.CotangentSpace R A')) :
    dualCotangentEquiv e y = dualCotangentMap (e : A →ₐc[R] A') y :=
  (rfl)

@[simp]
lemma dualCotangentEquiv_symm_apply (e : A ≃ₐc[R] A')
    (y : Module.Dual R (Bialgebra.CotangentSpace R A)) :
    (dualCotangentEquiv e).symm y = dualCotangentMap (e.symm : A' →ₐc[R] A) y :=
  (rfl)

lemma coe_dualCotangentEquiv (e : A ≃ₐc[R] A') :
    (dualCotangentEquiv e : Module.Dual R (Bialgebra.CotangentSpace R A') →ₗ[R]
      Module.Dual R (Bialgebra.CotangentSpace R A)) = dualCotangentMap (e : A →ₐc[R] A') :=
  (rfl)

/-- The differential of a bialgebra equivalence is bijective on cotangent duals. -/
lemma _root_.BialgEquiv.dualCotangentMap_bijective (e : A ≃ₐc[R] A') :
    Function.Bijective (dualCotangentMap (e : A →ₐc[R] A')) := by
  simpa only [← coe_dualCotangentEquiv, LinearEquiv.coe_coe] using
    (dualCotangentEquiv e).bijective

end Functoriality

section ScalarExtension

variable [Ring B] [Algebra R B]
  [Module.Finite R (Bialgebra.CotangentSpace R A)]
  [Module.Projective R (Bialgebra.CotangentSpace R A)]

/-- The tensor–Hom comparison followed by cotangent duality, before extending linearity
from the base ring to the coefficient ring. -/
private noncomputable def tangentScalarExtensionEquivBase :
    B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R A) ≃ₗ[R]
      Derivation R A (Bialgebra.CounitAlgebra R A B) :=
  TensorProduct.comm R B _ ≪≫ₗ
    dualTensorHomEquiv R (Bialgebra.CotangentSpace R A) B ≪≫ₗ
    (cotangentLinearEquiv (R := R) (A := A) (B := B)).restrictScalars R

private lemma algEquivSelf_tangentScalarExtensionEquivBase_tmul_apply
    (b : B) (f : Module.Dual R (Bialgebra.CotangentSpace R A)) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A B
        (tangentScalarExtensionEquivBase (R := R) (A := A) (B := B) (b ⊗ₜ[R] f) a) =
      b * algebraMap R B (f (Bialgebra.cotangentMap R A a)) := by
  simp only [tangentScalarExtensionEquivBase, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, TensorProduct.comm_tmul,
    cotangentLinearEquiv_apply, algEquivSelf_ofCotangentLinearMap_apply,
    dualTensorHomEquiv_tmul, Algebra.smul_def]
  exact Algebra.commutes _ _

private lemma tangentScalarExtensionEquivBase_map_smul
    (b : B) (x : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R A)) :
    tangentScalarExtensionEquivBase (R := R) (A := A) (B := B) (b • x) =
      b • tangentScalarExtensionEquivBase (R := R) (A := A) (B := B) x := by
  induction x using TensorProduct.inductionOn with
  | tmul b' f =>
      ext a
      apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
      rw [TauCeti.algEquivSelf_derivation_smul_apply,
        TensorProduct.smul_tmul', algEquivSelf_tangentScalarExtensionEquivBase_tmul_apply,
        algEquivSelf_tangentScalarExtensionEquivBase_tmul_apply]
      exact smul_mul_assoc b b' _
  | add x y hx hy => simp [smul_add, hx, hy]

/-- Scalar extension of tangent vectors. If the cotangent space is finite projective,
`B` tensored with its dual is naturally the space of `B`-valued tangent vectors.
The equivalence is linear over the coefficient ring, which may be noncommutative. -/
noncomputable def tangentScalarExtensionEquiv :
    B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R A) ≃ₗ[B]
      Derivation R A (Bialgebra.CounitAlgebra R A B) :=
  { (tangentScalarExtensionEquivBase (R := R) (A := A) (B := B)).toEquiv with
    map_add' := (tangentScalarExtensionEquivBase
      (R := R) (A := A) (B := B)).map_add
    map_smul' := tangentScalarExtensionEquivBase_map_smul }

/-- On pure tensors, scalar extension evaluates the cotangent functional and
multiplies it by the coefficient. The bundled pure-tensor simp rule is
`tangentScalarExtensionEquiv_tmul`. -/
lemma tangentScalarExtensionEquiv_tmul_apply
    (b : B) (f : Module.Dual R (Bialgebra.CotangentSpace R A)) (a : A) :
    tangentScalarExtensionEquiv (R := R) (A := A) (B := B) (b ⊗ₜ[R] f) a =
      b * algebraMap R B (f (Bialgebra.cotangentMap R A a)) := by
  apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
  -- The comparison is computed in `B`, then transported to the coefficient synonym.
  exact (algEquivSelf_tangentScalarExtensionEquivBase_tmul_apply b f a).trans
    (Bialgebra.CounitAlgebra.algEquivSelf_apply
      (R := R) (A := A) (B := B)
      (b * algebraMap R B (f (Bialgebra.cotangentMap R A a)) :
        Bialgebra.CounitAlgebra R A B)).symm

/-- Scalar extension evaluates a pure tangent tensor by multiplying its coefficient by the
cotangent functional's value, in the original coefficient ring. -/
lemma algEquivSelf_tangentScalarExtensionEquiv_tmul_apply
    (b : B) (f : Module.Dual R (Bialgebra.CotangentSpace R A)) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A B
        (tangentScalarExtensionEquiv (R := R) (A := A) (B := B) (b ⊗ₜ[R] f) a) =
      b * algebraMap R B (f (Bialgebra.cotangentMap R A a)) :=
  algEquivSelf_tangentScalarExtensionEquivBase_tmul_apply b f a

/-- On pure tensors, scalar extension is coefficient change of the cotangent-dual tangent
vector, followed by multiplication by the tensor coefficient. -/
@[simp]
theorem tangentScalarExtensionEquiv_tmul
    (b : B) (f : Module.Dual R (Bialgebra.CotangentSpace R A)) :
    tangentScalarExtensionEquiv (R := R) (A := A) (B := B) (b ⊗ₜ[R] f) =
      b • mapValue (A := A) (Algebra.ofId R B)
        (cotangentLinearEquiv (R := R) (A := A) (B := R) f) := by
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
  rw [TauCeti.algEquivSelf_derivation_smul_apply,
    mapValue_apply, cotangentLinearEquiv_apply_apply]
  simp only [Algebra.ofId_apply]
  rw [Bialgebra.CounitAlgebra.algEquivSelf_apply
      (R := R) (A := A) (B := B)
      (algebraMap R B (f (Bialgebra.cotangentMap R A a)) :
        Bialgebra.CounitAlgebra R A B)]
  exact algEquivSelf_tangentScalarExtensionEquivBase_tmul_apply b f a

/-- Over the base ring itself, scalar extension sends `1 ⊗ₜ f` to `cotangentLinearEquiv f`. -/
theorem tangentScalarExtensionEquiv_one_tmul_self
    (f : Module.Dual R (Bialgebra.CotangentSpace R A)) :
    tangentScalarExtensionEquiv (R := R) (A := A) (B := R) (1 ⊗ₜ[R] f) =
      cotangentLinearEquiv (R := R) (A := A) (B := R) f := by
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R A R).injective
  rw [tangentScalarExtensionEquiv_tmul, TauCeti.algEquivSelf_derivation_smul_apply,
    one_mul, Algebra.ofId_self, mapValue_id, LinearMap.id_apply]

/-- Scalar extension of tangent vectors intertwines the differential of `φ : A →ₐc[R] A'` on
cotangent duals with precomposition of `B`-valued derivations. -/
lemma tangentScalarExtensionEquiv_lTensor_dualCotangentMap {A' : Type*} [CommRing A']
    [Bialgebra R A'] [Module.Finite R (Bialgebra.CotangentSpace R A')]
    [Module.Projective R (Bialgebra.CotangentSpace R A')] (φ : A →ₐc[R] A')
    (x : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R A')) :
    tangentScalarExtensionEquiv (R := R) (A := A) (B := B)
        (LinearMap.lTensor B (dualCotangentMap φ) x) =
      derivationComp (B := B) φ
        (tangentScalarExtensionEquiv (R := R) (A := A') (B := B) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b y =>
    ext a
    rw [LinearMap.lTensor_tmul, derivationComp_apply, tangentScalarExtensionEquiv_tmul_apply,
      tangentScalarExtensionEquiv_tmul_apply, ← cotangentLinearEquiv_apply_apply,
      ← cotangentLinearEquiv_apply_apply, cotangentLinearEquiv_dualCotangentMap,
      derivationComp_apply]

open TrivSqZeroExt WithConv in
/-- Extracting the infinitesimal coefficient after scalar extension to the dual numbers: the
coefficient of the cotangent-linear equivalence agrees with the infinitesimal part of the
scalar-extended tangent vector. -/
theorem algEquivSelf_cotangentLinearEquiv_rTensor_sndHom
    (z : DualNumber (Bialgebra.CounitAlgebra R A R) ⊗[R]
      Module.Dual R (Bialgebra.CotangentSpace R A)) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A R
        (cotangentLinearEquiv (B := R)
          (TensorProduct.lid R (Module.Dual R (Bialgebra.CotangentSpace R A))
            (LinearMap.rTensor (Module.Dual R (Bialgebra.CotangentSpace R A))
              ((Bialgebra.CounitAlgebra.algEquivSelf R A R).toLinearMap ∘ₗ
                (sndHom (Bialgebra.CounitAlgebra R A R)
                  (Bialgebra.CounitAlgebra R A R)).restrictScalars R) z)) a) =
      Bialgebra.CounitAlgebra.algEquivSelf R A R
        ((Bialgebra.CounitAlgebra.algEquivSelf R A (DualNumber (Bialgebra.CounitAlgebra R A R))
          (tangentScalarExtensionEquiv (R := R) (A := A)
            (B := DualNumber (Bialgebra.CounitAlgebra R A R)) z a)).snd) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, add_apply, snd_add, hz, hw]
  | tmul c y =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      algEquivSelf_cotangentLinearEquiv_apply,
      algEquivSelf_tangentScalarExtensionEquiv_tmul_apply,
      LinearMap.smul_apply, smul_eq_mul]
    simp only [algebraMap_eq_inl', snd_mul, snd_inl, fst_inl,
      op_smul_eq_smul, smul_eq_mul]
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      LinearMap.restrictScalars_apply, sndHom_apply]
    -- The coefficient synonym carries the same ring operations, with transported instances.
    erw [mul_zero, zero_add, map_mul]
    rw [AlgEquiv.commutes]
    exact mul_comm _ _

end ScalarExtension

end Derivation

namespace TauCeti.Bialgebra

open Derivation

section Field

/-- A bialgebra morphism whose differential on `R`-valued derivations vanishes induces the zero
map on the cotangent space at the identity. -/
lemma cotangentSpaceMap_eq_zero_of_derivationComp_eq_zero {R : Type*} [Field R]
    {A A' : Type*} [CommRing A] [CommRing A'] [Bialgebra R A] [Bialgebra R A']
    (φ : A →ₐc[R] A') (hφ : TauCeti.derivationComp (B := R) φ = 0) :
    cotangentSpaceMap φ = 0 := by
  ext c
  obtain ⟨a, rfl⟩ := cotangentMap_surjective R A c
  rw [cotangentSpaceMap_cotangentMap, LinearMap.zero_apply,
    ← Module.forall_dual_apply_eq_zero_iff R]
  intro f
  rw [← algEquivSelf_cotangentLinearEquiv_apply, ← BialgHom.coe_toAlgHom,
    ← algEquivSelf_derivationComp_apply, hφ, LinearMap.zero_apply, zero_apply, map_zero]

end Field

end TauCeti.Bialgebra


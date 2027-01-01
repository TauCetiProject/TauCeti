/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.Derivation.Comp

/-!
# Naturality of the tangent and adjoint actions in the coefficient algebra

For a bialgebra `A` over `R`, the tangent space is naturally a functor of the
coefficient algebra:

`B ↦ Derivation R A (Bialgebra.CounitAlgebra R A B)`.

An `R`-algebra homomorphism `φ : B →ₐ[R] C`, and indeed any `R`-linear map of coefficients,
postcomposes a counit-valued derivation. The underlying maps of counit algebras are defined in
`Tangent.Basic`; this file packages postcomposition as `Derivation.mapValueLinear` and
`Derivation.mapValue`, proves its
functoriality, and, when `A` is a Hopf algebra, shows that it intertwines the adjoint
actions at `B` and `C`.
Together, these statements make the valuewise representations in
`Tangent.Adjoint` into a natural action on the Lie functor.

## Main declarations

* `TauCeti.Bialgebra.CounitAlgebra.mapAlgHom`: the coefficient algebra map.
* `TauCeti.Bialgebra.CounitAlgebra.map`: the same map, linear over the bialgebra
  through the counit actions.
* `Derivation.mapValueLinear`: postcomposition of counit-valued derivations with an `R`-linear
  map of coefficients. For instance a `ℚ`-linear form `ℝ → ℚ` turns real tangent vectors of a
  group over `ℚ` into rational ones.
* `Derivation.mapValue`: postcomposition of counit-valued derivations with an algebra
  homomorphism.
* `Derivation.mapValueLinear_derivationComp`, `Derivation.mapValue_derivationComp`: change of
  coefficients along a linear map or an algebra homomorphism commutes with the differential of a
  homomorphism of affine groups.
* `Derivation.mapValue_smul`: postcomposition with `φ` is semilinear over `φ`.
* `Derivation.mapValueLinear_smul_mapValue_ofId`: postcomposition of a `B`-multiple of an
  `R`-valued tangent vector with a linear form on `B`.
* `Derivation.mapValueLinear_injective`, `Derivation.mapValue_injective`: postcomposition with an
  injective linear map or algebra homomorphism is injective.
* `Derivation.mem_range_mapValueLinear_iff`, `Derivation.mem_range_mapValue_iff`: the image consists
  of the derivations whose values lie in the image of the map of coefficients.
* `Derivation.mapValue_adDerivation`: the adjoint action commutes with
  change of coefficient algebra.

The Lie-bracket compatibility, which requires additive inverses, is in
`Tangent.Lie.Naturality`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §14.
-/

public section

namespace Derivation

open TauCeti _root_.Coalgebra WithConv

variable {R A B C : Type*} [CommSemiring R] [CommSemiring A]

section Bialgebra

variable [Bialgebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]

/-- Postcomposition of a counit-valued derivation with an `R`-linear map of coefficients. The
map of coefficients need not be multiplicative, because the coordinate algebra acts on the
coefficients through the counit. -/
noncomputable def mapValueLinear (f : B →ₗ[R] C) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) →ₗ[R]
      Derivation R A (Bialgebra.CounitAlgebra R A C) :=
  ((Bialgebra.CounitAlgebra.mapLinear (A := A) f).compDer (R := R)).restrictScalars R

/-- Postcomposition with a linear map of coefficients acts pointwise. -/
@[simp]
theorem mapValueLinear_apply (f : B →ₗ[R] C)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a : A) :
    mapValueLinear f d a = f (d a) := by
  rw [mapValueLinear, LinearMap.coe_restrictScalars, coe_comp, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, coeFn_coe, Bialgebra.CounitAlgebra.mapLinear_apply]

/-- Postcomposition with a linear map of coefficients acts pointwise, after identifying the counit
coefficient modules with the coefficient algebras.

This is not a `simp` lemma: `CounitAlgebra.algEquivSelf_apply` already rewrites its left-hand
side. -/
theorem algEquivSelf_mapValueLinear_apply (f : B →ₗ[R] C)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A C (mapValueLinear f d a) =
      f (Bialgebra.CounitAlgebra.algEquivSelf R A B (d a)) := by
  rw [mapValueLinear, LinearMap.coe_restrictScalars, coe_comp, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, coeFn_coe]
  exact Bialgebra.CounitAlgebra.algEquivSelf_mapLinear f (d a)

/-- Postcomposition with the identity linear map is the identity on counit-valued
derivations. -/
@[simp]
theorem mapValueLinear_id :
    mapValueLinear (A := A) (LinearMap.id (R := R) (M := B)) =
      LinearMap.id (R := R) (M := Derivation R A (Bialgebra.CounitAlgebra R A B)) := by
  ext d a
  rw [mapValueLinear_apply, LinearMap.id_apply]
  -- The value `d a` lies in the counit-algebra synonym of `B`, the domain of `LinearMap.id`,
  -- so `LinearMap.id_apply` cannot rewrite it; the two sides agree by unfolding `id`.
  rfl

/-- Postcomposition with linear maps of coefficients preserves composition. -/
@[simp]
theorem mapValueLinear_comp {D : Type*} [Semiring D] [Algebra R D]
    (g : C →ₗ[R] D) (f : B →ₗ[R] C) :
    mapValueLinear (A := A) (g ∘ₗ f) = mapValueLinear g ∘ₗ mapValueLinear f := by
  ext d a
  rw [LinearMap.comp_apply, mapValueLinear_apply, mapValueLinear_apply, mapValueLinear_apply]
  -- As in `mapValueLinear_id`, the value `d a` lies in the counit-algebra synonym of `B`, so
  -- `LinearMap.comp_apply` cannot rewrite the remaining composite; it unfolds definitionally.
  rfl

/-- Postcomposition of a counit-valued derivation along an algebra homomorphism of
coefficients: the postcomposition `mapValueLinear` with its underlying linear map. This is the
functorial map on tangent vectors. -/
noncomputable def mapValue (phi : B →ₐ[R] C) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) →ₗ[R]
      Derivation R A (Bialgebra.CounitAlgebra R A C) :=
  mapValueLinear phi.toLinearMap

/-- Postcomposition with the underlying linear map of an algebra homomorphism is `mapValue`. -/
@[simp]
theorem mapValueLinear_toLinearMap (phi : B →ₐ[R] C) :
    mapValueLinear (A := A) phi.toLinearMap = mapValue phi :=
  (rfl)

/-- Postcomposition of a counit-valued derivation acts pointwise. -/
@[simp]
lemma mapValue_apply (phi : B →ₐ[R] C)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a : A) :
    mapValue phi d a = phi (d a) :=
  mapValueLinear_apply phi.toLinearMap d a

/-- Postcomposition is semilinear in the coefficients: scaling a tangent vector by `b` and then
applying `phi` scales its image by `phi b`. -/
@[simp]
theorem mapValue_smul (phi : B →ₐ[R] C) (b : B)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    mapValue phi (b • d) = phi b • mapValue phi d := by
  refine Derivation.ext fun a => (Bialgebra.CounitAlgebra.algEquivSelf R A C).injective ?_
  rw [algEquivSelf_derivation_smul_apply, mapValue_apply, mapValue_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_map, Bialgebra.CounitAlgebra.algEquivSelf_map,
    algEquivSelf_derivation_smul_apply, map_mul]

/-- Let `d` be a tangent vector with values in `R`. Postcomposing the multiple `b • d`, a tangent
vector with values in `B`, with an `R`-linear form `f` on `B` gives the multiple `f b • d`. -/
@[simp]
theorem mapValueLinear_smul_mapValue_ofId (f : B →ₗ[R] R) (b : B)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A R)) :
    mapValueLinear f (b • mapValue (Algebra.ofId R B) d) = f b • d := by
  refine Derivation.ext fun a ↦ (Bialgebra.CounitAlgebra.algEquivSelf R A R).injective ?_
  rw [algEquivSelf_mapValueLinear_apply, algEquivSelf_derivation_smul_apply, mapValue_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_map, Algebra.ofId_apply, ← Algebra.commutes,
    ← Algebra.smul_def]
  simpa only [_root_.map_smul, smul_apply, smul_eq_mul] using mul_comm _ _

/-- On underlying linear maps, change of coefficients is postcomposition by the
coefficient algebra map. -/
@[simp]
lemma coe_mapValue_linearMap (phi : B →ₐ[R] C)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    ↑(mapValue phi d) =
      (Bialgebra.CounitAlgebra.mapAlgHom (A := A) phi).toLinearMap.comp
        (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) := by
  ext a
  -- Extensionality presents the left side through its underlying linear map;
  -- `mapValue_apply` is stated through the derivation coercion.
  change mapValue phi d a = _
  rw [mapValue_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Bialgebra.CounitAlgebra.mapAlgHom_apply]
  rfl

/-- Postcomposition by the identity is the identity on counit-valued derivations. -/
@[simp]
theorem mapValue_id :
    mapValue (A := A) (AlgHom.id R B) =
      LinearMap.id (R := R)
        (M := Derivation R A (Bialgebra.CounitAlgebra R A B)) := by
  rw [← mapValueLinear_toLinearMap, AlgHom.toLinearMap_id, mapValueLinear_id]

/-- Postcomposition of counit-valued derivations preserves composition. -/
@[simp]
theorem mapValue_comp {D : Type*} [Semiring D] [Algebra R D]
    (psi : C →ₐ[R] D) (phi : B →ₐ[R] C) :
    mapValue (A := A) (psi.comp phi) =
      (mapValue (A := A) psi).comp (mapValue (A := A) phi) := by
  rw [← mapValueLinear_toLinearMap, AlgHom.comp_toLinearMap, mapValueLinear_comp,
    mapValueLinear_toLinearMap, mapValueLinear_toLinearMap]

/-- Mapping a counit-valued derivation along `phi` and then along `psi` maps it along
`psi ∘ phi`. -/
theorem mapValue_mapValue {D : Type*} [Semiring D] [Algebra R D] (psi : C →ₐ[R] D)
    (phi : B →ₐ[R] C) (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    mapValue psi (mapValue phi d) = mapValue (psi.comp phi) d := by
  rw [mapValue_comp, LinearMap.comp_apply]

/-- **Automorphisms act on tangent vectors**: postcomposition with a product of automorphisms of the
coefficient algebra is the composite of the postcompositions. -/
theorem mapValue_toAlgHom_mul (σ τ : B ≃ₐ[R] B)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    mapValue ((σ * τ : B ≃ₐ[R] B) : B →ₐ[R] B) d =
      mapValue (σ : B →ₐ[R] B) (mapValue (τ : B →ₐ[R] B) d) := by
  rw [mapValue_mapValue]
  exact congrArg (mapValue · d) (AlgHom.ext fun b ↦ by simp)

/-- The identity automorphism of the coefficient algebra acts trivially on tangent vectors. -/
@[simp]
theorem mapValue_toAlgHom_one (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    mapValue ((1 : B ≃ₐ[R] B) : B →ₐ[R] B) d = d := by
  rw [show ((1 : B ≃ₐ[R] B) : B →ₐ[R] B) = AlgHom.id R B from AlgHom.ext fun b ↦ by simp,
    mapValue_id, LinearMap.id_apply]

/-- Postcomposition with a linear map of coefficients commutes with precomposition along a bialgebra
morphism: the differential of a group homomorphism is natural in the coefficient module. -/
@[simp]
theorem mapValueLinear_derivationComp {A' : Type*} [CommSemiring A'] [Bialgebra R A']
    (f : B →ₗ[R] C) (φ : A' →ₐc[R] A) (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    mapValueLinear f (derivationComp (B := B) φ d) =
      derivationComp (B := C) φ (mapValueLinear f d) := by
  ext x
  apply (Bialgebra.CounitAlgebra.algEquivSelf R A' C).injective
  rw [algEquivSelf_derivationComp_apply, algEquivSelf_mapValueLinear_apply,
    algEquivSelf_mapValueLinear_apply, algEquivSelf_derivationComp_apply]

/-- Postcomposition with a homomorphism of coefficient algebras commutes with precomposition along a
bialgebra morphism: the differential of a group homomorphism is natural in the coefficients. -/
@[simp]
theorem mapValue_derivationComp {A' : Type*} [CommSemiring A'] [Bialgebra R A'] (ψ : B →ₐ[R] C)
    (φ : A' →ₐc[R] A) (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    mapValue ψ (derivationComp (B := B) φ d) = derivationComp (B := C) φ (mapValue ψ d) := by
  simpa only [mapValueLinear_toLinearMap] using mapValueLinear_derivationComp ψ.toLinearMap φ d

/-- Counit-valued derivations are determined by their changes of coefficients along a jointly
injective family of algebra homomorphisms. -/
theorem eq_of_forall_mapValue_eq {ι : Type*} {C : ι → Type*} [∀ i, Semiring (C i)]
    [∀ i, Algebra R (C i)] (phi : ∀ i, B →ₐ[R] C i)
    (hphi : ∀ x y, (∀ i, phi i x = phi i y) → x = y)
    {d d' : Derivation R A (Bialgebra.CounitAlgebra R A B)}
    (h : ∀ i, mapValue (phi i) d = mapValue (phi i) d') : d = d' := by
  ext a
  refine hphi _ _ fun i => ?_
  have hi := congr($(h i) a)
  rw [mapValue_apply, mapValue_apply] at hi
  -- `hi` is stated in the counit-algebra synonym of `C i`, the codomain of `phi i`.
  exact hi

/-- Change of coefficients along an injective linear map is injective on counit-valued
derivations. -/
theorem mapValueLinear_injective {f : B →ₗ[R] C} (hf : Function.Injective f) :
    Function.Injective (mapValueLinear (A := A) f) := by
  rw [mapValueLinear, LinearMap.coe_restrictScalars]
  exact LinearMap.compDer_injective (Bialgebra.CounitAlgebra.mapLinear_injective hf)

/-- Change of coefficients along an injective algebra homomorphism is injective on counit-valued
derivations. -/
theorem mapValue_injective {phi : B →ₐ[R] C} (hphi : Function.Injective phi) :
    Function.Injective (mapValue (A := A) phi) :=
  mapValueLinear_toLinearMap (A := A) phi ▸ mapValueLinear_injective (f := phi.toLinearMap) hphi

/-- For an injective linear map `f : B → C`, a `C`-valued tangent vector comes from a `B`-valued one
exactly when all its values lie in the image of `f`. -/
theorem mem_range_mapValueLinear_iff {f : B →ₗ[R] C} (hf : Function.Injective f)
    {d : Derivation R A (Bialgebra.CounitAlgebra R A C)} :
    d ∈ LinearMap.range (mapValueLinear (A := A) f) ↔
      ∀ a, Bialgebra.CounitAlgebra.algEquivSelf R A C (d a) ∈ LinearMap.range f := by
  rw [mapValueLinear, LinearMap.range_restrictScalars, Submodule.restrictScalars_mem,
    LinearMap.mem_range_compDer_iff (Bialgebra.CounitAlgebra.mapLinear_injective hf)]
  refine forall_congr' fun a ↦ ?_
  rw [LinearMap.mem_range, LinearMap.mem_range,
    (Bialgebra.CounitAlgebra.algEquivSelf R A B).surjective.exists]
  simp only [← Bialgebra.CounitAlgebra.algEquivSelf_mapLinear,
    (Bialgebra.CounitAlgebra.algEquivSelf R A C).injective.eq_iff]

/-- For an injective algebra homomorphism `φ : B → C`, a `C`-valued tangent vector comes from a
`B`-valued one exactly when all its values lie in the image of `φ`. -/
theorem mem_range_mapValue_iff {phi : B →ₐ[R] C} (hphi : Function.Injective phi)
    {d : Derivation R A (Bialgebra.CounitAlgebra R A C)} :
    d ∈ LinearMap.range (mapValue (A := A) phi) ↔
      ∀ a, Bialgebra.CounitAlgebra.algEquivSelf R A C (d a) ∈ phi.range := by
  simpa only [mapValueLinear_toLinearMap, LinearMap.mem_range, AlgHom.mem_range,
    AlgHom.toLinearMap_apply] using
    mem_range_mapValueLinear_iff (A := A) (f := phi.toLinearMap) hphi (d := d)

open TrivSqZeroExt in
/-- The counit coefficient of the constant dual-number lift of `e` is `e`. -/
theorem fstHom_comp_mapValue_inlAlgHom (e : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    (fstHom R (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B)).toLinearMap ∘ₗ
        ((Bialgebra.CounitAlgebra.algEquivSelf R A
          (DualNumber (Bialgebra.CounitAlgebra R A B))).toAlgHom.toLinearMap ∘ₗ
          (mapValue ((inlAlgHom R (Bialgebra.CounitAlgebra R A B)
            (Bialgebra.CounitAlgebra R A B)).comp
              (Bialgebra.CounitAlgebra.algEquivSelf R A B).symm.toAlgHom) e).toLinearMap) =
      e.toLinearMap := by
  ext x
  dsimp
  -- The evaluation lemmas identify the exported counit-algebra type synonyms.
  erw [mapValue_apply, AlgHom.comp_apply, inlAlgHom_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_apply, fstHom_apply, fst_inl,
    Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]

open TrivSqZeroExt in
/-- The infinitesimal coefficient of the constant dual-number lift of `e` vanishes. -/
theorem sndHom_comp_mapValue_inlAlgHom (e : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    ((sndHom (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B)).restrictScalars
        R) ∘ₗ
        ((Bialgebra.CounitAlgebra.algEquivSelf R A
          (DualNumber (Bialgebra.CounitAlgebra R A B))).toAlgHom.toLinearMap ∘ₗ
          (mapValue ((inlAlgHom R (Bialgebra.CounitAlgebra R A B)
            (Bialgebra.CounitAlgebra R A B)).comp
              (Bialgebra.CounitAlgebra.algEquivSelf R A B).symm.toAlgHom) e).toLinearMap) =
      0 := by
  ext x
  dsimp
  -- As above, evaluate through the counit coefficient identification.
  erw [mapValue_apply, AlgHom.comp_apply, inlAlgHom_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_apply, sndHom_apply, snd_inl]

end Bialgebra

section Adjoint

variable [HopfAlgebra R A] [CommSemiring B] [Algebra R B]
  [CommSemiring C] [Algebra R C]

open TrivSqZeroExt in
/-- Specializing a coefficient-extended tangent point by `DualNumber.lift` agrees with
mapping the original tangent point along the corresponding dual-number algebra map. -/
theorem mapValue_lift_tangentPoint
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (χ : DualNumber (Bialgebra.CounitAlgebra R A B) →ₐ[R] C) :
    let D := Bialgebra.CounitAlgebra R A C
    let φ := (χ.comp (inlAlgHom R (Bialgebra.CounitAlgebra R A B)
      (Bialgebra.CounitAlgebra R A B))).comp
        (Bialgebra.CounitAlgebra.algEquivSelf R A B).symm.toAlgHom
    let e : DualNumber D →ₐ[R] C := DualNumber.lift
      ⟨((Bialgebra.CounitAlgebra.algEquivSelf R A C).toAlgHom, χ DualNumber.eps),
        by rw [← map_mul, DualNumber.eps_mul_eps, map_zero], fun _ ↦ Commute.all _ _⟩
    AlgHom.mapValue (H := A) e
        (derivationMulEquivTangentKer R A C (Multiplicative.ofAdd (mapValue φ d))).val =
      AlgHom.mapValue χ
        (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val := by
  intro D φ e
  apply ofConv_injective
  apply AlgHom.ext
  intro x
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  have hscalar (r : R) :
      χ (inl (algebraMap R (Bialgebra.CounitAlgebra R A B) r)) = algebraMap R C r := by
    rw [← inlAlgHom_apply R _ _, (inlAlgHom R _ _).commutes, χ.commutes]
  have hdval : Bialgebra.CounitAlgebra.algEquivSelf R A C (mapValue φ d x) =
      χ (inl (d x)) := by
    rw [mapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map]
    simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
      inlAlgHom_apply]
  dsimp only [e]
  rw [DualNumber.lift_apply_apply,
    χ.apply_dualNumber
      ((derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val.ofConv x)]
  rw [fst_apply_of_mem_tangentKer (SetLike.coe_mem _),
    fst_apply_of_mem_tangentKer (SetLike.coe_mem _),
    derivationMulEquivTangentKer_apply_snd, derivationMulEquivTangentKer_apply_snd]
  simp only [toAdd_ofAdd, AlgEquiv.coe_toAlgHom]
  rw [hdval, hscalar]
  congr 1
  exact (Bialgebra.CounitAlgebra.algEquivSelf R A C).commutes _

/-- **The adjoint action is natural in the coefficient algebra.** Mapping a point and
a tangent vector along `phi` and then applying the adjoint action gives the same
result as applying the action first and postcomposing the resulting derivation. -/
@[simp]
theorem mapValue_adDerivation (phi : B →ₐ[R] C)
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    mapValue phi (adDerivation B g d) =
      adDerivation C
        (AlgHom.mapValue (R := R) (H := A)
          (Bialgebra.CounitAlgebra.mapAlgHom
            (R := R) (A := A) (B := B) (C := C) phi) g)
        (mapValue phi d) := by
  ext a
  rw [mapValue_apply, adDerivation_apply, adDerivation_apply]
  rw [← Bialgebra.CounitAlgebra.mapAlgHom_apply (A := A) phi]
  -- The algebra-hom coercion and its underlying linear map agree pointwise; the
  -- convolution distribution lemma is stated for the latter.
  change (Bialgebra.CounitAlgebra.mapAlgHom (A := A) phi).toLinearMap
      ((toConv g.ofConv.toLinearMap *
          toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
          toConv ((g⁻¹).ofConv.toLinearMap)).ofConv a) = _
  rw [← LinearMap.comp_apply
    (Bialgebra.CounitAlgebra.mapAlgHom (A := A) phi).toLinearMap]
  rw [LinearMap.algHom_comp_convMul_distrib, LinearMap.algHom_comp_convMul_distrib]
  simp only [AlgHom.mapValue_apply, coe_mapValue_linearMap, AlgHom.comp_toLinearMap,
    toConv_ofConv, WithConv.algHom_inv_def, AlgHom.toLinearMap_antipodeComp,
    LinearMap.comp_assoc]

end Adjoint

end Derivation

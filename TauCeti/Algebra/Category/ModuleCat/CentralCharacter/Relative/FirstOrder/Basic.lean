/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Basic
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.Basic
public import TauCeti.Algebra.Lie.Derivation.Center
public import TauCeti.RingTheory.Derivation.Character

/-!
# First-order transport between strict character fibers

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`, let `S` be a
commutative `k`-algebra and `e ∈ S` a scalar with `e * e = 0`. For a character `χ : Z → S`, let
`C(χ)` be the category of modules over `S ⊗[k] Λ` which are discrete over `Λ` and on which `Z` acts
through `χ` (`TauCeti.relativeDiscreteCentralCharacterModules`).

A continuous derivation `D` of `Λ` gives the automorphism `1 + e D` of `S ⊗[k] Λ`. It fixes `S` but
not `Z`: on the restriction of scalars of a module `M` in `C(χ)` along `1 + e D`, a central element
`z` acts by `χ z + e χ(D z)`. So restriction of scalars along `1 + e D` is an equivalence

`T(D) : C(χ) ≌ C(χ + e (χ ∘ D))`,

which transports modules along the first-order motion of their central character. This is
`Derivation.firstOrderCharacter` for the restriction of `D` to `Z`
(`TauCeti.derivationLieAlgebra.restrictCenter`). These equivalences are linear over `S`, and up to
isomorphisms given by the identity of the modules, `T(0)` is the identity and `T(D + E)` is `T(D)`
followed by `T(E)`.

The target depends only on the outer class of `D`. If `E = D + ad b`, multiplication by `1 + e ⊗ b`
is an isomorphism `T(D) ≅ T(E)`. It is indexed by `b`, not only by `ad b`: adding a central element
to `b` changes it, and the identity and composition laws hold for the elements `b` themselves.

## Main definitions

* `TauCeti.derivationLieAlgebra.firstOrderTransport`: the equivalence `T(D)`.
* `TauCeti.derivationLieAlgebra.firstOrderTransportZero` and
  `TauCeti.derivationLieAlgebra.firstOrderTransportAdd`: the comparisons for `0` and `D + E`.
* `TauCeti.derivationLieAlgebra.firstOrderTransportIsoOfSMulEq`: the isomorphism `T(D) ≅ T(E)` if
  `e ⊗ D l` and `e ⊗ E l` act in the same way on the modules in `C(χ)`.
* `TauCeti.derivationLieAlgebra.firstOrderTransportInnerIso`: the isomorphism `T(D) ≅ T(D + ad b)`.

## Main results

* `relativeDiscreteCentralCharacterModules_restrictScalars_firstOrderAlgEquiv_iff`, in the namespace
  `TauCeti.derivationLieAlgebra`: a module lies in `C(χ)` exactly when its restriction of scalars
  along `1 + e D` lies in `C(χ + e (χ ∘ D))`.
* `TauCeti.derivationLieAlgebra.firstOrderTransportInnerIso_zero`,
  `TauCeti.derivationLieAlgebra.firstOrderTransportInnerIso_trans` and
  `TauCeti.derivationLieAlgebra.firstOrderTransportInnerIso_symm`: the comparisons for inner changes
  compose by addition of the elements `b`.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base.
* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), for the action of derivations
  on categories of modules at the critical level.
-/

public section

open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra

universe w

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [CommRing k] {Λ : Type*} [Ring Λ] [Algebra k Λ]
  {S : Type*} [CommRing S] [Algebra k S]

namespace derivationLieAlgebra

variable (e : S) (he : e * e = 0) (D : derivationLieAlgebra k Λ)

/-- **Restriction of scalars along `1 + e D` moves the central character** from `χ` to
`χ + e (χ ∘ D)`, and detects it. -/
theorem relativeCentralCharacterModules_restrictScalars_firstOrderAlgEquiv_iff
    {χ : Subalgebra.center k Λ →ₐ[k] S} (M : ModuleCat.{w} (S ⊗[k] Λ)) :
    relativeCentralCharacterModules ((restrictCenter k Λ D).firstOrderCharacter e he χ)
        ((ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S D)).toRingHom).obj M) ↔
      relativeCentralCharacterModules χ M := by
  let σ := firstOrderAlgEquiv e he (baseChange S D)
  -- `1 ⊗ z` acts on the restriction as `(1 + e D) (1 ⊗ z)` acts on `M`, by
  -- `ModuleCat.restrictScalars.smul_def`, and `S` acts as on `M`, since `1 + e D` fixes `S`.
  have hl (z : Subalgebra.center k Λ) (m : M) : σ ((1 : S) ⊗ₜ[k] (z : Λ)) • m =
      ((1 : S) ⊗ₜ[k] (z : Λ)) • m + e • ((1 : S) ⊗ₜ[k] (restrictCenter k Λ D z : Λ)) • m := by
    rw [firstOrderAlgEquiv_baseChange_one_tmul, add_smul, coe_restrictCenter_apply,
      ← smul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hr (z : Subalgebra.center k Λ) (m : M) :
      σ (algebraMap S (S ⊗[k] Λ) ((restrictCenter k Λ D).firstOrderCharacter e he χ z)) • m =
        χ z • m + (e * χ (restrictCenter k Λ D z)) • m := by
    rw [AlgEquiv.commutes, algebraMap_smul, Derivation.firstOrderCharacter_apply, add_smul]
  have key : relativeCentralCharacterModules ((restrictCenter k Λ D).firstOrderCharacter e he χ)
      ((ModuleCat.restrictScalars σ.toRingHom).obj M) ↔
        ∀ (z : Subalgebra.center k Λ) (m : M), ((1 : S) ⊗ₜ[k] (z : Λ)) • m +
          e • ((1 : S) ⊗ₜ[k] (restrictCenter k Λ D z : Λ)) • m =
            χ z • m + (e * χ (restrictCenter k Λ D z)) • m :=
    (relativeCentralCharacterModules_iff _ _).trans <|
      forall₂_congr fun z m => Eq.congr (hl z m) (hr z m)
  rw [key, relativeCentralCharacterModules_iff]
  refine ⟨fun h z m => ?_, fun h z m => by rw [h, h, mul_smul]⟩
  -- Multiplying the hypothesis at `D z` by `e` leaves the first-order term of the one at `z`.
  have h' := congrArg (e • ·) (h (restrictCenter k Λ D z) m)
  simp only [smul_add, smul_smul, ← mul_assoc, he, zero_mul, zero_smul, add_zero] at h'
  have h₀ := h z m
  rw [h'] at h₀
  exact add_right_cancel h₀

section Discrete

variable [TopologicalSpace Λ] {D}

/-- The flow `1 + e D` of a continuous derivation is coefficientwise continuous. -/
theorem isCoefficientwiseContinuous_firstOrderAlgEquiv_baseChange
    (hD : Continuous (D : Module.End k Λ)) :
    IsCoefficientwiseContinuous fun l : Λ =>
      firstOrderAlgEquiv e he (baseChange S D) ((1 : S) ⊗ₜ[k] l) := by
  simp only [firstOrderAlgEquiv_baseChange_one_tmul]
  exact (IsCoefficientwiseContinuous.tmul 1 continuous_id).add (.tmul e hD)

/-- The inverse flow `1 - e D` of a continuous derivation is coefficientwise continuous. -/
theorem isCoefficientwiseContinuous_firstOrderAlgEquiv_baseChange_symm
    (hD : Continuous (D : Module.End k Λ)) :
    IsCoefficientwiseContinuous fun l : Λ =>
      (firstOrderAlgEquiv e he (baseChange S D)).symm ((1 : S) ⊗ₜ[k] l) := by
  simp only [firstOrderAlgEquiv_baseChange_symm_one_tmul, sub_eq_add_neg,
    ← TensorProduct.neg_tmul]
  exact (IsCoefficientwiseContinuous.tmul 1 continuous_id).add (.tmul (-e) hD)

/-- For a continuous derivation `D`, restriction of scalars along `1 + e D` preserves and detects
discreteness over `Λ`. -/
theorem relativeDiscreteModules_restrictScalars_firstOrderAlgEquiv_iff
    (hD : Continuous (D : Module.End k Λ)) (M : ModuleCat.{w} (S ⊗[k] Λ)) :
    relativeDiscreteModules k Λ S
        ((ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S D)).toRingHom).obj M) ↔
      relativeDiscreteModules k Λ S M := by
  refine ⟨fun h => ?_, relativeDiscreteModules_restrictScalars
    (isCoefficientwiseContinuous_firstOrderAlgEquiv_baseChange e he hD)⟩
  -- Restricting further along the inverse `1 - e D`, which is also continuous, gives back `M`. The
  -- inverse of the equivalence below is this restriction of scalars, by definition.
  exact (relativeDiscreteModules k Λ S).prop_of_iso
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (firstOrderAlgEquiv e he (baseChange S D)).toRingEquiv).unitIso.app M).symm
    (relativeDiscreteModules_restrictScalars
      (σ := (firstOrderAlgEquiv e he (baseChange S D)).symm.toRingHom)
      (isCoefficientwiseContinuous_firstOrderAlgEquiv_baseChange_symm e he hD) h)

/-- For a continuous derivation `D`, restriction of scalars along `1 + e D` carries exactly the
strict character fiber of `χ` to that of `χ + e (χ ∘ D)`. -/
theorem relativeDiscreteCentralCharacterModules_restrictScalars_firstOrderAlgEquiv_iff
    (hD : Continuous (D : Module.End k Λ)) {χ : Subalgebra.center k Λ →ₐ[k] S}
    (M : ModuleCat.{w} (S ⊗[k] Λ)) :
    relativeDiscreteCentralCharacterModules ((restrictCenter k Λ D).firstOrderCharacter e he χ)
        ((ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S D)).toRingHom).obj M) ↔
      relativeDiscreteCentralCharacterModules χ M := by
  rw [relativeDiscreteCentralCharacterModules_iff, relativeDiscreteCentralCharacterModules_iff,
    relativeCentralCharacterModules_restrictScalars_firstOrderAlgEquiv_iff,
    relativeDiscreteModules_restrictScalars_firstOrderAlgEquiv_iff e he hD]

/-- **First-order transport of strict character fibers.** For a square-zero scalar `e`, a
continuous derivation `D` and the character `χ' = χ + e (χ ∘ D)`, restriction of scalars along the
automorphism `1 + e D` of `S ⊗[k] Λ` is an equivalence from the fiber of `χ` to the fiber of `χ'`.
Its inverse is restriction of scalars along `1 - e D`. The target character is given up to an
equality, so that composites of transports have the expected targets. -/
-- The body is exposed because the lemmas on the natural transformations between composites of
-- transports are only type-correct once the functors unfold to restrictions of scalars.
@[expose] noncomputable def firstOrderTransport (hD : Continuous (D : Module.End k Λ))
    {χ χ' : Subalgebra.center k Λ →ₐ[k] S}
    (h : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ') :
    (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory ≌
      (relativeDiscreteCentralCharacterModules.{w} χ').FullSubcategory :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (firstOrderAlgEquiv e he (baseChange S D)).toRingEquiv).congrFullSubcategory (by
      ext M
      rw [← h]
      exact
        relativeDiscreteCentralCharacterModules_restrictScalars_firstOrderAlgEquiv_iff e he hD M)

section Transport

variable (hD : Continuous (D : Module.End k Λ)) {χ χ' : Subalgebra.center k Λ →ₐ[k] S}
  (h : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ')

/-- The module underlying the transport of `M` is the restriction of scalars of `M` along
`1 + e D`. -/
@[simp]
theorem firstOrderTransport_functor_obj_obj
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    ((firstOrderTransport e he hD h).functor.obj M).obj =
      (ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S D)).toRingHom).obj M.obj :=
  rfl

/-- Transport does not change the maps underlying morphisms. -/
@[simp]
theorem firstOrderTransport_functor_map_hom
    {M N : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory} (φ : M ⟶ N) :
    ((firstOrderTransport e he hD h).functor.map φ).hom =
      (ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S D)).toRingHom).map φ.hom :=
  rfl

/-- The module underlying the inverse transport of `M` is the restriction of scalars of `M` along
`1 - e D`. -/
@[simp]
theorem firstOrderTransport_inverse_obj_obj
    (M : (relativeDiscreteCentralCharacterModules.{w} χ').FullSubcategory) :
    ((firstOrderTransport e he hD h).inverse.obj M).obj =
      (ModuleCat.restrictScalars
        (firstOrderAlgEquiv e he (baseChange S D)).symm.toRingHom).obj M.obj :=
  rfl

/-- Inverse transport does not change the maps underlying morphisms. -/
@[simp]
theorem firstOrderTransport_inverse_map_hom
    {M N : (relativeDiscreteCentralCharacterModules.{w} χ').FullSubcategory} (φ : M ⟶ N) :
    ((firstOrderTransport e he hD h).inverse.map φ).hom =
      (ModuleCat.restrictScalars
        (firstOrderAlgEquiv e he (baseChange S D)).symm.toRingHom).map φ.hom :=
  rfl

-- Restriction of scalars keeps the underlying abelian group, so the unit and the counit are
-- identity maps by definition. The four lemmas are not simp lemmas: `simp` first rewrites the
-- objects in the types of the left-hand sides, by the lemmas on `functor` and `inverse` above.

/-- The unit of first-order transport is the identity on elements. -/
theorem firstOrderTransport_unitIso_hom_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((firstOrderTransport e he hD h).unitIso.hom.app M).hom.hom m = m :=
  rfl

/-- The inverse unit of first-order transport is the identity on elements. -/
theorem firstOrderTransport_unitIso_inv_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((firstOrderTransport e he hD h).unitIso.inv.app M).hom.hom m = m :=
  rfl

/-- The counit of first-order transport is the identity on elements. -/
theorem firstOrderTransport_counitIso_hom_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ').FullSubcategory) (m : M.obj) :
    ((firstOrderTransport e he hD h).counitIso.hom.app M).hom.hom m = m :=
  rfl

/-- The inverse counit of first-order transport is the identity on elements. -/
theorem firstOrderTransport_counitIso_inv_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ').FullSubcategory) (m : M.obj) :
    ((firstOrderTransport e he hD h).counitIso.inv.app M).hom.hom m = m :=
  rfl

/-- First-order transport is additive. -/
instance additive_firstOrderTransport_functor :
    (firstOrderTransport.{w} e he hD h).functor.Additive where

/-- The inverse of first-order transport is additive. -/
instance additive_firstOrderTransport_inverse :
    (firstOrderTransport.{w} e he hD h).inverse.Additive :=
  (firstOrderTransport.{w} e he hD h).inverse_additive

/-- First-order transport is linear over the coefficients. -/
instance linear_firstOrderTransport_functor :
    (firstOrderTransport.{w} e he hD h).functor.Linear S where
  map_smul φ s := ObjectProperty.hom_ext _ <|
    (ModuleCat.Algebra.restrictScalarsEquivalenceOfRingEquiv_linear
      (firstOrderAlgEquiv e he (baseChange S D))).map_smul φ.hom s

end Transport

section Coherence

variable {E F : derivationLieAlgebra k Λ} {χ χ' χ'' : Subalgebra.center k Λ →ₐ[k] S}

-- The lemmas below on components are not simp lemmas: `simp` first rewrites the objects in the
-- types of their left-hand sides, by the lemmas on the objects of the functors.

/-- Transport along the zero derivation is isomorphic to the identity, by the identity of the
underlying modules. -/
noncomputable def firstOrderTransportZero (χ : Subalgebra.center k Λ →ₐ[k] S) :
    (firstOrderTransport.{w} e he (D := (0 : derivationLieAlgebra k Λ)) continuous_const
      (χ := χ) (χ' := χ) (by rw [map_zero, Derivation.firstOrderCharacter_zero])).functor ≅ 𝟭 _ :=
  ((relativeDiscreteCentralCharacterModules χ).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules χ).ι
      (ModuleCat.restrictScalarsId' (firstOrderAlgEquiv e he
        (baseChange S (0 : derivationLieAlgebra k Λ))).toRingHom
        (RingHom.ext fun x => by
          simp only [baseChange_zero, firstOrderAlgEquiv_zero, RingEquiv.coe_toRingHom,
            AlgEquiv.coe_toRingEquiv, AlgEquiv.one_apply, RingHom.id_apply])))

/-- The map underlying the unit comparison of transport is that of restrictions of scalars. -/
theorem firstOrderTransportZero_hom_app_hom
    (h₀ : (firstOrderAlgEquiv e he (baseChange S (0 : derivationLieAlgebra k Λ))).toRingHom =
      RingHom.id (S ⊗[k] Λ))
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    ((firstOrderTransportZero e he χ).hom.app M).hom =
      (ModuleCat.restrictScalarsId' _ h₀).hom.app M.obj :=
  (rfl)

/-- The unit comparison of transport is the identity on elements. -/
theorem firstOrderTransportZero_hom_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((firstOrderTransportZero e he χ).hom.app M).hom.hom m = m :=
  (rfl)

/-- The inverse unit comparison of transport is the identity on elements. -/
theorem firstOrderTransportZero_inv_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((firstOrderTransportZero e he χ).inv.app M).hom.hom m = m :=
  (rfl)

/-- **Transport along a sum** `D + E` is transport along `D` followed by transport along `E`, by
the identity of the underlying modules. -/
noncomputable def firstOrderTransportAdd (hD : Continuous (D : Module.End k Λ))
    (hE : Continuous (E : Module.End k Λ))
    (hDE : Continuous ((D + E : derivationLieAlgebra k Λ) : Module.End k Λ))
    (h : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ')
    (h' : (restrictCenter k Λ E).firstOrderCharacter e he χ' = χ'') :
    (firstOrderTransport.{w} e he hDE
      (show (restrictCenter k Λ (D + E)).firstOrderCharacter e he χ = χ'' by
        rw [map_add, Derivation.firstOrderCharacter_add, h, h'])).functor ≅
      (firstOrderTransport e he hD h).functor ⋙ (firstOrderTransport e he hE h').functor :=
  ((relativeDiscreteCentralCharacterModules χ'').fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules χ).ι
      (ModuleCat.restrictScalarsComp' (firstOrderAlgEquiv e he (baseChange S E)).toRingHom
        (firstOrderAlgEquiv e he (baseChange S D)).toRingHom
        (firstOrderAlgEquiv e he (baseChange S (D + E))).toRingHom
        (RingHom.ext fun x => by
          simp only [baseChange_add, firstOrderAlgEquiv_add, RingEquiv.coe_toRingHom,
            AlgEquiv.coe_toRingEquiv, AlgEquiv.mul_apply, RingHom.comp_apply])))

section Add

variable (hD : Continuous (D : Module.End k Λ)) (hE : Continuous (E : Module.End k Λ))
  (hDE : Continuous ((D + E : derivationLieAlgebra k Λ) : Module.End k Λ))
  (h : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ')
  (h' : (restrictCenter k Λ E).firstOrderCharacter e he χ' = χ'')
  (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj)

/-- The map underlying the comparison for a sum of derivations is that of restrictions of
scalars. -/
theorem firstOrderTransportAdd_hom_app_hom
    (hcomp : (firstOrderAlgEquiv e he (baseChange S (D + E))).toRingHom =
      (firstOrderAlgEquiv e he (baseChange S D)).toRingHom.comp
        (firstOrderAlgEquiv e he (baseChange S E)).toRingHom) :
    ((firstOrderTransportAdd e he hD hE hDE h h').hom.app M).hom =
      (ModuleCat.restrictScalarsComp' _ _ _ hcomp).hom.app M.obj :=
  (rfl)

/-- The comparison for a sum of derivations is the identity on elements. -/
theorem firstOrderTransportAdd_hom_app_hom_hom_apply :
    ((firstOrderTransportAdd e he hD hE hDE h h').hom.app M).hom.hom m = m :=
  (rfl)

/-- The inverse comparison for a sum of derivations is the identity on elements. -/
theorem firstOrderTransportAdd_inv_app_hom_hom_apply :
    ((firstOrderTransportAdd e he hD hE hDE h h').inv.app M).hom.hom m = m :=
  (rfl)

end Add

omit [TopologicalSpace Λ] in
/-- If `e ⊗ D l` and `e ⊗ E l` act in the same way on a module for all `l`, so do the automorphisms
`1 + e D` and `1 + e E`. -/
private theorem firstOrderAlgEquiv_baseChange_smul_congr {M : ModuleCat.{w} (S ⊗[k] Λ)}
    (hDE : ∀ (l : Λ) (m : M),
      (e ⊗ₜ[k] (D : Module.End k Λ) l) • m = (e ⊗ₜ[k] (E : Module.End k Λ) l) • m)
    (x : S ⊗[k] Λ) (m : M) :
    firstOrderAlgEquiv e he (baseChange S D) x • m =
      firstOrderAlgEquiv e he (baseChange S E) x • m := by
  induction x using TensorProduct.inductionOn with
  | tmul s l =>
    have h (F : derivationLieAlgebra k Λ) :
        firstOrderAlgEquiv e he (baseChange S F) (s ⊗ₜ[k] l) • m =
          s • (((1 : S) ⊗ₜ[k] l) • m + (e ⊗ₜ[k] (F : Module.End k Λ) l) • m) := by
      rw [← add_smul, ← firstOrderAlgEquiv_baseChange_one_tmul F e he, ← smul_assoc, ← map_smul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, h, hDE]
  | add x y hx hy => rw [map_add, map_add, add_smul, add_smul, hx, hy]

omit [TopologicalSpace Λ] in
/-- If `e ⊗ D l` and `e ⊗ E l` act in the same way on a module, its restrictions of scalars along
`1 + e D` and `1 + e E` are isomorphic, by the identity. -/
private noncomputable def firstOrderRestrictionIsoOfSMulEq {M : ModuleCat.{w} (S ⊗[k] Λ)}
    (hDE : ∀ (l : Λ) (m : M),
      (e ⊗ₜ[k] (D : Module.End k Λ) l) • m = (e ⊗ₜ[k] (E : Module.End k Λ) l) • m) :
    (ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S D)).toRingHom).obj M ≅
      (ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S E)).toRingHom).obj M :=
  (firstOrderAlgEquiv e he (baseChange S D)).toRingHom.restrictScalarsIsoOfAddEquiv
    (W := (ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S E)).toRingHom).obj M)
    (AddEquiv.refl M)
    -- `x` acts on the restriction along `1 + e E` as `(1 + e E) x` acts on `M`, by definition.
    (firstOrderAlgEquiv_baseChange_smul_congr e he hDE)

omit [TopologicalSpace Λ] in
private theorem firstOrderRestrictionIsoOfSMulEq_hom_apply
    {M : ModuleCat.{w} (S ⊗[k] Λ)}
    (hDE : ∀ (l : Λ) (m : M),
      (e ⊗ₜ[k] (D : Module.End k Λ) l) • m = (e ⊗ₜ[k] (E : Module.End k Λ) l) • m) (m : M) :
    (firstOrderRestrictionIsoOfSMulEq e he hDE).hom m = m :=
  (firstOrderAlgEquiv e he (baseChange S D)).toRingHom.restrictScalarsIsoOfAddEquiv_hom_apply
    (W := (ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S E)).toRingHom).obj M)
    (AddEquiv.refl M)
    (firstOrderAlgEquiv_baseChange_smul_congr e he hDE) m

omit [TopologicalSpace Λ] in
private theorem firstOrderRestrictionIsoOfSMulEq_inv_apply
    {M : ModuleCat.{w} (S ⊗[k] Λ)}
    (hDE : ∀ (l : Λ) (m : M),
      (e ⊗ₜ[k] (D : Module.End k Λ) l) • m = (e ⊗ₜ[k] (E : Module.End k Λ) l) • m) (m : M) :
    (firstOrderRestrictionIsoOfSMulEq e he hDE).inv m = m :=
  (firstOrderAlgEquiv e he (baseChange S D)).toRingHom.restrictScalarsIsoOfAddEquiv_inv_apply
    (W := (ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S E)).toRingHom).obj M)
    (AddEquiv.refl M)
    (firstOrderAlgEquiv_baseChange_smul_congr e he hDE) m

/-- **Transport depends on `D` only through the operators `e ⊗ D l` on the modules in `C(χ)`.** If
`D` and `E` give the same operators, the transports along `D` and `E` are isomorphic, by the
identity of the underlying modules. -/
noncomputable def firstOrderTransportIsoOfSMulEq (hD : Continuous (D : Module.End k Λ))
    (hE : Continuous (E : Module.End k Λ))
    (h : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ')
    (h' : (restrictCenter k Λ E).firstOrderCharacter e he χ = χ')
    (hDE : ∀ M : ModuleCat.{w} (S ⊗[k] Λ), relativeDiscreteCentralCharacterModules χ M →
      ∀ (l : Λ) (m : M),
        (e ⊗ₜ[k] (D : Module.End k Λ) l) • m = (e ⊗ₜ[k] (E : Module.End k Λ) l) • m) :
    (firstOrderTransport.{w} e he hD h).functor ≅ (firstOrderTransport e he hE h').functor :=
  NatIso.ofComponents (fun M => (relativeDiscreteCentralCharacterModules χ').isoMk <|
    firstOrderRestrictionIsoOfSMulEq e he (hDE M.obj M.property))
    fun {M N} φ => ObjectProperty.hom_ext _ <| ConcreteCategory.hom_ext _ _ fun m =>
      -- Transport does not change the maps underlying morphisms
      -- (`firstOrderTransport_functor_map_hom`), so both composites send `m` to `φ m`.
      (firstOrderRestrictionIsoOfSMulEq_hom_apply e he (hDE N.obj N.property) (φ.hom m)).trans
        (congrArg φ.hom
          (firstOrderRestrictionIsoOfSMulEq_hom_apply e he (hDE M.obj M.property) m)).symm

section SMulEq

variable (hD : Continuous (D : Module.End k Λ)) (hE : Continuous (E : Module.End k Λ))
  (h : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ')
  (h' : (restrictCenter k Λ E).firstOrderCharacter e he χ = χ')
  (hDE : ∀ M : ModuleCat.{w} (S ⊗[k] Λ), relativeDiscreteCentralCharacterModules χ M →
    ∀ (l : Λ) (m : M),
      (e ⊗ₜ[k] (D : Module.End k Λ) l) • m = (e ⊗ₜ[k] (E : Module.End k Λ) l) • m)
  (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj)

/-- The comparison for derivations with the same operators is the identity on elements. -/
theorem firstOrderTransportIsoOfSMulEq_hom_app_hom_hom_apply :
    ((firstOrderTransportIsoOfSMulEq e he hD hE h h' hDE).hom.app M).hom.hom m = m :=
  firstOrderRestrictionIsoOfSMulEq_hom_apply e he (hDE M.obj M.property) m

/-- The inverse comparison for derivations with the same operators is the identity on elements. -/
theorem firstOrderTransportIsoOfSMulEq_inv_app_hom_hom_apply :
    ((firstOrderTransportIsoOfSMulEq e he hD hE h h' hDE).inv.app M).hom.hom m = m :=
  firstOrderRestrictionIsoOfSMulEq_inv_apply e he (hDE M.obj M.property) m

end SMulEq

/-- **Transport depends on the derivation only up to inner derivations.** If `E = D + ad b`, the
transports along `D` and `E` have the same target, and multiplication by `1 + e ⊗ b` is an
isomorphism between them. The comparison is indexed by the element `b`, not only by `ad b`: a
central change of `b` changes it by a central unit. -/
noncomputable def firstOrderTransportInnerIso (hD : Continuous (D : Module.End k Λ))
    (hE : Continuous (E : Module.End k Λ))
    (h : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ') (b : Λ)
    (hb : E = D + innerDerivation k b) :
    (firstOrderTransport.{w} e he hD h).functor ≅ (firstOrderTransport e he hE
      (show (restrictCenter k Λ E).firstOrderCharacter e he χ = χ' by
        rw [hb, restrictCenter_add_innerDerivation, h])).functor :=
  ((relativeDiscreteCentralCharacterModules χ').fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules χ).ι
      (firstOrderRestrictionInnerIso he ((1 : S) ⊗ₜ[k] b)
        (baseChange_eq_add_innerDerivation S hb)))

section Inner

variable {hD : Continuous (D : Module.End k Λ)} {hE : Continuous (E : Module.End k Λ)}
  {hF : Continuous (F : Module.End k Λ)}
  {h : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ'}

/-- The map underlying the inner comparison is that of restrictions of scalars. -/
theorem firstOrderTransportInnerIso_hom_app_hom (b : Λ) (hb : E = D + innerDerivation k b)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    ((firstOrderTransportInnerIso e he hD hE h b hb).hom.app M).hom =
      (firstOrderRestrictionInnerIso he ((1 : S) ⊗ₜ[k] b)
        (baseChange_eq_add_innerDerivation S hb)).hom.app M.obj :=
  (rfl)

/-- The inner comparison is multiplication by `1 + e ⊗ b`. -/
theorem firstOrderTransportInnerIso_hom_app_hom_hom_apply (b : Λ)
    (hb : E = D + innerDerivation k b)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((firstOrderTransportInnerIso e he hD hE h b hb).hom.app M).hom.hom m =
      (1 + e ⊗ₜ[k] b : S ⊗[k] Λ) • m := by
  have h₁ := firstOrderRestrictionInnerIso_hom_app_apply he ((1 : S) ⊗ₜ[k] b)
    (D := baseChange S D) (E := baseChange S E)
    (baseChange_eq_add_innerDerivation S hb) M.obj m
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h₁
  rw [firstOrderTransportInnerIso_hom_app_hom]
  -- The module underlying the transport of `M` is the restriction of scalars of `M.obj`, by
  -- definition (`firstOrderTransport_functor_obj_obj`), so `h₁` is the goal up to unfolding.
  exact h₁

/-- The map underlying the inverse inner comparison is that of restrictions of scalars. -/
theorem firstOrderTransportInnerIso_inv_app_hom (b : Λ) (hb : E = D + innerDerivation k b)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    ((firstOrderTransportInnerIso e he hD hE h b hb).inv.app M).hom =
      (firstOrderRestrictionInnerIso he ((1 : S) ⊗ₜ[k] b)
        (baseChange_eq_add_innerDerivation S hb)).inv.app M.obj :=
  (rfl)

/-- The inverse inner comparison is multiplication by `1 - e ⊗ b`. -/
theorem firstOrderTransportInnerIso_inv_app_hom_hom_apply (b : Λ)
    (hb : E = D + innerDerivation k b)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((firstOrderTransportInnerIso e he hD hE h b hb).inv.app M).hom.hom m =
      (1 - e ⊗ₜ[k] b : S ⊗[k] Λ) • m := by
  have h₁ := firstOrderRestrictionInnerIso_inv_app_apply he ((1 : S) ⊗ₜ[k] b)
    (D := baseChange S D) (E := baseChange S E)
    (baseChange_eq_add_innerDerivation S hb) M.obj m
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h₁
  rw [firstOrderTransportInnerIso_inv_app_hom]
  -- The module underlying the transport of `M` is the restriction of scalars of `M.obj`, by
  -- definition (`firstOrderTransport_functor_obj_obj`), so `h₁` is the goal up to unfolding.
  exact h₁

/-- The comparison for derivations with the same operators, followed by an inner comparison, is
multiplication by `1 + e ⊗ b`. -/
theorem firstOrderTransportIsoOfSMulEq_trans_innerIso_hom_app_hom_hom_apply
    (h' : (restrictCenter k Λ E).firstOrderCharacter e he χ = χ')
    (hDE : ∀ M : ModuleCat.{w} (S ⊗[k] Λ), relativeDiscreteCentralCharacterModules χ M →
      ∀ (l : Λ) (m : M),
        (e ⊗ₜ[k] (D : Module.End k Λ) l) • m = (e ⊗ₜ[k] (E : Module.End k Λ) l) • m)
    (b : Λ) (hb : F = E + innerDerivation k b)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((firstOrderTransportIsoOfSMulEq e he hD hE h h' hDE ≪≫
      firstOrderTransportInnerIso e he hE hF h' b hb).hom.app M).hom.hom m =
        (1 + e ⊗ₜ[k] b : S ⊗[k] Λ) • m := by
  rw [Iso.trans_hom, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp]
  -- The module underlying the transport of `M` is the restriction of scalars of `M.obj`, by
  -- definition (`firstOrderTransport_functor_obj_obj`), so the terms match up to unfolding.
  exact (LinearMap.comp_apply _ _ m).trans <|
    (firstOrderTransportInnerIso_hom_app_hom_hom_apply e he b hb M _).trans
      (congrArg _ (firstOrderTransportIsoOfSMulEq_hom_app_hom_hom_apply ..))

/-- Reversing the inner comparison negates the witness. -/
theorem firstOrderTransportInnerIso_symm (b : Λ) (hb : E = D + innerDerivation k b) :
    (firstOrderTransportInnerIso.{w} e he hD hE h b hb).symm =
      firstOrderTransportInnerIso e he hE hD _ (-b)
        (by rw [hb, map_neg, add_neg_cancel_right]) := by
  ext M : 4
  have := congrArg (fun i => i.hom.app M.obj) (firstOrderRestrictionInnerIso_symm he
    ((1 : S) ⊗ₜ[k] b) (D := baseChange S D) (E := baseChange S E)
    (baseChange_eq_add_innerDerivation S hb))
  simp only [← TensorProduct.tmul_neg] at this
  -- By definition, the maps underlying the comparisons are those of restrictions of scalars.
  exact this

/-- The zero witness gives the identity comparison. -/
@[simp]
theorem firstOrderTransportInnerIso_zero :
    firstOrderTransportInnerIso.{w} e he hD hD h 0 (by simp) = Iso.refl _ := by
  ext M : 4
  refine (firstOrderTransportInnerIso_hom_app_hom ..).trans ?_
  simp only [TensorProduct.tmul_zero, firstOrderRestrictionInnerIso_zero]
  -- Both sides are the identity of the module underlying the transport of `M`.
  rfl

/-- Successive inner comparisons add the witnesses. -/
theorem firstOrderTransportInnerIso_trans (b c : Λ) (hb : E = D + innerDerivation k b)
    (hc : F = E + innerDerivation k c) :
    firstOrderTransportInnerIso.{w} e he hD hE h b hb ≪≫
        firstOrderTransportInnerIso e he hE hF _ c hc =
      firstOrderTransportInnerIso e he hD hF h (b + c)
        (by rw [hc, hb, map_add, add_assoc]) := by
  ext M : 4
  have := congrArg (fun i => i.hom.app M.obj) (firstOrderRestrictionInnerIso_trans he
    ((1 : S) ⊗ₜ[k] b) ((1 : S) ⊗ₜ[k] c) (D := baseChange S D) (E := baseChange S E)
    (F := baseChange S F) (baseChange_eq_add_innerDerivation S hb)
    (baseChange_eq_add_innerDerivation S hc))
  simp only [← TensorProduct.tmul_add] at this
  -- By definition, the maps underlying the comparisons are those of restrictions of scalars.
  exact this

end Inner

end Coherence

end Discrete

end derivationLieAlgebra
end TauCeti

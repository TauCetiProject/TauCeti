/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Restriction
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IsGaloisGroup.Basic
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Points of an affine group with their Galois action

Let `G` be an affine group over a field `k`, with coordinate Hopf algebra `A`, and let `L/k` be a
field extension. The group `G(L)` of `L`-valued points, that is, of `k`-algebra homomorphisms
`A → L`, carries the action of `Gal(L/k)` through the values, `(σ • g) a = σ (g a)`. With the
discrete topology on `G(L)` this is the coefficient group of the Galois cohomology of `G`.

This file defines `TauCeti.GaloisPoints k A L`, a copy of `G(L)` with the discrete topology and the
Galois action. It is a separate type because `L` may carry a topology of its own, for instance as
an algebraic extension of a local field, and `G(L)` then has another topology. The action is
continuous when `G` is of finite type and `L/k` is algebraic. For algebraic `L/k` and arbitrary `G`
the automorphisms carrying one given point to another form a closed set. Over a Galois extension its
fixed points are the rational points `G(k)`.

## Main definitions

* `TauCeti.GaloisPoints k A L`: the group `G(L)`, discrete, with its Galois action.
* `TauCeti.GaloisPoints.equiv`: its identification with the convolution group of points.
* `TauCeti.GaloisPoints.map`: functoriality in the affine group.
* `TauCeti.GaloisPoints.mapValue`: extension of scalars `G(L) → G(M)` along a homomorphism `L → M`.
* `TauCeti.GaloisPoints.ofRational`: extension of scalars `G(k) → G(L)`.
* `TauCeti.GaloisPoints.fixedPointsEquiv`: over a Galois extension, `G(k) ≃* G(L)^{Gal(L/k)}`.

## Main results

* `TauCeti.GaloisPoints.isEmbedding_map_of_surjective`: the inclusion of a closed subgroup is a
  topological embedding on points.
* `TauCeti.GaloisPoints.mapValue_toAlgHom_mapValue_restrictNormalHom`: extension of scalars
  `G(L) → G(M)` is equivariant along the restriction `Gal(M/K) → Gal(L/K)`.
* `TauCeti.GaloisPoints.isOpen_stabilizer_of_map`: for `L/k` algebraic, a point has open stabilizer
  if its image under a homomorphism of finite type has one, for instance if the image is rational.
* `TauCeti.GaloisPoints.mem_range_mapValue_iff`: Galois descent for points of `G(M)` along an
  embedding `L → M`.
* `TauCeti.GaloisPoints.exists_eq_inv_mul_mapValue_of_tower`: a `1`-cocycle in `G(L)` is a
  coboundary if its inflation to a larger extension is one.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, II.1 and III.1.
-/

public section

open WithConv

namespace TauCeti

section Defs

variable (k A L : Type*) [CommSemiring k] [Semiring A] [_root_.HopfAlgebra k A]
  [CommSemiring L] [Algebra k L]

-- Exposed because the compiler needs the same representation of this type in importing modules.
/-- The group `G(L)` of `L`-valued points of the affine group `G` with coordinate Hopf algebra `A`
over `k`, with the discrete topology and the action of `Gal(L/k)` on values. -/
@[expose] def GaloisPoints : Type _ := WithConv (A →ₐ[k] L)

namespace GaloisPoints

noncomputable instance : Group (GaloisPoints k A L) :=
  inferInstanceAs (Group (WithConv (A →ₐ[k] L)))

/-- The points of a commutative affine group form a commutative group. -/
noncomputable instance [Coalgebra.IsCocomm k A] : CommGroup (GaloisPoints k A L) :=
  inferInstanceAs (CommGroup (WithConv (A →ₐ[k] L)))

instance : TopologicalSpace (GaloisPoints k A L) := ⊥

instance : DiscreteTopology (GaloisPoints k A L) := ⟨rfl⟩

/-- The identification of the convolution group of algebra homomorphisms `A →ₐ[k] L` with
`GaloisPoints k A L`. -/
noncomputable def equiv : WithConv (A →ₐ[k] L) ≃* GaloisPoints k A L := MulEquiv.refl _

variable {k A L}

/-- Two points are equal when they have the same values on the coordinate algebra. -/
@[ext]
theorem ext {x y : GaloisPoints k A L}
    (h : ∀ a, ((equiv k A L).symm x).ofConv a = ((equiv k A L).symm y).ofConv a) : x = y :=
  (equiv k A L).symm.injective <| WithConv.ext <| AlgHom.ext h

/-- The Galois action on points is the action of `L ≃ₐ[k] L` on algebra homomorphisms `A →ₐ[k] L`
by postcomposition. -/
noncomputable instance : SMul (L ≃ₐ[k] L) (GaloisPoints k A L) where
  smul σ x := equiv k A L (toConv (σ • ((equiv k A L).symm x).ofConv))

/-- The homomorphism underlying `σ • x` is the postcomposition of the one underlying `x`
with `σ`. -/
theorem ofConv_equiv_symm_smul (σ : L ≃ₐ[k] L) (x : GaloisPoints k A L) :
    ((equiv k A L).symm (σ • x)).ofConv = σ • ((equiv k A L).symm x).ofConv :=
  (rfl)

/-- The Galois action on points is postcomposition with the automorphism. -/
theorem equiv_symm_smul (σ : L ≃ₐ[k] L) (x : GaloisPoints k A L) :
    (equiv k A L).symm (σ • x) = AlgHom.mapValue σ.toAlgHom ((equiv k A L).symm x) := by
  apply WithConv.ext
  rw [ofConv_equiv_symm_smul, AlgEquiv.smul_algHom_def, AlgHom.mapValue_apply, ofConv_toConv]

/-- The Galois action on points is postcomposition with the automorphism. -/
theorem smul_equiv (σ : L ≃ₐ[k] L) (x : WithConv (A →ₐ[k] L)) :
    σ • equiv k A L x = equiv k A L (AlgHom.mapValue σ.toAlgHom x) := by
  rw [← MulEquiv.symm_apply_eq, equiv_symm_smul, MulEquiv.symm_apply_apply]

/-- The Galois action on points applies the automorphism to the values. -/
@[simp]
theorem equiv_symm_smul_apply (σ : L ≃ₐ[k] L) (x : GaloisPoints k A L) (a : A) :
    ((equiv k A L).symm (σ • x)).ofConv a = σ (((equiv k A L).symm x).ofConv a) := by
  rw [ofConv_equiv_symm_smul, AlgEquiv.smul_algHom_apply]

noncomputable instance : MulDistribMulAction (L ≃ₐ[k] L) (GaloisPoints k A L) where
  __ := Function.Injective.mulAction (fun x : GaloisPoints k A L ↦ ((equiv k A L).symm x).ofConv)
    (WithConv.ofConv_injective.comp (equiv k A L).symm.injective) ofConv_equiv_symm_smul
  smul_mul σ x y := by
    obtain ⟨x, rfl⟩ := (equiv k A L).surjective x
    obtain ⟨y, rfl⟩ := (equiv k A L).surjective y
    simp only [smul_equiv, ← map_mul]
  smul_one σ := by
    rw [← map_one (equiv k A L), smul_equiv, map_one]

/-- An automorphism fixes a point exactly when it fixes the underlying algebra homomorphism. -/
theorem smul_eq_self_iff {σ : L ≃ₐ[k] L} {x : GaloisPoints k A L} :
    σ • x = x ↔ σ • ((equiv k A L).symm x).ofConv = ((equiv k A L).symm x).ofConv := by
  rw [← ofConv_equiv_symm_smul]
  exact (WithConv.ofConv_injective.comp (equiv k A L).symm.injective).eq_iff.symm

/-- The relation `b = g a σ(g)⁻¹` between points, in terms of the convolution group of points. -/
theorem equiv_symm_mul_mul_mapValue_inv_eq_iff {σ : L ≃ₐ[k] L} {a b g : GaloisPoints k A L} :
    (equiv k A L).symm g * (equiv k A L).symm a *
        (AlgHom.mapValue (σ : L →ₐ[k] L) ((equiv k A L).symm g))⁻¹ = (equiv k A L).symm b ↔
      b = g * a * (σ • g)⁻¹ := by
  have h : AlgHom.mapValue (σ : L →ₐ[k] L) ((equiv k A L).symm g) =
      (equiv k A L).symm (σ • g) := (equiv_symm_smul σ g).symm
  rw [h, ← map_inv, ← map_mul, ← map_mul, EmbeddingLike.apply_eq_iff_eq, eq_comm]

section Map

variable {B : Type*} [Semiring B] [_root_.HopfAlgebra k B]

variable (L) in
/-- The homomorphism `G(L) → G'(L)` of a homomorphism `G → G'` of affine groups, given by a
bialgebra homomorphism of the coordinate algebras in the opposite direction. -/
noncomputable def map (φ : A →ₐc[k] B) : GaloisPoints k B L →ₜ* GaloisPoints k A L where
  toMonoidHom := (equiv k A L).toMonoidHom.comp <|
    (BialgHom.mapDomain φ).comp (equiv k B L).symm.toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

/-- The map on points is precomposition with the map of coordinate algebras. -/
@[simp]
theorem map_equiv (φ : A →ₐc[k] B) (x : WithConv (B →ₐ[k] L)) :
    map L φ (equiv k B L x) = equiv k A L (BialgHom.mapDomain φ x) :=
  (rfl)

/-- The values of the image of a point under a homomorphism of affine groups. -/
@[simp]
theorem equiv_symm_map_apply (φ : A →ₐc[k] B) (x : GaloisPoints k B L) (a : A) :
    ((equiv k A L).symm (map L φ x)).ofConv a = ((equiv k B L).symm x).ofConv (φ a) := by
  obtain ⟨x, rfl⟩ := (equiv k B L).surjective x
  rw [map_equiv, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    BialgHom.mapDomain_apply_apply]

/-- The map on points with the discrete topology is injective exactly when the map on the
convolution groups of points is. -/
theorem map_injective_iff {φ : A →ₐc[k] B} :
    Function.Injective (map L φ) ↔ Function.Injective (BialgHom.mapDomain (A := L) φ) := by
  rw [← EquivLike.injective_comp (equiv k B L), ← EquivLike.comp_injective _ (equiv k A L)]
  exact iff_of_eq (congrArg _ (funext (map_equiv φ)))

variable (k A L) in
/-- The identity of an affine group is the identity on points. -/
@[simp]
theorem map_id : map L (BialgHom.id k A) = ContinuousMonoidHom.id (GaloisPoints k A L) := by
  ext x a
  simp

/-- The map on points of a composite of homomorphisms of affine groups. -/
theorem map_comp {C : Type*} [Semiring C] [_root_.HopfAlgebra k C] (ψ : B →ₐc[k] C)
    (φ : A →ₐc[k] B) : map L (ψ.comp φ) = (map L φ).comp (map L ψ) := by
  ext x a
  simp

/-- Homomorphisms of affine groups over `k` commute with the Galois action on points. -/
@[simp]
theorem map_smul (φ : A →ₐc[k] B) (σ : L ≃ₐ[k] L) (x : GaloisPoints k B L) :
    map L φ (σ • x) = σ • map L φ x := by
  obtain ⟨x, rfl⟩ := (equiv k B L).surjective x
  rw [smul_equiv, map_equiv, map_equiv, smul_equiv, BialgHom.mapDomain_mapValue_apply]

/-- A closed immersion of affine groups is injective on points. -/
theorem map_injective_of_surjective {φ : A →ₐc[k] B} (hφ : Function.Surjective φ) :
    Function.Injective (map L φ) :=
  map_injective_iff.2 (φ.mapDomain_injective_of_surjective hφ)

/-- An isomorphism of affine groups is bijective on points. -/
theorem map_bijective_of_bijective {φ : A →ₐc[k] B} (hφ : Function.Bijective φ) :
    Function.Bijective (map L φ) := by
  have he : (BialgEquiv.ofBijective φ hφ).toBialgHom = φ :=
    BialgHom.ext fun x ↦ congrFun (BialgEquiv.coe_ofBijective φ hφ) x
  have hmap : Function.Bijective (BialgHom.mapDomain (A := L) φ) := by
    rw [← he, ← funext (BialgEquiv.mapDomainMulEquiv_apply (A := L) _)]
    exact MulEquiv.bijective _
  have hcomp : map L φ ∘ equiv k B L = equiv k A L ∘ BialgHom.mapDomain φ := funext (map_equiv φ)
  rw [← EquivLike.bijective_comp (equiv k B L), hcomp]
  exact (equiv k A L).bijective.comp hmap

/-- A closed immersion of affine groups is a topological embedding of the discrete groups of
points. -/
theorem isEmbedding_map_of_surjective {φ : A →ₐc[k] B} (hφ : Function.Surjective φ) :
    Topology.IsEmbedding (map L φ) :=
  (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
    (map_injective_of_surjective hφ) fun _ _ ↦ isClosed_discrete _).isEmbedding

end Map

section MapValue

variable {k : Type*} (A : Type*) {L M N : Type*} [CommSemiring k] [Semiring A]
  [_root_.HopfAlgebra k A] [CommSemiring L] [Algebra k L] [CommSemiring M] [Algebra k M]
  [CommSemiring N] [Algebra k N]

/-- Extension of scalars `G(L) → G(M)` along a homomorphism `τ : L →ₐ[k] M`. -/
noncomputable def mapValue (τ : L →ₐ[k] M) : GaloisPoints k A L →ₜ* GaloisPoints k A M where
  toMonoidHom := (equiv k A M).toMonoidHom.comp <|
    (AlgHom.mapValue τ).comp (equiv k A L).symm.toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

/-- Extension of scalars is postcomposition with the homomorphism of value algebras. -/
@[simp]
theorem mapValue_equiv (τ : L →ₐ[k] M) (x : WithConv (A →ₐ[k] L)) :
    mapValue A τ (equiv k A L x) = equiv k A M (AlgHom.mapValue τ x) := by
  simp [mapValue]

variable {A}

/-- The homomorphism `A → M` underlying the image of a point under extension of scalars is the
composite of the one underlying the point with `L → M`. -/
theorem equiv_symm_mapValue (τ : L →ₐ[k] M) (x : GaloisPoints k A L) :
    (equiv k A M).symm (mapValue A τ x) = AlgHom.mapValue τ ((equiv k A L).symm x) := by
  obtain ⟨x, rfl⟩ := (equiv k A L).surjective x
  rw [mapValue_equiv, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

/-- The values of the image of a point under extension of scalars. -/
@[simp]
theorem equiv_symm_mapValue_apply (τ : L →ₐ[k] M) (x : GaloisPoints k A L) (a : A) :
    ((equiv k A M).symm (mapValue A τ x)).ofConv a = τ (((equiv k A L).symm x).ofConv a) := by
  rw [equiv_symm_mapValue, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]

variable (k A L) in
/-- Extension of scalars along the identity is the identity. -/
@[simp]
theorem mapValue_id : mapValue A (AlgHom.id k L) = .id (GaloisPoints k A L) := by
  ext x a
  simp

/-- Extension of scalars along a composite is the composite of the extensions of scalars. -/
theorem mapValue_comp (υ : M →ₐ[k] N) (τ : L →ₐ[k] M) :
    mapValue A (υ.comp τ) = (mapValue A υ).comp (mapValue A τ) := by
  ext x a
  simp

/-- Extension of scalars along an injective homomorphism is injective. -/
theorem mapValue_injective {τ : L →ₐ[k] M} (hτ : Function.Injective τ) :
    Function.Injective (mapValue A τ) :=
  (equiv k A M).injective.comp <|
    (AlgHom.mapValue_injective hτ).comp (equiv k A L).symm.injective

/-- Extension of scalars along an injective homomorphism is a topological embedding of discrete
groups. -/
theorem isEmbedding_mapValue {τ : L →ₐ[k] M} (hτ : Function.Injective τ) :
    Topology.IsEmbedding (mapValue A τ) :=
  (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
    (mapValue_injective hτ) fun _ _ ↦ isClosed_discrete _).isEmbedding

/-- Extension of scalars along `τ` is equivariant for automorphisms `σ` of `L` and `g` of `M` that
`τ` intertwines. -/
theorem mapValue_smul {τ : L →ₐ[k] M} {σ : L ≃ₐ[k] L} {g : M ≃ₐ[k] M}
    (h : ∀ x, τ (σ x) = g (τ x)) (x : GaloisPoints k A L) :
    mapValue A τ (σ • x) = g • mapValue A τ x := by
  ext a
  simp [h]

/-- If `τ` intertwines the automorphisms `σ` of `L` and `g` of `M`, extension of scalars along `τ`
carries the `σ`-twisted conjugate `y x σ(y)⁻¹` to the `g`-twisted conjugate. -/
theorem mapValue_mul_mul_smul_inv {τ : L →ₐ[k] M} {σ : L ≃ₐ[k] L} {g : M ≃ₐ[k] M}
    (h : ∀ x, τ (σ x) = g (τ x)) (y x : GaloisPoints k A L) :
    mapValue A τ (y * x * (σ • y)⁻¹) =
      mapValue A τ y * mapValue A τ x * (g • mapValue A τ y)⁻¹ := by
  rw [map_mul, map_mul, map_inv, mapValue_smul h]

/-- Extension of scalars along an automorphism is the Galois action. -/
@[simp]
theorem mapValue_algEquiv (σ : L ≃ₐ[k] L) (x : GaloisPoints k A L) :
    mapValue A (σ : L →ₐ[k] L) x = σ • x := by
  ext a
  simp

/-- Extension of scalars is natural in the affine group. -/
@[simp]
theorem map_mapValue {B : Type*} [Semiring B] [_root_.HopfAlgebra k B] (φ : A →ₐc[k] B)
    (τ : L →ₐ[k] M) (x : GaloisPoints k B L) :
    map M φ (mapValue B τ x) = mapValue A τ (map L φ x) := by
  ext a
  simp

end MapValue

section Rational

variable (k A L) in
/-- Extension of scalars `G(k) → G(L)` on rational points. -/
noncomputable def ofRational : WithConv (A →ₐ[k] k) →* GaloisPoints k A L :=
  (equiv k A L).toMonoidHom.comp (AlgHom.mapValue (Algebra.ofId k L))

/-- The point of `G(L)` defined by a rational point. -/
theorem ofRational_apply (x : WithConv (A →ₐ[k] k)) :
    ofRational k A L x = equiv k A L (AlgHom.mapValue (Algebra.ofId k L) x) :=
  (rfl)

/-- The values of the point of `G(L)` defined by a rational point. -/
@[simp]
theorem equiv_symm_ofRational_apply (x : WithConv (A →ₐ[k] k)) (a : A) :
    ((equiv k A L).symm (ofRational k A L x)).ofConv a = algebraMap k L (x.ofConv a) := by
  rw [ofRational_apply, MulEquiv.symm_apply_apply, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_apply, Algebra.ofId_apply]

/-- Rational points are fixed by the Galois action. -/
@[simp]
theorem smul_ofRational (σ : L ≃ₐ[k] L) (x : WithConv (A →ₐ[k] k)) :
    σ • ofRational k A L x = ofRational k A L x := by
  refine smul_eq_self_iff.mpr (AlgEquiv.smul_algHom_eq_self_iff.mpr fun a ↦ ?_)
  rw [equiv_symm_ofRational_apply, AlgEquiv.commutes]

/-- Homomorphisms of affine groups over `k` commute with extension of scalars on rational points. -/
@[simp]
theorem map_ofRational {B : Type*} [Semiring B] [_root_.HopfAlgebra k B] (φ : A →ₐc[k] B)
    (x : WithConv (B →ₐ[k] k)) :
    map L φ (ofRational k B L x) = ofRational k A L (BialgHom.mapDomain φ x) := by
  rw [ofRational_apply, map_equiv, BialgHom.mapDomain_mapValue_apply, ofRational_apply]

/-- Extending scalars of a rational point to `L` and then to `M` is extending them to `M`. -/
@[simp]
theorem mapValue_ofRational {M : Type*} [CommSemiring M] [Algebra k M] (τ : L →ₐ[k] M)
    (x : WithConv (A →ₐ[k] k)) : mapValue A τ (ofRational k A L x) = ofRational k A M x := by
  ext a
  simp

variable [FaithfulSMul k L]

variable (k A L) in
/-- If `k → L` is injective, for instance for an extension of fields, extension of scalars is
injective on rational points. -/
theorem ofRational_injective : Function.Injective (ofRational k A L) :=
  (equiv k A L).injective.comp
    (AlgHom.mapValue_injective (FaithfulSMul.algebraMap_injective k L))

/-- If `k` is the ring of invariants of `L`, for instance if `L/k` is a Galois extension of fields,
a point is rational exactly when it is fixed by the Galois action. -/
theorem mem_range_ofRational_iff [Algebra.IsInvariant k L (L ≃ₐ[k] L)] {x : GaloisPoints k A L} :
    x ∈ (ofRational k A L).range ↔ ∀ σ : L ≃ₐ[k] L, σ • x = x := by
  obtain ⟨t, rfl⟩ := (equiv k A L).surjective x
  simp only [smul_equiv, EmbeddingLike.apply_eq_iff_eq]
  refine Iff.trans ?_ (AlgHom.mem_mrange_mapValue_toAlgHom_iff k)
  simp only [MonoidHom.mem_range, MonoidHom.mem_mrange, ofRational_apply,
    EmbeddingLike.apply_eq_iff_eq]
  -- `Algebra.ofId k L` is by definition the structure map of the tower `k → k → L`.
  rfl

variable (k A L) in
/-- If `k` is the ring of invariants of `L`, for instance if `L/k` is a Galois extension of fields,
the rational points `G(k)` are the Galois-fixed points of `G(L)`. -/
noncomputable def fixedPointsEquiv [Algebra.IsInvariant k L (L ≃ₐ[k] L)] :
    WithConv (A →ₐ[k] k) ≃* FixedPoints.subgroup (L ≃ₐ[k] L) (GaloisPoints k A L) :=
  (MonoidHom.ofInjective (ofRational_injective k A L)).trans <|
    MulEquiv.subgroupCongr <| Subgroup.ext fun _ ↦
      mem_range_ofRational_iff.trans (FixedPoints.mem_subgroup ..).symm

/-- The Galois-fixed point of a rational point is its extension of scalars. -/
@[simp]
theorem coe_fixedPointsEquiv [Algebra.IsInvariant k L (L ≃ₐ[k] L)] (x : WithConv (A →ₐ[k] k)) :
    (fixedPointsEquiv k A L x : GaloisPoints k A L) = ofRational k A L x := by
  rw [fixedPointsEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MonoidHom.ofInjective_apply]

/-- The rational point of a Galois-fixed point extends to that point. -/
@[simp]
theorem ofRational_fixedPointsEquiv_symm [Algebra.IsInvariant k L (L ≃ₐ[k] L)]
    (x : FixedPoints.subgroup (L ≃ₐ[k] L) (GaloisPoints k A L)) :
    ofRational k A L ((fixedPointsEquiv k A L).symm x) = x := by
  rw [← coe_fixedPointsEquiv, MulEquiv.apply_symm_apply]

end Rational

end GaloisPoints

end Defs

namespace GaloisPoints

variable {k A L : Type*} [Field k] [Semiring A] [_root_.HopfAlgebra k A] [Field L] [Algebra k L]

/-- For an affine group of finite type and an algebraic extension `L/k`, the Galois action on the
discrete group `G(L)` is continuous: a point takes its values in a finite extension of `k`. -/
instance [Algebra.FiniteType k A] [Algebra.IsIntegral k L] :
    ContinuousSMul (L ≃ₐ[k] L) (GaloisPoints k A L) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ ?_
  convert AlgHom.stabilizer_isOpen_of_finiteType ((equiv k A L).symm x).ofConv
    fun a ↦ Algebra.IsIntegral.isIntegral _ using 1
  exact Set.ext fun _ ↦ smul_eq_self_iff

/-- For an algebraic extension `L/k`, the automorphisms carrying a point `x` of `G(L)` to a point
`y` form a closed set. In contrast to the continuity of the action, this does not need `G` to be of
finite type. -/
theorem isClosed_setOfPred_smul_eq [Algebra.IsIntegral k L] (x y : GaloisPoints k A L) :
    IsClosed {σ : L ≃ₐ[k] L | σ • x = y} := by
  have h : {σ : L ≃ₐ[k] L | σ • x = y} = ⋂ a : A,
      {σ | σ (((equiv k A L).symm x).ofConv a) = ((equiv k A L).symm y).ofConv a} := by
    ext σ
    simp [GaloisPoints.ext_iff]
  rw [h]
  exact isClosed_iInter fun a ↦
    (Algebra.IsIntegral.isIntegral (R := k) _).isLocallyConstant_apply.isClosed_fiber _

/-- Let `G → G'` be a homomorphism of finite type of affine groups and `L/k` an algebraic extension.
A point of `G(L)` has open stabilizer if its image in `G'(L)` has one, for instance if the image is
rational: its coordinates are generated over those of the image by finitely many elements of `L`.
The groups themselves need not be of finite type. -/
theorem isOpen_stabilizer_of_map {A B : Type*} [CommRing A] [_root_.HopfAlgebra k A]
    [CommRing B] [_root_.HopfAlgebra k B] [Algebra.IsIntegral k L] {φ : A →ₐc[k] B}
    (hφ : (φ : A →ₐ[k] B).FiniteType) {g : GaloisPoints k B L}
    (hg : IsOpen (MulAction.stabilizer (L ≃ₐ[k] L) (map L φ g) : Set (L ≃ₐ[k] L))) :
    IsOpen (MulAction.stabilizer (L ≃ₐ[k] L) g : Set (L ≃ₐ[k] L)) := by
  let _ := (φ : A →ₐ[k] B).toAlgebra
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType A B from hφ).out
  let y := ((equiv k B L).symm g).ofConv
  refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer (L ≃ₐ[k] L) (map L φ g) ⊓
    ⨅ b : s, MulAction.stabilizer (L ≃ₐ[k] L) (y b)) (fun σ ⟨hσg, hσ⟩ ↦ ?_) ?_
  · refine MulAction.mem_stabilizer_iff.2 (ext fun b ↦ (equiv_symm_smul_apply σ g b).trans ?_)
    have hb : b ∈ Algebra.adjoin A (s : Set B) := hs ▸ Algebra.mem_top
    change σ (y b) = y b
    induction hb using Algebra.adjoin_induction with
    | mem b hb => exact MulAction.mem_stabilizer_iff.1 (Subgroup.mem_iInf.1 hσ ⟨b, hb⟩)
    | algebraMap a =>
      have ha := equiv_symm_smul_apply σ (map L φ g) a
      rw [MulAction.mem_stabilizer_iff.1 hσg, equiv_symm_map_apply] at ha
      exact ha.symm
    | add b c _ _ hb hc => rw [map_add, map_add, hb, hc]
    | mul b c _ _ hb hc => rw [map_mul, map_mul, hb, hc]
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hg.inter (isOpen_iInter_of_finite fun b ↦ stabilizer_isOpen_of_isIntegral (y b))

/-- **Galois descent for points.** Let `τ : L → M` be an embedding of extensions of `k` such that
only the elements of the image of `L` are fixed by all automorphisms of `M` over this image, for
instance with `M/k` Galois. A point of `G(M)` comes from `G(L)` exactly when it is fixed by the
automorphisms of `M` that fix the image of `L`. -/
theorem mem_range_mapValue_iff {M : Type*} [Field M] [Algebra k M] (τ : L →ₐ[k] M)
    [IsGaloisGroup Gal(M/τ.fieldRange) τ.fieldRange M] {x : GaloisPoints k A M} :
    x ∈ Set.range (mapValue A τ) ↔ ∀ g ∈ τ.fieldRange.fixingSubgroup, g • x = x := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩ g hg
    have h (y : L) : τ ((1 : L ≃ₐ[k] L) y) = g (τ y) := by
      rw [AlgEquiv.one_apply]
      exact ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ (τ.mem_fieldRange_self y)).symm
    rw [← mapValue_smul h, one_smul]
  obtain ⟨y, hy⟩ : (equiv k A M).symm x ∈ MonoidHom.mrange (AlgHom.mapValue (H := A) τ) := by
    refine (AlgHom.mem_mrange_mapValue_iff τ.injective).2 fun a ↦ ?_
    rw [← AlgHom.fieldRange_toSubalgebra, IntermediateField.mem_toSubalgebra]
    rw [← IntermediateField.fixedField_fixingSubgroup τ.fieldRange,
      IntermediateField.mem_fixedField_iff]
    exact fun g hg ↦ by rw [← equiv_symm_smul_apply, h g hg]
  exact ⟨equiv k A L y, by rw [mapValue_equiv, hy, MulEquiv.apply_symm_apply]⟩

/-- **Extension of scalars is equivariant along restriction of automorphisms.** Let `L/K` be a
normal subextension of `M/K`. For an automorphism `γ` of `M/K` and an `L`-point `b`, applying the
restriction of `γ` to `L` and then extending scalars to `M` is the same as extending scalars to `M`
and then applying `γ`. -/
theorem mapValue_toAlgHom_mapValue_restrictNormalHom {K H L M : Type*} [Field K] [Semiring H]
    [Bialgebra K H] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [Normal K L] (γ : Gal(M/K)) (b : WithConv (H →ₐ[K] L)) :
    AlgHom.mapValue (IsScalarTower.toAlgHom K L M)
        (AlgHom.mapValue (AlgEquiv.restrictNormalHom L γ : L →ₐ[K] L) b) =
      AlgHom.mapValue (γ : M →ₐ[K] M) (AlgHom.mapValue (IsScalarTower.toAlgHom K L M) b) := by
  have h : (IsScalarTower.toAlgHom K L M).comp (AlgEquiv.restrictNormalHom L γ : L →ₐ[K] L) =
      (γ : M →ₐ[K] M).comp (IsScalarTower.toAlgHom K L M) :=
    AlgHom.ext fun x ↦ γ.restrictNormal_commutes L x
  exact DFunLike.congr_fun (AlgHom.mapValue_comp_mapValue_eq h) b

/-- **Coboundaries descend along a tower.** Let `L ⊆ M` be normal extensions of `K` with `M/L`
Galois, and let `c` be a map from `Gal(L/K)` to the `L`-points of an affine group. If the inflation
of `c` to `Gal(M/K)` is a coboundary in the `M`-points, then `c` is a coboundary in the `L`-points.
In particular `c` is then a `1`-cocycle. -/
theorem exists_eq_inv_mul_mapValue_of_tower {K H L M : Type*} [Field K] [Semiring H]
    [_root_.HopfAlgebra K H] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [Normal K L] [Normal K M] [IsGalois L M]
    (c : Gal(L/K) → WithConv (H →ₐ[K] L))
    (h : ∃ b : WithConv (H →ₐ[K] M), ∀ γ : Gal(M/K),
      AlgHom.mapValue (IsScalarTower.toAlgHom K L M) (c (AlgEquiv.restrictNormalHom L γ)) =
        b⁻¹ * AlgHom.mapValue (γ : M →ₐ[K] M) b) :
    ∃ b : WithConv (H →ₐ[K] L), ∀ γ : Gal(L/K),
      c γ = b⁻¹ * AlgHom.mapValue (γ : L →ₐ[K] L) b := by
  obtain ⟨b, hb⟩ := h
  let ι := IsScalarTower.toAlgHom K L M
  have hι : Function.Injective ι := ι.injective
  have h₁ : c 1 = 1 := by
    have h := hb 1
    rw [map_one, AlgEquiv.aut_one (A₁ := M), AlgEquiv.refl_toAlgHom, AlgHom.mapValue_id,
      MonoidHom.id_apply, inv_mul_cancel] at h
    exact AlgHom.mapValue_injective hι (h.trans (map_one _).symm)
  -- Because `c 1 = 1`, the point `b` is fixed by `Gal(M/L)`, so it comes from `G(L)`.
  have : IsGalois ι.fieldRange M := IsGalois.fieldRange_toAlgHom_iff.2 inferInstance
  obtain ⟨b', hb'⟩ := (mem_range_mapValue_iff ι (x := equiv K H M b)).2 fun γ hγ ↦ by
    rw [← ι.ker_restrictNormalHom, AlgHom.restrictNormalHom_toAlgHom, MonoidHom.mem_ker] at hγ
    have h := hb γ
    rw [hγ, h₁, map_one, eq_comm, inv_mul_eq_one] at h
    rw [smul_equiv, ← h]
  obtain ⟨b, rfl⟩ := (equiv K H L).surjective b'
  rw [mapValue_equiv, (equiv K H M).injective.eq_iff] at hb'
  subst hb'
  refine ⟨b, fun γ ↦ AlgHom.mapValue_injective hι ?_⟩
  obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) (E := M) γ
  rw [hb, map_mul, map_inv, mapValue_toAlgHom_mapValue_restrictNormalHom]

end GaloisPoints

end TauCeti

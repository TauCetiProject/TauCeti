/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Galois.Restriction
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.FiniteType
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
continuous when `G` is of finite type and `L/k` is algebraic, and over a Galois extension its
fixed points are the rational points `G(k)`.

## Main definitions

* `TauCeti.GaloisPoints k A L`: the group `G(L)`, discrete, with its Galois action.
* `TauCeti.GaloisPoints.equiv`: its identification with the convolution group of points.
* `TauCeti.GaloisPoints.map`: functoriality in the affine group.
* `TauCeti.GaloisPoints.ofRational`: extension of scalars `G(k) → G(L)`.
* `TauCeti.GaloisPoints.fixedPointsEquiv`: over a Galois extension, `G(k) ≃* G(L)^{Gal(L/k)}`.

## Main results

* `AlgHom.mem_range_mapValue_toAlgHom_iff`: for a Galois extension `L/K` of fields over `k`, and
  more generally if `K` is the ring of invariants of `L`, the group `G(K)` is the group of fixed
  points of the automorphisms of `L/K` in `G(L)`.
* `TauCeti.GaloisPoints.mapValue_toAlgHom_mapValue_restrictNormalHom`: extension of scalars
  `G(L) → G(M)` is equivariant along the restriction `Gal(M/K) → Gal(L/K)`.
* `TauCeti.GaloisPoints.exists_eq_inv_mul_mapValue_of_tower`: a `1`-cocycle in `G(L)` is a
  coboundary if its inflation to a larger extension is one.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, II.1 and III.1.
-/

public section

open WithConv

namespace TauCeti

/-- Let `K` be the ring of invariants of `L`, for instance let `L / K` be a Galois extension of
fields. The image of `G(K)` in `G(L)` consists of the points fixed by the automorphisms of `L` over
`K`. -/
theorem _root_.AlgHom.mem_range_mapValue_toAlgHom_iff {R H : Type*} [CommSemiring R] [Semiring H]
    [_root_.HopfAlgebra R H] (K : Type*) {L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [FaithfulSMul K L]
    [Algebra.IsInvariant K L (L ≃ₐ[K] L)] {t : WithConv (H →ₐ[R] L)} :
    t ∈ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R K L)).range ↔
      ∀ γ : L ≃ₐ[K] L, AlgHom.mapValue ((γ : L →ₐ[K] L).restrictScalars R) t = t := by
  refine (AlgHom.mem_mrange_mapValue_iff (FaithfulSMul.algebraMap_injective K L)).trans
    ⟨fun h γ ↦ ?_, fun h x ↦ ?_⟩
  · refine WithConv.ext (AlgHom.ext fun x ↦ ?_)
    obtain ⟨a, ha⟩ := h x
    simp [← ha]
  · refine Algebra.IsInvariant.isInvariant (self := ‹Algebra.IsInvariant K L (L ≃ₐ[K] L)›) _
      fun γ ↦ ?_
    simpa using congrArg (fun s : WithConv (H →ₐ[R] L) ↦ s.ofConv x) (h γ)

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

end Map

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
  refine Iff.trans ?_ (AlgHom.mem_range_mapValue_toAlgHom_iff k)
  simp only [MonoidHom.mem_range, ofRational_apply, EmbeddingLike.apply_eq_iff_eq]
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
Galois, and let `c` be a `1`-cocycle of `Gal(L/K)` in the `L`-points of an affine group. If the
inflation of `c` to `Gal(M/K)` is a coboundary in the `M`-points, then `c` is a coboundary in the
`L`-points. -/
theorem exists_eq_inv_mul_mapValue_of_tower {K H L M : Type*} [Field K] [Semiring H]
    [_root_.HopfAlgebra K H] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [Normal K L] [Normal K M] [IsGalois L M]
    (c : Gal(L/K) → WithConv (H →ₐ[K] L))
    (hc : ∀ γ δ, c (γ * δ) = c γ * AlgHom.mapValue (γ : L →ₐ[K] L) (c δ))
    (h : ∃ b : WithConv (H →ₐ[K] M), ∀ γ : Gal(M/K),
      AlgHom.mapValue (IsScalarTower.toAlgHom K L M) (c (AlgEquiv.restrictNormalHom L γ)) =
        b⁻¹ * AlgHom.mapValue (γ : M →ₐ[K] M) b) :
    ∃ b : WithConv (H →ₐ[K] L), ∀ γ : Gal(L/K),
      c γ = b⁻¹ * AlgHom.mapValue (γ : L →ₐ[K] L) b := by
  obtain ⟨b, hb⟩ := h
  let ι := IsScalarTower.toAlgHom K L M
  have hι : Function.Injective ι := ι.injective
  have h₁ : c 1 = 1 := by
    have h := hc 1 1
    rwa [mul_one, AlgEquiv.aut_one, AlgEquiv.refl_toAlgHom, AlgHom.mapValue_id, MonoidHom.id_apply,
      left_eq_mul] at h
  -- Because `c 1 = 1`, the point `b` is fixed by `Gal(M/L)`, so its values lie in `L`.
  obtain ⟨b, rfl⟩ : b ∈ (AlgHom.mapValue (H := H) ι).range := by
    refine (AlgHom.mem_range_mapValue_toAlgHom_iff L).2 fun γ ↦ ?_
    have h := hb (γ.restrictScalars K)
    have hγ : AlgEquiv.restrictNormalHom L (γ.restrictScalars K) = 1 :=
      (AlgEquiv.restrictNormal_eq_one_iff_algebraMap K L M _).2 γ.commutes
    rw [hγ, h₁, map_one, eq_comm, inv_mul_eq_one] at h
    exact h.symm
  refine ⟨b, fun γ ↦ AlgHom.mapValue_injective hι ?_⟩
  obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) (E := M) γ
  rw [hb, map_mul, map_inv, mapValue_toAlgHom_mapValue_restrictNormalHom]

end GaloisPoints

end TauCeti

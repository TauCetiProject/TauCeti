/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.FixedPoint
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# The centralizer of a set of rational points

Let `G = Spec H` be an affine group over a commutative ring `R` and let `S` be a set of elements of
`G(R)`. The centralizer `C_G(S)` is the closed subgroup of `G` of the points that commute with each
element of `S`. It is the subgroup of the points fixed by the inner automorphisms of the elements
of `S`, so it is defined by the Hopf ideal `TauCeti.HopfIdeal.fixedPoint` of these automorphisms.

Its `R`-points are the centralizer of `S` in the abstract group `G(R)`. The differential of the
inner automorphism of `s` is the adjoint action of `s`, so the Lie algebra of `C_G(S)` is the space
of the tangent vectors that the adjoint action of `S` fixes. Neither statement needs smoothness or
finite type.

For the image `S` of a homomorphism `σ : Γ → G(R)` these are the group `S_σ` of the elements that
commute with `σ`, and its Lie algebra `H⁰(Γ, Ad σ)`.

Let `L → G` be a homomorphism of affine groups over a field `k`. If a set `T` of elements of `L(k)`
separates the functions on `L`, then the centralizer of `L → G` is the centralizer of the image of
`T`. For `T = L(k)` this applies if `k` is algebraically closed and `L` is reduced and of finite
type.

## Main definitions

* `TauCeti.HopfIdeal.pointCentralizer`: the Hopf ideal of the centralizer of `S`.

## Main results

* `TauCeti.HopfIdeal.mem_quotientPointsSubgroup_pointCentralizer_iff`: its points with values in
  any algebra.
* `TauCeti.HopfIdeal.quotientPointsSubgroup_pointCentralizer`: its `R`-points are the centralizer
  of `S`.
* `TauCeti.HopfIdeal.baseChangePointsMulEquiv_mem_quotientPointsSubgroup_pointCentralizer_iff`: the
  points of the centralizer in `G_K` of an element of `G(K)`, described in `G`.
* `TauCeti.HopfIdeal.quotientPointsSubgroup_sup_pointCentralizer`: the `R`-points of the centralizer
  of `S` in a closed subgroup `N` are the elements of `N(R)` that centralize `S`.
* `TauCeti.HopfIdeal.pointCentralizer_le_of_subset`: the centralizer of a set of points of a
  commutative closed subgroup contains this subgroup.
* `TauCeti.HopfIdeal.mem_lieSubalgebra_pointCentralizer_iff`: its Lie algebra is the space of the
  vectors fixed by the adjoint action of `S`.
* `BialgHom.pointCentralizer_image_mapDomain`: over a field `k`, the centralizer of `L → G` is the
  centralizer of the image of any subset of `L(k)` that separates the functions on `L`.
* `BialgHom.pointCentralizer_range_mapDomain`: over an algebraically closed field `k`, the
  centralizer of `L → G` is the centralizer of the image of `L(k)`, for `L` reduced of finite type.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §1.k and §10.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfIdeal

open TauCeti.HopfAlgebra

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- The scheme-theoretic centralizer of a set `S` of base-valued points of an affine group: the
closed subgroup of the points that conjugation by each element of `S` fixes. -/
noncomputable def pointCentralizer (S : Set (WithConv (H →ₐ[R] R))) : HopfIdeal R H :=
  fixedPoint fun s : S ↦ (pointConjugationBialgEquiv s.val).toBialgHom

theorem pointCentralizer_def (S : Set (WithConv (H →ₐ[R] R))) :
    pointCentralizer S = fixedPoint fun s : S ↦ (pointConjugationBialgEquiv s.val).toBialgHom :=
  (rfl)

/-- **Points of the centralizer.** An `A`-valued point lies in the centralizer of `S` exactly when
it commutes with each element of `S`, regarded as an `A`-valued point. -/
theorem mem_quotientPointsSubgroup_pointCentralizer_iff (S : Set (WithConv (H →ₐ[R] R)))
    (A : CommAlgCat.{w} R) (x : HopfAlgebra.points (R := R) (H := H) A) :
    x ∈ CommHopfAlgCat.quotientPointsSubgroup (.of R H) (pointCentralizer S) A ↔
      ∀ s ∈ S, Commute (AlgHom.mapValue (H := H) (Algebra.ofId R A) s) x := by
  have h := CommHopfAlgCat.mem_quotientPointsSubgroup_fixedPointHopfIdeal_iff (H := .of R H)
    (fun s : S ↦ _root_.CommHopfAlgCat.ofHom (pointConjugationBialgEquiv s.val).toBialgHom) A x
  rw [CommHopfAlgCat.fixedPointHopfIdeal_def] at h
  refine h.trans (Subtype.forall.trans (forall₂_congr fun s _ ↦ ?_))
  rw [_root_.CommHopfAlgCat.hom_ofHom, mapDomain_pointConjugationBialgEquiv, mul_inv_eq_iff_eq_mul,
    commute_iff_eq]

/-- The base-valued points of the centralizer of `S` form the centralizer of `S` in the group of
base-valued points. -/
@[simp]
theorem quotientPointsSubgroup_pointCentralizer (S : Set (WithConv (H →ₐ[R] R))) :
    CommHopfAlgCat.quotientPointsSubgroup (.of R H) (pointCentralizer S) (CommAlgCat.of R R) =
      Subgroup.centralizer S := by
  ext x
  rw [mem_quotientPointsSubgroup_pointCentralizer_iff, Subgroup.mem_centralizer_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply, commute_iff_eq]

/-- **Points of the centralizer over an extension of the base.** Let `K` be a commutative
`R`-algebra, `γ ∈ G(K)`, and let `A` be a `K`-algebra. An `A`-point of `G`, regarded as a point of
`G_K`, lies in the centralizer of `γ` in `G_K` if and only if it commutes with the image of `γ` in
`G(A)`. -/
theorem baseChangePointsMulEquiv_mem_quotientPointsSubgroup_pointCentralizer_iff
    {K : Type*} [CommRing K] [Algebra R K] {A : Type w} [CommRing A] [Algebra R A] [Algebra K A]
    [IsScalarTower R K A] (γ : WithConv (H →ₐ[R] K)) (x : WithConv (H →ₐ[R] A)) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := K) x ∈
        CommHopfAlgCat.quotientPointsSubgroup (.of K (K ⊗[R] H))
          (pointCentralizer {AlgHom.baseChangePointsMulEquiv (k := R) γ}) (CommAlgCat.of K A) ↔
      x ∈ Subgroup.centralizer
        {(AlgHom.mapValue (IsScalarTower.toAlgHom R K A) γ : WithConv (H →ₐ[R] A))} := by
  have h : AlgHom.mapValue (Algebra.ofId K A) (AlgHom.baseChangePointsMulEquiv (k := R) γ) =
      AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (AlgHom.mapValue (IsScalarTower.toAlgHom R K A) γ) :=
    AlgHom.mapValue_baseChangePointsMulEquiv (Algebra.ofId K A) γ
  rw [mem_quotientPointsSubgroup_pointCentralizer_iff, Set.forall_mem_singleton,
    Subgroup.mem_centralizer_singleton_iff, h, Commute.symm_iff]
  exact commute_map_iff (AlgHom.baseChangePointsMulEquiv (k := R) (K := K)).injective

/-- Let `N` be the closed subgroup defined by `I`. The base-valued points of the centralizer of `S`
in `N` are the elements of `N(R)` that centralize `S`. -/
theorem quotientPointsSubgroup_sup_pointCentralizer {H : _root_.CommHopfAlgCat.{v} R}
    (I : HopfIdeal R H) (S : Set (WithConv (H →ₐ[R] R))) :
    CommHopfAlgCat.quotientPointsSubgroup H (I ⊔ pointCentralizer S) (CommAlgCat.of R R) =
      CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of R R) ⊓ Subgroup.centralizer S := by
  rw [CommHopfAlgCat.quotientPointsSubgroup_sup]
  -- The lemma is about `CommHopfAlgCat.of R H`, which is `H` by eta for structures.
  exact congrArg (_ ⊓ ·) (quotientPointsSubgroup_pointCentralizer S)

/-- **The centralizer of points of a commutative subgroup contains the subgroup.** Let `I` cut out a
commutative closed subgroup, such as a torus, and let `S` be a set of its base-valued points. In
Hopf ideal order, the ideal of the centralizer of `S` is contained in `I`. -/
theorem pointCentralizer_le_of_subset {H : _root_.CommHopfAlgCat.{v} R} {I : HopfIdeal R H}
    [Coalgebra.IsCocomm R (CommHopfAlgCat.quotient H I)] {S : Set (WithConv (H →ₐ[R] R))}
    (hS : S ⊆ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of R R)) :
    pointCentralizer S ≤ I := by
  refine (le_iff_forall_quotientPointsSubgroup_le _ I).mpr fun A x hx ↦
    (mem_quotientPointsSubgroup_pointCentralizer_iff S A x).mpr fun s hs ↦ ?_
  have := CommHopfAlgCat.instIsMulCommutativeQuotientPointsSubgroup H I A
  refine setLike_mul_comm ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I A _).mpr
    fun h hh ↦ ?_) hx
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I _ s).mp (hS hs) h hh, map_zero]

/-- **The Lie algebra of the centralizer.** It consists of the tangent vectors that the adjoint
action of each element of `S` fixes. -/
theorem mem_lieSubalgebra_pointCentralizer_iff (S : Set (WithConv (H →ₐ[R] R)))
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    d ∈ (pointCentralizer S).lieSubalgebra (B := R) ↔
      ∀ s ∈ S, Derivation.adjointRepresentation R H R s d = d := by
  rw [pointCentralizer, mem_lieSubalgebra_fixedPoint_iff]
  simp only [Subtype.forall, derivationComp_pointConjugationBialgEquiv,
    Derivation.adjointRepresentation_apply, Derivation.mapValue_ofId_eq_pointInCounitAlgebra]

end TauCeti.HopfIdeal

namespace BialgHom

open TauCeti TauCeti.HopfIdeal

variable {k H C : Type*} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing C]
  [Bialgebra k C]

/-- **The centralizer is determined by a separating set of rational points.** Let `L → G` be a
homomorphism of affine groups over a field `k`, and let `T ⊆ L(k)` be a set of points such that a
function on `L` that vanishes at each point of `T` is zero. Then the centralizer in `G` of the image
of `T` is the centralizer of `L → G`, as a closed subgroup scheme. -/
theorem pointCentralizer_image_mapDomain (π : H →ₐc[k] C) {T : Set (WithConv (C →ₐ[k] k))}
    (hT : ∀ c, (∀ t ∈ T, t.ofConv c = 0) → c = 0) :
    pointCentralizer (BialgHom.mapDomain (A := k) π '' T) = BialgHom.centralizerHopfIdeal π := by
  refine eq_of_forall_quotientPointsSubgroup_eq (H := .of k H) fun A ↦ ?_
  ext g
  rw [mem_quotientPointsSubgroup_pointCentralizer_iff, Set.forall_mem_image,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker, AlgHom.toRingHom_eq_coe]
  have hmap (t : WithConv (C →ₐ[k] k)) :
      AlgHom.mapValue (Algebra.ofId k A) (BialgHom.mapDomain π t) =
        BialgHom.mapDomain π (toConv ((Algebra.ofId k A).comp t.ofConv)) := by
    rw [← BialgHom.mapDomain_mapValue_apply, AlgHom.mapValue_apply]
  simp only [hmap]
  refine ⟨fun h ↦ ?_, fun h t _ ↦ ?_⟩
  · -- The conjugation defect of `g` lies in `A ⊗ C`, and it vanishes at each point of `T`.
    refine (BialgHom.centralizerHopfIdeal_le_ker_iff_map_centralizerDefect_eq_zero π _).2 fun x ↦
      tensor_eq_zero_of_forall_tensorComponent_eq_zero
        (fun t : T ↦ t.val.ofConv.toLinearMap) (fun c hc ↦ hT c fun t ht ↦ hc ⟨t, ht⟩) _ ?_
    rintro ⟨t, htT⟩
    let ψ := Algebra.TensorProduct.productMap (.id k A) ((Algebra.ofId k A).comp t.ofConv)
    have hψ : LinearMap.tensorComponent t.ofConv.toLinearMap = ψ.toLinearMap := by
      ext a c
      simp [ψ, Algebra.ofId_apply, Algebra.smul_def, mul_comm]
    have ht := (commute_iff_eq _ _).1 (h htT)
    rw [← eq_mul_inv_iff_mul_eq] at ht
    refine (LinearMap.congr_fun hψ _).trans
      ((BialgHom.apply_map_centralizerDefect π g ψ x).trans ?_)
    rw [Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right,
      AlgHom.mapValue_id, MonoidHom.id_apply, sub_eq_zero]
    exact congrArg (fun p : WithConv (H →ₐ[k] A) ↦ p.ofConv x) ht.symm
  · have := BialgHom.commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker π h (.id k A)
      (toConv ((Algebra.ofId k A).comp t.ofConv))
    rw [AlgHom.mapValue_id, MonoidHom.id_apply] at this
    exact this.symm

/-- **The centralizer of a reduced group is the centralizer of its rational points.** Let `L → G` be
a homomorphism of affine groups over an algebraically closed field `k`, with `L` reduced and of
finite type. Then the centralizer in `G` of the image of `L(k)` is the centralizer of `L → G`, as a
closed subgroup scheme. -/
theorem pointCentralizer_range_mapDomain [IsAlgClosed k] [Algebra.FiniteType k C] [IsReduced C]
    (π : H →ₐc[k] C) :
    pointCentralizer (Set.range (BialgHom.mapDomain (A := k) π)) =
      BialgHom.centralizerHopfIdeal π := by
  rw [← Set.image_univ]
  exact pointCentralizer_image_mapDomain π fun c hc ↦
    eq_of_forall_algHom_apply_eq (k := k) (K := k) fun t ↦
      (hc (toConv t) (Set.mem_univ _)).trans (map_zero t).symm

end BialgHom

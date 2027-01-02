/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.FixedPoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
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
* `TauCeti.HopfIdeal.mkPointCentralizer`: the map of coordinate rings of its inclusion.

## Main results

* `TauCeti.HopfIdeal.mem_quotientPointsSubgroup_pointCentralizer_iff`: its points with values in
  any algebra.
* `TauCeti.HopfIdeal.quotientPointsSubgroup_pointCentralizer`: its `R`-points are the centralizer
  of `S`.
* `TauCeti.HopfIdeal.range_mapDomain_mkPointCentralizer`: its points with values in any algebra as
  the image of the points of the centralizer.
* `TauCeti.HopfIdeal.pointCentralizer_le_iff`: a closed subgroup is contained in the centralizer of
  `S` exactly when each element of `S` centralizes it.
* `TauCeti.HopfIdeal.pointCentralizer_le_of_isCocomm`: a commutative closed subgroup that contains
  `S` is contained in the centralizer.
* `TauCeti.HopfIdeal.baseChangeHopfIdeal_pointCentralizer`: the centralizer commutes with base
  change.
* `TauCeti.HopfIdeal.pointCentralizer_image_conj`: the centralizer of a conjugate of `S` is the
  conjugate of the centralizer.
* `TauCeti.HopfIdeal.baseChangePointsMulEquiv_mem_quotientPointsSubgroup_pointCentralizer_iff`: the
  points of the centralizer in `G_K` of an element of `G(K)`, described in `G`.
* `TauCeti.HopfIdeal.quotientPointsSubgroup_sup_pointCentralizer`: the `R`-points of the centralizer
  of `S` in a closed subgroup `N` are the elements of `N(R)` that centralize `S`.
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

/-- The restriction of functions from an affine group to the centralizer of `S`: the map of
coordinate rings of the inclusion of the centralizer. -/
noncomputable abbrev mkPointCentralizer (S : Set (WithConv (H →ₐ[R] R))) :
    H →ₐc[R] CommHopfAlgCat.quotient (.of R H) (pointCentralizer S) :=
  (CommHopfAlgCat.mkQuotient (.of R H) (pointCentralizer S)).hom

/-- The inclusion of the centralizer of `S` into the ambient group identifies its `A`-points with
the centralizer of the image of `S` in the group of `A`-points. -/
theorem range_mapDomain_mkPointCentralizer (S : Set (WithConv (H →ₐ[R] R)))
    (A : Type w) [CommRing A] [Algebra R A] :
    (BialgHom.mapDomain (A := A) (mkPointCentralizer S)).range =
      Subgroup.centralizer (AlgHom.mapValue (H := H) (Algebra.ofId R A) '' S) := by
  ext x
  rw [← SetLike.mem_coe, MonoidHom.coe_range, CommHopfAlgCat.range_mapDomain_mkQuotient,
    SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.forall_mem_image]
  exact mem_quotientPointsSubgroup_pointCentralizer_iff S (.of R A) x

/-- The inclusion of the centralizer of `g` into the ambient group identifies its `A`-points with
the centralizer of `g` in the group of `A`-points. -/
theorem range_mapDomain_mkPointCentralizer_singleton (g : WithConv (H →ₐ[R] R))
    (A : Type w) [CommRing A] [Algebra R A] :
    (BialgHom.mapDomain (A := A) (mkPointCentralizer {g})).range =
      Subgroup.centralizer {AlgHom.mapValue (H := H) (Algebra.ofId R A) g} := by
  rw [range_mapDomain_mkPointCentralizer, Set.image_singleton]

/-- The inclusion of the centralizer of `S` into the ambient group is injective on points. -/
theorem mapDomain_mkPointCentralizer_injective (S : Set (WithConv (H →ₐ[R] R)))
    (A : Type*) [CommRing A] [Algebra R A] :
    Function.Injective (BialgHom.mapDomain (A := A) (mkPointCentralizer S)) :=
  BialgHom.mapDomain_injective_of_surjective _
    (CommHopfAlgCat.mkQuotient_surjective (.of R H) (pointCentralizer S))

/-- A point lies in its own centralizer. -/
theorem mem_quotientPointsSubgroup_pointCentralizer_self (g : WithConv (H →ₐ[R] R)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of R H) (pointCentralizer {g})
      (CommAlgCat.of R R) := by
  rw [quotientPointsSubgroup_pointCentralizer]
  exact Subgroup.mem_centralizer_singleton_iff.mpr rfl

/-- A closed subgroup `L` is contained in the centralizer of `S` exactly when each element of `S`
centralizes `L`. Hopf ideals reverse inclusions. -/
theorem pointCentralizer_le_iff {S : Set (WithConv (H →ₐ[R] R))} {J : HopfIdeal R H} :
    pointCentralizer S ≤ J ↔ S ⊆ J.centralizerPoints := by
  rw [le_iff_forall_quotientPointsSubgroup_le (H := .of R H)]
  refine ⟨fun h s hs ↦ mem_centralizerPoints_iff_forall_commute.mpr fun A x hx ↦
    (mem_quotientPointsSubgroup_pointCentralizer_iff S A x).mp (h A hx) s hs, fun h A x hx ↦ ?_⟩
  exact (mem_quotientPointsSubgroup_pointCentralizer_iff S A x).mpr fun s hs ↦
    commute_mapValue_of_mem_centralizerPoints (h hs) hx

/-- **A commutative closed subgroup lies in the centralizer of its points.** If the closed subgroup
defined by `J` is commutative and contains `S`, it is contained in the centralizer of `S`. -/
theorem pointCentralizer_le_of_isCocomm {J : HopfIdeal R H}
    [Coalgebra.IsCocomm R (CommHopfAlgCat.quotient (.of R H) J)] {S : Set (WithConv (H →ₐ[R] R))}
    (hS : ∀ s ∈ S, s ∈ CommHopfAlgCat.quotientPointsSubgroup (.of R H) J (CommAlgCat.of R R)) :
    pointCentralizer S ≤ J := by
  refine (le_iff_forall_quotientPointsSubgroup_le (H := .of R H) _ _).mpr fun A x hx ↦ ?_
  refine (mem_quotientPointsSubgroup_pointCentralizer_iff S A x).mpr fun s hs ↦ ?_
  -- The instance is not found by unification through the coordinate ring `.of R H`.
  have := CommHopfAlgCat.instIsMulCommutativeQuotientPointsSubgroup (.of R H) J A
  exact setLike_mul_comm (s := CommHopfAlgCat.quotientPointsSubgroup (.of R H) J A)
    (CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup (.of R H) J (Algebra.ofId R A) (hS s hs)) hx

/-- In a commutative affine group every centralizer is the whole group. -/
@[simp]
theorem pointCentralizer_eq_bot [Coalgebra.IsCocomm R H] (S : Set (WithConv (H →ₐ[R] R))) :
    pointCentralizer S = ⊥ :=
  eq_of_forall_quotientPointsSubgroup_eq (H := .of R H) fun A ↦ by
    rw [CommHopfAlgCat.quotientPointsSubgroup_bot, eq_top_iff]
    exact fun x _ ↦ (mem_quotientPointsSubgroup_pointCentralizer_iff S A x).mpr fun _ _ ↦
      .all _ _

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

/-- **The centralizer commutes with base change.** The base change to `K` of the centralizer of `S`
is the centralizer of the image of `S` in the group of points of `G_K`. -/
theorem baseChangeHopfIdeal_pointCentralizer {K : Type w} [CommRing K] [Algebra R K]
    (S : Set (WithConv (H →ₐ[R] R))) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (H := .of R H) (pointCentralizer S) =
      pointCentralizer (H := K ⊗[R] H) (AlgHom.pointsBaseChange K '' S) := by
  refine eq_of_forall_quotientPointsSubgroup_eq (H := .of K (K ⊗[R] H)) fun A ↦ ?_
  let : Algebra R A := Algebra.compHom A (algebraMap R K)
  have : IsScalarTower R K A := .of_algebraMap_eq' rfl
  ext x
  obtain ⟨x, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := K) (A := H)).surjective x
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (H := .of R H)
    (pointCentralizer S) x).symm.trans ?_
  rw [mem_quotientPointsSubgroup_pointCentralizer_iff]
  refine Iff.trans ?_ (mem_quotientPointsSubgroup_pointCentralizer_iff (H := K ⊗[R] H) _ A _).symm
  rw [Set.forall_mem_image]
  refine forall₂_congr fun s _ ↦ ?_
  have h : AlgHom.mapValue (Algebra.ofId K A) (AlgHom.pointsBaseChange K s) =
      AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (AlgHom.mapValue (Algebra.ofId R A) s) := by
    ext; simp
  rw [h]
  exact (commute_map_iff (AlgHom.baseChangePointsMulEquiv (k := R) (K := K)).injective).symm

/-- **The centralizer of a conjugate.** The centralizer of `y * S * y⁻¹` is the conjugate by `y` of
the centralizer of `S`. -/
theorem pointCentralizer_image_conj (y : WithConv (H →ₐ[R] R)) (S : Set (WithConv (H →ₐ[R] R))) :
    pointCentralizer (MulAut.conj y '' S) = (pointCentralizer S).conjugate y := by
  refine eq_conjugate_of_forall_mem_iff y fun A x ↦ ?_
  rw [mem_quotientPointsSubgroup_pointCentralizer_iff,
    mem_quotientPointsSubgroup_pointCentralizer_iff, Set.forall_mem_image]
  refine forall₂_congr fun s _ ↦ ?_
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv]
  exact commute_map_iff (MulAut.conj (AlgHom.mapValue (Algebra.ofId R A) y)).injective

/-- The centralizer of `y * g * y⁻¹` is the conjugate by `y` of the centralizer of `g`. -/
theorem pointCentralizer_conj (y g : WithConv (H →ₐ[R] R)) :
    pointCentralizer {y * g * y⁻¹} = (pointCentralizer {g}).conjugate y := by
  rw [← pointCentralizer_image_conj, Set.image_singleton, MulAut.conj_apply]

/-- Let `N` be the closed subgroup defined by `I`. The base-valued points of the centralizer of `S`
in `N` are the elements of `N(R)` that centralize `S`. -/
theorem quotientPointsSubgroup_sup_pointCentralizer {H : _root_.CommHopfAlgCat.{v} R}
    (I : HopfIdeal R H) (S : Set (WithConv (H →ₐ[R] R))) :
    CommHopfAlgCat.quotientPointsSubgroup H (I ⊔ pointCentralizer S) (CommAlgCat.of R R) =
      CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of R R) ⊓ Subgroup.centralizer S := by
  rw [CommHopfAlgCat.quotientPointsSubgroup_sup]
  -- The lemma is about `CommHopfAlgCat.of R H`, which is `H` by eta for structures.
  exact congrArg (_ ⊓ ·) (quotientPointsSubgroup_pointCentralizer S)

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

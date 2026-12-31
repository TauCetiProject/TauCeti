/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Divisibility
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.PointSubgroupClosure
import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Count
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint

/-!
# Density of the torsion of abelian varieties

Let `A` be an abelian variety over a field `K`, and let `ℓ ≠ 1` be a natural number that is nonzero
in `K`, for instance a prime different from the characteristic. The kernels `A[ℓ ^ k]` of the
multiplications by the powers of `ℓ` are together dense in `A`. If `K` is separably closed, already
the rational points killed by a power of `ℓ` are dense, and so are the rational points killed by
some integer that is nonzero in `K`.

Over an algebraically closed field, the closure of the `ℓ`-power torsion points is an abelian
subvariety `B` of `A`, because these points form a divisible group. It contains all `ℓ`-torsion
points of `A`, whose number is `ℓ ^ (2 * dim A)`, whereas `B` has only `ℓ ^ (2 * dim B)` of them. So
`B` has the dimension of `A`, and `B = A`. Over an arbitrary field, the kernels `A[ℓ ^ k]` contain
the images of the `ℓ`-power torsion points over an algebraic closure. Over a separably closed field,
`A[ℓ ^ k]` is étale, so its rational points are dense in it.

Both hypotheses on `ℓ` are needed. For `ℓ = 1` the only torsion point is the origin. On a
supersingular elliptic curve in characteristic `p`, all the kernels `A[p ^ k]` are supported at the
origin.

By `AlgebraicGeometry.ext_of_dense_iUnion_range_of_isSeparated`, two morphisms from `A` to a
separated `K`-scheme are equal as soon as they agree on all the kernels `A[ℓ ^ k]`.

## Main results

* `AbelianVariety.dense_iUnion_range_torsionι`: over any field, the union of the kernels `A[ℓ ^ k]`
  is dense in `A`.
* `AbelianVariety.dense_primaryComponent`: over a separably closed field, the rational points
  killed by a power of `ℓ` are dense in `A`.
* `AbelianVariety.dense_primeToCharTorsion`: over a separably closed field, the rational points
  killed by some integer that is nonzero in the field are dense in `A`.

## References

* J. S. Milne, *Abelian Varieties* (2022), §12, lemma on torsion density.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K) {ℓ : ℕ}

/-- Over an algebraically closed field, the rational points killed by a power of `ℓ` are dense: the
special case of `dense_primaryComponent` from which the density over any field is deduced. -/
private theorem dense_primaryComponent_of_isAlgClosed [IsAlgClosed K] (hℓK : (ℓ : K) ≠ 0)
    (hℓ : ℓ ≠ 1) :
    Dense (Over.pointValue '' (CommGroup.primaryComponent
      (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) ℓ : Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) := by
  have hroot := A.isRootable_primaryComponent hℓK
  -- The closure is an abelian subvariety `i : B ⟶ A` through which all `ℓ`-torsion points factor.
  let B := A.pointSubgroupClosureIdentityComponent (CommGroup.primaryComponent _ ℓ)
  let i : B ⟶ A := A.pointSubgroupClosureIdentityComponentι _
  -- `Hom.toSchemeHom i` is by definition the underlying morphism of `Hom.toOverHom i`.
  have : Mono (Hom.toOverHom i) :=
    have : Mono (Hom.toOverHom i).left := inferInstanceAs (Mono (Hom.toSchemeHom i))
    Over.mono_of_mono_left _
  obtain ⟨a, ha⟩ := A.toOver.hom.exists_topologicalKrullDim_eq_natCast
  obtain ⟨b, hb⟩ := B.toOver.hom.exists_topologicalKrullDim_eq_natCast
  rw [dense_iff_dim_pointSubgroupClosureIdentityComponent_eq hroot]
  refine (isIsogeny_of_isFinite i ?_).dim_eq
  -- Hence `A` has at most as many `ℓ`-torsion points as `B`, that is `ℓ ^ (2a) ≤ ℓ ^ (2b)`.
  let kA := (zpowGroupHom (ℓ : ℤ) : (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) →* _).ker
  let kB := (zpowGroupHom (ℓ : ℤ) : (𝟙_ (Over (Spec (.of K))) ⟶ B.toOver) →* _).ker
  have hA : Nat.card kA = ℓ ^ (2 * a) :=
    A.natCard_ker_zpowGroupHom_of_dim_eq ha (by rwa [Int.cast_natCast])
  have hB : Nat.card kB = ℓ ^ (2 * b) :=
    B.natCard_ker_zpowGroupHom_of_dim_eq hb (by rwa [Int.cast_natCast])
  have hle : kA ≤ kB.map (IsMonHom.monoidHom (Hom.toOverHom i) _) := fun x hx ↦ by
    rw [MonoidHom.mem_ker, zpowGroupHom_apply] at hx
    obtain ⟨q, rfl⟩ := exists_comp_toOverHom_pointSubgroupClosureIdentityComponentι hroot
      (CommGroup.mem_primaryComponent.2 ⟨1, by rwa [pow_one, ← zpow_natCast]⟩)
    refine ⟨q, (cancel_mono (Hom.toOverHom i)).1 ?_, rfl⟩
    rw [zpowGroupHom_apply, GrpObj.zpow_comp, hx, MonObj.one_comp]
  have hℓ₂ : 2 ≤ ℓ := by
    have : ℓ ≠ 0 := ne_zero_of_map (f := Nat.castRingHom K) hℓK
    lia
  have hdvd : ℓ ^ (2 * a) ∣ ℓ ^ (2 * b) := by
    rw [← hA, ← hB]
    exact (Subgroup.card_dvd_of_le hle).trans (Subgroup.card_map_dvd _ _)
  rw [dim_def, dim_def, ha, hb]
  exact_mod_cast Nat.le_of_mul_le_mul_left ((Nat.pow_dvd_pow_iff_le_right hℓ₂).1 hdvd) two_pos

/-- **The `ℓ`-power torsion of an abelian variety is dense.** If `ℓ ≠ 1` is nonzero in the field
`K`, the union of the kernels `A[ℓ ^ k]` is dense in the abelian variety `A` over `K`. -/
theorem dense_iUnion_range_torsionι (hℓK : (ℓ : K) ≠ 0) (hℓ : ℓ ≠ 1) :
    Dense (⋃ k : ℕ,
      Set.range (GroupScheme.torsionι (CommGrp.mk A.toOver) ((ℓ : ℤ) ^ k)).left) := by
  let L := AlgebraicClosure K
  have hℓL : (ℓ : L) ≠ 0 := hℓK.isUnit.natCast_ne_zero_of_algebra
  have : Surjective (A.baseChangeπ L) :=
    MorphismProperty.of_isPullback (A.isPullback_baseChangeπ L).flip inferInstance
  refine ((A.baseChangeπ L).surjective.denseRange.dense_image (A.baseChangeπ L).continuous
    ((A.baseChange L).dense_primaryComponent_of_isAlgClosed hℓL hℓ)).mono ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.1 hx
  -- The rational torsion point `x` of `A_L` is an `L`-valued torsion point of `A`.
  have hP : baseChangePointMulEquiv A L _ x ^ ((ℓ : ℤ) ^ k) = 1 := by
    rw [← Nat.cast_pow, zpow_natCast, ← map_pow, hk, map_one]
  refine Set.mem_iUnion.2 ⟨k, (GroupScheme.torsionLift (G := CommGrp.mk A.toOver) _ hP).left
    (IsLocalRing.closedPoint L), ?_⟩
  have h := congrArg Over.Hom.left (GroupScheme.torsionLift_ι (G := CommGrp.mk A.toOver) _ hP)
  rw [Over.comp_left, Over.homMulEquivOfIsPullback_apply_left] at h
  -- Evaluate at the closed point: the unit of `Over (Spec L)` is `Spec L` over itself, and a
  -- composite applied to a point is the iterated application, both by definition.
  exact congr($h (IsLocalRing.closedPoint L))

/-- **The rational `ℓ`-power torsion points are dense.** Over a separably closed field in which
`ℓ ≠ 1` is nonzero, the rational points of an abelian variety killed by a power of `ℓ` are dense. -/
theorem dense_primaryComponent [IsSepClosed K] (hℓK : (ℓ : K) ≠ 0) (hℓ : ℓ ≠ 1) :
    Dense (Over.pointValue '' (CommGroup.primaryComponent
      (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) ℓ : Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) := by
  refine .of_closure ((A.dense_iUnion_range_torsionι hℓK hℓ).mono (Set.iUnion_subset fun k ↦ ?_))
  let T := (GroupScheme.torsion (CommGrp.mk A.toOver) ((ℓ : ℤ) ^ k)).X
  let j : T ⟶ A.toOver := GroupScheme.torsionι (CommGrp.mk A.toOver) ((ℓ : ℤ) ^ k)
  have : Etale T.hom := GroupScheme.etale_torsion_hom_of_intCast_ne_zero _
    (by push_cast; exact pow_ne_zero k hℓK)
  -- `A[ℓ ^ k]` is étale, so its rational points are dense in it.
  refine (j.left.continuous.range_subset_closure_image_dense
    (Over.denseRange_pointValue_of_smooth T)).trans (closure_mono ?_)
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  have hp : (p ≫ j) ^ ((ℓ : ℤ) ^ k) = 1 := (GroupScheme.exists_comp_torsionι_iff _).1 ⟨p, rfl⟩
  exact ⟨p ≫ j, CommGroup.mem_primaryComponent.2 ⟨k, by exact_mod_cast hp⟩,
    Over.pointValue_comp p j⟩

/-- **The rational prime-to-characteristic torsion points are dense.** Over a separably closed
field, the rational points of an abelian variety killed by some integer that is nonzero in the field
are dense. -/
theorem dense_primeToCharTorsion [IsSepClosed K] :
    Dense (Over.pointValue '' (A.primeToCharTorsion :
      Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) := by
  obtain ⟨ℓ, hℓ, hℓK⟩ := exists_prime_natCast_ne_zero K
  exact (A.dense_primaryComponent hℓK hℓ.ne_one).mono
    (Set.image_mono (primaryComponent_le_primeToCharTorsion hℓK))

end TauCeti.AlgebraicGeometry.AbelianVariety

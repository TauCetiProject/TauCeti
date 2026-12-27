/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normalizer
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Normalizing a reduced closed subgroup is detected on geometric points

Let `G = Spec H` be an affine group over a field `k` and `N ⊆ G` a closed subgroup, cut out by a
Hopf ideal `I`. A rational point `g` of `G` normalizes the subgroup scheme `N` when conjugation
by `g` fixes `I`. Such a point normalizes the group `N(A)` of points of `N` with values in every
commutative `k`-algebra `A`, but normalizing the points with values in one algebra says nothing
about `N` in general: the rational points of `N` can be too few to see it.

When `N` is reduced and of finite type, its points with values in an algebraically closed
extension `K` of `k` separate its functions, so they do see it: `g` normalizes the subgroup scheme
`N` exactly when its image in `G(K)` normalizes the group `N(K)`. Over an algebraically closed
field this identifies the rational points of the scheme normalizer `N_G(N)` with the normalizer of
`N(k)` in `G(k)`.

Neither the algebraically closed field nor reducedness can be dropped. For the diagonal torus `T`
of `GL₂` over the field with two elements, `T(k)` is trivial and every rational point normalizes
it, but the upper unitriangular point does not normalize `T`. For the subgroup `μ_p` of `GL₂`
embedded by `t ↦ diag(t, 1)` over an algebraically closed field of characteristic `p`, the only
rational point of `μ_p` is the identity, which every point normalizes, while the rational points
normalizing the subgroup scheme `μ_p` are the diagonal matrices.

## Main declarations

* `TauCeti.HopfIdeal.conjugate_eq_self_iff_mapValue_mem_normalizer`: a rational point fixes the
  ideal of a reduced closed subgroup of finite type exactly when its image normalizes the points
  of the subgroup with values in an algebraically closed extension.
* `TauCeti.HopfIdeal.conjugate_eq_self_iff_mem_normalizer`: over an algebraically closed field, it
  fixes the ideal exactly when it normalizes the rational points.
* `TauCeti.HopfIdeal.quotientPointsSubgroup_conjugate`: the rational points of a conjugate subgroup
  are the conjugate of its rational points.
* `TauCeti.HopfIdeal.conjugate_eq_iff_conj_smul_quotientPointsSubgroup_eq`: over an algebraically
  closed field, a rational point conjugates one reduced closed subgroup onto another exactly when it
  conjugates their rational points.
* `TauCeti.HopfIdeal.stabilizer_eq_normalizer_quotientPointsSubgroup`: the stabilizer of the ideal
  under conjugation is the normalizer of the rational points.
* `TauCeti.HopfIdeal.quotientPointsSubgroup_normalizer_eq_normalizer`: the rational points of the
  scheme normalizer are the normalizer of the rational points.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.83 and §1.j.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §1.7.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.HopfIdeal

universe u v w

open Pointwise in
/-- The rational points of the conjugate `g N g⁻¹` of a closed subgroup `N` are the conjugate by `g`
of the rational points of `N`. -/
theorem quotientPointsSubgroup_conjugate {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}
    (I : HopfIdeal R H) (g : WithConv (H →ₐ[R] R)) :
    CommHopfAlgCat.quotientPointsSubgroup H (I.conjugate g) (CommAlgCat.of R R) =
      MulAut.conj g • CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of R R) := by
  cases H
  ext x
  rw [mem_conj_smul, ← CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff I g]
  simp [mul_assoc]

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k} (I : HopfIdeal k H)
  [Algebra.FiniteType k (CommHopfAlgCat.quotient H I)] [IsReduced (CommHopfAlgCat.quotient H I)]

/-- **Normalizing a reduced closed subgroup is detected on geometric points.** Let `N` be a
reduced closed subgroup of finite type of an affine group `G` over a field `k`, cut out by the
Hopf ideal `I`, and let `K` be an algebraically closed extension of `k`. A rational point `g` of
`G` normalizes the subgroup scheme `N`, that is, conjugation by `g` fixes `I`, exactly when the
image of `g` in `G(K)` normalizes the group `N(K)`. -/
theorem conjugate_eq_self_iff_mapValue_mem_normalizer (K : Type w) [Field K] [Algebra k K]
    [IsAlgClosed K] (g : WithConv (H →ₐ[k] k)) :
    I.conjugate g = I ↔
      AlgHom.mapValue (Algebra.ofId k K) g ∈ Subgroup.normalizer
        (CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k K) : Set _) := by
  -- Destruct the bundle so the type-level conjugation API uses the same bundled algebra.
  cases H
  -- A point whose image normalizes `N(K)` carries `N(K)` into the points of the conjugate, and
  -- the points of the reduced subgroup `N` detect the inclusion of ideals.
  have key (h : WithConv (_ →ₐ[k] k))
      (hh : AlgHom.mapValue (Algebra.ofId k K) h ∈ Subgroup.normalizer
        (CommHopfAlgCat.quotientPointsSubgroup _ I (CommAlgCat.of k K) : Set _)) :
      I.conjugate h ≤ I := by
    refine le_of_quotientPointsSubgroup_le (K := K) fun x hx ↦ ?_
    have hmem := (CommHopfAlgCat.pointConjugation_mem_conjugate_iff I h (CommAlgCat.of k K) _).mpr
      ((Subgroup.mem_normalizer_iff''.mp hh x).mp hx)
    simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hmem
  refine ⟨fun hg ↦ Subgroup.mem_normalizer_iff.mpr fun x ↦ ?_, fun hg ↦ (key g hg).antisymm ?_⟩
  · simpa only [hg] using
      (CommHopfAlgCat.pointConjugation_mem_conjugate_iff I g (CommAlgCat.of k K) x).symm
  · have hinv := conjugate_mono g (key g⁻¹ (by rw [map_inv]; exact inv_mem hg))
    rwa [conjugate_conjugate_inv] at hinv

variable [IsAlgClosed k]

/-- Over an algebraically closed field, a rational point normalizes a reduced closed subgroup
scheme of finite type exactly when it normalizes its group of rational points. -/
theorem conjugate_eq_self_iff_mem_normalizer (g : WithConv (H →ₐ[k] k)) :
    I.conjugate g = I ↔ g ∈ Subgroup.normalizer
      (CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k k) : Set _) := by
  simpa only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] using
    conjugate_eq_self_iff_mapValue_mem_normalizer I k g

variable {I} in
open Pointwise in
/-- Over an algebraically closed field, a rational point `g` conjugates one reduced closed subgroup
scheme of finite type onto another exactly when it conjugates their groups of rational points. -/
theorem conjugate_eq_iff_conj_smul_quotientPointsSubgroup_eq {J : HopfIdeal k H}
    [Algebra.FiniteType k (CommHopfAlgCat.quotient H J)] [IsReduced (CommHopfAlgCat.quotient H J)]
    (g : WithConv (H →ₐ[k] k)) :
    I.conjugate g = J ↔
      MulAut.conj g • CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k k) =
        CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k k) := by
  refine ⟨fun h ↦ by rw [← quotientPointsSubgroup_conjugate, h], fun h ↦ le_antisymm ?_ ?_⟩
  · exact le_of_quotientPointsSubgroup_le (K := k)
      (by rw [quotientPointsSubgroup_conjugate, h])
  · rw [← inv_inv g, ← conjugate_le_iff_le_conjugate_inv]
    exact le_of_quotientPointsSubgroup_le (K := k)
      (by rw [quotientPointsSubgroup_conjugate, ← h, map_inv, inv_smul_smul])

/-- Over an algebraically closed field, the stabilizer of the Hopf ideal of a reduced closed
subgroup of finite type, under conjugation by rational points, is the normalizer of its group of
rational points. -/
theorem stabilizer_eq_normalizer_quotientPointsSubgroup :
    MulAction.stabilizer (WithConv (H →ₐ[k] k)) I = Subgroup.normalizer
      (CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k k) : Set _) := by
  ext g
  rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate, conjugate_eq_self_iff_mem_normalizer]

/-- **The rational points of the normalizer are the normalizer of the rational points.** Over an
algebraically closed field `k`, for a reduced closed subgroup `N` of finite type of an affine
group `G`, the group of rational points of the scheme normalizer `N_G(N)` is the normalizer of
`N(k)` in `G(k)`. -/
theorem quotientPointsSubgroup_normalizer_eq_normalizer :
    CommHopfAlgCat.quotientPointsSubgroup H I.normalizer (CommAlgCat.of k k) =
      Subgroup.normalizer
        (CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k k) : Set _) := by
  ext g
  rw [mem_quotientPointsSubgroup_normalizer_iff_conjugate_eq, conjugate_eq_self_iff_mem_normalizer]

end TauCeti.HopfIdeal

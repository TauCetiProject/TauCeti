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

* `TauCeti.HopfIdeal.conjugate_eq_iff_conj_mapValue_smul_quotientPointsSubgroup_eq`: a rational
  point conjugates one reduced closed subgroup onto another exactly when it conjugates their points
  with values in an algebraically closed extension.
* `TauCeti.HopfIdeal.conjugate_eq_self_iff_mapValue_mem_normalizer`: a rational point fixes the
  ideal of a reduced closed subgroup of finite type exactly when its image normalizes the points
  of the subgroup with values in an algebraically closed extension.
* `TauCeti.HopfIdeal.conjugate_eq_self_iff_mem_normalizer`: over an algebraically closed field, it
  fixes the ideal exactly when it normalizes the rational points.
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

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k} (I : HopfIdeal k H)
  [Algebra.FiniteType k (CommHopfAlgCat.quotient H I)] [IsReduced (CommHopfAlgCat.quotient H I)]

variable {I} in
open scoped Pointwise in
/-- **Conjugacy of reduced closed subgroups is detected on geometric points.** Let `N` and `M` be
reduced closed subgroups of finite type of an affine group `G` over a field `k`, cut out by the Hopf
ideals `I` and `J`, and let `K` be an algebraically closed extension of `k`. A rational point `g` of
`G` conjugates the subgroup scheme `N` onto `M` exactly when the image of `g` in `G(K)` conjugates
the group `N(K)` onto `M(K)`. -/
theorem conjugate_eq_iff_conj_mapValue_smul_quotientPointsSubgroup_eq {J : HopfIdeal k H}
    [Algebra.FiniteType k (CommHopfAlgCat.quotient H J)] [IsReduced (CommHopfAlgCat.quotient H J)]
    (K : Type w) [Field K] [Algebra k K] [IsAlgClosed K] (g : WithConv (H →ₐ[k] k)) :
    I.conjugate g = J ↔
      MulAut.conj (AlgHom.mapValue (Algebra.ofId k K) g) •
          CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k K) =
        CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k K) := by
  have hpts := CommHopfAlgCat.quotientPointsSubgroup_conjugate (A := CommAlgCat.of k K) (K := H)
  refine ⟨fun h ↦ by rw [← hpts, h], fun h ↦ le_antisymm ?_ ?_⟩
  · exact le_of_quotientPointsSubgroup_le (K := K) (by rw [hpts, h])
  · rw [← inv_inv g, ← conjugate_le_iff_le_conjugate_inv]
    exact le_of_quotientPointsSubgroup_le (K := K)
      (by rw [hpts, ← h, map_inv, map_inv, inv_smul_smul])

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
  rw [conjugate_eq_iff_conj_mapValue_smul_quotientPointsSubgroup_eq K, ← map_conj_eq_conj_smul,
    Subgroup.mem_normalizer_iff_map_conj_eq]

variable [IsAlgClosed k]

/-- Over an algebraically closed field, a rational point normalizes a reduced closed subgroup
scheme of finite type exactly when it normalizes its group of rational points. -/
theorem conjugate_eq_self_iff_mem_normalizer (g : WithConv (H →ₐ[k] k)) :
    I.conjugate g = I ↔ g ∈ Subgroup.normalizer
      (CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k k) : Set _) := by
  simpa only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] using
    conjugate_eq_self_iff_mapValue_mem_normalizer I k g

variable {I} in
open scoped Pointwise in
/-- Over an algebraically closed field, a rational point `g` conjugates one reduced closed subgroup
scheme of finite type onto another exactly when it conjugates their groups of rational points. -/
theorem conjugate_eq_iff_conj_smul_quotientPointsSubgroup_eq {J : HopfIdeal k H}
    [Algebra.FiniteType k (CommHopfAlgCat.quotient H J)] [IsReduced (CommHopfAlgCat.quotient H J)]
    (g : WithConv (H →ₐ[k] k)) :
    I.conjugate g = J ↔
      MulAut.conj g • CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k k) =
        CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k k) := by
  simpa only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] using
    conjugate_eq_iff_conj_mapValue_smul_quotientPointsSubgroup_eq k g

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

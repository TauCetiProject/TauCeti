/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel

/-!
# Adelic points of closed subgroups

Let `H` be a commutative Hopf algebra over the fraction field `K` of a Dedekind domain `R`, and let
`I` be a Hopf ideal of `H`, cutting out the closed subgroup scheme `Spec (H ⧸ I)` of `G = Spec H`.
Its rational points are the adelic points meeting `G(K)` along the rational diagonal: a rational
point kills `I` after extending its coefficients to `𝔸_K` exactly when it kills `I` over `K`,
since `K → 𝔸_K` is injective. This needs `𝔸_K` nontrivial, which holds for number fields; for
`R = K = 𝔽_p` there are no places and `𝔸_K` is the zero ring.

If `G = N ⋊ M` for a normal closed subgroup `N` and a closed subgroup `M`, then every adelic point
of `G` is uniquely a product of adelic points of `N` and of `M`.

## Main declarations

* `TauCeti.AdelicPoints.mem_quotientPointsSubgroup_iff_forall_finiteLocalProjection`: a finite
  adelic point lies in the closed subgroup cut out by `I` exactly when all its local components do.
* `TauCeti.AdelicPoints.diagonal_mem_quotientPointsSubgroup_iff`: a rational point lies in the
  adelic points cut out by `I` exactly when it lies in the rational points cut out by `I`.
* `TauCeti.AdelicPoints.comap_diagonal_quotientPointsSubgroup`,
  `TauCeti.AdelicPoints.map_diagonal_quotientPointsSubgroup`: the same statement as a preimage and
  as an image under the rational diagonal.
* `TauCeti.HopfIdeal.IsComplement.isComplement'_adelicPoints`: the adelic points of a normal closed
  subgroup and of a complement are complementary subgroups.
-/

public section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat

universe u

namespace TauCeti

namespace AdelicPoints

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {H : _root_.CommHopfAlgCat.{u} K}

/-- A finite adelic point lies in the closed subgroup scheme cut out by a Hopf ideal `I` exactly
when all its local components do. -/
theorem mem_quotientPointsSubgroup_iff_forall_finiteLocalProjection (I : HopfIdeal K H)
    {x : FiniteAdelicPoints R K H} :
    x ∈ quotientPointsSubgroup H I (CommAlgCat.of K (FiniteAdeleRing R K)) ↔
      ∀ v, finiteLocalProjection R K H v x ∈
        quotientPointsSubgroup H I (CommAlgCat.of K (v.adicCompletion K)) := by
  refine (mem_quotientPointsSubgroup_iff H I (CommAlgCat.of K (FiniteAdeleRing R K)) x).trans
    (.trans ?_ (forall_congr' fun v ↦ (mem_quotientPointsSubgroup_iff H I
      (CommAlgCat.of K (v.adicCompletion K)) (finiteLocalProjection R K H v x)).symm))
  constructor
  · intro h v a ha
    simpa using congr($(h a ha) v)
  · intro h a ha
    refine FiniteAdeleRing.ext K fun v ↦ ?_
    simpa using h v a ha

variable [Nontrivial (AdeleRing R K)]

/-- A rational point lies in the adelic points of the closed subgroup scheme cut out by a Hopf
ideal `I` exactly when it lies in its rational points. -/
@[simp]
theorem diagonal_mem_quotientPointsSubgroup_iff (I : HopfIdeal K H) (g : WithConv (H →ₐ[K] K)) :
    diagonal R K H g ∈ quotientPointsSubgroup H I (CommAlgCat.of K (AdeleRing R K)) ↔
      g ∈ quotientPointsSubgroup H I (CommAlgCat.of K K) := by
  rw [diagonal_eq_mapValue]
  exact mapValue_mem_quotientPointsSubgroup_iff H I (algebraMap K (AdeleRing R K)).injective g

variable (R K H)

/-- The rational points of the closed subgroup scheme cut out by `I` are the preimage of its
adelic points under the rational diagonal. -/
theorem comap_diagonal_quotientPointsSubgroup (I : HopfIdeal K H) :
    (quotientPointsSubgroup H I (CommAlgCat.of K (AdeleRing R K))).comap (diagonal R K H) =
      quotientPointsSubgroup H I (CommAlgCat.of K K) := by
  rw [diagonal_eq_mapValue]
  exact comap_mapValue_quotientPointsSubgroup H I (algebraMap K (AdeleRing R K)).injective

/-- The image under the rational diagonal of the rational points of the closed subgroup scheme
cut out by `I` is the intersection of its adelic points with the image of `G(K)`. -/
theorem map_diagonal_quotientPointsSubgroup (I : HopfIdeal K H) :
    (quotientPointsSubgroup H I (CommAlgCat.of K K)).map (diagonal R K H) =
      quotientPointsSubgroup H I (CommAlgCat.of K (AdeleRing R K)) ⊓ (diagonal R K H).range := by
  rw [← comap_diagonal_quotientPointsSubgroup R K H I, Subgroup.map_comap_eq, inf_comm]

end AdelicPoints

/-- Let `P = N ⋊ M`. Every adelic point of `P` is uniquely a product `n m` of adelic points `n` of
`N` and `m` of `M`. This is `TauCeti.HopfIdeal.IsComplement.isComplement'_quotientPointsSubgroup`
with the ambient group written as `TauCeti.AdelicPoints`, which carries the adelic topology, so that
results on complementary subgroups of topological groups apply. -/
theorem HopfIdeal.IsComplement.isComplement'_adelicPoints (R : Type*) [CommRing R]
    [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    {P : _root_.CommHopfAlgCat.{u} K} {I J : HopfIdeal K P} (hIJ : I.IsComplement J)
    (hI : I.IsNormal) :
    Subgroup.IsComplement' (G := AdelicPoints R K P)
      (quotientPointsSubgroup P I (CommAlgCat.of K (AdeleRing R K)))
      (quotientPointsSubgroup P J (CommAlgCat.of K (AdeleRing R K))) :=
  (hIJ.isComplement'_quotientPointsSubgroup hI.toIdeal_eq_span_coinvariants_counit_eq_zero _).symm

end TauCeti

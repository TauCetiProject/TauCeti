/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.ClosureOrder
public import Mathlib.RingTheory.KrullDimension.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Dimension
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.AffineCoordinates
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ZeroLocus
import TauCeti.LinearAlgebra.SymmetricAlgebra.AffineRestriction
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Dimensions of closed subsets covered by orbits

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k`, acting on
a finite-dimensional representation `M`. The polynomial functions on `M` are the symmetric algebra
`S(M*)` of the dual. This file bounds the dimension of a closed subset of `M`, the Krull dimension
of a quotient `S(M*) ⧸ I`, by the dimension of the orbits that it meets.

* If every zero of `I` lies in the closure of one orbit `O`, then `dim (S(M*) ⧸ I) ≤ dim O`
  (`TauCeti.Comodule.VectorOrbit.ringKrullDim_quotient_le_topologicalKrullDim_image`). The
  dimension of `O` is that of its image in the projective completion `P(M × k)`. The affine chart
  `M → P(M × k)`, `u ↦ [(u, 1)]`, is a topological embedding, and it carries the zero locus of `I`
  into the closure of `O`, which has the dimension of `O`.
* If a prime ideal `P` has zeros in only finitely many orbits, one of these orbits contains all the
  zeros of `P` in its closure, so `S(M*) ⧸ P` has dimension at most that of the orbit of some zero
  of `P` (`TauCeti.Comodule.VectorOrbit.exists_ringKrullDim_quotient_le_topologicalKrullDim_image`).

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., GTM 126, §1.8.
-/

public section

open AlgebraicGeometry

namespace TauCeti.Comodule

universe u

attribute [local instance] prodTrivial

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- **A closed subset of the closure of an orbit has at most the dimension of the orbit.** If every
common zero of an ideal `I` of polynomial functions on `M` lies in the closure of the orbit `O`,
then the Krull dimension of `S(M*) ⧸ I` is at most the dimension of `O`. -/
theorem VectorOrbit.ringKrullDim_quotient_le_topologicalKrullDim_image
    {I : Ideal (SymmetricAlgebra k (Module.Dual k M))} {O : VectorOrbit k H M}
    (h : ∀ w : M, I ≤ RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k M w) : _ →+* k) →
      mk w ≤ O) :
    ringKrullDim (SymmetricAlgebra k (Module.Dual k M) ⧸ I) ≤ topologicalKrullDim O.image := by
  induction O using VectorOrbit.ind with | h v
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k))
  -- Restriction of polynomial functions on `M × k` to the affine chart `M × {1}`.
  let D := (SymmetricAlgebra.affineComap ((0, 1) : M × k) (LinearMap.inl k M k)).toRingHom
  have ht : SymmetricAlgebra.ι k _ (LinearMap.snd k M k) ∈ 𝒜 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k _ _
  have hDt : D (SymmetricAlgebra.ι k _ (LinearMap.snd k M k)) = 1 := by simp [D]
  -- The affine chart `M → P(M × k)`, with global coordinates given by this restriction.
  have hirr := Proj.map_irrelevant_eq_top_of_isUnit 𝒜 one_pos ht
    (f := (Scheme.ΓSpecIso (.of (SymmetricAlgebra k (Module.Dual k M)))).inv.hom.comp D)
    (by rw [RingHom.comp_apply, hDt, map_one]; exact isUnit_one)
  let j := Proj.fromOfGlobalSections 𝒜 _ hirr
  have hj : Topology.IsEmbedding j := Proj.isEmbedding_fromOfGlobalSections 𝒜
    (SymmetricAlgebra.affineComap_surjective (0, 1) (LinearMap.fst_comp_inl k M k)) ht hDt hirr
  rw [image_mk, ← topologicalKrullDim_closure_range_projectiveOrbitMap,
    ← Ideal.topologicalKrullDim_zeroLocus]
  -- It carries the zero locus of `I` into the closure of the orbit.
  suffices hmaps : Set.MapsTo j (PrimeSpectrum.zeroLocus (I : Set _))
      (closure (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
        (Module.isUnimodular_mk_one v)))) from
    (hj.isInducing.restrict hmaps).topologicalKrullDim_le
  intro x hx
  by_contra hxO
  -- Otherwise some homogeneous `s` vanishes on the orbit but not at `j x`.
  obtain ⟨i, s, hs, hsO, hsx⟩ :=
    ProjectiveSpectrum.exists_homogeneous_mem_notMem_of_isClosed isClosed_closure hxO
  -- The restriction of `s` does not vanish at `x`, hence not at some rational zero `w` of `I`.
  have hDs : D s ∉ I.radical := by
    refine fun hmem ↦ hsx ?_
    have hsnd : SymmetricAlgebra.ι k _ (LinearMap.snd k M k) ∉ (j x).asHomogeneousIdeal := by
      rw [Proj.mem_fromOfGlobalSections_apply_iff 𝒜 D hirr one_pos ht, hDt]
      exact x.isPrime.one_notMem
    refine ((j x).isPrime.mem_or_mem ((Proj.mem_fromOfGlobalSections_apply_iff 𝒜 D hirr
      (by omega : 0 < 1 + i) (SetLike.mul_mem_graded ht hs) x).mpr ?_)).resolve_left hsnd
    rw [map_mul, hDt, one_mul]
    exact x.isPrime.radical_le_iff.mpr hx hmem
  rw [mem_radical_iff_forall_algHom_apply_eq_zero (k := k) (K := k)] at hDs
  push Not at hDs
  obtain ⟨g, hg, hgs⟩ := hDs
  obtain ⟨w, rfl⟩ := SymmetricAlgebra.exists_eq_lift_eval g
  -- But `w` lies in the closure of the orbit.
  have hsw := (mem_projectiveOrbitMap_counit_iff _ (Module.isUnimodular_mk_one w) hs).mp
    (hsO _ (mk_le_mk_iff.mp (h w hg)))
  exact hgs (by simpa [D] using hsw)

/-- **The dimension of an irreducible closed subset meeting finitely many orbits.** Let `P` be a
prime ideal of polynomial functions on a representation. If the common zeros of `P` meet only
finitely many rational orbits, then the dimension of `S(M*) ⧸ P` is at most the dimension of the
orbit of some zero `v` of `P`. -/
theorem VectorOrbit.exists_ringKrullDim_quotient_le_topologicalKrullDim_image
    {P : Ideal (SymmetricAlgebra k (Module.Dual k M))} [P.IsPrime]
    (hP : ((mk : M → VectorOrbit k H M) ''
      {v | P ≤ RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k M v) : _ →+* k)}).Finite) :
    ∃ v : M, P ≤ RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k M v) : _ →+* k) ∧
      ringKrullDim (SymmetricAlgebra k (Module.Dual k M) ⧸ P) ≤
        topologicalKrullDim (mk v : VectorOrbit k H M).image := by
  obtain ⟨_, ⟨v, hv, rfl⟩, hmax⟩ := exists_isGreatest_image_mk_of_isPrime hP
  exact ⟨v, hv, ringKrullDim_quotient_le_topologicalKrullDim_image fun w hw ↦
    hmax (Set.mem_image_of_mem _ hw)⟩

end TauCeti.Comodule

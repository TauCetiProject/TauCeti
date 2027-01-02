/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Rank
public import TauCeti.Algebra.AlgebraicGroup.LieAutomorphism.Inner.NilpotentOrbit
public import TauCeti.Algebra.Lie.AdjointAction.Regular
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Boundary
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.CentralizerDimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.WeightedDiagram
import TauCeti.Algebra.Lie.CartanExists
import TauCeti.Algebra.Lie.Killing.Regular
import TauCeti.Algebra.Lie.Sl2.Principal
import TauCeti.Algebra.Lie.Sl2.WeightedDiagram.Dominant
import TauCeti.Algebra.Lie.Weights.IsSimple
import TauCeti.Algebra.Lie.Weights.Subregular.Nilradical
import TauCeti.Algebra.Lie.Weights.Subregular.Semisimple

/-!
# The subregular nilpotent orbit of a simple Lie algebra

Let `L` be a finite-dimensional simple Lie algebra over an algebraically closed field `k` of
characteristic zero. The centralizer of an element of `L` that is not regular has dimension at least
`rank L + 2` (`LieAlgebra.rank_add_two_le_finrank_ker_ad_of_not_isCentralizerRegular`). This file
proves that exactly one nilpotent orbit attains this bound, the **subregular orbit**, and that its
closure is the set of all nilpotent elements that are not regular
(`TauCeti.exists_subregular_orbit`). Orbits are those of the group
`Int(L) = TauCeti.intLieAlgebra k L` of inner automorphisms, and closures are cut out by polynomial
functions on `L`, the elements of `Sym(L*)`.

* **A greatest orbit.** Fix a Cartan subalgebra and a base of its root system, and let `nᵢ` be the
  span of the root spaces of the positive roots other than the simple root `αᵢ`. Every nilpotent
  element that is not regular is conjugate into some `nᵢ`, by Kostant's criterion, and hence into a
  fixed one, because the `nᵢ` have the same conjugates
  (`TauCeti.exists_mem_intLieAlgebra_smul_mem_rootSpaceSpan_posRoots_sdiff_singleton`). There are
  finitely many nilpotent orbits, so some orbit `O` that meets the linear subspace `nᵢ` contains it
  in its closure. So `O` is the greatest of the nilpotent orbits that are not regular.
* **Its dimension.** Some semisimple element has a centralizer of dimension `rank L + 2`
  (`TauCeti.exists_apply_eq_zero_and_finrank_ker_ad_eq_rank_add_two`), and every centralizer
  dimension occurs at a nilpotent element (`TauCeti.exists_isNilpotent_ad_and_finrank_ker_ad_eq`).
  The orbit of that nilpotent element lies in the closure of `O`, so the centralizers of the
  elements of `O` have dimension at most `rank L + 2`.
* **Uniqueness.** The dimension of the centralizer strictly increases along the closure order, so a
  nilpotent orbit in the closure of `O` with centralizers of the same dimension is `O`.

## Main results

* `TauCeti.exists_isNilpotent_ad_and_finrank_ker_ad_eq`: in a Lie algebra with nondegenerate Killing
  form, every centralizer dimension occurs at a nilpotent element.
* `TauCeti.exists_subregular_orbit`: a simple Lie algebra has a unique nilpotent orbit with
  centralizers of dimension `rank L + 2`, and its closure consists of the nilpotent elements that
  are not regular.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §4.2.
* R. Steinberg, *Conjugacy Classes in Algebraic Groups*, Lecture Notes in Mathematics **366**,
  Springer, 1974, §3.10.
* Z. Yun, *Lectures on Springer theories and orbital integrals*, arXiv:1602.01451, §1.3.8.
-/

public section

open LieAlgebra LieAlgebra.IsKilling Module TauCeti.Comodule

namespace TauCeti

universe u v

variable {k : Type u} {L : Type v} [Field k] [CharZero k] [IsAlgClosed k] [LieRing L]
  [LieAlgebra k L]

attribute [local instance] Derivation.adjointComodule

local notation "𝒪" b => CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra _ _)
  (LieAutomorphism.innerHopfIdeal b)

/-- **Every centralizer dimension occurs at a nilpotent element.** Let `L` be a Lie algebra with
nondegenerate Killing form over an algebraically closed field of characteristic zero. For every
`x : L` there is an `e : L` with `ad e` nilpotent whose centralizer has the dimension of the
centralizer of `x`. -/
theorem exists_isNilpotent_ad_and_finrank_ker_ad_eq [IsKilling k L] (x : L) :
    ∃ e : L, IsNilpotent (ad k L e) ∧
      finrank k (LinearMap.ker (ad k L e)) = finrank k (LinearMap.ker (ad k L x)) := by
  have : FiniteDimensional k L := finite_of_isKilling (R := k) (L := L)
  let b := Module.finBasis k L
  let e := LieAutomorphism.innerTangentLieEquiv b
  have := isKilling_of_equiv e
  have := LieAutomorphism.isDomain_quotient_innerHopfIdeal b
  obtain ⟨y, hy, hyx⟩ := exists_isNilpotent_ad_and_finrank_ker_ad_eq_of_isDomain (e x)
  obtain ⟨y, rfl⟩ := e.surjective y
  exact ⟨y, (e.isNilpotent_ad_apply_iff y).mp hy, (e.finrank_ker_ad_apply y).symm.trans
    (hyx.trans (e.finrank_ker_ad_apply x))⟩

omit [CharZero k] [IsAlgClosed k] in
/-- Conjugate elements have centralizers of the same dimension. -/
private theorem finrank_ker_ad_eq_of_mem_orbit [LieAlgebra ℚ L] {x y : L}
    (h : y ∈ MulAction.orbit (intLieAlgebra k L) x) :
    finrank k (LinearMap.ker (ad k L y)) = finrank k (LinearMap.ker (ad k L x)) := by
  obtain ⟨g, rfl⟩ := h
  have := (intLieAlgebraLieEquiv g).finrank_ker_ad_apply x
  rwa [intLieAlgebraLieEquiv_apply] at this

/-- **The greatest nilpotent orbit that is not regular.** In a simple Lie algebra, some nilpotent
element `e` that is not regular has all of these in the closure of its orbit. The closure order is
that of the rational adjoint orbits of the inner automorphism group scheme. -/
private theorem exists_forall_mk_innerTangentLieEquiv_le [IsSimple k L] [FiniteDimensional k L]
    [LieAlgebra ℚ L] {n : ℕ} (b : Basis (Fin n) k L) :
    ∃ e : L, IsNilpotent (ad k L e) ∧ ¬ IsCentralizerRegular k e ∧
      ∀ x : L, IsNilpotent (ad k L x) → ¬ IsCentralizerRegular k x →
        (VectorOrbit.mk (LieAutomorphism.innerTangentLieEquiv b x) :
          VectorOrbit k (𝒪 b) (Dual k (Bialgebra.CotangentSpace k (𝒪 b)))) ≤
            VectorOrbit.mk (LieAutomorphism.innerTangentLieEquiv b e) := by
  let φ := LieAutomorphism.innerTangentLieEquiv b
  have := isKilling_of_equiv φ
  obtain ⟨H, _, ⟨Δ⟩⟩ := exists_isCartanSubalgebra_base k L
  obtain ⟨i, hi⟩ := Δ.support_nonempty
  let W := (rootSpaceSpan H (posRoots (rootSystem H) Δ \ {i})).toSubmodule
  have hW {y : L} (hy : y ∈ W) : IsNilpotent (ad k L y) ∧ ¬ IsCentralizerRegular k y := by
    refine ⟨isNilpotent_toEnd_of_mem_positiveNilradical (b := Δ)
      ((mem_rootSpaceSpan_posRoots_sdiff_singleton_iff Δ).mp hy).1, fun h ↦ ?_⟩
    have := rank_add_two_le_finrank_ker_ad_of_mem_rootSpaceSpan Δ hi hy
    rw [isCentralizerRegular_iff_finrank_ker_ad_eq_rank] at h
    omega
  have hfin : ((VectorOrbit.mk : _ → VectorOrbit k (𝒪 b)
      (Dual k (Bialgebra.CotangentSpace k (𝒪 b)))) ''
        (W.map φ.toLinearEquiv.toLinearMap : Set _)).Finite := by
    refine VectorOrbit.finite_setOf_isNilpotentAd.subset ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact VectorOrbit.isNilpotentAd_mk_iff.mpr ((φ.isNilpotent_ad_apply_iff y).mpr (hW hy).1)
  obtain ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, hmax⟩ := VectorOrbit.exists_isGreatest_image_mk hfin
  refine ⟨e, (hW he).1, (hW he).2, fun x hx hxr ↦ ?_⟩
  -- a nilpotent element that is not regular is conjugate into `W`
  obtain ⟨g, hg, hgx⟩ := exists_mem_intLieAlgebra_smul_mem_positiveNilradical Δ hx
  have hgr : ¬ IsCentralizerRegular k (g • x) := by
    rwa [isCentralizerRegular_iff_finrank_ker_ad_eq_rank,
      finrank_ker_ad_eq_of_mem_orbit (x := x) (y := g • x) ⟨⟨g, hg⟩, rfl⟩,
      ← isCentralizerRegular_iff_finrank_ker_ad_eq_rank]
  rw [isCentralizerRegular_iff_forall_genWeightSpaceProjection_ne_zero Δ hgx] at hgr
  push Not at hgr
  obtain ⟨j, hj, hjx⟩ := hgr
  obtain ⟨g', hg', hgx'⟩ := exists_mem_intLieAlgebra_smul_mem_rootSpaceSpan_posRoots_sdiff_singleton
    Δ hj hi ((mem_rootSpaceSpan_posRoots_sdiff_singleton_iff Δ).mpr ⟨hgx, hjx⟩)
  rw [(LieAutomorphism.mk_innerTangentLieEquiv_eq_mk_iff b x (g' • g • x)).mpr
    ⟨⟨g' * g, mul_mem hg' hg⟩, mul_smul g' g x⟩]
  exact hmax ⟨_, ⟨_, hgx', rfl⟩, rfl⟩

/-- **The subregular orbit.** Let `L` be a finite-dimensional simple Lie algebra over an
algebraically closed field of characteristic zero. There is a nilpotent element `e` whose
centralizer has dimension `rank L + 2`, and every nilpotent element with a centralizer of this
dimension lies in the `Int(L)`-orbit of `e`. The closure of this orbit, the set of common zeros of
the polynomial functions on `L` that vanish on it, consists of the nilpotent elements that are not
regular. -/
theorem exists_subregular_orbit [IsSimple k L] [FiniteDimensional k L] [LieAlgebra ℚ L] :
    ∃ e : L, IsNilpotent (ad k L e) ∧
      finrank k (LinearMap.ker (ad k L e)) = LieAlgebra.rank k L + 2 ∧
      (∀ x : L, IsNilpotent (ad k L x) →
        finrank k (LinearMap.ker (ad k L x)) = LieAlgebra.rank k L + 2 →
          x ∈ MulAction.orbit (intLieAlgebra k L) e) ∧
      ∀ x : L, (∀ p : SymmetricAlgebra k (Dual k L),
          (∀ y ∈ MulAction.orbit (intLieAlgebra k L) e,
            SymmetricAlgebra.lift (Dual.eval k L y) p = 0) →
          SymmetricAlgebra.lift (Dual.eval k L x) p = 0) ↔
        IsNilpotent (ad k L x) ∧ ¬ IsCentralizerRegular k x := by
  let b := Module.finBasis k L
  let φ := LieAutomorphism.innerTangentLieEquiv b
  -- the dimension of the centralizer strictly grows along the closure order
  have hlt {x y : L} (h : (VectorOrbit.mk (φ y) :
      VectorOrbit k (𝒪 b) (Dual k (Bialgebra.CotangentSpace k (𝒪 b)))) < VectorOrbit.mk (φ x)) :
      finrank k (LinearMap.ker (ad k L x)) < finrank k (LinearMap.ker (ad k L y)) := by
    have := finrank_range_ad_lt_of_mk_lt_mk h
    have hx := (ad k _ (φ x)).finrank_range_add_finrank_ker
    have hy := (ad k _ (φ y)).finrank_range_add_finrank_ker
    rw [← φ.finrank_ker_ad_apply x, ← φ.finrank_ker_ad_apply y]
    omega
  have hreg (x : L) : IsCentralizerRegular k x ↔ _ :=
    isCentralizerRegular_iff_finrank_ker_ad_eq_rank
  obtain ⟨e, he, hereg, hmax⟩ := exists_forall_mk_innerTangentLieEquiv_le b
  have hge := rank_add_two_le_finrank_ker_ad_of_not_isCentralizerRegular hereg
  have hle {x : L} (hx : IsNilpotent (ad k L x)) (hxr : ¬ IsCentralizerRegular k x) :
      finrank k (LinearMap.ker (ad k L e)) ≤ finrank k (LinearMap.ker (ad k L x)) := by
    rcases (hmax x hx hxr).eq_or_lt with h | h
    · exact (finrank_ker_ad_eq_of_mem_orbit
        ((LieAutomorphism.mk_innerTangentLieEquiv_eq_mk_iff b x e).mp h)).le
    · exact (hlt h).le
  -- some nilpotent element has the centralizer dimension of a subregular semisimple element
  have hedim : finrank k (LinearMap.ker (ad k L e)) = LieAlgebra.rank k L + 2 := by
    obtain ⟨H, _, -⟩ := exists_isCartanSubalgebra_base k L
    obtain ⟨z, -, hz⟩ := exists_apply_eq_zero_and_finrank_ker_ad_eq_rank_add_two (K := k) (H := H)
      (Classical.arbitrary _)
    obtain ⟨y, hy, hyz⟩ := exists_isNilpotent_ad_and_finrank_ker_ad_eq (k := k) (z : L)
    exact ((hle hy (by rw [hreg]; omega)).trans (hyz.trans hz).le).antisymm hge
  refine ⟨e, he, hedim, fun x hx hxdim ↦ ?_, fun x ↦ ?_⟩
  · rcases (hmax x hx (by rw [hreg]; omega)).eq_or_lt with h | h
    · exact (LieAutomorphism.mk_innerTangentLieEquiv_eq_mk_iff b e x).mp h.symm
    · have := hlt h
      omega
  · rw [← LieAutomorphism.mk_innerTangentLieEquiv_le_mk_iff b e x]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ hmax x h.1 h.2⟩
    · have := (VectorOrbit.isNilpotentAd_iff_of_le h).mpr
        (VectorOrbit.isNilpotentAd_mk_iff.mpr ((φ.isNilpotent_ad_apply_iff e).mpr he))
      exact (φ.isNilpotent_ad_apply_iff x).mp (VectorOrbit.isNilpotentAd_mk_iff.mp this)
    · rw [hreg]
      rcases h.eq_or_lt with h | h
      · have := finrank_ker_ad_eq_of_mem_orbit
          ((LieAutomorphism.mk_innerTangentLieEquiv_eq_mk_iff b e x).mp h.symm)
        omega
      · have := hlt h
        omega

end TauCeti

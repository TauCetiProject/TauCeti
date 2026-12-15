/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Krasner
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.Analysis.AbsoluteValue.Equivalence
import TauCeti.RingTheory.Valuation.Henselian

/-!
# Krasner's lemma over a henselian base

Mathlib proves Krasner's lemma for a complete nonarchimedean base field `K`
(`IsKrasner.of_completeSpace`). Completeness enters only through the spectral norm: over a
complete field the norm of an algebraic extension is the spectral norm, so conjugate elements have
the same norm. This file shows that the henselian property of the valuation ring of `K` suffices:
`K` need not be complete.

Let `K` be a nontrivially normed field with an ultrametric norm whose closed unit ball, the
valuation subring of `NormedField.valuation`, is a henselian local ring, and let `L` be a normed
field over `K` whose norm extends that of `K`. Two `K`-embeddings `f` and `g` of an algebraic
extension `M` of `K` into `L` pull the closed unit ball of `L` back to valuation subrings of `M`
lying over the unit ball of `K`. A henselian valuation subring has a unique prolongation to an
algebraic extension (`ValuationSubring.existsUnique_comap_eq_of_henselianRing`), so the two
pullbacks agree, and two such norms with the same unit ball coincide because they agree on the
nontrivially normed field `K`. In particular conjugate elements of `L` have the same norm, which is
what the argument of `IsKrasner.of_completeSpace_of_normal` needs. The conjugate is found inside
`L`, so no normality of `L` and no extension of the norm to an algebraic closure is required.

The main application is the henselization of a valued field of height one, which is henselian but
not complete.

## Main results

* `IsKrasner.of_forall_isConjRoot_norm_eq`: if conjugate elements of an ultrametric normed field
  `L` over `K` have the same norm, then `IsKrasner K L`.
* `AlgHom.norm_apply_eq_of_henselianLocalRing`: over a henselian base, all `K`-embeddings of an
  algebraic extension into a normed `K`-algebra induce the same norm.
* `IsConjRoot.norm_eq_of_henselianLocalRing`: over a henselian base, conjugate elements have the
  same norm.
* `IsKrasner.of_henselianLocalRing`: **Krasner's lemma over a henselian base.**

## Attribution

The proof of `IsKrasner.of_forall_isConjRoot_norm_eq` adapts that of Mathlib's
`IsKrasner.of_completeSpace_of_normal` (Jiedong Jiang, in
`Mathlib/Analysis/Normed/Field/Krasner.lean`), replacing the spectral norm by the hypothesis that
conjugates have the same norm; `IsKrasner.of_henselianLocalRing` supplies that hypothesis through
`IsConjRoot.norm_eq_of_henselianLocalRing`.

## References

* M. Temkin, *Tame distillation and desingularization by `p`-alterations*, Ann. of Math. 186
  (2017), proof of Lemma 2.5.2, which applies Krasner's lemma over the henselization.
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §4.1
  (unique prolongation over a henselian valuation ring).
-/

public section

open IntermediateField

namespace IsKrasner

/-- **Krasner's lemma from equal norms of conjugates.** Let `L` be a field over `K` with an
ultrametric norm. If any two conjugate elements of `L` that are integral over `K` have the same
norm, then `IsKrasner K L` holds. The proof is that of Mathlib's
`IsKrasner.of_completeSpace_of_normal`, with the spectral norm replaced by this hypothesis; the
conjugate is found inside `L`, so `L / K` need not be normal. -/
theorem of_forall_isConjRoot_norm_eq {K L : Type*} [Field K] [NormedField L] [Algebra K L]
    [IsUltrametricDist L]
    (h : ∀ x x' : L, IsIntegral K x → IsConjRoot K x x' → ‖x‖ = ‖x'‖) : IsKrasner K L where
  krasner' {x} {y} xsep sp yint kr := by
    let z := x - y
    have := IntermediateField.adjoin.finiteDimensional yint
    let y' : K⟮y⟯ := AdjoinSimple.gen K y
    have zsep : IsSeparable K⟮y⟯ z :=
      Field.isSeparable_sub (IsSeparable.tower_top K⟮y⟯ xsep) (isSeparable_algebraMap y')
    -- It suffices to show that `z = x - y ∈ K⟮y⟯`.
    suffices z ∈ K⟮y⟯ by simpa [z, y'] using add_mem this y'.property
    have : z ∈ K⟮y⟯ ↔ z ∈ (⊥ : Subalgebra K⟮y⟯ L) := by simp [Algebra.mem_bot]
    rw [this]
    -- Otherwise `z` has a conjugate `z' ≠ z` over `K⟮y⟯` in `L`.
    by_contra hz
    obtain ⟨z', hne, h1⟩ := (notMem_iff_exists_ne_and_isConjRoot zsep
        (minpoly_sub_algebraMap_splits y' (IsIntegral.minpoly_splits_tower_top
          xsep.isIntegral sp))).mp hz
    -- `z'` is also conjugate to `z` over `K`, so it has the norm of `z`.
    have hzint : IsIntegral K z := xsep.isIntegral.sub yint
    have hnorm : ‖z'‖ = ‖z‖ := (h z z' hzint (h1.of_isScalarTower (K := K) hzint)).symm
    -- Then `‖z - z'‖ ≤ max ‖z‖ ‖z'‖ = ‖x - y‖ < ‖x - (z' + y)‖ = ‖z - z'‖`.
    have : ‖z - z'‖ < ‖z - z'‖ :=
      calc
        _ ≤ max ‖z‖ ‖z'‖ := by
          simpa [norm_neg, sub_eq_add_neg] using (IsUltrametricDist.norm_add_le_max z (-z'))
        _ = ‖x - y‖ := by rw [hnorm, max_self]
        _ < ‖x - (z' + y)‖ := by
          apply kr (z' + y)
          · apply IsConjRoot.of_isScalarTower (L := K⟮y⟯) xsep.isIntegral
            simpa [z, y'] using IsConjRoot.add_algebraMap y' h1
          · simpa [z, sub_eq_iff_eq_add] using hne
        _ = ‖z - z'‖ := by congr 1; ring
    exact lt_irrefl _ this

end IsKrasner

variable {K L M : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  [Field M] [Algebra K M] [IsUltrametricDist K]
  [HenselianLocalRing (NormedField.valuation (K := K)).valuationSubring]

namespace AlgHom

/-- Over a nontrivially normed field `K` whose closed unit ball is a henselian local ring, all
`K`-embeddings of an algebraic extension `M` of `K` into a normed field `L` over `K` induce the
same norm on `M`. No completeness of `K` is assumed. -/
theorem norm_apply_eq_of_henselianLocalRing [Algebra.IsAlgebraic K M] (f g : M →ₐ[K] L) (x : M) :
    ‖f x‖ = ‖g x‖ := by
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  let A := (NormedField.valuation (K := K)).valuationSubring
  let B := (NormedField.valuation (K := L)).valuationSubring
  -- The unit ball of `L` pulled back along a `K`-embedding lies over the unit ball of `K`, so by
  -- uniqueness of the prolongation the pullbacks along `f` and `g` agree.
  have hcomap (φ : M →ₐ[K] L) :
      (B.comap (φ : M →+* L)).comap (algebraMap K M) = A := by
    ext c
    simp [A, B, ← NNReal.coe_le_coe]
  obtain ⟨_, -, huniq⟩ := A.existsUnique_comap_eq_of_henselianRing (L := M)
  have hfg := (huniq _ (hcomap f)).trans (huniq _ (hcomap g)).symm
  have hle (y : M) : ‖f y‖ ≤ 1 ↔ ‖g y‖ ≤ 1 := by
    simpa [B, ← NNReal.coe_le_coe] using congrArg (y ∈ ·) hfg
  -- So the absolute values `‖f ·‖` and `‖g ·‖` on `M` are equivalent, and they agree on `K`.
  let v (φ : M →ₐ[K] L) : AbsoluteValue M ℝ :=
    (NormedField.toAbsoluteValue L).comp (RingHom.injective (φ : M →+* L))
  have hv (φ : M →ₐ[K] L) (y : M) : v φ y = ‖φ y‖ := by simp [v]
  have hequiv : (v f).IsEquiv (v g) := by
    refine AbsoluteValue.isEquiv_iff_lt_one_iff.2 fun y ↦ ?_
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have (φ : M →ₐ[K] L) : v φ y < 1 ↔ ¬‖φ y⁻¹‖ ≤ 1 := by
      rw [hv, not_le, map_inv₀, norm_inv, one_lt_inv₀ (norm_pos_iff.2 ((map_ne_zero φ).2 hy))]
    rw [this, this, hle]
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have hc₀ : algebraMap K M c ≠ 0 := by simpa using (zero_lt_one.trans hc).ne'
  have hvc (φ : M →ₐ[K] L) : v φ (algebraMap K M c) = ‖c‖ := by
    rw [hv, φ.commutes, norm_algebraMap']
  have hvw := hequiv.eq_of_apply_eq hc₀ (by rw [hvc]; exact hc.ne') (by rw [hvc, hvc])
  exact congrArg (· x) hvw

end AlgHom

/-- Over a nontrivially normed field `K` whose closed unit ball is a henselian local ring,
conjugate elements of a normed field `L` over `K` have the same norm. -/
theorem IsConjRoot.norm_eq_of_henselianLocalRing {x x' : L} (hx : IsIntegral K x)
    (h : IsConjRoot K x x') : ‖x‖ = ‖x'‖ := by
  have : Algebra.IsAlgebraic K K⟮x⟯ := isAlgebraic_adjoin_simple hx
  let g : K⟮x⟯ →ₐ[K] L :=
    (algHomAdjoinIntegralEquiv K hx).symm ⟨x', (isConjRoot_iff_mem_minpoly_aroots hx).1 h⟩
  have hg : g (AdjoinSimple.gen K x) = x' := algHomAdjoinIntegralEquiv_symm_apply_gen K hx _
  simpa [hg] using (K⟮x⟯.val).norm_apply_eq_of_henselianLocalRing g (AdjoinSimple.gen K x)

namespace IsKrasner

/-- **Krasner's lemma over a henselian base.** Let `K` be a nontrivially normed field with an
ultrametric norm whose closed unit ball is a henselian local ring, and `L` a normed field over `K`
whose norm extends that of `K`. Then `IsKrasner K L` holds: if `x` is separable over `K` with all
its conjugates in `L`, and `y ∈ L` integral over `K` is closer to `x` than every other conjugate
of `x`, then `x ∈ K⟮y⟯`. Neither completeness of `K` nor normality or algebraicity of `L / K` is
assumed. -/
instance of_henselianLocalRing : IsKrasner K L :=
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  of_forall_isConjRoot_norm_eq fun _ _ hx h ↦ h.norm_eq_of_henselianLocalRing hx

end IsKrasner

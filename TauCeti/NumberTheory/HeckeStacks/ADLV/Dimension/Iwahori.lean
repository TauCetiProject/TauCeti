/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Iwahori

/-!
# Nonempty affine Deligne–Lusztig loci at Iwahori level

Let `X_w(b)` be the affine Deligne–Lusztig loci of `GL_n` in the Witt vector affine flag variety
over a field `k` (`TauCeti.ADLV.wittIwahoriLocus`), for `w` in the Iwahori–Weyl group with monomial
lift `m_w`. The locus is nonempty if and only if its dimension is nonnegative; the empty locus has
dimension `⊥`. This file gives the elementary criterion for nonemptiness, for every `w`: the flag of
`g` lies in `X_w(b)` if `g⁻¹ b σ(g) = m_w`.

## Main results

* `TauCeti.ADLV.dimension_wittIwahoriLocus_nonneg_of_twistedConjClasses_mk_eq`: `X_w(b)` is nonempty
  if `b` is `σ`-conjugate to `m_w` over an extension field of `k` of characteristic `p`.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_iwahoriWeylLift_nonneg`: the case `b = m_w`.
-/

public section

open Equiv Matrix MonoidHom TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.ADLV

open AffineGrassmannian GeneralLinear ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime]

/-- The unit `p` of `W(A)[1/p]`. -/
local notation "ϖ" A => IsLocalization.Away.algebraMap_isUnit
  (S := Localization.Away (p : WittVector p A)) (p : WittVector p A)

variable {n r : ℕ} {k : Type u} [Field k]
  {b : GL (Fin n) (Localization.Away (p : WittVector p k))}
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}

/-- **A criterion for `X_w(b)` to be nonempty.** Let `w` be any element of the Iwahori–Weyl group,
with monomial lift `m_w`. If `b` and `m_w` are `σ`-conjugate over an extension field `K` of `k` of
characteristic `p`, then `X_w(b)` is nonempty. -/
theorem dimension_wittIwahoriLocus_nonneg_of_twistedConjClasses_mk_eq (K : Type w) [Field K]
    [Algebra k K] [CharP K p]
    (h : TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
      .mk _ (iwahoriWeylLift (ϖ K).unit w)) :
    0 ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor := by
  let E := AlgebraicClosure K
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have hE : CommAlgCat.isPerfectFpAlgebra p (.of k E) := CommAlgCat.isPerfectFpAlgebra_iff.2
    ⟨inferInstanceAs (PerfectRing E p), CharP.cast_eq_zero E p⟩
  obtain ⟨g, hg⟩ := TwistedConjClasses.mk_eq_mk_iff_exists_twistedConjugate_eq.1 h
  replace hg := congrArg (wittMapGL E) hg
  rw [map_twistedConjugate _ (MonoidHom.ext (wittMapGL_wittFrobeniusGL E r)), wittMapGL_wittMapGL,
    wittMapGL_iwahoriWeylLift] at hg
  exact dimension_nonneg_iff.2 ⟨⟨.of k E, hE⟩, Field.toIsField E,
    ⟨_, smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq hg⟩⟩

/-- For every element `w` of the Iwahori–Weyl group with monomial lift `m_w`, and every field `k` of
characteristic `p`, the locus `X_w(m_w)` is nonempty. -/
theorem dimension_wittIwahoriLocus_iwahoriWeylLift_nonneg [CharP k p]
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    0 ≤ dimension (wittIwahoriLocus.{u} r (iwahoriWeylLift (ϖ k).unit w) w).toFunctor :=
  dimension_wittIwahoriLocus_nonneg_of_twistedConjClasses_mk_eq k
    (by rw [wittMapGL_iwahoriWeylLift])

end TauCeti.ADLV

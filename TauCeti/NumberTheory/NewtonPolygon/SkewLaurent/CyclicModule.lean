/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Factorization
import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Splitting
import TauCeti.LinearAlgebra.Quotient.SpanSingleton
import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.NearbyFace

/-!
# Cyclic difference modules across a slope threshold

A difference module with a cyclic vector is a cyclic left module `D ⧸ D P` over the skew Laurent
operator ring `D = L[Φ, Φ⁻¹; σ]`, where `L` is a division ring with a valuation preserved by the
action of `ℤ`. This file shows that an operator `A` whose slopes lie above a geometric slope `γ`
kills no nonzero element of `D ⧸ D R` when the slopes of `R` lie below `γ`. The hypotheses are
stated in the normalized form produced by the threshold factorization `P = A * R`
(`SkewMonoidAlgebra.existsUnique_mul_of_newtonFace_eq_singleton`).

That isomorphic modules `D ⧸ D P ≅ D ⧸ D Q` give `P` and `Q` the same Newton slope multiplicities
is `SkewMonoidAlgebra.newtonSlopeMultiplicity_eq_of_quotientEquiv`, in
`TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Module`.

## Main results

* `SkewMonoidAlgebra.mem_span_singleton_of_mul_mem_span_singleton_of_newtonFace` gives
  `U ∈ D R` from `A * U ∈ D R` when the action preserves the valuation, `A` has lower support
  bound `0` and Newton face `{0}` at `γ`, and `R` has upper support bound `d` and Newton face
  `{d}` at `γ`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §§2.2.1–2.2.2.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §1.3.
-/

public section

open Filter Multiplicative TauCeti Topology

namespace SkewMonoidAlgebra

section DivisionRing

variable {L : Type*} [DivisionRing L] [MulSemiringAction (Multiplicative ℤ) L]
  {v : AddValuation L (WithTop ℝ)}

local notation "D" => SkewMonoidAlgebra L (Multiplicative ℤ)

/-- **No solutions across a slope threshold.** Let every slope of `A` lie above the geometric
slope `γ` and every slope of `R` below it, in the normalized form produced by threshold
factorization: `A` has no terms below `0` and Newton face `{0}` at `γ`, and `R` has no terms
above `d` and Newton face `{d}` at `γ`. If `A * U` lies in the left ideal `D R`, so does `U`.
Equivalently, `A` kills no nonzero element of `D ⧸ D R`. No completeness of the valuation is
needed. -/
theorem mem_span_singleton_of_mul_mem_span_singleton_of_newtonFace
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x) {A R U : D} {γ : ℝ} {d : ℤ}
    (hAs : ∀ i : ℤ, i < 0 → A.coeff (ofAdd i) = 0) (hAf : A.newtonFace v γ = {0})
    (hRs : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) (hRf : R.newtonFace v γ = {d})
    (h : A * U ∈ Ideal.span {R}) : U ∈ Ideal.span {R} := by
  have hd : Disjoint (A.newtonSlopes v) (R.newtonSlopes v) := by
    refine Multiset.disjoint_left.mpr fun {σ} hA hR ↦ ?_
    rcases le_total σ γ with hσ | hσ
    · exact (mem_newtonSlopes_iff.mp hA).ne'
        (newtonSlopeMultiplicity_eq_zero_of_le hAs hAf hσ)
    · exact (mem_newtonSlopes_iff.mp hR).ne'
        (newtonSlopeMultiplicity_eq_zero_of_ge hRs hRf hσ)
  have := subsingleton_linearMap_quotient_span_of_disjoint_newtonSlopes hv
    (ne_zero_of_newtonFace_eq_singleton hAf) hd
  let e := Submodule.quotSpanSingletonLinearMapEquivKer ℕ (D ⧸ Ideal.span {R}) A
  have hk : DistribSMul.toLinearMap ℕ (D ⧸ Ideal.span {R}) A (Submodule.Quotient.mk U) = 0 := by
    rw [DistribSMul.toLinearMap_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul,
      Submodule.Quotient.mk_eq_zero]
    exact h
  have he := e.surjective.subsingleton
  apply (Submodule.Quotient.mk_eq_zero _).mp
  simpa only [ZeroMemClass.coe_zero] using
    congrArg Subtype.val (he.elim ⟨_, LinearMap.mem_ker.mpr hk⟩ 0)

end DivisionRing

end SkewMonoidAlgebra

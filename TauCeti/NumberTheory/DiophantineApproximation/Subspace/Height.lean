/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Span
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.Height.Subspace.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Exceptional

/-!
# The height of the span of an approximation domain

Let `K` be a number field, and let `V(Q) = approxSpan S₀ L c Q` be the span of the approximation
domain `approxDomain S₀ L c Q`, for forms `L v` linearly independent at every infinite place and
at every place of `S₀`. Write `cMax v = ⨆ i, c v i` for the largest exponent at the place `v`, and

```text
W = ∑ v | ∞, mult v · cMax v + ∑ v ∈ S₀, cMax v.
```

The height of `V(Q)` grows at most like a power of the level: there is `C > 0`, depending only on
`K`, `S₀` and the forms, such that for every exponent family `c` and every `Q ≥ 1`

```text
relativeSubspaceHeight V(Q) ≤ C · Q ^ (dim V(Q) · W).
```

The argument, carried out in `TauCeti.NumberTheory.DiophantineApproximation.Subspace.Exceptional`
for the logarithmic form below: `V(Q)` has a basis `y` drawn from the domain. At an infinite
place, or at a place of `S₀`, the coordinates of each `y b` are bounded by a constant times
`Q ^ cMax v`, because the forms there are independent; so every Plücker coordinate of `y`, a minor
of order `dim V(Q)`, is bounded by a constant times `Q ^ (dim V(Q) · cMax v)`. At the other finite
places the `y b` are integral, hence so are their Plücker coordinates, and the height of the
Plücker point is at most the product of its local sup norms over the infinite places and `S₀`.

In the proof of the Subspace Theorem this bound holds at every level, without any hypothesis on
the weight of `c`. It is the upper half of the two-sided estimate for the height of a hyperplane
`V(Q)` (`dim V(Q) = #ι - 1`). For exponent families whose weight `W` stays bounded (for instance a
fixed `c`), together with Northcott's theorem for subspaces, it leaves only finitely many candidate
subspaces `V(Q)` at bounded levels. The constant does not depend on `c`, so the bound is uniform
over families of exponents moving with the level.

## Main results

* `TauCeti.NumberField.exists_forall_relativeSubspaceHeight_approxSpan_le`: the bound above.

It is derived from its logarithmic form, `h(V(Q)) ≤ dim V(Q) · W · log Q + C`, which is
`TauCeti.NumberField.exists_forall_relativeSubspaceLogHeight_approxSpan_le` in
`TauCeti.NumberTheory.DiophantineApproximation.Subspace.Exceptional`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Lemma 7.5.21, upper bound.
* J.-H. Evertse and H. P. Schlickewei, *A quantitative version of the absolute subspace theorem*,
  J. reine angew. Math. 548 (2002), Lemma 12.3.
* A version of this bound is formalized in Ralf Stephan's
  `DiophantineApproximation/SubspaceHeightBounds.lean` in `rwst/Subspace-Theorems`, snapshot
  `09835cb` (Apache 2.0).
-/

public section

open Module NumberField Height Submodule

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [LinearOrder ι]

/-- **The height of the span of an approximation domain** (Bombieri–Gubler, Lemma 7.5.21, upper
bound). For forms linearly independent at every infinite place and at every place of `S₀`, there
is `C > 0`, depending only on `K`, `S₀` and the forms, such that for every exponent family `c` and
every level `Q ≥ 1` the relative height of `V(Q) = approxSpan S₀ L c Q` is at most
`C * Q ^ (dim V(Q) * W)`, where `W = ∑ v | ∞, mult v · cMax v + ∑ v ∈ S₀, cMax v` and
`cMax v = ⨆ i, c v i`. -/
theorem exists_forall_relativeSubspaceHeight_approxSpan_le [Finite ι]
    {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}, 1 ≤ Q →
      relativeSubspaceHeight (approxSpan S₀ L c Q) ≤
        C * Q ^ ((finrank K (approxSpan S₀ L c Q) : ℝ) *
          (∑ v : InfinitePlace K, (v.mult : ℝ) * (⨆ i, c v.val i) + ∑ v ∈ S₀, ⨆ i, c v.val i)) := by
  obtain ⟨C₆, -, h⟩ := exists_forall_relativeSubspaceLogHeight_approxSpan_le hLInf hLFin
  refine ⟨Real.exp C₆, Real.exp_pos _, fun c Q hQ ↦ ?_⟩
  have hlog := h c hQ
  rw [relativeSubspaceLogHeight_eq_log_relativeSubspaceHeight] at hlog
  have hQpos : 0 < Q := by linarith
  rw [← Real.log_le_log_iff (relativeSubspaceHeight_pos _) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_rpow hQpos]
  linarith

end TauCeti.NumberField

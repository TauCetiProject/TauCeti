/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.Thinning
import TauCeti.Probability.ConditionalProbability

/-!
# The offspring law of the surviving lines of descent

Let `ν` be an offspring law with generating function `f` and extinction probability `q`. In a
Bienaymé–Galton–Watson tree, each child of the root has an infinite line of descent with
probability `1 - q`, independently of the others, so the number of these children is the binomial
thinning `thinLaw (1 - q) ν`; and the tree is infinite exactly when there is at least one of them.
The *reduced offspring law* `ν.reducedLaw` is this thinned law conditioned to be positive: it is
the number of children of the root with an infinite line of descent, given that the tree is
infinite. It is the offspring law of the tree formed by the vertices with an infinite line of
descent (Lyons–Peres, Proposition 5.28 (i)).

This file computes the law itself. The thinned law has mass `f q = q` at `0`
(`TauCeti.Probability.thinLaw_symm_extinctionProb_real_singleton_zero`), and conditioning divides
the other masses by `1 - q`. This factor cancels the retention probability, so that the mean is
that of `ν`, and the generating function is `f` conjugated by the affine map that sends `[0, 1]`
onto `[q, 1]`. No moment assumption is made: the mean may be infinite.

## Main definitions

* `MeasureTheory.Measure.reducedLaw ν`: the thinning of `ν` by the survival probability `1 - q`,
  conditioned to be positive. It is the zero measure when `q = 1`.

## Main statements

* `MeasureTheory.Measure.isProbabilityMeasure_reducedLaw`: it is a probability measure when
  `q < 1`, and `MeasureTheory.Measure.reducedLaw_eq_zero_iff`: it is zero exactly when `q = 1`.
* `MeasureTheory.Measure.reducedLaw_singleton_zero`: it has no mass at `0`.
* `MeasureTheory.Measure.offspringMean_reducedLaw`: if `q < 1`, its mean is that of `ν`.
* `MeasureTheory.Measure.pgf_reducedLaw`: its generating function is
  `s ↦ (f (q + (1 - q) s) - q) / (1 - q)`.
* `MeasureTheory.Measure.reducedLaw_eq_self_iff`: it is `ν` itself exactly when `ν {0} = 0`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 5.28, pp. 156–157.
-/

public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal

namespace TauCeti.Probability

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- When each individual of a family of law `ν` is kept with the survival probability `1 - q`, no
one is kept with probability `q`, the extinction probability. -/
theorem thinLaw_symm_extinctionProb_real_singleton_zero :
    (thinLaw (σ ⟨ν.extinctionProb, extinctionProb_nonneg, extinctionProb_le_one⟩) ν).real {0} =
      ν.extinctionProb := by
  rw [thinLaw_real_singleton_zero, coe_symm_eq, sub_sub_cancel, pgf_extinctionProb]

end TauCeti.Probability

namespace MeasureTheory.Measure

open TauCeti.Probability

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- The *reduced offspring law* of `ν`: the law of the number of individuals kept when each of
`L`, `L` of law `ν`, is kept independently with the survival probability `1 - q`, conditioned on
at least one individual being kept. It is the zero measure when `q = 1`. -/
def reducedLaw : Measure ℕ :=
  (thinLaw (σ ⟨ν.extinctionProb, extinctionProb_nonneg, extinctionProb_le_one⟩) ν)[|{0}ᶜ]

/-- Unfolding `MeasureTheory.Measure.reducedLaw`. -/
theorem reducedLaw_def : ν.reducedLaw =
    (thinLaw (σ ⟨ν.extinctionProb, extinctionProb_nonneg, extinctionProb_le_one⟩) ν)[|{0}ᶜ] :=
  (rfl)

/-- The reduced offspring law is a probability measure or the zero measure. -/
instance : IsZeroOrProbabilityMeasure ν.reducedLaw := by
  rw [reducedLaw_def]
  infer_instance

/-- The reduced offspring law has no mass at `0`: a vertex with an infinite line of descent has a
child with one. -/
@[simp]
theorem reducedLaw_singleton_zero : ν.reducedLaw {0} = 0 := by
  rw [reducedLaw_def, cond_compl_singleton_apply_self]

/-- The reduced offspring law is the zero measure exactly when the extinction probability is
`1`. -/
@[simp]
theorem reducedLaw_eq_zero_iff : ν.reducedLaw = 0 ↔ ν.extinctionProb = 1 := by
  rw [reducedLaw_def, cond_compl_singleton_eq_zero_iff, ← ENNReal.toReal_eq_one_iff,
    ← measureReal_def, thinLaw_symm_extinctionProb_real_singleton_zero]

variable {ν} in
/-- If extinction is not almost sure, the reduced offspring law is a probability measure. -/
theorem isProbabilityMeasure_reducedLaw (hq : ν.extinctionProb < 1) :
    IsProbabilityMeasure ν.reducedLaw :=
  (eq_zero_or_isProbabilityMeasure ν.reducedLaw).resolve_left fun h ↦
    hq.ne ((reducedLaw_eq_zero_iff ν).1 h)

/-- The masses of the reduced offspring law at `k ≠ 0` are those of the thinning of `ν` by the
survival probability `1 - q`, divided by `1 - q`. -/
theorem reducedLaw_real_singleton {k : ℕ} (hk : k ≠ 0) :
    ν.reducedLaw.real {k} =
      (thinLaw (σ ⟨ν.extinctionProb, extinctionProb_nonneg, extinctionProb_le_one⟩) ν).real {k} /
        (1 - ν.extinctionProb) := by
  rw [reducedLaw_def, cond_compl_singleton_real_singleton hk,
    thinLaw_symm_extinctionProb_real_singleton_zero]

variable {ν} in
/-- If extinction is not almost sure, the reduced offspring law has the mean of `ν`, in `[0, ∞]`:
the thinning multiplies the mean by `1 - q`, and the conditioning divides it by `1 - q`. -/
theorem offspringMean_reducedLaw (hq : ν.extinctionProb < 1) :
    ν.reducedLaw.offspringMean = ν.offspringMean := by
  have hpos : 0 < 1 - ν.extinctionProb := sub_pos.2 hq
  rw [reducedLaw_def, offspringMean_def, lintegral_cond_compl_singleton_of_eq_zero (by simp),
    ← offspringMean_def, offspringMean_thinLaw, ← ofReal_measureReal,
    probReal_compl_eq_one_sub (measurableSet_singleton 0),
    thinLaw_symm_extinctionProb_real_singleton_zero, coe_symm_eq, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simpa using hpos) ENNReal.ofReal_ne_top, one_mul]

/-- **The generating function of the reduced offspring law** (Lyons–Peres, Proposition 5.28 (i)).
On `[-1, 1]` it is `s ↦ (f (q + (1 - q) s) - q) / (1 - q)`, where `f` is the generating function
of `ν` and `q` its extinction probability. For `q = 1` both sides are `0`. -/
theorem pgf_reducedLaw {s : ℝ} (hs : |s| ≤ 1) :
    pgf id ν.reducedLaw s =
      (pgf id ν (ν.extinctionProb + (1 - ν.extinctionProb) * s) - ν.extinctionProb) /
        (1 - ν.extinctionProb) := by
  rw [reducedLaw_def, pgf_def,
    integral_cond_compl_singleton (integrable_pow_of_abs_le_one aemeasurable_id hs), ← pgf_def,
    pgf_thinLaw _ _ hs, thinLaw_symm_extinctionProb_real_singleton_zero]
  simp [div_eq_inv_mul]

/-- The reduced offspring law is `ν` exactly when every individual has a child: then every line of
descent is infinite. -/
@[simp]
theorem reducedLaw_eq_self_iff : ν.reducedLaw = ν ↔ ν {0} = 0 := by
  refine ⟨fun h ↦ h ▸ reducedLaw_singleton_zero ν, fun h ↦ ?_⟩
  have hq := extinctionProb_eq_zero_iff.2 h
  have hσ : σ ⟨ν.extinctionProb, extinctionProb_nonneg, extinctionProb_le_one⟩ = 1 :=
    Subtype.ext (by simp [hq])
  rw [reducedLaw_def, hσ, thinLaw_one]
  exact (cond_congr_ae (ae_eq_univ.2 (by rwa [compl_compl]))).trans (cond_univ ν)

end MeasureTheory.Measure

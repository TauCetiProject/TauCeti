/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.HasLaw
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# No entry of a Haar distributed unitary matrix has a sign

For a Haar distributed orthogonal or unitary matrix, no entry has a nonnegative real part almost
surely. Hence a random orthogonal or unitary matrix with such an entry is not Haar distributed. This
applies to a matrix of eigenvectors that are normalized by making their first coordinates
nonnegative.

## Main results

* `TauCeti.not_ae_re_nonneg_haarProb_unitaryGroup`: the statement about Haar probability.
* `TauCeti.not_hasLaw_haarProb_unitaryGroup_of_ae_re_nonneg`: a random orthogonal or unitary matrix
  with an entry of almost surely nonnegative real part is not Haar distributed.
-/

public section

open Matrix MeasureTheory ProbabilityTheory

namespace TauCeti

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- No entry of a Haar distributed orthogonal or unitary matrix has a nonnegative real part almost
surely. -/
theorem not_ae_re_nonneg_haarProb_unitaryGroup (i j : ι) :
    ¬ ∀ᵐ U : unitaryGroup ι 𝕜 ∂haarProb (unitaryGroup ι 𝕜),
      0 ≤ RCLike.re ((U : Matrix ι ι 𝕜) i j) := fun h ↦ by
  -- By continuity the real part is nonnegative everywhere, but it is `-1` for the negative of a
  -- permutation matrix.
  have hall := (Continuous.ae_le_iff_le _ continuous_const
    (continuous_subtypeVal.matrix_elem i j).re).1 h (-permutationUnitary (Equiv.swap i j))
  norm_num [Unitary.coe_neg] at hall

/-- **A random unitary matrix with a nonnegative entry is not Haar distributed.** If a fixed entry
of a random orthogonal or unitary matrix has a nonnegative real part almost surely, then the matrix
is not Haar distributed. This applies to a matrix of eigenvectors whose signs or phases are fixed by
making the first coordinate of every eigenvector nonnegative. -/
theorem not_hasLaw_haarProb_unitaryGroup_of_ae_re_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V : Ω → unitaryGroup ι 𝕜} (i j : ι)
    (hV : ∀ᵐ ω ∂P, 0 ≤ RCLike.re ((V ω : Matrix ι ι 𝕜) i j)) :
    ¬ HasLaw V (haarProb (unitaryGroup ι 𝕜)) P := fun h ↦ by
  refine not_ae_re_nonneg_haarProb_unitaryGroup (𝕜 := 𝕜) i j ?_
  rw [← h.map_eq]
  exact (ae_map_iff h.aemeasurable (isClosed_le continuous_const
    (continuous_subtypeVal.matrix_elem i j).re).measurableSet).2 hV

end TauCeti

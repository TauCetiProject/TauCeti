/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Hardy.Space
public import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
import TauCeti.Probability.Martingale.MaximalInequality.DyadicL1

/-!
# The dyadic martingale Hardy space `H¹` is a proper subspace of `L¹`

For a filtration with σ-finite levels, indexed by a nonempty countable linear order, that generates
the σ-algebra, and for `1 < p ≤ ∞`, the inclusion of the martingale Hardy space `Hᵖ` into `Lᵖ` is
an isomorphism (`TauCeti.MartingaleHardySpace.continuousLinearEquivLpOfISupEq`, in
`TauCeti.Probability.Martingale.Hardy.Lp`; at `p = ∞` a nonempty directed index set suffices,
`TauCeti.MartingaleHardySpace.equivLpTopOfISupEq`). This file shows that at `p = 1` the inclusion
need not be surjective: for the dyadic filtration of the unit interval and any nonzero real Banach
space `E`, some integrable function has a non-integrable dyadic maximal function
(`TauCeti.unitInterval.exists_integrable_lintegral_iSup_enorm_condExp_eq_top`), so its `L¹` class
is not the image of an `H¹` input
(`TauCeti.unitInterval.not_surjective_toLpCLM_one_dyadicFiltration`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.2.a and §3.5.a, pp. 174–177 and 221–226.
-/

public section

open MeasureTheory
open scoped unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **`H¹` is a proper subspace of `L¹`.** For the dyadic filtration of the unit interval, which
generates its σ-algebra (`TauCeti.unitInterval.iSup_dyadicFiltration`), and a nonzero real Banach
space `E`, the inclusion of the martingale Hardy space `H¹` into `L¹` is not surjective. This is
in contrast with `1 < p ≤ ∞`, where for this filtration the inclusion of `Hᵖ` into `Lᵖ` is an
isomorphism (`TauCeti.MartingaleHardySpace.continuousLinearEquivLpOfISupEq`,
`TauCeti.MartingaleHardySpace.equivLpTopOfISupEq`). -/
theorem not_surjective_toLpCLM_one_dyadicFiltration (𝕜 : Type*) [NormedField 𝕜]
    [NormedSpace 𝕜 E] [Nontrivial E] :
    ¬ Function.Surjective
      (MartingaleHardySpace.toLpCLM 𝕜 E 1 dyadicFiltration (volume : Measure I)) := by
  intro h
  obtain ⟨f, hf, hfmax⟩ := exists_integrable_lintegral_iSup_enorm_condExp_eq_top (E := E)
  obtain ⟨g, hg⟩ := h (hf.toL1 f)
  have hlt := (MartingaleHardySpace.eMartingaleHardyNorm_toLpCLM g).trans_lt eNorm_lt_top
  rw [hg, eMartingaleHardyNorm_one_eq_lintegral] at hlt
  refine hlt.ne (Eq.trans (lintegral_congr_ae ?_) hfmax)
  filter_upwards [ae_all_iff.2 fun n ↦ condExp_congr_ae (m := dyadicFiltration n)
    (Integrable.coeFn_toL1 hf)] with x hx
  simp only [hx]

end TauCeti.unitInterval

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszProjection.Splitting
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining
import TauCeti.Algebra.Ring.Commute

/-!
# Functoriality of Riesz splittings

Functoriality of Riesz projections along arbitrary linear intertwiners—including intertwining of
the spectral summands and complementary inverses—follows by applying
`ContinuousLinearMap.IsSpectralProjection.semiconj`,
`ContinuousLinearMap.IsSpectralProjection.mapsTo_range_of_semiconj`,
`ContinuousLinearMap.IsSpectralProjection.mapsTo_ker_of_semiconj`, and
`ContinuousLinearMap.IsSpectralProjection.semiconj_inverse` to `hE.toIsSpectralProjection` via
`Function.Semiconj.one_sub_smul`.

This module records the specialized commutant corollaries: every bounded operator commuting
with an operator commutes with its Riesz projector
(`ContinuousLinearMap.IsRieszProjection.commute_of_commute`) and its complementary inverse
(`ContinuousLinearMap.IsRieszProjection.commute_inverse_of_commute`), without choosing bases or
assuming that the coefficient ring is a field.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §7.
* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127**
  (1997), 417–479, Appendix A4.
-/

public section

open scoped ZeroAtInfty TauCeti.RingOpNorm

namespace ContinuousLinearMap.IsRieszProjection

variable {I R : Type*} [TopologicalSpace I]
  [NormedCommRing R] [TauCeti.NormedRing.IsTate R]
  {u E : C₀(I, R) →L[R] C₀(I, R)} {a : R} {h : ℕ}

/-- A bounded operator commuting with `u` commutes with every Riesz projector of `u`. -/
theorem commute_of_commute (hE : IsRieszProjection u a h E)
    {w : C₀(I, R) →L[R] C₀(I, R)} (hw : Commute w u) : Commute w E :=
  hE.toIsSpectralProjection.commute_of_commute
    (Commute.one_sub_smul_right (A := C₀(I, R) →L[R] C₀(I, R)) hw a)

/-- A bounded operator commuting with `u` commutes with the complementary inverse of any
Riesz projector of `u`. -/
theorem commute_inverse_of_commute (hE : IsRieszProjection u a h E)
    {w : C₀(I, R) →L[R] C₀(I, R)} (hw : Commute w u) :
    Commute w hE.toIsSpectralProjection.inverse :=
  hE.toIsSpectralProjection.commute_inverse_of_commute
    (Commute.one_sub_smul_right (A := C₀(I, R) →L[R] C₀(I, R)) hw a)

end ContinuousLinearMap.IsRieszProjection

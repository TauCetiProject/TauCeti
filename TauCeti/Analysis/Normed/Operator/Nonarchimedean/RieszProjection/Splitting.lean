/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszProjection.Basic
public import TauCeti.Analysis.Normed.Operator.RowCompact.Idempotent
public import Mathlib.Topology.Algebra.Module.Complement

/-!
# Finite projectivity of the stabilised Riesz eigenspace

For a Riesz projection `E` of `u` at `a` with nilpotence bound `h`, put `C = 1 - a • u`. The
spectral-projection API identifies `range E = ker (C ^ n)` and `ker E = range (C ^ n)` for every
`n ≥ h` as topological complements (`ContinuousLinearMap.IsSpectralProjection.range_eq_ker_pow`,
`ContinuousLinearMap.IsSpectralProjection.range_pow_eq_ker`,
`ContinuousLinearMap.IsSpectralProjection.isTopCompl_ker_range_pow`).

When `u` is a row-compact endomorphism of `C₀(I, R)` over a complete ultrametric Tate ring `R`,
this module deduces that the stabilised generalised eigenspace `ker (C ^ n)` (`n ≥ h`) is finitely
generated (`ContinuousLinearMap.IsRieszProjection.finite_ker_pow`) and projective over `R`
(`ContinuousLinearMap.IsRieszProjection.projective_ker_pow`), with no Noetherian or good-zero
hypothesis. This applies over coefficient rings with nilpotents and includes order zero, when the
kernel is zero and the complementary range is the whole module.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §7.
* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127**
  (1997), 417–479, Appendix A4.
-/

public section

open scoped ZeroAtInfty TauCeti.RingOpNorm

namespace ContinuousLinearMap

variable {I R : Type*} [TopologicalSpace I] [NormedCommRing R]
  [TauCeti.NormedRing.IsTate R]

namespace IsRieszProjection

variable {u E : C₀(I, R) →L[R] C₀(I, R)} {a : R} {h n : ℕ}

variable [DiscreteTopology I] [DecidableEq I] [IsUltrametricDist R]

variable [CompleteSpace R]

/-- The stabilised generalised eigenspace of a row-compact operator is finitely generated. -/
theorem finite_ker_pow (hE : IsRieszProjection u a h E) (hu : u.IsRowCompact) (hn : h ≤ n) :
    Module.Finite R (LinearMap.ker (((1 - a • u) ^ n : C₀(I, R) →L[R] C₀(I, R)) :
      C₀(I, R) →ₗ[R] C₀(I, R))) := by
  rw [← (hE.toIsSpectralProjection.of_le hn).range_eq_ker_pow]
  exact (hE.isRowCompact hu).finite_range_of_isIdempotentElem
    hE.toIsSpectralProjection.isIdempotentElem

/-- The stabilised generalised eigenspace of a row-compact operator is projective over the
coefficient ring. No Noetherian hypothesis is needed. -/
theorem projective_ker_pow (hE : IsRieszProjection u a h E) (hu : u.IsRowCompact) (hn : h ≤ n) :
    Module.Projective R (LinearMap.ker (((1 - a • u) ^ n : C₀(I, R) →L[R] C₀(I, R)) :
      C₀(I, R) →ₗ[R] C₀(I, R))) := by
  rw [← (hE.toIsSpectralProjection.of_le hn).range_eq_ker_pow]
  exact (hE.isRowCompact hu).projective_range_of_isIdempotentElem
    hE.toIsSpectralProjection.isIdempotentElem

end IsRieszProjection

end ContinuousLinearMap

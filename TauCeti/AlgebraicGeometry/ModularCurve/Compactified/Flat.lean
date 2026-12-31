/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Compactified.DiamondQuotient
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Regular
import TauCeti.RingTheory.KrullDimension.Localization
import TauCeti.RingTheory.Nagata.Polynomial
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Flatness of compactified coarse moduli schemes over the projective `j`-line

The compactification of a coarse moduli scheme `M(𝒫)` over a ring `R` is the normalization of the
projective `j`-line `ℙ¹_j` in `M(𝒫)`. If `M(𝒫)` is normal, so is its compactification. Let `R` be a
regular ring of dimension at most one such that `R[X]` is a Nagata ring, for instance `ℤ[1/N]`. Then
`ℙ¹_j` is regular of dimension at most two, and a finite morphism from a normal scheme to `ℙ¹_j` is
flat as soon as every component of the source dominates a component of `ℙ¹_j`. So the
compactification is flat over `ℙ¹_j`, if `M(𝒫)` is normal, and flat and of finite type over the
affine `j`-line.

This applies to the compactified modular curves `X_H` between `X₁(N)` and `X₀(N)`. No information on
the boundary, such as a calculation with the Tate curve, is needed.

## Main results

* `TauCeti.AlgebraicGeometry.CoarseModuliData.flat_compactificationToProjectiveJLine`: the
  compactification of a normal coarse moduli scheme, flat and of finite type over the affine
  `j`-line, is flat over the projective `j`-line.
* `TauCeti.AlgebraicGeometry.isNormalScheme_xOneQuotient`: the curve `X_H` is a normal scheme, over
  a Noetherian normal ring.
* `TauCeti.AlgebraicGeometry.flat_xOneQuotientToProjectiveJLine` and
  `TauCeti.AlgebraicGeometry.flat_xOneQuotientToBase`: the curve `X_H` is flat over `ℙ¹_j` and over
  `R`. The case `R = ℤ[1/N]` is
  `TauCeti.AlgebraicGeometry.flat_xOneQuotientToProjectiveJLine_away`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 8.6.
* The Stacks Project, Lemma 10.128.1 (00R4), miracle flatness.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R]

namespace CoarseModuliData

variable {P : ModuliProblem (Spec (.of R))} (C : CoarseModuliData P) [IsAffineHom C.structureMap]

/-- **The compactification of a coarse moduli scheme is flat over the projective `j`-line** when the
coarse moduli scheme is normal, and flat and locally of finite type over the affine `j`-line, over a
regular ring `R` of dimension at most one for which `R[X]` is a Nagata ring. -/
instance flat_compactificationToProjectiveJLine [IsRegularRing R] [Ring.KrullDimLE 1 R]
    [Ring.IsNagata R[X]] [LocallyOfFiniteType C.toJLine] [Flat C.toJLine] [IsNormalScheme C.M] :
    Flat C.compactificationToProjectiveJLine := by
  have : Flat (C.toCompactification ≫ C.compactificationToProjectiveJLine) := by
    rw [toCompactification_comp_compactificationToProjectiveJLine, toProjectiveJLine_def]
    infer_instance
  have : IsLocallyNoetherian C.M := LocallyOfFiniteType.isLocallyNoetherian C.toJLine
  exact projectiveLine.flat_of_flat_comp _ C.toCompactification

end CoarseModuliData

/-! ### The curves `X_H` -/

variable {N : ℕ} [NeZero N] (hN : ∀ b : Spec (.of R), (N : (Spec (.of R)).residueField b) ≠ 0)
  (h4 : 4 ≤ N) (H : Subgroup (ZMod N)ˣ)

/-- **The compactified modular curve `X_H` is a normal scheme**, over a Noetherian ring `R` whose
spectrum is a normal scheme. -/
instance isNormalScheme_xOneQuotient [IsNoetherianRing R] [IsNormalScheme (Spec (.of R))] :
    IsNormalScheme (xOneQuotient hN h4 H) :=
  have : IsLocallyNoetherian (yOneQuotient hN h4 H) :=
    LocallyOfFiniteType.isLocallyNoetherian (yOneQuotientToBase hN h4 H)
  .of_isOpenImmersion (xOneQuotientIsoNormalization hN h4 H).hom

section Regular

variable [IsRegularRing R] [Ring.KrullDimLE 1 R] [Ring.IsNagata R[X]]

/-- **The compactified modular curve `X_H` is flat over the projective `j`-line**, over a regular
ring `R` of dimension at most one for which `R[X]` is a Nagata ring. -/
instance flat_xOneQuotientToProjectiveJLine : Flat (xOneQuotientToProjectiveJLine hN h4 H) :=
  have : IsFinite (yOneQuotientCoarseModuliData hN h4 H).toJLine := by
    rw [yOneQuotientCoarseModuliData_toJLine]
    exact isFinite_yOneQuotientToJLine hN h4 H
  have : IsNormalScheme (yOneQuotientCoarseModuliData hN h4 H).M := by
    rw [yOneQuotientCoarseModuliData_M]
    infer_instance
  (morphismProperty_xOneQuotientToProjectiveJLine_iff hN h4 H @Flat).mpr
    (yOneQuotientCoarseModuliData hN h4 H).flat_compactificationToProjectiveJLine

/-- The compactified modular curve `X_H` is flat over `R`, if `R` is a regular ring of dimension at
most one for which `R[X]` is a Nagata ring. -/
instance flat_xOneQuotientToBase : Flat (xOneQuotientToBase hN h4 H) := by
  rw [← xOneQuotientToProjectiveJLine_over]
  infer_instance

end Regular

/-- **The curve `X_H` over `ℤ[1/N]` is flat over the projective `j`-line**, for every `N ≥ 4` and
every subgroup `H` of `(ℤ/Nℤ)ˣ`. -/
theorem flat_xOneQuotientToProjectiveJLine_away :
    Flat (xOneQuotientToProjectiveJLine
      (Scheme.natCast_residueField_Spec_localizationAway_ne_zero (R := ℤ) (n := N)) h4 H) :=
  inferInstance

end TauCeti.AlgebraicGeometry

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart.Basic
public import TauCeti.RingTheory.Smooth.GeometricallyReduced
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.RingHom.Etale

/-!
# The algebra of an étale chart

The algebra `R` of an étale chart of a presheaf on the affine site of a commutative ring `k` is
étale over a polynomial ring over `k`. So it is of finite presentation over `k`
(`EtaleChart.finitePresentation_R`), Noetherian when `k` is (`EtaleChart.isNoetherianRing_R`) and
reduced when `k` is (`EtaleChart.isReduced_R`).
-/

public section

open CategoryTheory

universe u

namespace TauCeti.FunctorOfPoints.EtaleChart

variable {k : Type u} [CommRing k] {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
  (c : EtaleChart F d)

/-- The algebra of an étale chart is of finite presentation over `k`. -/
theorem finitePresentation_R : Algebra.FinitePresentation k c.R := by
  let : Algebra (MvPolynomial (Fin d) k) c.R :=
    (MvPolynomial.aeval (R := k) c.coord).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin d) k) c.R := IsScalarTower.of_algHom _
  have : Algebra.Etale (MvPolynomial (Fin d) k) c.R := RingHom.etale_algebraMap.1 c.etale_aeval
  exact Algebra.FinitePresentation.trans k (MvPolynomial (Fin d) k) c.R

/-- The algebra of an étale chart over a reduced ring is reduced: it is smooth over a polynomial
ring. -/
theorem isReduced_R [IsReduced k] : IsReduced c.R := by
  let := (MvPolynomial.aeval (R := k) c.coord).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) k) c.R := RingHom.etale_algebraMap.1 c.etale_aeval
  exact isReduced_of_smooth (MvPolynomial (Fin d) k) c.R

/-- The algebra of an étale chart over a Noetherian ring is Noetherian: it is of finite type over
a polynomial ring. -/
theorem isNoetherianRing_R [IsNoetherianRing k] : IsNoetherianRing c.R := by
  let := (MvPolynomial.aeval (R := k) c.coord).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) k) c.R := RingHom.etale_algebraMap.1 c.etale_aeval
  exact Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin d) k) c.R

end TauCeti.FunctorOfPoints.EtaleChart

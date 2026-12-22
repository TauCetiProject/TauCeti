/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible

/-!
# Checks for the density of Frobenius elements

Two checks for `TauCeti.GaloisRep.dense_frobeniusSet`, the density in `G_F` of the arithmetic
Frobenius lifts above a set of places of Dirichlet density one.

* The places outside a finite set have Dirichlet density one
  (`NumberField.Set.hasDirichletDensity_one_of_finite_compl`), so their Frobenius lifts are dense
  in `G_F`.
* Two continuous characters of `G_F` with values in a monoid with a Hausdorff topology that agree
  on the Frobenius lifts above a set of places of density one are equal. Continuity is needed: an
  abstract character of a profinite group can be trivial on a dense subgroup without being
  trivial. For example, the direct sum `⊕ ℤ/2` is dense in the profinite group `∏ ℤ/2`, and a
  nonzero linear functional on the `𝔽₂`-vector space `∏ ℤ/2` vanishing on `⊕ ℤ/2` is a
  nontrivial character that is trivial on it.
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.Examples.GaloisRep.FrobeniusDensity

open TauCeti.GaloisRep

variable {F : Type*} [Field F] [NumberField F] {Pl : Set (HeightOneSpectrum (𝓞 F))}

/-- **Frobenius lifts outside finitely many places are dense.** -/
theorem dense_frobeniusSet_of_finite_compl (hPl : Plᶜ.Finite) : Dense (frobeniusSet Pl) :=
  dense_frobeniusSet (NumberField.Set.hasDirichletDensity_one_of_finite_compl hPl)

/-- **Continuous characters are determined on Frobenius elements.** Two continuous characters of
`G_F` with values in a monoid with a Hausdorff topology that agree at every arithmetic Frobenius
lift above a set of places of Dirichlet density one are equal. -/
theorem eq_of_forall_mem_frobeniusSet {H : Type*} [Monoid H] [TopologicalSpace H] [T2Space H]
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    {χ₁ χ₂ : ContinuousMonoidHom (Field.absoluteGaloisGroup F) H}
    (h : ∀ Φ ∈ frobeniusSet Pl, χ₁ Φ = χ₂ Φ) : χ₁ = χ₂ :=
  ContinuousMonoidHom.ext fun g ↦ congrFun
    (χ₁.continuous.ext_on (dense_frobeniusSet hPl) χ₂.continuous h) g

end TauCeti.Examples.GaloisRep.FrobeniusDensity

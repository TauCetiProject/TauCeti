/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.Normed.Field.ZPowers
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Coordinate
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic.Manifold

/-!
# Holomorphic uniformization of the multiplicative elliptic quotient

For a complex unit `q` of norm less than one, `UpperHalfPlane.latticeQuotientDiffeomorphZPowers`
identifies the torus of periods `1, τ` with the multiplicative quotient by exponentiation,
giving the quotient its compactness instance. The construction uses the discreteness of the
powers of `q` from `TauCeti.instDiscreteTopologyZPowersOfNormLtOne` and the local biholomorphism
property of the coset projection from `Subgroup.isLocalDiffeomorph_quotientMk`. The normalized
period lattice is independent of the logarithm choice by
`UpperHalfPlane.lattice_periodPair_eq_of_exp_two_pi_I_eq`.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, §1.2.
-/

public noncomputable section

open Complex Function
open scoped ContDiff Manifold Real

namespace UpperHalfPlane

variable {q : ℂˣ} [Fact (‖(q : ℂ)‖ < 1)]

private theorem isLocalDiffeomorph_latticeQuotientEquivZPowers (τ : ℍ)
    (hq : (q : ℂ) = cexp (2 * π * I * τ)) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω
      (fun x ↦ (latticeQuotientEquivZPowers τ hq x).toMul) := by
  let e (x : ℂ) : ℂˣ := (TauCeti.expTwoPiIMulHom x).toMul
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hcomp : (fun y ↦ (latticeQuotientEquivZPowers τ hq y).toMul) ∘
      QuotientAddGroup.mk (s := τ.periodPair.lattice.toAddSubgroup) =
      QuotientGroup.mk (s := Subgroup.zpowers q) ∘ e := by
    funext x
    simp [e, TauCeti.expTwoPiIMulHom_apply, latticeQuotientEquivZPowers_mk]
  refine (?_ : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω
      ((fun y ↦ (latticeQuotientEquivZPowers τ hq y).toMul) ∘ QuotientAddGroup.mk) x)
    |>.of_comp_right (τ.periodPair.lattice.toAddSubgroup.isLocalDiffeomorph_quotientMk x)
  rw [hcomp]
  exact (TauCeti.isLocalDiffeomorph_expTwoPiIMulHom x).comp
    (hg := (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk (e x))

/-- Exponentiation by `2πi` identifies the complex torus of periods `1, τ` with the native
coset space of the multiplicative shift `q = exp (2πi τ)`, as complex manifolds. -/
def latticeQuotientDiffeomorphZPowers (τ : ℍ) (hq : (q : ℂ) = cexp (2 * π * I * τ)) :
    (ℂ ⧸ τ.periodPair.lattice.toAddSubgroup) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      (ℂˣ ⧸ Subgroup.zpowers q) :=
  (isLocalDiffeomorph_latticeQuotientEquivZPowers τ hq).diffeomorphOfBijective
    (Additive.toMul.bijective.comp (latticeQuotientEquivZPowers τ hq).bijective)

/-- The biholomorphism sends an additive class to the multiplicative class of its exponential. -/
@[simp]
theorem latticeQuotientDiffeomorphZPowers_mk (τ : ℍ)
    (hq : (q : ℂ) = cexp (2 * π * I * τ)) (x : ℂ) :
    latticeQuotientDiffeomorphZPowers τ hq x =
      QuotientGroup.mk (s := Subgroup.zpowers q)
        (Units.mk0 (cexp (2 * π * I * x)) (exp_ne_zero _)) := by
  rw [latticeQuotientDiffeomorphZPowers, IsLocalDiffeomorph.coe_diffeomorphOfBijective]
  exact congrArg Additive.toMul (latticeQuotientEquivZPowers_mk τ hq x)

end UpperHalfPlane

namespace TauCeti

variable {q : ℂˣ} [Fact (‖(q : ℂ)‖ < 1)]

/-- The multiplicative elliptic quotient is compact. -/
instance instCompactSpaceQuotientZPowers : CompactSpace (ℂˣ ⧸ Subgroup.zpowers q) := by
  have hq : ‖(q : ℂ)‖ < 1 := Fact.out
  obtain ⟨τ, hτ⟩ := (TauCeti.UpperHalfPlane.exists_qParam_eq_iff zero_lt_one).mpr ⟨q.ne_zero, hq⟩
  have hexp : (q : ℂ) = cexp (2 * π * I * τ) := by
    simpa [Periodic.qParam] using hτ.symm
  let e := _root_.UpperHalfPlane.latticeQuotientDiffeomorphZPowers τ hexp
  exact e.surjective.compactSpace e.continuous

end TauCeti

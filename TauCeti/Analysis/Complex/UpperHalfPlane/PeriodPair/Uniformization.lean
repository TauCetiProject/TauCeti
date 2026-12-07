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
import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Geometry.Manifold.Complex.InverseFunction

/-!
# Holomorphic uniformization of the multiplicative elliptic quotient

For a complex unit `q` of norm less than one, the powers of `q` form a discrete subgroup of
the punctured plane. The coset projection is a holomorphic covering. The exponential upgrades
`UpperHalfPlane.latticeQuotientEquivZPowers` to a biholomorphism and gives compactness of the
multiplicative quotient. For the normalized logarithm `τ = log(q) / (2πi)`, the periods `1, τ`
become `2πi, log(q)` upon returning to the coordinate of the unscaled exponential.
The projection supplies local charts for descending functions and bundles equivariant under the
shift.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, §1.2.
-/

public noncomputable section

open Complex Function IsManifold Set
open scoped ContDiff Manifold Real

namespace UpperHalfPlane

/-- Two logarithmic parameters for the same multiplicative shift give the same normalized
period lattice. -/
theorem lattice_periodPair_eq_of_exp_two_pi_I_eq {τ τ' : ℍ}
    (h : cexp (2 * π * I * τ) = cexp (2 * π * I * τ')) :
    τ.periodPair.lattice = τ'.periodPair.lattice := by
  ext x
  let q := Units.mk0 _ (exp_ne_zero (2 * π * I * τ))
  let t := Units.mk0 _ (exp_ne_zero (2 * π * I * x))
  exact (mem_zpowers_iff_mem_lattice_periodPair τ (q := q) (t := t) rfl rfl).symm.trans
    (mem_zpowers_iff_mem_lattice_periodPair τ' (q := q) (t := t) h rfl)

variable {q : ℂˣ} [Fact (‖(q : ℂ)‖ < 1)]

private theorem isLocalDiffeomorph_latticeQuotientEquivZPowers (τ : ℍ)
    (hq : (q : ℂ) = cexp (2 * π * I * τ)) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω
      (fun x ↦ (latticeQuotientEquivZPowers τ hq x).toMul) := by
  let e (x : ℂ) : ℂˣ := (TauCeti.expTwoPiIMulHom x).toMul
  have he (x : ℂ) : (e x : ℂ) = cexp (2 * π * I * x) := by
    simp [e, TauCeti.expTwoPiIMulHom_apply]
  have hv : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω ((↑) : ℂˣ → ℂ) := by
    intro x
    have hchart : (extChartAt 𝓘(ℂ) x : ℂˣ → ℂ) = Units.val := by
      funext y
      simp [extChartAt]
    rw [← hchart]
    exact TauCeti.isLocalDiffeomorphAt_extChartAt_self x
  have he' : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω e := by
    have hcomp : ((↑) : ℂˣ → ℂ) ∘ e = fun x ↦ cexp (2 * π * I * x) := funext he
    have hd (x : ℂ) : HasDerivAt (fun z : ℂ ↦ cexp (2 * π * I * z))
        (cexp (2 * π * I * x) * (2 * π * I)) x :=
      (Complex.hasDerivAt_exp _).comp x (by simpa using (hasDerivAt_id x).const_mul (2 * π * I))
    have hloc : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (((↑) : ℂˣ → ℂ) ∘ e) := by
      rw [hcomp]
      apply (mdifferentiable_iff_differentiable.mpr fun x ↦ (hd x).differentiableAt)
        |>.isLocalDiffeomorph_of_bijective_mfderiv
      intro x
      rw [mfderiv_eq_fderiv, (hd x).hasFDerivAt.fderiv]
      simp only [ContinuousLinearMap.coe_comp]
      exact (NormedSpace.fromTangentSpace _).symm.bijective.comp
        ((mulRight_bijective₀ _ (mul_ne_zero (exp_ne_zero _) two_pi_I_ne_zero)).comp
          (NormedSpace.fromTangentSpace x).bijective)
    exact fun x ↦ (hloc x).of_comp_left (hv (e x))
      (Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr (hcomp ▸ by fun_prop)).continuousAt
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hcomp : (fun y ↦ (latticeQuotientEquivZPowers τ hq y).toMul) ∘
      QuotientAddGroup.mk (s := τ.periodPair.lattice.toAddSubgroup) =
      QuotientGroup.mk (s := Subgroup.zpowers q) ∘ e := by
    funext x
    simp [e, TauCeti.expTwoPiIMulHom_apply, latticeQuotientEquivZPowers_mk]
  exact ((hcomp ▸ (he' x).comp (hg := (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk (e x)))
    : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω
        ((fun y ↦ (latticeQuotientEquivZPowers τ hq y).toMul) ∘ QuotientAddGroup.mk) x)
    |>.of_comp_right (τ.periodPair.lattice.toAddSubgroup.isLocalDiffeomorph_quotientMk x)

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

/-- The multiplicative elliptic quotient is compact. -/
instance instCompactSpaceQuotientZpowers : CompactSpace (ℂˣ ⧸ Subgroup.zpowers q) := by
  have hq : ‖(q : ℂ)‖ < 1 := Fact.out
  obtain ⟨τ, hτ⟩ := (TauCeti.UpperHalfPlane.exists_qParam_eq_iff zero_lt_one).mpr ⟨q.ne_zero, hq⟩
  have hexp : (q : ℂ) = cexp (2 * π * I * τ) := by
    simpa [Periodic.qParam] using hτ.symm
  let e := latticeQuotientDiffeomorphZPowers τ hexp
  exact e.surjective.compactSpace e.continuous

end UpperHalfPlane

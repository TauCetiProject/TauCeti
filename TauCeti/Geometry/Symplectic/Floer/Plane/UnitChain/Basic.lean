/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.OrbitDegree
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Plane.Action
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Output
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# The mod-two unit chain

Let `H` be a one-periodic Hamiltonian on a symplectic vector space `(V, ω)` of dimension `2n`, and
let `B ⊆ V`. On the plane `ℂ`, fix a perturbation `K` which is `H(t) dt` far out on the end, in the
end coordinates `φ⁻(s, t) = exp (-2π (s + i t))` of the negative PSS plane, so that the end at `∞`
is an output, at `s → -∞`. The main example is the perturbation `β(-s - 1) H(t) dt` of the negative
PSS plane of `H`, `TauCeti.Floer.PSSPlane.perturbation`. This file defines the chain over `ZMod 2`
on the one-periodic orbits of `H` in `B` whose value at an orbit `x` of degree `n` is the number of
solutions of the Floer equation on this plane with values in `B` and end `x`. When the data are
regular and `B` satisfies an a priori bound, this chain is meant to represent the unit of
Hamiltonian Floer homology.

* **Conventions.** The degree `TauCeti.SymplecticForm.floerDegree` is the Conley–Zehnder index, in
  the normalization in which a small nondegenerate maximum of `H` has degree `n`. The index of a
  negative plane with end `x` is `n - deg x`, so the rigid planes end at orbits of degree `n`.
* **Action.** If the integrated curvature of `K` is at least `-C` along the planes in a compact set
  `B`, the unit chain is supported on orbits of action at most `C`. For the perturbation of the
  negative PSS plane of `H`, if `H(t) ≤ h(t)` on `B`, a plane with end `x` has energy at most
  `∫₀¹ h(t) dt - A_H(x)`. So the unit chain is supported on orbits of action at most `∫₀¹ h(t) dt`,
  for instance the integral of the maxima of `H(t)` on a compact set `B`.
* **Moduli spaces.** The planes counted here have finite energy, and the actions of their loops
  converge. For a compact set `B` and almost complex structures which far out on the end do not
  depend on `s`, both follow from uniform convergence of the loops, so the planes with end `x` are
  the elements of the moduli space `ω.floerPlaneSpace K J B fun t ↦ x (-t)`.
* **Asymptotics.** When the orbits in a compact set `B` are nondegenerate, every finite-energy
  solution on the negative PSS plane of `H` with values in `B` ends at one of them, if the suspended
  vector field of `H` is globally Lipschitz and the almost complex structures far out on the end do
  not depend on `s`.

Finiteness for regular data, and the boundary of the unit chain, are treated in
`TauCeti/Geometry/Symplectic/Floer/Plane/UnitChain/Cycle.lean`. The unit chain at a maximum of `H`
is computed in `TauCeti/Geometry/Symplectic/Floer/Plane/UnitChain/Maximum.lean`.

## Main definitions

* `TauCeti.SymplecticForm.negativePSSPlanes`: the negative PSS planes ending at a loop.
* `TauCeti.SymplecticForm.pssUnitChain`: the mod-two unit chain.

## Main results

* `TauCeti.SymplecticForm.lintegral_floerEnergyDensity_le_of_mem_negativePSSPlanes`,
  `TauCeti.SymplecticForm.hamiltonianAction_le_integral_of_mem_negativePSSPlanes`: the energy of a
  negative PSS plane and the action of its end.
* `TauCeti.SymplecticForm.hamiltonianAction_le_integral_of_pssUnitChain_ne_zero`: the action of the
  unit chain.
* `TauCeti.SymplecticForm.pssUnitChain_apply_eq_zero`: the same for a general perturbation, in terms
  of a lower bound of the integrated curvature.
* `TauCeti.SymplecticForm.mem_negativePSSPlanes_iff_isFloerPlane`,
  `TauCeti.SymplecticForm.ncard_negativePSSPlanes`: the comparison with the moduli spaces
  `TauCeti.SymplecticForm.floerPlaneSpace`.
* `TauCeti.SymplecticForm.exists_mem_negativePSSPlanes_of_floer_plane`: finite-energy solutions on
  the negative plane end at orbits.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS maps and their moduli spaces.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 12, on the PSS isomorphism and the unit.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart)
open TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {H : ℝ → V → ℝ} {B : Set V} {x : ℝ → V} {u : ℝ × ℝ → V}

/-! ### Negative PSS planes ending at a loop -/

variable (ω K J H B x) in
/-- **Negative PSS planes ending at a loop.** For a perturbation `K` on the plane, almost complex
structures `J(z, x)`, in the real coordinates `ℝ × ℝ ≃ ℂ`, a Hamiltonian `H`, a set `B ⊆ V` and a
loop `x`, this is the set of finite-energy solutions `u` with values in `B` of the Floer equation
`(du - X_K)^{0,1} = 0` for `J(z, u)` whose loops `t ↦ u(φ⁻(s, t))` converge uniformly to `x`, with
their `H`-actions, as `s → -∞`. Here `φ⁻(s, t) = exp (-2π (s + i t))` is the end lift of the
negative plane. The perturbation is meant to be `H(t) dt` far out on the end, as for the
perturbation `TauCeti.Floer.PSSPlane.perturbation` of the negative PSS plane given by `H`; this is
not part of the definition.

On the end of the positive plane, `H(t) dt` reads `-H(-t) dt`, for which the action of `x` run
backwards is the negative of its `H`-action; this is how the definition refers to
`TauCeti.SymplecticForm.floerPlanes`. The conditions are written out for `H` itself in
`TauCeti.SymplecticForm.mem_negativePSSPlanes`. For compact `B` and data as in
`TauCeti.SymplecticForm.mem_negativePSSPlanes_iff_isFloerPlane`, finite energy and the convergence
of the actions follow from the other conditions. -/
def negativePSSPlanes : Set (ℝ × ℝ → V) :=
  {u | (∃ E, u ∈ ω.floerPlanes K J (fun t y ↦ -H (-t) y) B E (-ω.hamiltonianAction H x)) ∧
    TendstoUniformly (fun s t ↦ (u ∘ realChart negative.cylindricalEndLift) (s, t)) x atBot}

/-- The negative PSS planes ending at `x` are the Floer planes of the reversed Hamiltonian
`-H(-t)`, of some energy bound, whose loops along the end converge uniformly to `x`. -/
theorem mem_negativePSSPlanes_iff_exists_mem_floerPlanes :
    u ∈ ω.negativePSSPlanes K J H B x ↔
      (∃ E, u ∈ ω.floerPlanes K J (fun t y ↦ -H (-t) y) B E (-ω.hamiltonianAction H x)) ∧
      TendstoUniformly (fun s t ↦ (u ∘ realChart negative.cylindricalEndLift) (s, t)) x atBot :=
  Iff.rfl

/-- Membership in the set of negative PSS planes ending at `x`, in terms of the action of `H` and
the end lift of the negative plane. -/
theorem mem_negativePSSPlanes (hH : Periodic H 1) :
    u ∈ ω.negativePSSPlanes K J H B x ↔ ContDiff ℝ 1 u ∧ (∀ z, u z ∈ B) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z) ≠ ⊤ ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H
        (fun t ↦ (u ∘ realChart negative.cylindricalEndLift) (s, t))) atBot
          (𝓝 (ω.hamiltonianAction H x)) ∧
      TendstoUniformly (fun s t ↦ (u ∘ realChart negative.cylindricalEndLift) (s, t)) x atBot := by
  simp only [mem_negativePSSPlanes_iff_exists_mem_floerPlanes, mem_floerPlanes_comp_neg hH]
  constructor
  · rintro ⟨⟨E, h₁, h₂, h₃, h₄, h₅⟩, h₆⟩
    exact ⟨h₁, h₂, h₃, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₄, h₅, h₆⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨⟨_, h₁, h₂, h₃, (ENNReal.ofReal_toReal h₄).ge, h₅⟩, h₆⟩

/-- A negative PSS plane ending at `x` is a Floer plane with output `x`: read on the end of the
positive plane, its loops converge to `t ↦ x(-t)`. The converse is
`TauCeti.SymplecticForm.mem_negativePSSPlanes_iff_isFloerPlane`. -/
theorem isFloerPlane_of_mem_negativePSSPlanes (hu : u ∈ ω.negativePSSPlanes K J H B x) :
    ω.IsFloerPlane K J B (fun t ↦ x (-t)) u :=
  have ⟨⟨_, hE⟩, hux⟩ := hu
  ⟨contDiff_one_of_mem_floerPlanes hE, apply_mem_of_mem_floerPlanes hE,
    isComplexLinearMap_of_mem_floerPlanes hE, tendstoUniformly_comp_realChart_negative_iff.1 hux⟩

/-- A loop at which a negative PSS plane ends is one-periodic. -/
theorem periodic_of_mem_negativePSSPlanes (hu : u ∈ ω.negativePSSPlanes K J H B x) :
    Periodic x 1 :=
  periodic_of_tendsto_comp_realChart_cylindricalEndLift _ hu.2.tendsto_at

/-- **Negative PSS planes are as regular as the data.** If `J(z, x)` is of class `C^ℓ` and `H` is
one-periodic and of class `C^{ℓ + 1}`, `ℓ ≤ ∞`, every negative PSS plane for the perturbation given
by `H` is of class `C^ℓ`. -/
theorem contDiff_of_mem_negativePSSPlanes {ℓ : ℕ∞} (hH : Periodic H 1)
    (hHs : ContDiff ℝ (ℓ + 1) (uncurry H))
    (hJ : ContDiff ℝ ℓ (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hu : u ∈ ω.negativePSSPlanes (negative.perturbation H) J H B x) : ContDiff ℝ ℓ u := by
  obtain ⟨⟨E, hE⟩, -⟩ := hu
  have hK (v : ℂ) := contDiff_uncurry_perturbation (p := negative) (n := ℓ + 1) hH
    (by exact_mod_cast hHs) v
  exact contDiff_of_mem_floerPlanes (by exact_mod_cast hK 1) (by exact_mod_cast hK Complex.I) hJ hE

/-- The actions of the loops of a negative PSS plane, in the form used in the energy identity. -/
private theorem tendsto_hamiltonianAction_endSign_mul (hH : Periodic H 1)
    (hu : u ∈ ω.negativePSSPlanes (negative.perturbation H) J H B x) :
    Tendsto (fun R ↦ ω.hamiltonianAction H (fun t ↦ u (Complex.equivRealProdCLM
      (negative.cylindricalEndLift (↑(negative.endSign * R) + ↑t * Complex.I))))) atTop
        (𝓝 (ω.hamiltonianAction H x)) := by
  simpa only [comp_def, endSign_negative, neg_one_mul, TauCeti.Complex.realChart_mk] using
    ((mem_negativePSSPlanes hH).1 hu).2.2.2.2.1.comp tendsto_neg_atTop_atBot

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A bound `H(t) ≤ h(t)` on `B` along a map into `B`, in the one-sided form `-ε H(t, u) ≤ h(t)`
used for the negative plane, whose end has sign `ε = -1`. -/
private theorem neg_endSign_mul_le_of_forall_le {h : ℝ → ℝ}
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, H t y ≤ h t) (hB : ∀ z, u z ∈ B) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, -(negative.endSign * H t (u z)) ≤ h t := fun t ht z ↦ by
  rw [endSign_negative, neg_one_mul, neg_neg]
  exact hle t ht _ (hB z)

/-- **The output action of a negative PSS plane.** If `H(t) ≤ h(t)` on `B`, the end `x` of a
negative PSS plane in `B` has action at most `∫₀¹ h(t) dt`. For compact `B` the best such `h(t)` is
the maximum of `H(t)` on `B`. No bound of `H` from below, or outside `B`, is needed. -/
theorem hamiltonianAction_le_integral_of_mem_negativePSSPlanes (hH : Periodic H 1)
    (hHs : ContDiff ℝ 3 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y)) {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, H t y ≤ h t)
    (hu : u ∈ ω.negativePSSPlanes (negative.perturbation H) J H B x) :
    ω.hamiltonianAction H x ≤ ∫ t in (0 : ℝ)..1, h t := by
  obtain ⟨-, hB, hfl, -⟩ := (mem_negativePSSPlanes hH).1 hu
  have := neg_integral_le_endSign_mul_of_tendsto_hamiltonianAction_pssPlanePerturbation
    (p := negative) ω hH (hHs.of_le (by norm_num))
    (contDiff_of_mem_negativePSSPlanes (ℓ := 2) hH (by exact_mod_cast hHs) hJ hu) hh
    (neg_endSign_mul_le_of_forall_le hle hB)
    (fun z ↦ hJt z _ (hB z)) hfl (tendsto_hamiltonianAction_endSign_mul hH hu)
  simpa using this

/-- **The energy of a negative PSS plane.** If `H(t) ≤ h(t)` on `B`, a negative PSS plane in `B`
with end `x` has energy at most `∫₀¹ h(t) dt - A_H(x)`. -/
theorem lintegral_floerEnergyDensity_le_of_mem_negativePSSPlanes (hH : Periodic H 1)
    (hHs : ContDiff ℝ 3 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y)) {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, H t y ≤ h t)
    (hu : u ∈ ω.negativePSSPlanes (negative.perturbation H) J H B x) :
    ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z y ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u z) ≤
      ENNReal.ofReal ((∫ t in (0 : ℝ)..1, h t) - ω.hamiltonianAction H x) := by
  obtain ⟨-, hB, hfl, -⟩ := (mem_negativePSSPlanes hH).1 hu
  have := lintegral_floerEnergyDensity_pssPlanePerturbation_le_of_forall_le
    (p := negative) ω hH (hHs.of_le (by norm_num))
    (contDiff_of_mem_negativePSSPlanes (ℓ := 2) hH (by exact_mod_cast hHs) hJ hu) hh
    (neg_endSign_mul_le_of_forall_le hle hB)
    (fun z ↦ hJt z _ (hB z)) hfl (tendsto_hamiltonianAction_endSign_mul hH hu)
  simpa [neg_add_eq_sub] using this

/-! ### The unit chain -/

variable (ω K J B) in
/-- **The mod-two unit chain.** Let `K` be a perturbation on the plane, meant to be `H(t) dt` far
out on the end of the negative plane, such as the perturbation of the negative PSS plane given by
`H`. On the one-periodic orbits `x` of `H` in `B`, the chain is the number modulo two of negative
PSS planes in `B` ending at `x`, if the degree of `x` is `n`, half the real dimension of `V`, and
zero otherwise. For `n` equal to the degree of `x` the planes have index `n - n = 0`, so for smooth
regular data there are finitely many
(`TauCeti.SymplecticForm.finite_negativePSSPlanes_of_floerDegree_eq`). The number is `Set.ncard`,
which is zero for an infinite set.

Planes which leave `B` are not counted. The chain is meant as a cycle representing the unit when `B`
satisfies an a priori bound: every finite-energy trajectory or plane with ends in `B` has all its
values in `B`. For an arbitrary compact set `B` it need not be a cycle. -/
def pssUnitChain (hH : ContDiff ℝ 2 (uncurry H)) (x : ω.periodicOrbitsIn H B) : ZMod 2 :=
  if floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) then
    ((ω.negativePSSPlanes K J H B x).ncard : ZMod 2) else 0

variable {hH : ContDiff ℝ 2 (uncurry H)} {x : ω.periodicOrbitsIn H B}

/-- The value of the unit chain at an orbit of any degree. -/
theorem pssUnitChain_apply : ω.pssUnitChain K J B hH x =
    if floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) then
      ((ω.negativePSSPlanes K J H B x).ncard : ZMod 2) else 0 :=
  (rfl)

/-- At an orbit of degree `n`, half the dimension of `V`, the unit chain is the number modulo two
of negative PSS planes ending there. -/
theorem pssUnitChain_apply_of_floerDegree_eq
    (h : floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ)) :
    ω.pssUnitChain K J B hH x = ((ω.negativePSSPlanes K J H B x).ncard : ZMod 2) := by
  rw [pssUnitChain_apply, ite_eq_left h]

/-- The unit chain vanishes at the orbits of degree different from half the dimension of `V`. -/
theorem pssUnitChain_apply_of_floerDegree_ne
    (h : floerDegree hH x ≠ (Module.finrank ℝ V / 2 : ℕ)) :
    ω.pssUnitChain K J B hH x = 0 := by
  rw [pssUnitChain_apply, ite_eq_right h]

/-- **The degree of the unit chain** is half the dimension of `V`. -/
theorem floerDegree_eq_of_pssUnitChain_ne_zero (h : ω.pssUnitChain K J B hH x ≠ 0) :
    floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) :=
  not_imp_comm.1 pssUnitChain_apply_of_floerDegree_ne h

/-- If the unit chain is nonzero at `x`, there is a negative PSS plane ending at `x`. -/
theorem nonempty_negativePSSPlanes_of_pssUnitChain_ne_zero (h : ω.pssUnitChain K J B hH x ≠ 0) :
    (ω.negativePSSPlanes K J H B x).Nonempty := by
  rw [pssUnitChain_apply_of_floerDegree_eq (floerDegree_eq_of_pssUnitChain_ne_zero h)] at h
  exact Set.nonempty_of_ncard_ne_zero fun h0 ↦ h (by rw [h0, Nat.cast_zero])

/-- **The action of the unit chain.** If `H(t) ≤ h(t)` on `B`, the unit chain of the negative PSS
plane of `H` is supported on the orbits of action at most `∫₀¹ h(t) dt`. -/
theorem hamiltonianAction_le_integral_of_pssUnitChain_ne_zero (hHper : Periodic H 1)
    (hHs : ContDiff ℝ 3 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y)) {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, H t y ≤ h t)
    (hx : ω.pssUnitChain (negative.perturbation H) J B hH x ≠ 0) :
    ω.hamiltonianAction H x ≤ ∫ t in (0 : ℝ)..1, h t :=
  have ⟨_, hu⟩ := nonempty_negativePSSPlanes_of_pssUnitChain_ne_zero hx
  hamiltonianAction_le_integral_of_mem_negativePSSPlanes hHper hHs hJ hJt hh hle hu

end Defs

/-! ### Comparison with the moduli spaces of Floer planes -/

section Comparison

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {x : ℝ → V}
  (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
    K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
  (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
  (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
  (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
  (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
  (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))

include hKH hH hB hJt hJeq hKs hKt hJ

/-- **Negative PSS planes in a compact set are the Floer planes with the same output.** Let `K` be
`C³` and equal to `H(t) dt` on the part `s ≤ -T₀` of the end of the negative plane, for a
one-periodic Hamiltonian `H`, and let `J(z, x)` be `C²`, tamed by `ω` for `x` in the compact set
`B`, and equal to `J_e(t, x)` there. Then every Floer plane in `B` with output `x` has finite
energy, and the actions of its loops tend to that of `x`. The orbits of `H` may be degenerate. -/
theorem mem_negativePSSPlanes_iff_isFloerPlane {u : ℝ × ℝ → V} :
    u ∈ ω.negativePSSPlanes K J H B x ↔ ω.IsFloerPlane K J B (fun t ↦ x (-t)) u := by
  refine ⟨isFloerPlane_of_mem_negativePSSPlanes, fun hu ↦ ?_⟩
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  obtain ⟨E, hE⟩ := IsFloerPlane.exists_forall_mem_floerPlanes (ω := ω)
    (H := fun t x ↦ -H (-t) x) (Je := fun t ↦ Je (-t))
    (eq_smul_endAngularForm_positive_of_negative hKH) hH' hB hJt
    (fun _ hζ ↦ apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ) hKs hKt hJ
  refine mem_negativePSSPlanes_iff_exists_mem_floerPlanes.2 ⟨⟨E, ?_⟩,
    tendstoUniformly_comp_realChart_negative_iff.2 hu.tendstoUniformly⟩
  rw [← ω.hamiltonianAction_comp_neg hH (by simpa using Function.Periodic.comp_neg hu.periodic)]
  exact hE _ _ hu

/-- The set of negative PSS planes in a compact set `B` ending at `x` is the moduli space of Floer
planes in `B` with output `x`, for data as in
`TauCeti.SymplecticForm.mem_negativePSSPlanes_iff_isFloerPlane`. -/
theorem image_coe_floerPlaneSpace_eq_negativePSSPlanes :
    (fun u : C(ℝ × ℝ, V) ↦ (u : ℝ × ℝ → V)) '' ω.floerPlaneSpace K J B (fun t ↦ x (-t)) =
      ω.negativePSSPlanes K J H B x := by
  ext u
  rw [mem_negativePSSPlanes_iff_isFloerPlane hKH hH hB hJt hJeq hKs hKt hJ]
  exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ mem_floerPlaneSpace.1 hw,
    fun hu ↦ ⟨⟨u, hu.contDiff.continuous⟩, mem_floerPlaneSpace.2 hu, rfl⟩⟩

/-- The number of negative PSS planes in a compact set `B` ending at `x` is the number of elements
of the moduli space of Floer planes in `B` with output `x`, for data as in
`TauCeti.SymplecticForm.mem_negativePSSPlanes_iff_isFloerPlane`. -/
theorem ncard_negativePSSPlanes :
    (ω.negativePSSPlanes K J H B x).ncard =
      Nat.card (ω.floerPlaneSpace K J B fun t ↦ x (-t)) := by
  rw [← image_coe_floerPlaneSpace_eq_negativePSSPlanes hKH hH hB hJt hJeq hKs hKt hJ,
    ncard_image_of_injective _ DFunLike.coe_injective, Nat.card_coe_set_eq]

/-- **The unit chain is supported on orbits of small action.** For data as in
`TauCeti.SymplecticForm.mem_negativePSSPlanes_iff_isFloerPlane`, if the integrated curvature of `K`
is at least `-C` along every Floer plane in `B` with output `x`, and the action of `x` is greater
than `C`, then the unit chain vanishes at `x`. For the perturbation of the negative PSS plane given
by `H`, a constant is given by a bound of `H` on `B` from above; see
`TauCeti.SymplecticForm.hamiltonianAction_le_integral_of_pssUnitChain_ne_zero`, which does not need
compactness of `B`. -/
theorem pssUnitChain_apply_eq_zero (hHs : ContDiff ℝ 2 (uncurry H)) {C : ℝ}
    {x : ω.periodicOrbitsIn H B}
    (hC : ∀ u, ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u →
      -C ≤ ∫ z, ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    (hx : C < ω.hamiltonianAction H x) :
    ω.pssUnitChain K J B hHs x = 0 := by
  by_contra h
  obtain ⟨u, hu⟩ := nonempty_negativePSSPlanes_of_pssUnitChain_ne_zero h
  have hu := isFloerPlane_of_mem_negativePSSPlanes hu
  exact hx.not_ge (hamiltonianAction_le_of_isFloerPlane_comp_neg hKH hH hB hJt hJeq hKs hKt hJ hu
    (hC u hu))

end Comparison

/-! ### Asymptotics -/

section Asymptotics

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ} {B : Set V} {T₀ : ℝ} {u : ℝ × ℝ → V}

/-- **Finite-energy negative PSS planes end at orbits.** Let `H` be a smooth one-periodic
Hamiltonian with globally Lipschitz suspended vector field whose one-periodic orbits in a compact
set `B` are nondegenerate, and let `J(z, x)` be smooth almost complex structures which on the part
`s ≤ -T₀` of the end are `J_e(t, x)`, tamed by `ω` for `x ∈ B`. Then every `C¹` solution `u` in `B`
of the Floer equation of the negative PSS plane with finite energy is a negative PSS plane ending at
a one-periodic orbit of `H` in `B`. That the actions of its loops along the end converge is part of
the conclusion. -/
theorem exists_mem_negativePSSPlanes_of_floer_plane (hH : Periodic H 1)
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hJet : ∀ t, ∀ y ∈ B, ω.Tames (Je t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hu : ContDiff ℝ 1 u) (huB : ∀ z, u z ∈ B)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv
        (fun z y ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u z :
          ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z y ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u z) ≠ ⊤) :
    ∃ x : ω.periodicOrbitsIn H B, u ∈ ω.negativePSSPlanes (negative.perturbation H) J H B x := by
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  -- The negative plane given by `H` is the positive one given by `-H(-t)`.
  obtain ⟨y, hyp, hy, hyB, hyA, κ, hκ, C, hexp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_floer_plane
      (T₀ := max T₀ 2) (Je := fun t ↦ Je (-t))
      (fun w x _ hw ↦ perturbation_negative_eq_smul_endAngularForm_positive
        ((le_max_right _ _).trans hw) x) hH' hB (fun t ↦ hJet (-t))
      (fun ζ hζ ↦ apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq
        ((le_max_left _ _).trans hζ)) hL'
      (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL'
        (hHs.of_le (by simp)) hH hnd)
      (contDiff_uncurry_perturbation hH hHs 1) (contDiff_uncurry_perturbation hH hHs Complex.I) hJ
      hu huB hfl hE
  have hxp : Periodic (fun t ↦ y (-t)) 1 := Periodic.comp_neg hyp
  refine ⟨⟨fun t ↦ y (-t), mem_periodicOrbitsIn.2 ⟨hxp,
    ω.hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_reverse hy, fun t ↦ hyB _⟩⟩,
    ⟨_, mem_floerPlanes.2 ⟨hu, huB, hfl, (ENNReal.ofReal_toReal hE).ge, ?_⟩⟩, ?_⟩
  · have hA := ω.hamiltonianAction_comp_neg hH hxp
    simp only [neg_neg] at hA
    rwa [← hA]
  · refine tendstoUniformly_comp_realChart_negative_iff.2 ?_
    simp only [neg_neg]
    exact tendstoUniformly_of_eventually_norm_sub_le
      (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ)
      (hexp.mono fun s hs t ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t))

end Asymptotics

end TauCeti.SymplecticForm

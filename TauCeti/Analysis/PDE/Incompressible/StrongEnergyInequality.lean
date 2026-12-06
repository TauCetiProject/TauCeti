/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo

/-!
# The strong energy inequality for the Navier–Stokes equations

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, for
example Lebesgue measure. A Leray–Hopf solution `u` of the Navier–Stokes equations on `(a, b)`
with viscosity `ν`, force `f` and initial value `u₀` (`TauCeti.IsLerayHopfSolution`) satisfies the
energy inequality from the initial time,

`‖u(t)‖² + 2ν ∫ₐᵗ ‖∇u‖² ≤ ‖u₀‖² + 2 ∫ₐᵗ ⟪f, u⟫` for almost every `t`.

The **strong energy inequality** asks for the same inequality from almost every later time `s` as
well,

`‖u(t)‖² + 2ν ∫ₛᵗ ‖∇u‖² ≤ ‖u(s)‖² + 2 ∫ₛᵗ ⟪f, u⟫` for almost every `s` and almost every `t > s`.

It is not part of the definition of a Leray–Hopf solution, and a theorem that uses it assumes it.
Leray's construction provides it. Its point is that it survives restarting the equation at a later
time. This file defines it as a separate predicate,
`TauCeti.SatisfiesStrongEnergyInequality`, and proves that a weak solution satisfying it restricts,
for almost every `s`, to a Leray–Hopf solution on `(s, b)` with initial value `u(s)`, which again
satisfies the strong energy inequality. Along the weakly continuous representative `w` of `u`, the
inequality then holds from almost every `s` at every later time `t`. This is the form in which
arguments of eventual regularity use it: they restart a Leray–Hopf solution at a time where its
gradient is small.

## Main declarations

* `TauCeti.SatisfiesStrongEnergyInequality`: the strong energy inequality.
* `TauCeti.SatisfiesStrongEnergyInequality.isLerayHopfSolution`: a weak solution satisfying the
  strong energy inequality is a Leray–Hopf solution.
* `TauCeti.SatisfiesStrongEnergyInequality.ae_satisfiesStrongEnergyInequality`: the strong energy
  inequality is inherited by `(s, b)` with initial value `u(s)`, for almost every `s`.
* `TauCeti.SatisfiesStrongEnergyInequality.ae_isLerayHopfSolution`: **restriction in time**. For
  `f ∈ L¹(a, b; L²)`, a weak solution satisfying the strong energy inequality is, for almost every
  `s`, a Leray–Hopf solution on `(s, b)` with initial value `u(s)`.
* `TauCeti.SatisfiesStrongEnergyInequality.ae_norm_sq_add_two_mul_integral_le`: along the weakly
  continuous representative `w`, `‖w t‖² + 2ν ∫ₛᵗ ‖∇u‖² ≤ ‖w s‖² + 2 ∫ₛᵗ ⟪f, u⟫` for almost every
  `s` and every `t ∈ [s, b]`.

## References

* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. **63**
  (1934), 193–248.
* P. G. Lemarié-Rieusset, *The Navier–Stokes Problem in the 21st Century*, 2nd ed., CRC Press,
  2023, Proposition 12.1 (the strong energy inequality from almost every time).
* J. C. Robinson, J. L. Rodrigo, W. Sadowski, *The Three-Dimensional Navier–Stokes Equations*,
  Cambridge University Press, 2016 (Leray–Hopf solutions and the strong energy inequality).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Filter SolenoidalW1p
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The strong energy inequality** for `u : ℝ → H¹_σ(E)` on `(a, b)` with viscosity `ν`, force
`f` and initial value `u₀ ∈ L²_σ(E)`: the energy inequality
`‖u(t)‖² + 2ν ∫ₛᵗ ‖∇u‖² ≤ ‖u(s)‖² + 2 ∫ₛᵗ ⟪f, u⟫` holds from `s = a`, with `u(a)` replaced by
`u₀`, and from almost every `s ∈ (a, b)`, in each case for almost every `t ∈ (s, b)`. Norms and
inner products are those of `L²`, and `‖∇u‖²` is `TauCeti.SolenoidalW1p.gradientForm` on the
diagonal.

Changing `u` on a null set of times does not affect it. It is a separate condition, not part of the
definition of a Leray–Hopf solution (`TauCeti.IsLerayHopfSolution`), whose energy inequality is the
case `s = a`. -/
structure SatisfiesStrongEnergyInequality (ν : ℝ) (f : ℝ → Lp E 2 μ)
    (u₀ : (solenoidalLp E 2 μ).toSubmodule) (a b : ℝ) (u : ℝ → SolenoidalW1p E 2 μ) : Prop where
  /-- The energy inequality from the initial time `a`. -/
  energy_le : ∀ᵐ t ∂volume.restrict (Ioo a b),
    ‖toLpL E 2 μ (u t)‖ ^ 2 + 2 * ν * ∫ r in a..t, gradientForm μ (u r) (u r) ≤
      ‖u₀‖ ^ 2 + 2 * ∫ r in a..t, ⟪f r, (toLpL E 2 μ (u r) : Lp E 2 μ)⟫_ℝ
  /-- The energy inequality from almost every later time `s`. -/
  ae_energy_le : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ᵐ t ∂volume.restrict (Ioo s b),
    ‖toLpL E 2 μ (u t)‖ ^ 2 + 2 * ν * ∫ r in s..t, gradientForm μ (u r) (u r) ≤
      ‖toLpL E 2 μ (u s)‖ ^ 2 + 2 * ∫ r in s..t, ⟪f r, (toLpL E 2 μ (u r) : Lp E 2 μ)⟫_ℝ

namespace SatisfiesStrongEnergyInequality

variable {ν a b : ℝ} {f : ℝ → Lp E 2 μ} {u₀ : (solenoidalLp E 2 μ).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 μ}

/-- A weak solution that satisfies the strong energy inequality is a Leray–Hopf solution. -/
theorem isLerayHopfSolution (hS : SatisfiesStrongEnergyInequality ν f u₀ a b u)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) : IsLerayHopfSolution ν f u₀ a b u :=
  ⟨h, hS.energy_le⟩

/-- **Restriction to a shorter time interval.** The strong energy inequality on `(a, b)` implies
the strong energy inequality on `(a, b')` for every `b' ≤ b`. -/
theorem mono (hS : SatisfiesStrongEnergyInequality ν f u₀ a b u) {b' : ℝ} (hb : b' ≤ b) :
    SatisfiesStrongEnergyInequality ν f u₀ a b' u where
  energy_le := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hb) hS.energy_le
  ae_energy_le := (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hb)
    hS.ae_energy_le).mono fun _ hs ↦ ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right hb) hs

/-- The energy inequality from a time `s ≥ a`, with initial energy `e`, only sees a function of
time almost everywhere on `(a, b)`. -/
private theorem energy_le_congr {v : ℝ → SolenoidalW1p E 2 μ} {s e : ℝ} (hs : a ≤ s)
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v)
    (h : ∀ᵐ t ∂volume.restrict (Ioo s b),
      ‖toLpL E 2 μ (u t)‖ ^ 2 + 2 * ν * ∫ r in s..t, gradientForm μ (u r) (u r) ≤
        e + 2 * ∫ r in s..t, ⟪f r, (toLpL E 2 μ (u r) : Lp E 2 μ)⟫_ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo s b),
      ‖toLpL E 2 μ (v t)‖ ^ 2 + 2 * ν * ∫ r in s..t, gradientForm μ (v r) (v r) ≤
        e + 2 * ∫ r in s..t, ⟪f r, (toLpL E 2 μ (v r) : Lp E 2 μ)⟫_ℝ := by
  filter_upwards [h, ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hs) huv,
    ae_restrict_mem measurableSet_Ioo] with t ht htv htI
  rwa [htv, intervalIntegral_congr_of_ae_eq huv (fun _ x ↦ gradientForm μ x x) hs htI.1.le
    htI.2.le, intervalIntegral_congr_of_ae_eq huv
    (fun r x ↦ ⟪f r, (toLpL E 2 μ x : Lp E 2 μ)⟫_ℝ) hs htI.1.le htI.2.le] at ht

/-- **Changing a function of time on a null set keeps the strong energy inequality.** -/
theorem congr_ae (hS : SatisfiesStrongEnergyInequality ν f u₀ a b u)
    {v : ℝ → SolenoidalW1p E 2 μ} (huv : u =ᵐ[volume.restrict (Ioo a b)] v) :
    SatisfiesStrongEnergyInequality ν f u₀ a b v where
  energy_le := energy_le_congr le_rfl huv hS.energy_le
  ae_energy_le := by
    filter_upwards [hS.ae_energy_le, huv, ae_restrict_mem measurableSet_Ioo] with s hs hsv hsI
    rw [← hsv]
    exact energy_le_congr hsI.1.le huv hs

/-- **The strong energy inequality survives restarting.** If `u` satisfies the strong energy
inequality on `(a, b)`, then for almost every `s ∈ (a, b)` it satisfies the strong energy
inequality on `(s, b)` with initial value `u(s)`. -/
theorem ae_satisfiesStrongEnergyInequality (hS : SatisfiesStrongEnergyInequality ν f u₀ a b u) :
    ∀ᵐ s ∂volume.restrict (Ioo a b),
      SatisfiesStrongEnergyInequality ν f (toLpL E 2 μ (u s)) s b u := by
  filter_upwards [hS.ae_energy_le, ae_restrict_mem measurableSet_Ioo] with s hs hsI
  exact ⟨hs, ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hsI.1.le) hS.ae_energy_le⟩

/-- **Restriction in time.** Let `f ∈ L¹(a, b; L²)`, and let `u` be a weak solution on `(a, b)`
that satisfies the strong energy inequality. Then for almost every `s ∈ (a, b)`, `u` is a
Leray–Hopf solution on `(s, b)` with initial value `u(s)`. By
`TauCeti.SatisfiesStrongEnergyInequality.ae_satisfiesStrongEnergyInequality` it also satisfies the
strong energy inequality there. -/
theorem ae_isLerayHopfSolution (hS : SatisfiesStrongEnergyInequality ν f u₀ a b u)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b)) :
    ∀ᵐ s ∂volume.restrict (Ioo a b), IsLerayHopfSolution ν f (toLpL E 2 μ (u s)) s b u := by
  obtain ⟨w, hw, hwu, -⟩ := h.exists_ae_eq_forall_continuousOn_inner hf
  filter_upwards [hwu, hS.ae_satisfiesStrongEnergyInequality, ae_restrict_mem measurableSet_Ioo]
    with s hs hS' hsI
  refine hS'.isLerayHopfSolution ?_
  rw [hs]
  exact h.mono_left hw hwu ⟨hsI.1.le, hsI.2⟩

/-- **The strong energy inequality at every later time.** Let `f ∈ L¹(a, b; L²)`, let `u` be a weak
solution on `(a, b)` that satisfies the strong energy inequality, and let `w` be a representative
of `u` that is weakly continuous on `[a, b]`, as given by
`TauCeti.IsNavierStokesWeakSolution.exists_ae_eq_forall_continuousOn_inner`. Then for almost every
`s ∈ (a, b)` and every `t ∈ [s, b]`, `‖w t‖² + 2ν ∫ₛᵗ ‖∇u‖² ≤ ‖w s‖² + 2 ∫ₛᵗ ⟪f, u⟫`. The case
`s = a` is `TauCeti.IsLerayHopfSolution.norm_sq_add_two_mul_integral_le`. -/
theorem ae_norm_sq_add_two_mul_integral_le (hS : SatisfiesStrongEnergyInequality ν f u₀ a b u)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    {w : ℝ → (solenoidalLp E 2 μ).toSubmodule}
    (hw : ∀ g : Lp E 2 μ, ContinuousOn (fun t ↦ ⟪(w t : Lp E 2 μ), g⟫_ℝ) (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ t ∈ Icc s b,
      ‖w t‖ ^ 2 + 2 * ν * ∫ r in s..t, gradientForm μ (u r) (u r) ≤
        ‖w s‖ ^ 2 + 2 * ∫ r in s..t, ⟪f r, (toLpL E 2 μ (u r) : Lp E 2 μ)⟫_ℝ := by
  filter_upwards [hwu, hS.ae_isLerayHopfSolution h hf, ae_restrict_mem measurableSet_Ioo]
    with s hs hLH hsI t ht
  have hsub : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo_left hsI.1.le
  rw [← hs]
  exact hLH.norm_sq_add_two_mul_integral_le (hf.mono_set hsub)
    (fun g ↦ (hw g).mono (Icc_subset_Icc_left hsI.1.le))
    (hwu.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))) hs.symm ht

end SatisfiesStrongEnergyInequality

end TauCeti

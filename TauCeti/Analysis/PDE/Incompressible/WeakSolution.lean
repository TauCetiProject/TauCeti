/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Form
public import TauCeti.Analysis.PDE.Incompressible.LinearStokes
public import TauCeti.Analysis.PDE.Incompressible.Tensor
public import TauCeti.Data.ENNReal.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.PDE.Incompressible.Convective.ProdiSerrin
import TauCeti.Analysis.PDE.Incompressible.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.WeaklyContinuousRepresentative
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Weak and Leray–Hopf solutions of the Navier–Stokes equations

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, for
example Lebesgue measure. The incompressible Navier–Stokes equations with viscosity `ν`, force `f`
and initial value `u₀ ∈ L²_σ(E)` on `(a, b) × E` are

`∂ₜu + (u·∇)u + ∇p = νΔu + f`, `div u = 0`, `u(a) = u₀`.

This file defines their weak solutions in the energy class and Leray–Hopf solutions, and proves the
first facts about them: for a force `f ∈ L¹(a, b; L²)`, every weak solution has a representative
that is weakly continuous in time with values in `L²_σ(E)` and takes the initial value `u₀`; along
it the energy inequality of a Leray–Hopf solution holds at every time, and the initial value is
attained strongly in `L²`. For `ν ≥ 0` the energy inequality also yields the a priori bound
`‖u(t)‖₂ ≤ ‖u₀‖₂ + ∫ₐᵗ ‖f‖₂` and the bound `(‖u₀‖₂ + ∫ₐᵗ ‖f‖₂)²` on the dissipation
`2ν ∫ₐᵗ ‖∇u‖₂²`, through Ou-Iang's inequality, in the form
`TauCeti.norm_sq_add_two_mul_integral_le_sq_of_forall_le`.

A weak solution (`TauCeti.IsNavierStokesWeakSolution`) is a `u ∈ L²(a, b; H¹_σ(E))` that is
essentially bounded in time with values in `L²(E; E)`, such that, for every smooth compactly
supported solenoidal field `φ`,

`d/dt ∫ ⟪u, φ⟫ = ∫ ⟪f, φ⟫ - ν ∫ ⟪∇u, ∇φ⟫ + ∫ ⟪u, (u·∇)φ⟫`

holds weakly on `(a, b)`, and `∫ ⟪u(t), φ⟫ → ∫ ⟪u₀, φ⟫` as `t → a⁺` outside a null set. Matrices
are paired by the Hilbert–Schmidt inner product, and `((u·∇)φ)(x) = Dφ(x) (u x)`. Since `φ` is
solenoidal, the pressure does not appear, and the last term is `-∫ ⟪(u·∇)u, φ⟫` after an
integration by parts that uses `div u = 0`. In this form the convective term is integrable for
every `u ∈ L²(E; E)`, in every dimension. For `a < b` and `f ∈ L¹(a, b; L²)` this definition is
equivalent to the space-time weak formulation
`-∫∫ ⟪u, ∂ₜΦ⟫ + ν ∫∫ ⟪∇u, ∇Φ⟫ - ∫∫ ⟪u, (u·∇)Φ⟫ = ∫ ⟪u₀, Φ(a)⟫ + ∫∫ ⟪f, Φ⟫`, tested with
space-time fields `Φ` with divergence-free time slices
(`TauCeti.isNavierStokesWeakSolution_iff_isNavierStokesSpaceTimeWeakSolution` in
`TauCeti.Analysis.PDE.Incompressible.SpaceTimeWeakFormulation`).

A Leray–Hopf solution (`TauCeti.IsLerayHopfSolution`) is a weak solution satisfying the energy
inequality `‖u(t)‖² + 2ν ∫ₐᵗ ‖∇u‖² ≤ ‖u₀‖² + 2 ∫ₐᵗ ⟪f, u⟫` for almost every `t`. For
`f ∈ L¹(a, b; L²)` it then attains its initial value strongly in `L²`
(`TauCeti.IsLerayHopfSolution.tendsto_norm_sub`). This is the energy inequality from the initial
time only. Leray's own definition (Definition 4.5 of Ozanski and Pooley, there for `f = 0`) asks
for the strong energy inequality `‖u(t)‖² + 2ν ∫ₛᵗ ‖∇u‖² ≤ ‖u(s)‖² + 2 ∫ₛᵗ ⟪f, u⟫` (with the force
term, in the forced case), for almost every `s` and every later `t`. In dimension three it is not
known to follow from the energy inequality from `a`, so the class defined here is the weaker one;
the strong energy inequality is the predicate `TauCeti.SatisfiesStrongEnergyInequality` of
`TauCeti.Analysis.PDE.Incompressible.StrongEnergyInequality`, and
`TauCeti.SatisfiesStrongEnergyInequality.isLerayHopfSolution` shows that it implies this class.

For Lebesgue measure and dimension `d ∈ {2, 3, 4}`, a weak solution has a weak time derivative in
the dual of `H¹_σ(E)`: in the Gelfand triple `H¹_σ(E) ↪ L²_σ(E) ↪ (H¹_σ(E))*` the equation reads
`∂ₜu = ν Δu - B(u, u) + ℙf`, where `B(u, u) = ℙ (u · ∇) u` is
`TauCeti.SolenoidalW1p.convectiveFormL`, and for `f ∈ L^{4/d}(a, b; L²)` the derivative lies in
`L^{4/d}(a, b; (H¹_σ)*)`. The test fields of the weak formulation are dense in `H¹_σ(E)`, which is
how the identity tested against them extends to the whole dual. Whenever the convective term lies
in `L²(a, b; (H¹_σ)*)`, the energy identity of the Gelfand triple applies: the weak solution is
continuous with values in `L²_σ(E)` and satisfies the energy equality, and in particular it is a
Leray–Hopf solution. This is the case in dimension two, where `4 / d = 2`, and for weak solutions
in the Prodi–Serrin class `L^q(a, b; Lʳ)`, `2 / q + d / r = 1`, `d < r ≤ ∞`, by
`TauCeti.SolenoidalW1p.memLp_convectiveFormL_comp_of_memLp`. In dimension two, two weak solutions
`u` and `v` with viscosity `ν > 0` and the same force are then stable in `L²`:
`‖u(t) - v(t)‖² ≤ ‖u(s) - v(s)‖² exp ((2ν)⁻¹ ∫ₛᵗ ‖∇v‖²)`. The energy identity for `z = u - v`
reads `d/dt ‖z‖² = -2ν ‖∇z‖² - 2 b(z, v, z)`, and Ladyzhenskaya's inequality, with constant `1` in
the plane, bounds `|b(z, v, z)|` by `‖z‖₂ ‖∇z‖₂ ‖∇v‖₂`. In particular weak solutions in the plane
are determined by their initial value.

## Main declarations

* `TauCeti.IsNavierStokesWeakSolution`: weak solutions in the energy class.
* `TauCeti.IsLerayHopfSolution`: weak solutions satisfying the energy inequality.
* `TauCeti.integrable_integral_inner_of_integrable`: for `f ∈ L¹(ρ; L²)`, the force term of the
  weak formulation is `ρ`-integrable; `TauCeti.integrable_integral_hilbertSchmidtInner_fderiv` and
  `TauCeti.integrable_integral_inner_fderiv_apply`: for `u ∈ L¹(ρ; L²)`, respectively
  `u ∈ L²(ρ; L²)`, so are the viscous and convective terms, and
  `TauCeti.IsNavierStokesWeakSolution.integrableOn_deriv`: for `f ∈ L¹(a, b; L²)`, so is the time
  derivative in the weak formulation.
* `TauCeti.IsNavierStokesWeakSolution.exists_ae_eq_forall_continuousOn_inner`: for
  `f ∈ L¹(a, b; L²)`, a weak solution has a representative `w`, weakly continuous on `[a, b]` with
  values in `L²_σ(E)`, with `w a = u₀`.
* `TauCeti.IsLerayHopfSolution.norm_sq_add_two_mul_integral_le`: for `f ∈ L¹(a, b; L²)`, along
  that representative, the energy inequality holds at every time of `[a, b]`.
* `TauCeti.IsLerayHopfSolution.tendsto_norm_sub`: for `f ∈ L¹(a, b; L²)`, a Leray–Hopf solution
  attains its initial value strongly in `L²`.
* `TauCeti.IsLerayHopfSolution.norm_sq_add_two_mul_integral_le_sq`: for `ν ≥ 0` and
  `f ∈ L¹(a, b; L²)`, along that representative,
  `‖w t‖² + 2ν ∫ₐᵗ ‖∇u‖² ≤ (‖u₀‖ + ∫ₐᵗ ‖f‖)²` at every time of `[a, b]`.
* `TauCeti.IsLerayHopfSolution.ae_norm_le_add_integral`: the a priori bound
  `‖u(t)‖₂ ≤ ‖u₀‖₂ + ∫ₐᵗ ‖f‖₂` at almost every time.
* `TauCeti.IsLerayHopfSolution.two_mul_integral_gradientForm_le_sq`: the dissipation bound
  `2ν ∫ₐᵗ ‖∇u‖² ≤ (‖u₀‖₂ + ∫ₐᵗ ‖f‖₂)²` at every time of `[a, b]`.
* `TauCeti.IsNavierStokesWeakSolution.mono` and `TauCeti.IsLerayHopfSolution.mono`: restriction
  to a shorter time interval.
* `TauCeti.IsNavierStokesWeakSolution.mono_left`: restriction to `(s, b)` for every `s ∈ [a, b)`,
  with the value at `s` of the weakly continuous representative as the initial value.
* `TauCeti.IsNavierStokesWeakSolution.hasWeakLineDerivOn_gelfandDual`: for `d ∈ {2, 3, 4}`, the
  time derivative `ν Δu - B(u, u) + ℙf` in `(H¹_σ)*`, which lies in `L^{4/d}(a, b; (H¹_σ)*)`
  (`IsNavierStokesWeakSolution.memLp_neg_smul_gradientForm_sub_convectiveFormL_add_gelfandDual`).
* `TauCeti.IsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_memLp_convectiveFormL`,
  `TauCeti.IsNavierStokesWeakSolution.norm_sq_add_two_mul_integral_eq_of_memLp_convectiveFormL`,
  `TauCeti.IsNavierStokesWeakSolution.ae_norm_sq_add_two_mul_integral_eq_of_memLp_convectiveFormL`
  and `TauCeti.IsNavierStokesWeakSolution.isLerayHopfSolution_of_memLp_convectiveFormL`: a weak
  solution whose convective term lies in `L²(a, b; (H¹_σ)*)` is continuous with values in
  `L²_σ(E)`, satisfies the energy equality, also from the initial value at almost every time, and
  is a Leray–Hopf solution.
* `TauCeti.SolenoidalW1p.convectiveFormL_apply_apply_eq_divergenceL`: for `d ∈ {2, 3, 4}`, the
  convective term is a divergence, `B(u, v) = ℙ div (v ⊗ u)` as functionals on `H¹_σ(E)`.
* `TauCeti.IsNavierStokesWeakSolution.isLinearStokesSolution`: for `d ∈ {2, 3, 4}`, a weak
  solution solves the linear Stokes system (`TauCeti.IsLinearStokesSolution`) with the matrix force
  `-(u ⊗ u)`.
* `TauCeti.IsNavierStokesWeakSolution.memLp_eight_div_finrank`,
  `TauCeti.IsNavierStokesWeakSolution.memLp_four_of_finrank_eq_two`: for `d ∈ {2, 3, 4}`, by
  Ladyzhenskaya's inequality a weak solution lies in `L^{8/d}(a, b; L⁴)`, so in `L⁴(a, b; L⁴)` in
  the plane.
* `TauCeti.IsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_finrank_eq_two` and
  `TauCeti.IsNavierStokesWeakSolution.norm_sq_add_two_mul_integral_eq_of_finrank_eq_two`: in
  dimension two, a weak solution is continuous with values in `L²_σ(E)` and satisfies the energy
  equality `‖u(t)‖² + 2ν ∫ₛᵗ ‖∇u‖² = ‖u(s)‖² + 2 ∫ₛᵗ ⟪f, u⟫`.
* `TauCeti.IsNavierStokesWeakSolution.isLerayHopfSolution_of_finrank_eq_two`: in dimension two,
  every weak solution is a Leray–Hopf solution.
* `TauCeti.IsNavierStokesWeakSolution.norm_sub_sq_le_mul_exp_of_finrank_eq_two` and
  `TauCeti.IsNavierStokesWeakSolution.ae_norm_sub_sq_le_mul_exp_of_finrank_eq_two`: in dimension
  two, for `ν > 0`, the stability estimate
  `‖u(t) - v(t)‖² ≤ ‖u(s) - v(s)‖² exp ((2ν)⁻¹ ∫ₛᵗ ‖∇v‖²)` between two weak solutions with the same
  force, along their continuous representatives and almost everywhere from the initial values.
* `TauCeti.IsNavierStokesWeakSolution.ae_eq_of_finrank_eq_two`: in dimension two, for `ν > 0`, weak
  solutions are unique.
* `TauCeti.IsNavierStokesWeakSolution.memLp_convectiveFormL_two_of_memLp`: for a weak solution in
  the Prodi–Serrin class `L^q(a, b; Lʳ)`, `2 / q + d / r = 1`, `d < r ≤ ∞`, the convective term
  lies in `L²(a, b; (H¹_σ)*)`.
* `TauCeti.IsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_memLp`,
  `TauCeti.IsNavierStokesWeakSolution.norm_sq_add_two_mul_integral_eq_of_memLp` and
  `TauCeti.IsNavierStokesWeakSolution.isLerayHopfSolution_of_memLp`: the same for weak solutions
  in the Prodi–Serrin class `L^q(a, b; Lʳ)`, `2 / q + d / r = 1`, `d < r ≤ ∞`.

## References

* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. **63**
  (1934), 193–248.
* E. Hopf, *Über die Anfangswertaufgabe für die hydrodynamischen Grundgleichungen*, Math. Nachr.
  **4** (1951), 213–231.
* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter III, §1 and §3 (weak solutions), Chapter III, Lemma 1.4 (a related weak
  continuity statement), and Chapter III, Theorem 3.2 (the two-dimensional uniqueness, energy
  equality and continuity in time).
* J.-L. Lions, G. Prodi, *Un théorème d'existence et unicité dans les équations de Navier–Stokes
  en dimension 2*, C. R. Acad. Sci. Paris **248** (1959), 3519–3521 (uniqueness in the plane).
* O. A. Ladyzhenskaya, *Solution in the large of the nonstationary boundary value problem for the
  Navier–Stokes system with two space variables*, Comm. Pure Appl. Math. **12** (1959), 427–433.
* G. Prodi, *Un teorema di unicità per le equazioni di Navier–Stokes*, Ann. Mat. Pura Appl. 48
  (1959), 173–182.
* J. Serrin, *The initial value problem for the Navier–Stokes equations*, in Nonlinear Problems,
  University of Wisconsin Press, 1963, 69–98.
* G. P. Galdi, *An introduction to the Navier–Stokes initial-boundary value problem*, in
  Fundamental Directions in Mathematical Fluid Mechanics, Birkhäuser, 2000, Theorem 4.1 and
  Remark 4.3 (the energy equality in the Prodi–Serrin class).
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Definition 4.5 (Leray's definition, with the strong energy inequality; the class of this file
  asks for the energy inequality from the initial time only).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set Filter Topology TopologicalSpace ContinuousLinearMap SolenoidalW1p
open scoped ENNReal InnerProductSpace Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Weak solutions of the Navier–Stokes equations** `∂ₜu + (u·∇)u + ∇p = νΔu + f`,
`div u = 0`, `u(a) = u₀` on `(a, b) × E`: functions `u ∈ L²(a, b; H¹_σ(E))`, essentially bounded
in time with values in `L²(E; E)`, such that for every smooth compactly supported solenoidal field
`φ` the function `t ↦ ∫ ⟪u t, φ⟫` has weak derivative
`∫ ⟪f, φ⟫ - ν ∫ ⟪∇u, ∇φ⟫ + ∫ ⟪u, (u·∇)φ⟫` on `(a, b)` and tends to `∫ ⟪u₀, φ⟫` as `t → a⁺`
outside a null set. Matrices are paired by the Hilbert–Schmidt inner product. The pressure does not
appear, because `φ` is solenoidal. The measure `μ` on `E` must be an additive Haar measure. -/
structure IsNavierStokesWeakSolution (ν : ℝ) (f : ℝ → Lp E 2 μ)
    (u₀ : (solenoidalLp E 2 μ).toSubmodule) (a b : ℝ) (u : ℝ → SolenoidalW1p E 2 μ) : Prop where
  /-- A weak solution lies in `L²(a, b; H¹_σ(E))`. -/
  memLp : MemLp u 2 (volume.restrict (Ioo a b))
  /-- A weak solution lies in `L^∞(a, b; L²(E; E))`. -/
  memLp_top : MemLp (fun t ↦ (toLpL E 2 μ (u t) : Lp E 2 μ)) ∞ (volume.restrict (Ioo a b))
  /-- For every solenoidal test field `φ`, the function `∫ ⟪u, φ⟫` of time has weak derivative
  `∫ ⟪f, φ⟫ - ν ∫ ⟪∇u, ∇φ⟫ + ∫ ⟪u, (u·∇)φ⟫` on `(a, b)`. -/
  hasWeakLineDerivOn (φ : 𝓓((⊤ : Opens E), E)) (hφ : φ ∈ TestFunction.solenoidalSubmodule ⊤) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x, φ x⟫_ℝ ∂μ)
      (fun t ↦ ∫ x, ⟪f t x, φ x⟫_ℝ ∂μ -
        ν * ∫ x, (weakFDerivL E 2 μ (u t) x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) ∂μ +
        ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x,
          fderiv ℝ (φ : E → E) x ((toLpL E 2 μ (u t) : Lp E 2 μ) x)⟫_ℝ ∂μ) 1
  /-- For every solenoidal test field `φ`, `∫ ⟪u t, φ⟫` tends to `∫ ⟪u₀, φ⟫` as `t → a⁺` outside
  a null set. -/
  tendsto (φ : 𝓓((⊤ : Opens E), E)) (hφ : φ ∈ TestFunction.solenoidalSubmodule ⊤) :
    Tendsto (fun t ↦ ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x, φ x⟫_ℝ ∂μ) (𝓝[>] a ⊓ ae volume)
      (𝓝 (∫ x, ⟪(u₀ : Lp E 2 μ) x, φ x⟫_ℝ ∂μ))

/-- **Leray–Hopf solutions of the Navier–Stokes equations**: weak solutions that satisfy the energy
inequality `‖u(t)‖² + 2ν ∫ₐᵗ ‖∇u‖² ≤ ‖u₀‖² + 2 ∫ₐᵗ ⟪f, u⟫` for almost every `t ∈ (a, b)`, with
`L²` norms and inner products in space and the pointwise Hilbert–Schmidt norm of `∇u`.

For `f ∈ L¹(a, b; L²)` such a solution attains its initial value strongly in `L²`
(`TauCeti.IsLerayHopfSolution.tendsto_norm_sub`).

The inequality is required from the initial time `a` only. Leray's definition, as given by Ozanski
and Pooley (Definition 4.5), asks for the strong energy inequality from almost every starting time
`s` to every later time; in dimension three this is not known to follow, so this structure is the
weaker class. The strong energy inequality is `TauCeti.SatisfiesStrongEnergyInequality`, and
`TauCeti.SatisfiesStrongEnergyInequality.isLerayHopfSolution` is the bridge to this structure. -/
structure IsLerayHopfSolution (ν : ℝ) (f : ℝ → Lp E 2 μ)
    (u₀ : (solenoidalLp E 2 μ).toSubmodule) (a b : ℝ) (u : ℝ → SolenoidalW1p E 2 μ) : Prop
    extends IsNavierStokesWeakSolution ν f u₀ a b u where
  /-- The energy inequality, at almost every time. -/
  energy_le : ∀ᵐ t ∂volume.restrict (Ioo a b),
    ‖toLpL E 2 μ (u t)‖ ^ 2 + 2 * ν * ∫ s in a..t, gradientForm μ (u s) (u s) ≤
      ‖u₀‖ ^ 2 + 2 * ∫ s in a..t, ⟪f s, (toLpL E 2 μ (u s) : Lp E 2 μ)⟫_ℝ

variable {ν a b : ℝ} {f : ℝ → Lp E 2 μ} {u₀ : (solenoidalLp E 2 μ).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 μ}

/-! ### The terms of the weak formulation are integrable in time -/

omit [FiniteDimensional ℝ E] in
/-- **The force term of the weak formulation is integrable in time.** For `f ∈ L¹(ρ; L²)` and
every test field `φ`, the pairing `t ↦ ∫ ⟪f t, φ⟫` is `ρ`-integrable. -/
theorem integrable_integral_inner_of_integrable {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {f : α → Lp E 2 μ} (hf : Integrable f ρ) (φ : 𝓓((⊤ : Opens E), E)) :
    Integrable (fun t ↦ ∫ x, ⟪f t x, φ x⟫_ℝ ∂μ) ρ := by
  simp_rw [← TestFunction.inner_ambientToLp]
  exact ((innerSL ℝ).flip (TestFunction.ambientToLp ℝ 2 μ φ)).integrable_comp hf

/-- **The viscous term of the weak formulation is integrable in time.** Let `u` be a path in
`H¹_σ(E)` that is `ρ`-integrable with values in `L²(E; E)`. Then for every test field `φ` the term
`t ↦ ∫ ⟪∇u t, ∇φ⟫` is `ρ`-integrable. -/
theorem integrable_integral_hilbertSchmidtInner_fderiv {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {u : α → SolenoidalW1p E 2 μ}
    (hu : Integrable (fun t ↦ (toLpL E 2 μ (u t) : Lp E 2 μ)) ρ) (φ : 𝓓((⊤ : Opens E), E)) :
    Integrable (fun t ↦ ∫ x, (weakFDerivL E 2 μ (u t) x).hilbertSchmidtInner
      (fderiv ℝ (φ : E → E) x) ∂μ) ρ := by
  -- Green's formula moves the derivative of `u` onto `φ`, so `u ∈ L¹(ρ; L²)` suffices.
  have hG (w : SolenoidalW1p E 2 μ) :=
    (hasWeakFDerivOn w).integral_hilbertSchmidtInner_fderiv_eq_neg_integral_inner_laplacianCLM φ
  simp_rw [hG]
  exact (integrable_integral_inner_of_integrable hu (LineDeriv.laplacianCLM ℝ E _ φ)).neg

/-- **The convective term of the weak formulation is integrable in time.** Let `u` be a path in
`H¹_σ(E)` that lies in `L²(ρ; L²(E; E))`. Then for every test field `φ` the term
`t ↦ ∫ ⟪u t, (u t·∇)φ⟫` is `ρ`-integrable. -/
theorem integrable_integral_inner_fderiv_apply {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {u : α → SolenoidalW1p E 2 μ}
    (hu : MemLp (fun t ↦ (toLpL E 2 μ (u t) : Lp E 2 μ)) 2 ρ) (φ : 𝓓((⊤ : Opens E), E)) :
    Integrable (fun t ↦ ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x,
      fderiv ℝ (φ : E → E) x ((toLpL E 2 μ (u t) : Lp E 2 μ) x)⟫_ℝ ∂μ) ρ := by
  set M := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL μ ∞ 2 2
    (TestFunction.ambientToLp ℝ ∞ μ (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))
  simp_rw [TestFunction.integral_inner_fderiv_apply_eq_inner_holderL]
  exact memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hu (M.comp_memLp' hu))

namespace IsNavierStokesWeakSolution

/-- A weak solution is essentially bounded in `L²(E; E)`. -/
private theorem exists_ae_norm_le (h : IsNavierStokesWeakSolution ν f u₀ a b u) :
    ∃ C, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖toLpL E 2 μ (u t)‖ ≤ C :=
  ⟨_, (ae_le_lpNorm_exponent_top h.memLp_top).mono fun t ht ↦ by
    rwa [← Submodule.norm_coe]⟩

/-- **The time derivative in the weak formulation is integrable.** If `f ∈ L¹(a, b; L²)`, then for
every test field `φ` the weak derivative of `t ↦ ∫ ⟪u t, φ⟫` is integrable on `(a, b)`. -/
theorem integrableOn_deriv (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (hf : IntegrableOn f (Ioo a b)) (φ : 𝓓((⊤ : Opens E), E)) :
    IntegrableOn (fun t ↦ ∫ x, ⟪f t x, φ x⟫_ℝ ∂μ -
        ν * ∫ x, (weakFDerivL E 2 μ (u t) x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) ∂μ +
        ∫ x, ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x,
          fderiv ℝ (φ : E → E) x ((toLpL E 2 μ (u t) : Lp E 2 μ) x)⟫_ℝ ∂μ) (Ioo a b) := by
  exact ((integrable_integral_inner_of_integrable hf φ).sub
    ((integrable_integral_hilbertSchmidtInner_fderiv (h.memLp_top.integrable le_top) φ).const_mul
      ν)).add (integrable_integral_inner_fderiv_apply (h.memLp_top.mono_exponent le_top) φ)

/-- **A weak solution is weakly continuous in time.** If `f ∈ L¹(a, b; L²)`, then a weak solution
agrees almost everywhere on `(a, b)` with a function `w` with values in `L²_σ(E)` such that
`t ↦ ⟪w t, g⟫` is continuous on `[a, b]` for every `g ∈ L²(E; E)`, and `w a = u₀`. -/
theorem exists_ae_eq_forall_continuousOn_inner (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (hf : IntegrableOn f (Ioo a b)) :
    ∃ w : ℝ → (solenoidalLp E 2 μ).toSubmodule,
      (∀ g : Lp E 2 μ, ContinuousOn (fun t ↦ ⟪(w t : Lp E 2 μ), g⟫_ℝ) (Icc a b)) ∧
      (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧ w a = u₀ := by
  rcases le_or_gt b a with hba | hab
  · -- On an empty interval, the constant `u₀` will do.
    refine ⟨fun _ ↦ u₀, fun g ↦ continuousOn_const, ?_, rfl⟩
    simp [Ioo_eq_empty_of_le hba, EventuallyEq]
  -- The classes of the solenoidal test fields are dense in `L²_σ(E)`.
  let ι (φ : TestFunction.solenoidalSubmodule (⊤ : Opens E)) : (solenoidalLp E 2 μ).toSubmodule :=
    ⟨TestFunction.ambientToLp ℝ (2 : ℝ≥0∞) μ (φ : 𝓓((⊤ : Opens E), E)),
      ambientToLp_mem_solenoidalLp_iff.2 φ.property⟩
  have hD : Dense (range ι) := by
    refine Topology.IsInducing.subtypeVal.dense_iff.2 fun g ↦ ?_
    have hg : (g : Lp E 2 μ) ∈ ((TestFunction.solenoidalSubmodule (⊤ : Opens E)).map
        (TestFunction.ambientToLp ℝ (2 : ℝ≥0∞) μ).toLinearMap).topologicalClosure := by
      rw [topologicalClosure_map_solenoidalSubmodule (p := 2) (by norm_num) ENNReal.ofNat_ne_top]
      exact g.property
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hg
    refine closure_mono ?_ hg
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨_, ⟨⟨φ, hφ⟩, rfl⟩, rfl⟩
  have hinner (v : (solenoidalLp E 2 μ).toSubmodule)
      (φ : TestFunction.solenoidalSubmodule (⊤ : Opens E)) :
      ⟪v, ι φ⟫_ℝ = ∫ x, ⟪(v : Lp E 2 μ) x, (φ : 𝓓((⊤ : Opens E), E)) x⟫_ℝ ∂μ := by
    rw [Submodule.coe_inner, TestFunction.inner_ambientToLp]
  -- Each pairing with a test field has a continuous representative.
  obtain ⟨C, hC⟩ := h.exists_ae_norm_le
  have hG : ∀ d ∈ range ι, ∃ G : ℝ → ℝ, ContinuousOn G (Icc a b) ∧
      (fun t ↦ ⟪toLpL E 2 μ (u t), d⟫_ℝ) =ᵐ[volume.restrict (Ioo a b)] G := by
    rintro _ ⟨φ, rfl⟩
    obtain ⟨G, hGc, hGae⟩ := (h.hasWeakLineDerivOn φ φ.property).exists_continuousOn_ae_eq
      (h.integrableOn_deriv hf φ)
    refine ⟨G, hGc, hGae.mono fun t ht ↦ ?_⟩
    beta_reduce at ht ⊢
    rw [hinner, ht]
  -- `L²_σ(E)` is separable, as a subspace of the separable space `L²(E; E)`.
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨w, hwc, hwu, -⟩ := TauCeti.exists_ae_eq_forall_continuousOn_inner hab hD hC hG
  refine ⟨w, fun g ↦ (hwc (solenoidalProjection μ g)).congr fun t _ ↦ ?_, hwu, ?_⟩
  · simp only [solenoidalProjection_def, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  -- The initial value: both `⟪w a, ι φ⟫` and `⟪u₀, ι φ⟫` are the essential limit at `a⁺`.
  refine (hD.eq_of_inner_left ℝ ?_)
  rintro _ ⟨φ, rfl⟩
  have hne : (𝓝[>] a ⊓ ae volume).NeBot :=
    isOpen_Ioi.neBot_nhdsWithin_inf_ae (by rw [closure_Ioi]; exact mem_Ici.2 le_rfl)
  have hlim : Tendsto (fun t ↦ ⟪w t, ι φ⟫_ℝ) (𝓝[>] a ⊓ ae volume) (𝓝 ⟪w a, ι φ⟫_ℝ) :=
    ((hwc (ι φ) a (left_mem_Icc.2 hab.le)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT hab)).tendsto.mono_left inf_le_left
  have hu₀ := h.tendsto φ φ.property
  rw [← hinner] at hu₀
  refine tendsto_nhds_unique (hlim.congr' ?_) hu₀
  filter_upwards [hwu.filter_mono (nhdsGT_inf_ae_le_ae_restrict_Ioo hab)] with t ht
  rw [← ht, hinner]

/-- **Restriction in time.** A weak solution on `(a, b)` is a weak solution on `(a, b')` for every
`b' ≤ b`. -/
theorem mono (h : IsNavierStokesWeakSolution ν f u₀ a b u) {b' : ℝ} (hb : b' ≤ b) :
    IsNavierStokesWeakSolution ν f u₀ a b' u where
  memLp := h.memLp.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hb) le_rfl)
  memLp_top := h.memLp_top.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hb) le_rfl)
  hasWeakLineDerivOn φ hφ :=
    (h.hasWeakLineDerivOn φ hφ).mono (Ω' := ⟨Ioo a b', isOpen_Ioo⟩) (Ioo_subset_Ioo_right hb)
  tendsto := h.tendsto

/-- **Restriction in time, from a later initial time.** Let `w` be a representative of a weak
solution `u` on `(a, b)` that is weakly continuous on `[a, b]`, as given by
`TauCeti.IsNavierStokesWeakSolution.exists_ae_eq_forall_continuousOn_inner`. Then for every
`s ∈ [a, b)`, `u` is a weak solution on `(s, b)` with initial value `w s`. -/
theorem mono_left (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    {w : ℝ → (solenoidalLp E 2 μ).toSubmodule}
    (hw : ∀ g : Lp E 2 μ, ContinuousOn (fun t ↦ ⟪(w t : Lp E 2 μ), g⟫_ℝ) (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s : ℝ}
    (hs : s ∈ Ico a b) :
    IsNavierStokesWeakSolution ν f (w s) s b u where
  memLp := h.memLp.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hs.1) le_rfl)
  memLp_top := h.memLp_top.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hs.1) le_rfl)
  hasWeakLineDerivOn φ hφ :=
    (h.hasWeakLineDerivOn φ hφ).mono (Ω' := ⟨Ioo s b, isOpen_Ioo⟩) (Ioo_subset_Ioo_left hs.1)
  tendsto φ _ := by
    -- `⟪w t, φ⟫` is continuous at `s` from the right, and equals `∫ ⟪u t, φ⟫` for almost every `t`.
    have hlim := ((hw (TestFunction.ambientToLp ℝ 2 μ φ) s
      (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hs)).tendsto.mono_left
        (inf_le_left (b := ae volume))
    rw [TestFunction.inner_ambientToLp] at hlim
    refine hlim.congr' ?_
    filter_upwards [(hwu.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hs.1)
      le_rfl))).filter_mono (nhdsGT_inf_ae_le_ae_restrict_Ioo hs.2)] with t ht
    rw [← TestFunction.inner_ambientToLp, ← ht]

/-- **Changing a weak solution on a null set of times.** If `a < b`, a function of time equal almost
everywhere on `(a, b)` to a weak solution of the Navier–Stokes equations is a weak solution. -/
theorem congr_ae (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hab : a < b)
    {v : ℝ → SolenoidalW1p E 2 μ} (huv : u =ᵐ[volume.restrict (Ioo a b)] v) :
    IsNavierStokesWeakSolution ν f u₀ a b v where
  memLp := h.memLp.ae_eq huv
  memLp_top := h.memLp_top.ae_eq <| by
    filter_upwards [huv] with t ht
    rw [ht]
  hasWeakLineDerivOn φ hφ := by
    refine ((h.hasWeakLineDerivOn φ hφ).congr_ae ?_).congr_ae_deriv ?_ <;>
    · filter_upwards [huv] with t ht
      simp only [ht]
  tendsto φ hφ := (h.tendsto φ hφ).congr' <| by
    refine EventuallyEq.filter_mono ?_ (nhdsGT_inf_ae_le_ae_restrict_Ioo hab)
    filter_upwards [huv] with t ht
    rw [ht]

/-- **Translation in time.** If `u` is a weak solution on `(a, b)` with force `f` and initial value
`u₀`, then `t ↦ u (t + c)` is a weak solution on `(a - c, b - c)` with force `t ↦ f (t + c)` and
the same initial value. -/
theorem comp_add_right (h : IsNavierStokesWeakSolution ν f u₀ a b u) (c : ℝ) :
    IsNavierStokesWeakSolution ν (fun t ↦ f (t + c)) u₀ (a - c) (b - c) fun t ↦ u (t + c) where
  memLp := h.memLp.comp_measurePreserving (measurePreserving_add_right_restrict_Ioo a b c)
  memLp_top := h.memLp_top.comp_measurePreserving (measurePreserving_add_right_restrict_Ioo a b c)
  hasWeakLineDerivOn φ hφ := (h.hasWeakLineDerivOn φ hφ).comp_add_right
    (V := ⟨Ioo (a - c) (b - c), isOpen_Ioo⟩) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  tendsto φ hφ := (h.tendsto φ hφ).comp (tendsto_add_right_nhdsGT_inf_ae a c)

end IsNavierStokesWeakSolution

/-- **The energy inequality only sees a function of time almost everywhere.** If `u = v` almost
everywhere on `(a, b)` and `a ≤ s`, then the energy inequality on `(s, b)` from time `s` with
initial energy `e` holds for `v` whenever it holds for `u`. -/
theorem ae_energy_le_congr {v : ℝ → SolenoidalW1p E 2 μ} {s e : ℝ} (hs : a ≤ s)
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

namespace IsLerayHopfSolution

/-- **Restriction in time.** A Leray–Hopf solution on `(a, b)` is a Leray–Hopf solution on
`(a, b')` for every `b' ≤ b`. -/
theorem mono (h : IsLerayHopfSolution ν f u₀ a b u) {b' : ℝ} (hb : b' ≤ b) :
    IsLerayHopfSolution ν f u₀ a b' u where
  toIsNavierStokesWeakSolution := h.toIsNavierStokesWeakSolution.mono hb
  energy_le := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hb) h.energy_le

/-- **Changing a Leray–Hopf solution on a null set of times.** If `a < b`, a function of time equal
almost everywhere on `(a, b)` to a Leray–Hopf solution is a Leray–Hopf solution. -/
theorem congr_ae (h : IsLerayHopfSolution ν f u₀ a b u) (hab : a < b)
    {v : ℝ → SolenoidalW1p E 2 μ} (huv : u =ᵐ[volume.restrict (Ioo a b)] v) :
    IsLerayHopfSolution ν f u₀ a b v where
  toIsNavierStokesWeakSolution := h.toIsNavierStokesWeakSolution.congr_ae hab huv
  energy_le := ae_energy_le_congr le_rfl huv h.energy_le

/-- The pairing of the force with a Leray–Hopf solution is integrable in time. -/
private theorem integrableOn_inner (h : IsLerayHopfSolution ν f u₀ a b u)
    (hf : IntegrableOn f (Ioo a b)) :
    IntegrableOn (fun s ↦ ⟪f s, (toLpL E 2 μ (u s) : Lp E 2 μ)⟫_ℝ) (Ioo a b) :=
  memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 (memLp_one_iff_integrable.2 hf)
    h.memLp_top)

/-- The right side of the energy inequality minus the dissipation,
`s ↦ ‖u₀‖² + 2 ∫ₐˢ ⟪f, u⟫ - 2ν ∫ₐˢ ‖∇u‖²`, is continuous on `[a, b]` if `f ∈ L¹(a, b; L²)`. -/
private theorem continuousOn_energy_rhs (h : IsLerayHopfSolution ν f u₀ a b u)
    (hf : IntegrableOn f (Ioo a b)) (hab : a ≤ b) :
    ContinuousOn (fun s ↦ ‖u₀‖ ^ 2 +
      2 * (∫ r in a..s, ⟪f r, (toLpL E 2 μ (u r) : Lp E 2 μ)⟫_ℝ) -
      2 * ν * ∫ r in a..s, gradientForm μ (u r) (u r)) (Icc a b) :=
  (continuousOn_const.add (continuousOn_const.mul
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (h.integrableOn_inner hf) (left_mem_Icc.2 hab)))).sub
    (continuousOn_const.mul
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        h.memLp.integrable_gradientForm_self (left_mem_Icc.2 hab)))

/-- **The energy inequality at every time.** Let `w` be a representative of a Leray–Hopf solution
that is weakly continuous on `[a, b]` with `w a = u₀`, as given by
`TauCeti.IsNavierStokesWeakSolution.exists_ae_eq_forall_continuousOn_inner`. If
`f ∈ L¹(a, b; L²)`, then `‖w t‖² + 2ν ∫ₐᵗ ‖∇u‖² ≤ ‖u₀‖² + 2 ∫ₐᵗ ⟪f, u⟫` for every `t ∈ [a, b]`,
where `‖∇u‖²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal. -/
theorem norm_sq_add_two_mul_integral_le (h : IsLerayHopfSolution ν f u₀ a b u)
    (hf : IntegrableOn f (Ioo a b)) {w : ℝ → (solenoidalLp E 2 μ).toSubmodule}
    (hw : ∀ g : Lp E 2 μ, ContinuousOn (fun t ↦ ⟪(w t : Lp E 2 μ), g⟫_ℝ) (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (hwa : w a = u₀)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + 2 * ν * ∫ s in a..t, gradientForm μ (u s) (u s) ≤
      ‖u₀‖ ^ 2 + 2 * ∫ s in a..t, ⟪f s, (toLpL E 2 μ (u s) : Lp E 2 μ)⟫_ℝ := by
  rcases ht.1.eq_or_lt with rfl | hat
  · simp [hwa]
  have hab : a < b := hat.trans_le ht.2
  -- The right side minus the dissipation, `Φ`, is continuous on `[a, b]`.
  set Φ : ℝ → ℝ := fun s ↦ ‖u₀‖ ^ 2 + 2 * (∫ r in a..s, ⟪f r, (toLpL E 2 μ (u r) : Lp E 2 μ)⟫_ℝ) -
    2 * ν * ∫ r in a..s, gradientForm μ (u r) (u r) with hΦdef
  have hΦ : ContinuousOn Φ (Icc a b) := h.continuousOn_energy_rhs hf hab.le
  -- On a dense set of times, `‖w s‖² ≤ Φ s`.
  set S := {s | s ∈ Ioo a b ∧ ‖w s‖ ^ 2 ≤ Φ s}
  have hS : ∀ᵐ s ∂volume.restrict (Ioo a b), s ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h.energy_le, hwu] with s hs hE hsw
    refine ⟨hs, ?_⟩
    rw [hsw] at hE
    simp only [hΦdef]
    linarith
  have hSI : S ⊆ Icc a b := fun s hs ↦ Ioo_subset_Icc_self hs.1
  have hne : (𝓝[S] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (Icc_subset_closure_of_ae_restrict_Ioo hab hS ht)
  -- Weak lower semicontinuity of the norm: `2 ⟪w s, w t⟫ ≤ ‖w s‖² + ‖w t‖² ≤ Φ s + ‖w t‖²`.
  have hlim₁ : Tendsto (fun s ↦ 2 * ⟪(w s : Lp E 2 μ), (w t : Lp E 2 μ)⟫_ℝ) (𝓝[S] t)
      (𝓝 (2 * ‖w t‖ ^ 2)) := by
    have := ((hw (w t) t ht).mono hSI).tendsto.const_mul 2
    rwa [real_inner_self_eq_norm_sq, Submodule.norm_coe] at this
  have hlim₂ : Tendsto (fun s ↦ Φ s + ‖w t‖ ^ 2) (𝓝[S] t) (𝓝 (Φ t + ‖w t‖ ^ 2)) :=
    ((hΦ t ht).mono hSI).add_const _
  have hle := le_of_tendsto_of_tendsto hlim₁ hlim₂ <| eventually_nhdsWithin_of_forall fun s hs ↦ by
    have h₁ := real_inner_le_norm (w s : Lp E 2 μ) (w t : Lp E 2 μ)
    rw [Submodule.norm_coe, Submodule.norm_coe] at h₁
    nlinarith [two_mul_le_add_sq ‖w s‖ ‖w t‖, hs.2]
  simp only [hΦdef] at hle
  linarith

/-- **Strong attainment of the initial value.** If `f ∈ L¹(a, b; L²)`, then a Leray–Hopf solution
satisfies `‖u t - u₀‖₂ → 0` as `t → a⁺` outside a null set. -/
theorem tendsto_norm_sub (h : IsLerayHopfSolution ν f u₀ a b u) (hab : a < b)
    (hf : IntegrableOn f (Ioo a b)) :
    Tendsto (fun t ↦ ‖(toLpL E 2 μ (u t) : Lp E 2 μ) - u₀‖) (𝓝[>] a ⊓ ae volume) (𝓝 0) := by
  obtain ⟨w, hwc, hwu, hwa⟩ :=
    h.toIsNavierStokesWeakSolution.exists_ae_eq_forall_continuousOn_inner hf
  -- `‖w t - u₀‖² ≤ B t`, where `B` is continuous on `[a, b]` and vanishes at `a`.
  set B : ℝ → ℝ := fun t ↦ (‖u₀‖ ^ 2 +
    2 * (∫ s in a..t, ⟪f s, (toLpL E 2 μ (u s) : Lp E 2 μ)⟫_ℝ) -
    2 * ν * ∫ s in a..t, gradientForm μ (u s) (u s)) -
    2 * ⟪(w t : Lp E 2 μ), (u₀ : Lp E 2 μ)⟫_ℝ + ‖u₀‖ ^ 2 with hBdef
  have hle (t : ℝ) (ht : t ∈ Icc a b) : ‖(w t : Lp E 2 μ) - u₀‖ ^ 2 ≤ B t := by
    have hE := h.norm_sq_add_two_mul_integral_le hf hwc hwu hwa ht
    rw [norm_sub_sq_real, Submodule.norm_coe, Submodule.norm_coe]
    simp only [hBdef]
    linarith
  have hB0 : B a = 0 := by
    simp only [hBdef, intervalIntegral.integral_same, hwa, real_inner_self_eq_norm_sq,
      Submodule.norm_coe]
    ring
  have hB : Tendsto B (𝓝[Icc a b] a) (𝓝 0) := by
    have hc : ContinuousOn B (Icc a b) :=
      ((h.continuousOn_energy_rhs hf hab.le).sub (continuousOn_const.mul (hwc _))).add
        continuousOn_const
    rw [← hB0]
    exact hc a (left_mem_Icc.2 hab.le)
  have hw0 : Tendsto (fun t ↦ ‖(w t : Lp E 2 μ) - u₀‖) (𝓝[Icc a b] a) (𝓝 0) := by
    have h₂ : Tendsto (fun t ↦ ‖(w t : Lp E 2 μ) - u₀‖ ^ 2) (𝓝[Icc a b] a) (𝓝 0) :=
      squeeze_zero' (.of_forall fun _ ↦ by positivity) (eventually_nhdsWithin_of_forall hle) hB
    simpa [Real.sqrt_sq (norm_nonneg _)] using h₂.sqrt
  refine ((hw0.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))).mono_left
    inf_le_left).congr' ?_
  filter_upwards [hwu.filter_mono (nhdsGT_inf_ae_le_ae_restrict_Ioo hab)] with t ht
  rw [← ht]

/-- **The a priori energy bound at every time.** Let `w` be a representative of a Leray–Hopf
solution that is weakly continuous on `[a, b]` with `w a = u₀`, as given by
`TauCeti.IsNavierStokesWeakSolution.exists_ae_eq_forall_continuousOn_inner`. If `ν ≥ 0` and
`f ∈ L¹(a, b; L²)`, then `‖w t‖² + 2ν ∫ₐᵗ ‖∇u‖² ≤ (‖u₀‖ + ∫ₐᵗ ‖f‖)²` for every `t ∈ [a, b]`,
where `‖∇u‖²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal. -/
theorem norm_sq_add_two_mul_integral_le_sq (h : IsLerayHopfSolution ν f u₀ a b u) (hν : 0 ≤ ν)
    (hf : IntegrableOn f (Ioo a b)) {w : ℝ → (solenoidalLp E 2 μ).toSubmodule}
    (hw : ∀ g : Lp E 2 μ, ContinuousOn (fun t ↦ ⟪(w t : Lp E 2 μ), g⟫_ℝ) (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (hwa : w a = u₀)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + 2 * ν * ∫ s in a..t, gradientForm μ (u s) (u s) ≤
      (‖u₀‖ + ∫ s in a..t, ‖f s‖) ^ 2 := by
  subst hwa
  exact norm_sq_add_two_mul_integral_le_sq_of_forall_le hν hf (h.integrableOn_inner hf) hwu ht
    fun s hs ↦ h.norm_sq_add_two_mul_integral_le hf hw hwu rfl (Icc_subset_Icc_right ht.2 hs)

/-- **The a priori bound.** If `ν ≥ 0` and `f ∈ L¹(a, b; L²)`, then a Leray–Hopf solution satisfies
`‖u(t)‖₂ ≤ ‖u₀‖₂ + ∫ₐᵗ ‖f‖₂` for almost every `t ∈ (a, b)`. -/
theorem ae_norm_le_add_integral (h : IsLerayHopfSolution ν f u₀ a b u) (hν : 0 ≤ ν)
    (hf : IntegrableOn f (Ioo a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ‖toLpL E 2 μ (u t)‖ ≤ ‖u₀‖ + ∫ s in a..t, ‖f s‖ := by
  obtain ⟨w, hwc, hwu, hwa⟩ :=
    h.toIsNavierStokesWeakSolution.exists_ae_eq_forall_continuousOn_inner hf
  subst hwa
  filter_upwards [hwu, ae_restrict_mem measurableSet_Ioo] with t hwt ht
  rw [hwt]
  exact norm_le_add_integral_of_forall_le hν hf (h.integrableOn_inner hf) hwu
    (Ioo_subset_Icc_self ht) fun s hs ↦ h.norm_sq_add_two_mul_integral_le hf hwc hwu rfl
      (Icc_subset_Icc_right (Ioo_subset_Icc_self ht).2 hs)

/-- **The a priori bound on the dissipation.** If `ν ≥ 0` and `f ∈ L¹(a, b; L²)`, then a Leray–Hopf
solution satisfies `2ν ∫ₐᵗ ‖∇u‖² ≤ (‖u₀‖₂ + ∫ₐᵗ ‖f‖₂)²` for every `t ∈ [a, b]`, where `‖∇u‖²` is
`TauCeti.SolenoidalW1p.gradientForm` on the diagonal. -/
theorem two_mul_integral_gradientForm_le_sq (h : IsLerayHopfSolution ν f u₀ a b u) (hν : 0 ≤ ν)
    (hf : IntegrableOn f (Ioo a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    2 * ν * ∫ s in a..t, gradientForm μ (u s) (u s) ≤ (‖u₀‖ + ∫ s in a..t, ‖f s‖) ^ 2 := by
  obtain ⟨w, hwc, hwu, hwa⟩ :=
    h.toIsNavierStokesWeakSolution.exists_ae_eq_forall_continuousOn_inner hf
  linarith [h.norm_sq_add_two_mul_integral_le_sq hν hf hwc hwu hwa ht, sq_nonneg ‖w t‖]

end IsLerayHopfSolution

/-! ### The time derivative in the dual of `H¹_σ` -/

section Volume

variable {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)} {U : ℝ → Lp E 4 (volume : Measure E)}

/-- **The convective term is a divergence.** In dimension `d ∈ {2, 3, 4}`, the convective term
`B(u, v) = ℙ (u · ∇) v` on `H¹_σ(E)` is the functional `div (v ⊗ u)`, that is
`w ↦ -∫ ⟪v ⊗ u, ∇w⟫`, where `(v ⊗ u)(x) h = ⟪u(x), h⟫ v(x)` is formed in `L⁴`. -/
theorem SolenoidalW1p.convectiveFormL_apply_apply_eq_divergenceL (hd : finrank ℝ E ∈ Icc 2 4)
    (u v : SolenoidalW1p E 2 (volume : Measure E)) :
    convectiveFormL hd u v = divergenceL volume
      (tensorLpL 2 (WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume v))
        (WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume u))) := by
  ext w
  rw [convectiveFormL_apply_apply_eq_neg, convectiveFormL_apply_apply_apply,
    divergenceL_apply_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tensorLpL (p := 2) (WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume v))
      (WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume u)),
    WeakDerivStep.coeFn_toLpFourL hd (subtypeₗᵢ E 2 volume v),
    WeakDerivStep.coeFn_toLpFourL hd (subtypeₗᵢ E 2 volume u)] with x h₁ h₂ h₃
  rw [h₁, hilbertSchmidtInner_rankOne_left, h₂, h₃, real_inner_comm]
  simp [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL]

namespace IsNavierStokesWeakSolution

/-- **The convective term of a weak solution is integrable in time**: in dimension
`d ∈ {2, 3, 4}`, the convective term `B(u, u) = ℙ (u · ∇) u` of a weak solution lies in
`L^{4/d}(a, b; (H¹_σ)*)`. The exponent is `2` for `d = 2` and `4 / 3` for `d = 3`. -/
theorem memLp_convectiveFormL (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) :
    MemLp (fun t ↦ convectiveFormL hd (u t) (u t)) (4 / finrank ℝ E)
      (volume.restrict (Ioo a b)) :=
  have hu := h.memLp.aestronglyMeasurable
  have hU := (weakFDerivL E 2 volume).comp_memLp' h.memLp
  memLp_convectiveFormL_comp hd hu hu h.memLp_top hU h.memLp_top hU

/-- **Weak solutions lie in `L^{8/d}(a, b; L⁴)`.** In dimension `d ∈ {2, 3, 4}`, Ladyzhenskaya's
inequality puts a weak solution in `L^{8/d}(a, b; L⁴)`, that is in `L⁴(a, b; L⁴)` for `d = 2` and
in `L^{8/3}(a, b; L⁴)` for `d = 3`: so does every `L⁴` path `U` that agrees with `u` almost
everywhere in space at almost every time. -/
theorem memLp_eight_div_finrank (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t) :
    MemLp U (8 / finrank ℝ E) (volume.restrict (Ioo a b)) := by
  have hu : AEStronglyMeasurable (fun t ↦ subtypeₗᵢ E 2 volume (u t))
      (volume.restrict (Ioo a b)) :=
    (subtypeₗᵢ E 2 volume).continuous.comp_aestronglyMeasurable h.memLp.aestronglyMeasurable
  refine (WeakDerivStep.memLp_toLpFourL_comp hd hu ?_ ?_).ae_eq
    (huU.mono fun t ht ↦ Lp.ext ((coeFn_toLpL_ae_eq_toLpFourL hd (u t)).symm.trans ht))
  · exact memLp_prev_subtypeₗᵢ_comp h.memLp.aestronglyMeasurable h.memLp_top
  · exact memLp_weakFDeriv_subtypeₗᵢ_comp h.memLp.aestronglyMeasurable
      ((weakFDerivL E 2 volume).comp_memLp' h.memLp)

/-- **Weak solutions in the plane lie in `L⁴(a, b; L⁴)`**, by Ladyzhenskaya's inequality: so does
every `L⁴` path `U` that agrees with `u` almost everywhere in space at almost every time. -/
theorem memLp_four_of_finrank_eq_two (hd : finrank ℝ E = 2)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t) :
    MemLp U 4 (volume.restrict (Ioo a b)) := by
  have h₈ := h.memLp_eight_div_finrank (by rw [hd]; norm_num) huU
  have h₈₂ : (8 : ℝ≥0∞) / 2 = 4 :=
    ((ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).2 (by norm_num)).symm
  rwa [hd, Nat.cast_ofNat, h₈₂] at h₈

/-- For a solenoidal test field `φ`, the pairings of a weak solution in its weak formulation are
the values at the element `v` of `H¹_σ(E)` given by `φ` of the functionals of the Gelfand triple:
`∫ ⟪f, φ⟫ - ν ∫ ⟪∇u, ∇φ⟫ + ∫ ⟪u, (u·∇)φ⟫ = (ℙf - ν A u - B(u, u)) v`. -/
private theorem deriv_eq_apply (hd : finrank ℝ E ∈ Icc 2 4) (g : Lp E 2 (volume : Measure E))
    (w : SolenoidalW1p E 2 (volume : Measure E)) {v : SolenoidalW1p E 2 (volume : Measure E)}
    {φ : 𝓓((⊤ : Opens E), E)} (hv : v.IsTestField φ) :
    ∫ x, ⟪g x, φ x⟫_ℝ ∂volume - ν * ∫ x, (weakFDerivL E 2 volume w x).hilbertSchmidtInner
        (fderiv ℝ (φ : E → E) x) ∂volume +
      ∫ x, ⟪(toLpL E 2 volume w : Lp E 2 (volume : Measure E)) x,
        fderiv ℝ (φ : E → E) x ((toLpL E 2 volume w : Lp E 2 (volume : Measure E)) x)⟫_ℝ ∂volume =
      (-(ν • gradientForm volume) w - convectiveFormL hd w w +
        (toLpL E 2 volume).gelfandDual (solenoidalProjection volume g)) v := by
  have hD := TestFunction.coeFn_ambientToLp_fderivCLM (p := 2) (ν := (volume : Measure E))
    (k := ⊤) le_top φ
  rw [← hv.weakFDerivL_eq] at hD
  have h₁ : gradientForm volume w v = ∫ x, (weakFDerivL E 2 volume w x).hilbertSchmidtInner
      (fderiv ℝ (φ : E → E) x) ∂volume := by
    rw [gradientForm_apply_apply]
    refine integral_congr_ae ?_
    filter_upwards [hD] with x hx
    rw [hx]
  have h₂ : convectiveFormL hd w w v = -∫ x, ⟪(toLpL E 2 volume w : Lp E 2 (volume : Measure E)) x,
      fderiv ℝ (φ : E → E) x ((toLpL E 2 volume w : Lp E 2 (volume : Measure E)) x)⟫_ℝ ∂volume := by
    rw [convectiveFormL_apply_apply_eq_neg, convectiveFormL_apply_apply_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hD] with x hx
    rw [hx, real_inner_comm]
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
  rw [h₁, h₂, gelfandDual_toLpL_solenoidalProjection_apply, hv.toLpL_eq,
    TestFunction.inner_ambientToLp]
  ring

/-- **The time derivative of a weak solution.** In dimension `d ∈ {2, 3, 4}`, if
`f ∈ L¹(a, b; L²)`, then a weak solution `u`, as a function with values in the dual of `H¹_σ(E)`
through the Gelfand triple, has the weak time derivative `ν Δu - B(u, u) + ℙf` on `(a, b)`. Here
`ν Δu` is the functional `-ν A u` of the gradient form `A`, and `B(u, u) = ℙ (u · ∇) u` is
`TauCeti.SolenoidalW1p.convectiveFormL`. -/
theorem hasWeakLineDerivOn_gelfandDual (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b)) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLpL E 2 volume).gelfandDual (toLpL E 2 volume (u t)))
      (fun t ↦ -(ν • gradientForm volume) (u t) - convectiveFormL hd (u t) (u t) +
        (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f t))) 1 := by
  have h4 : (1 : ℝ≥0∞) ≤ 4 / finrank ℝ E := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
    exact_mod_cast hd.2
  -- Test against the elements of `H¹_σ(E)` given by solenoidal test fields, which are dense.
  let S := {v : SolenoidalW1p E 2 (volume : Measure E) |
    ∃ φ ∈ TestFunction.solenoidalSubmodule (⊤ : Opens E), v.IsTestField φ}
  refine hasWeakLineDerivOn_of_forall_clm_comp ?_ ?_
    (fun v : S ↦ apply ℝ ℝ (v : SolenoidalW1p E 2 (volume : Measure E))) (fun y z hyz ↦ ?_) ?_
  · exact IntegrableOn.locallyIntegrableOn
      ((((toLpL E 2 volume).gelfandDual.comp (toLpL E 2 volume)).comp_memLp' h.memLp).integrable
        one_le_two)
  · exact IntegrableOn.locallyIntegrableOn
      (((((ν • gradientForm volume).comp_memLp' h.memLp).integrable one_le_two).neg.sub
        ((h.memLp_convectiveFormL hd).integrable h4)).add
        (((toLpL E 2 volume).gelfandDual.comp (solenoidalProjection volume)).integrable_comp hf))
  · exact DFunLike.coe_injective <| Continuous.ext_on
      (SolenoidalW1p.dense_setOf_exists_mem_solenoidalSubmodule ENNReal.one_lt_two
        ENNReal.ofNat_ne_top)
      y.continuous z.continuous fun v hv ↦ hyz ⟨v, hv⟩
  · rintro ⟨v, φ, hφ, hv⟩
    refine ((h.hasWeakLineDerivOn φ hφ).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
      (.of_forall fun t ↦ deriv_eq_apply hd (f t) (u t) hv)
    rw [apply_apply, gelfandDual_apply, Submodule.coe_inner, hv.toLpL_eq,
      TestFunction.inner_ambientToLp]

/-- **Weak solutions solve the linear Stokes system.** In dimension `d ∈ {2, 3, 4}`, let
`f ∈ L¹(a, b; L²)`. A weak solution `u` of the Navier–Stokes equations on `(a, b)` is a weak
solution of the linear Stokes system `∂ₜu - νΔu + ∇p = f + div F` with the matrix force
`F = -(U ⊗ U)`, for any `L⁴` path `U` that agrees with `u` almost everywhere in space at almost
every time, such as its image under `TauCeti.WeakDerivStep.toLpFourL`. -/
theorem isLinearStokesSolution (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    (huU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t) :
    IsLinearStokesSolution ν f (fun t ↦ -tensorLpL 2 (U t) (U t)) a b u where
  memLp := h.memLp
  hasWeakLineDerivOn v := by
    refine (((h.hasWeakLineDerivOn_gelfandDual hd hf).clm_comp (apply ℝ ℝ v)).congr_ae
      (.of_forall fun t ↦ ?_)).congr_ae_deriv ?_
    · simp only [apply_apply, gelfandDual_apply, Submodule.coe_inner]
    filter_upwards [huU] with t ht
    have ht : U t = WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume (u t)) :=
      Lp.ext (ht.symm.trans (coeFn_toLpL_ae_eq_toLpFourL hd (u t)))
    simp only [apply_apply, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      gelfandDual_toLpL_solenoidalProjection_apply, map_neg, ht,
      convectiveFormL_apply_apply_eq_divergenceL hd]
    ring

/-- **Solutions of the linear Stokes system with the convective force are weak solutions.** In
dimension `d ∈ {2, 3, 4}`, let `a < b` and let `u` be a weak solution on `(a, b)` of the linear
Stokes system `∂ₜu - νΔu + ∇p = f + div F` with the matrix force `F = -(U ⊗ U)`, for an `L⁴` path
`U` that agrees with `u` almost everywhere in space at almost every time. If `u` agrees almost
everywhere on `(a, b)` with a path `w` continuous on `[a, b]` with values in `L²_σ(E)` and
`w a = u₀`, then `u` is a weak solution of the Navier–Stokes equations with initial value `u₀`.
This is the converse of `TauCeti.IsNavierStokesWeakSolution.isLinearStokesSolution`. -/
theorem _root_.TauCeti.IsLinearStokesSolution.isNavierStokesWeakSolution
    (hd : finrank ℝ E ∈ Icc 2 4) (hab : a < b)
    (h : IsLinearStokesSolution ν f (fun t ↦ -tensorLpL 2 (U t) (U t)) a b u)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t)
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule} (hw : ContinuousOn w (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (hw₀ : w a = u₀) :
    IsNavierStokesWeakSolution ν f u₀ a b u where
  memLp := h.memLp
  memLp_top := by
    have hwc : ContinuousOn (fun t ↦ (w t : Lp E 2 (volume : Measure E))) (Icc a b) :=
      continuous_subtypeVal.comp_continuousOn hw
    refine (hwc.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self).ae_eq ?_
    filter_upwards [hwu] with t ht
    rw [ht]
  hasWeakLineDerivOn φ hφ := by
    -- Test against the element `v` of `H¹_σ(E)` given by `φ`.
    obtain ⟨v, hv₁, hv₂⟩ := exists_toLpL_eq_and_weakFDerivL_eq
      (ambientToLp_mem_solenoidalLp_iff.2 hφ)
      (TestFunction.hasWeakFDerivOn_ambientToLp (p := 2) (ν := (volume : Measure E)) (k := ⊤)
        le_top φ)
    have hv : v.IsTestField φ := ⟨hv₁, hv₂⟩
    refine ((h.hasWeakLineDerivOn v).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv ?_
    · dsimp only
      rw [hv.toLpL_eq, TestFunction.inner_ambientToLp]
    filter_upwards [huU] with t ht
    have ht : U t = WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume (u t)) :=
      Lp.ext (ht.symm.trans (coeFn_toLpL_ae_eq_toLpFourL hd (u t)))
    rw [deriv_eq_apply hd (f t) (u t) hv]
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      gelfandDual_toLpL_solenoidalProjection_apply, map_neg, ht,
      convectiveFormL_apply_apply_eq_divergenceL hd]
    ring
  tendsto φ _ := by
    -- `⟪w t, φ⟫` is continuous at `a` from the right, and equals `∫ ⟪u t, φ⟫` for almost every `t`.
    have hc : ContinuousWithinAt (fun t ↦ ⟪(w t : Lp E 2 (volume : Measure E)),
        TestFunction.ambientToLp ℝ 2 volume φ⟫_ℝ) (Icc a b) a :=
      (continuous_subtypeVal.comp_continuousOn hw).inner continuousOn_const a
        (left_mem_Icc.2 hab.le)
    have hlim := (hc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ⟨le_rfl, hab⟩)).tendsto.mono_left
      (inf_le_left (b := ae volume))
    rw [TestFunction.inner_ambientToLp, hw₀] at hlim
    refine hlim.congr' ?_
    filter_upwards [hwu.filter_mono (nhdsGT_inf_ae_le_ae_restrict_Ioo hab)] with t ht
    rw [← TestFunction.inner_ambientToLp, ← ht]

/-- **The time derivative of a weak solution is integrable**: in dimension `d ∈ {2, 3, 4}`, if
`f ∈ L^{4/d}(a, b; L²)`, for instance if `f ∈ L²(a, b; L²)`, then the time derivative
`ν Δu - B(u, u) + ℙf` of a weak solution
(`TauCeti.IsNavierStokesWeakSolution.hasWeakLineDerivOn_gelfandDual`) lies in
`L^{4/d}(a, b; (H¹_σ)*)`. The exponent is `2` for `d = 2` and `4 / 3` for `d = 3`. -/
theorem memLp_neg_smul_gradientForm_sub_convectiveFormL_add_gelfandDual
    (hd : finrank ℝ E ∈ Icc 2 4) (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (hf : MemLp f (4 / finrank ℝ E) (volume.restrict (Ioo a b))) :
    MemLp (fun t ↦ -(ν • gradientForm volume) (u t) - convectiveFormL hd (u t) (u t) +
      (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f t))) (4 / finrank ℝ E)
      (volume.restrict (Ioo a b)) := by
  -- On a bounded interval, `L²` is contained in `L^{4/d}`, since `4 / d ≤ 2`, so the viscous term
  -- lies in `L^{4/d}`.
  have h2 : 4 / (finrank ℝ E : ℝ≥0∞) ≤ 2 :=
    ENNReal.div_le_of_le_mul (by have := hd.1; norm_cast; omega)
  exact ((((ν • gradientForm volume).comp_memLp' h.memLp).neg.mono_exponent h2).sub
    (h.memLp_convectiveFormL hd)).add
    (((toLpL E 2 volume).gelfandDual.comp (solenoidalProjection volume)).comp_memLp' hf)

/-- If `f ∈ L¹(a, b; L²)` and the convective term lies in `L²(a, b; (H¹_σ)*)`, the time derivative
of a weak solution is `D + ℙf` with `D ∈ L²(a, b; (H¹_σ)*)` and `ℙf ∈ L¹(a, b; L²)`, as the
Gelfand-triple identities require. -/
private theorem hasWeakLineDerivOn_gelfandDual_and_memLp (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    (hB : MemLp (fun t ↦ convectiveFormL hd (u t) (u t)) 2 (volume.restrict (Ioo a b))) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ (toLpL E 2 volume).gelfandDual (toLpL E 2 volume (u t)))
        (fun t ↦ -(ν • gradientForm volume) (u t) - convectiveFormL hd (u t) (u t) +
          (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f t))) 1 ∧
      MemLp (fun t ↦ -(ν • gradientForm volume) (u t) - convectiveFormL hd (u t) (u t)) 2
        (volume.restrict (Ioo a b)) ∧
      IntegrableOn (fun t ↦ solenoidalProjection (volume : Measure E) (f t)) (Ioo a b) :=
  ⟨h.hasWeakLineDerivOn_gelfandDual hd hf,
    ((ν • gradientForm volume).comp_memLp' h.memLp).neg.sub hB,
    (solenoidalProjection (volume : Measure E)).integrable_comp hf⟩

/-- **Weak solutions with a square integrable convective term are continuous in time.** In
dimension `d ∈ {2, 3, 4}`, if `f ∈ L¹(a, b; L²)` and the convective term `B(u, u)` of a weak
solution lies in `L²(a, b; (H¹_σ)*)`, then the weak solution agrees almost everywhere on `(a, b)`
with a function `w` continuous on `[a, b]` with values in `L²_σ(E)`, and `w a = u₀`. -/
theorem exists_continuousOn_ae_eq_of_memLp_convectiveFormL (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    (hB : MemLp (fun t ↦ convectiveFormL hd (u t) (u t)) 2 (volume.restrict (Ioo a b))) :
    ∃ w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule, ContinuousOn w (Icc a b) ∧
      (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧ w a = u₀ := by
  rcases le_or_gt b a with hba | hab
  · -- On an empty interval, the constant `u₀` will do.
    refine ⟨fun _ ↦ u₀, continuousOn_const, ?_, rfl⟩
    simp [Ioo_eq_empty_of_le hba, EventuallyEq]
  obtain ⟨hD, hD₂, hPf⟩ := h.hasWeakLineDerivOn_gelfandDual_and_memLp hd hf hB
  obtain ⟨w, hw, hwu⟩ := hD.exists_continuousOn_ae_eq_of_gelfandDual_add h.memLp hD₂ hPf
  refine ⟨w, hw, hwu, ?_⟩
  -- The weakly continuous representative takes the value `u₀` at `a`, and agrees with `w` on
  -- `[a, b]`, since both are weakly continuous there and agree almost everywhere.
  obtain ⟨w', hw', hw'u, hw'a⟩ := h.exists_ae_eq_forall_continuousOn_inner hf
  set S := {s | s ∈ Ioo a b ∧ w s = w' s}
  have hS : ∀ᵐ s ∂volume.restrict (Ioo a b), s ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hwu, hw'u] with s hs h₁ h₂
    exact ⟨hs, h₁.symm.trans h₂⟩
  rw [← hw'a]
  refine Subtype.ext (ext_inner_right ℝ fun g ↦ ?_)
  refine Set.EqOn.of_subset_closure (s := S)
    (fun s hs ↦ by simp only [Function.comp_apply, hs.2])
    ((continuous_subtypeVal.comp_continuousOn hw).inner continuousOn_const) (hw' g)
    (fun s hs ↦ Ioo_subset_Icc_self hs.1) (Icc_subset_closure_of_ae_restrict_Ioo hab hS)
    (left_mem_Icc.2 hab.le)

/-- **The energy equality for a square integrable convective term.** In dimension
`d ∈ {2, 3, 4}`, let `f ∈ L¹(a, b; L²)`, let `u` be a weak solution whose convective term `B(u, u)`
lies in `L²(a, b; (H¹_σ)*)`, and let `w` be continuous on `[a, b]` and equal almost everywhere on
`(a, b)` to `u`, as given by
`TauCeti.IsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_memLp_convectiveFormL`. Then for
all `s, t ∈ [a, b]`, `‖w t‖² + 2ν ∫ₛᵗ ‖∇u‖² = ‖w s‖² + 2 ∫ₛᵗ ⟪f, w⟫`, where `‖∇u‖²` is
`TauCeti.SolenoidalW1p.gradientForm` on the diagonal. -/
theorem norm_sq_add_two_mul_integral_eq_of_memLp_convectiveFormL (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    (hB : MemLp (fun t ↦ convectiveFormL hd (u t) (u t)) 2 (volume.restrict (Ioo a b)))
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule} (hw : ContinuousOn w (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + 2 * ν * ∫ r in s..t, gradientForm volume (u r) (u r) =
      ‖w s‖ ^ 2 + 2 * ∫ r in s..t, ⟪f r, (w r : Lp E 2 (volume : Measure E))⟫_ℝ := by
  obtain ⟨hD, hD₂, hPf⟩ := h.hasWeakLineDerivOn_gelfandDual_and_memLp hd hf hB
  have hid := hD.norm_sq_sub_norm_sq_eq_of_gelfandDual_add h.memLp hD₂ hPf hw hwu hs ht
  have hD : IntegrableOn (fun r ↦ -(ν * gradientForm volume (u r) (u r))) (Ioo a b) :=
    (h.memLp.integrable_gradientForm_self.const_mul ν).neg
  have hfw : IntegrableOn (fun r ↦ ⟪f r, (w r : Lp E 2 (volume : Measure E))⟫_ℝ) (Ioo a b) :=
    (innerSL ℝ).integrableOn_of_bilin_of_continuousOn_of_ae_mem hf
      (continuous_subtypeVal.comp_continuousOn hw) isCompact_Icc
      (ae_restrict_of_forall_mem measurableSet_Ioo Ioo_subset_Icc_self)
  -- The convective term drops out: `B(u, u) u = 0`.
  simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul, convectiveFormL_apply_apply_self,
    sub_zero, solenoidalProjection_def,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at hid
  rw [intervalIntegral.integral_add (hD.intervalIntegrable_of_mem_Icc hs ht)
    (hfw.intervalIntegrable_of_mem_Icc hs ht), intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at hid
  linarith

/-- **The energy equality from the initial value.** In dimension `d ∈ {2, 3, 4}`, if
`f ∈ L¹(a, b; L²)` and the convective term `B(u, u)` of a weak solution lies in
`L²(a, b; (H¹_σ)*)`, then for almost every `t ∈ (a, b)`,
`‖u t‖² + 2ν ∫ₐᵗ ‖∇u‖² = ‖u₀‖² + 2 ∫ₐᵗ ⟪f, u⟫`: the energy equality
`TauCeti.IsNavierStokesWeakSolution.norm_sq_add_two_mul_integral_eq_of_memLp_convectiveFormL`
along the continuous representative, which agrees with `u` almost everywhere and equals `u₀` at
`a`. -/
theorem ae_norm_sq_add_two_mul_integral_eq_of_memLp_convectiveFormL (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    (hB : MemLp (fun t ↦ convectiveFormL hd (u t) (u t)) 2 (volume.restrict (Ioo a b))) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖toLpL E 2 volume (u t)‖ ^ 2 + 2 * ν * ∫ s in a..t, gradientForm volume (u s) (u s) =
        ‖u₀‖ ^ 2 + 2 * ∫ s in a..t,
          ⟪f s, (toLpL E 2 volume (u s) : Lp E 2 (volume : Measure E))⟫_ℝ := by
  obtain ⟨w, hw, hwu, hwa⟩ := h.exists_continuousOn_ae_eq_of_memLp_convectiveFormL hd hf hB
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hwu] with t ht hwt
  have hE := h.norm_sq_add_two_mul_integral_eq_of_memLp_convectiveFormL hd hf hB hw hwu
    (left_mem_Icc.2 (ht.1.le.trans ht.2.le)) (Ioo_subset_Icc_self ht)
  -- Along `(a, t)`, the pairing `⟪f, w⟫` is `⟪f, u⟫` almost everywhere.
  have hint : ∫ r in a..t, ⟪f r, (w r : Lp E 2 (volume : Measure E))⟫_ℝ =
      ∫ r in a..t, ⟪f r, (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.1.le]
    exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioo_right ht.2)
      (hwu.mono fun r hr ↦ by simp only [hr])
  rw [hwt, hE, hwa, hint]

/-- **Weak solutions with a square integrable convective term are Leray–Hopf solutions.** In
dimension `d ∈ {2, 3, 4}`, if `f ∈ L¹(a, b; L²)` and the convective term `B(u, u)` of a weak
solution lies in `L²(a, b; (H¹_σ)*)`, then the weak solution satisfies the energy inequality, and
in fact the energy equality
`TauCeti.IsNavierStokesWeakSolution.ae_norm_sq_add_two_mul_integral_eq_of_memLp_convectiveFormL`. -/
theorem isLerayHopfSolution_of_memLp_convectiveFormL (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    (hB : MemLp (fun t ↦ convectiveFormL hd (u t) (u t)) 2 (volume.restrict (Ioo a b))) :
    IsLerayHopfSolution ν f u₀ a b u where
  toIsNavierStokesWeakSolution := h
  energy_le := (h.ae_norm_sq_add_two_mul_integral_eq_of_memLp_convectiveFormL hd hf hB).mono
    fun _ ht ↦ ht.le

/-! ### Dimension two -/

/-- In dimension two the convective term of a weak solution lies in `L²(a, b; (H¹_σ)*)`. -/
private theorem memLp_convectiveFormL_two_of_finrank_eq_two (hd : finrank ℝ E = 2)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) :
    ∃ hd' : finrank ℝ E ∈ Icc 2 4,
      MemLp (fun t ↦ convectiveFormL hd' (u t) (u t)) 2 (volume.restrict (Ioo a b)) := by
  have hd' : finrank ℝ E ∈ Icc 2 4 := by rw [hd]; norm_num
  have h₂ := h.memLp_convectiveFormL hd'
  rw [hd, Nat.cast_ofNat, show (4 : ℝ≥0∞) / 2 = 2 from
    ((ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).2 (by norm_num)).symm] at h₂
  exact ⟨hd', h₂⟩

/-- **Weak solutions in the plane are continuous in time.** In dimension two, if
`f ∈ L¹(a, b; L²)`, then a weak solution agrees almost everywhere on `(a, b)` with a function `w`
continuous on `[a, b]` with values in `L²_σ(E)`, and `w a = u₀`. -/
theorem exists_continuousOn_ae_eq_of_finrank_eq_two (hd : finrank ℝ E = 2)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b)) :
    ∃ w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule, ContinuousOn w (Icc a b) ∧
      (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧ w a = u₀ :=
  have ⟨hd', hB⟩ := h.memLp_convectiveFormL_two_of_finrank_eq_two hd
  h.exists_continuousOn_ae_eq_of_memLp_convectiveFormL hd' hf hB

/-- **The energy equality in the plane.** In dimension two, let `f ∈ L¹(a, b; L²)` and let `w` be
continuous on `[a, b]` and equal almost everywhere on `(a, b)` to a weak solution `u`, as given by
`TauCeti.IsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_finrank_eq_two`. Then for all
`s, t ∈ [a, b]`, `‖w t‖² + 2ν ∫ₛᵗ ‖∇u‖² = ‖w s‖² + 2 ∫ₛᵗ ⟪f, w⟫`, where `‖∇u‖²` is
`TauCeti.SolenoidalW1p.gradientForm` on the diagonal. -/
theorem norm_sq_add_two_mul_integral_eq_of_finrank_eq_two (hd : finrank ℝ E = 2)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule} (hw : ContinuousOn w (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + 2 * ν * ∫ r in s..t, gradientForm volume (u r) (u r) =
      ‖w s‖ ^ 2 + 2 * ∫ r in s..t, ⟪f r, (w r : Lp E 2 (volume : Measure E))⟫_ℝ :=
  have ⟨hd', hB⟩ := h.memLp_convectiveFormL_two_of_finrank_eq_two hd
  h.norm_sq_add_two_mul_integral_eq_of_memLp_convectiveFormL hd' hf hB hw hwu hs ht

/-- **Weak solutions in the plane are Leray–Hopf solutions.** In dimension two, if
`f ∈ L¹(a, b; L²)`, then every weak solution satisfies the energy inequality, and in fact the
energy equality
`TauCeti.IsNavierStokesWeakSolution.norm_sq_add_two_mul_integral_eq_of_finrank_eq_two`. -/
theorem isLerayHopfSolution_of_finrank_eq_two (hd : finrank ℝ E = 2)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b)) :
    IsLerayHopfSolution ν f u₀ a b u :=
  have ⟨hd', hB⟩ := h.memLp_convectiveFormL_two_of_finrank_eq_two hd
  h.isLerayHopfSolution_of_memLp_convectiveFormL hd' hf hB

/-! ### Stability and uniqueness in the plane -/

/-- In dimension two, the difference `u - v` of two weak solutions with the same force
`f ∈ L¹(a, b; L²)` has the weak time derivative `-ν A (u - v) - (B(u, u) - B(v, v))` in the dual of
`H¹_σ(E)`, which lies in `L²(a, b; (H¹_σ)*)`: the forces cancel. -/
private theorem exists_hasWeakLineDerivOn_gelfandDual_sub_of_finrank_eq_two
    (hd : finrank ℝ E = 2) {v₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)} (hu : IsNavierStokesWeakSolution ν f u₀ a b u)
    (hv : IsNavierStokesWeakSolution ν f v₀ a b v) (hf : IntegrableOn f (Ioo a b)) :
    ∃ hd' : finrank ℝ E ∈ Icc 2 4,
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ (toLpL E 2 volume).gelfandDual (toLpL E 2 volume (u t - v t)))
        (fun t ↦ -(ν • gradientForm volume) (u t - v t) -
          (convectiveFormL hd' (u t) (u t) - convectiveFormL hd' (v t) (v t))) 1 ∧
      MemLp (fun t ↦ -(ν • gradientForm volume) (u t - v t) -
          (convectiveFormL hd' (u t) (u t) - convectiveFormL hd' (v t) (v t))) 2
        (volume.restrict (Ioo a b)) := by
  obtain ⟨hd', hBu⟩ := hu.memLp_convectiveFormL_two_of_finrank_eq_two hd
  obtain ⟨_, hBv⟩ := hv.memLp_convectiveFormL_two_of_finrank_eq_two hd
  obtain ⟨hDu, hDu₂, -⟩ := hu.hasWeakLineDerivOn_gelfandDual_and_memLp hd' hf hBu
  obtain ⟨hDv, hDv₂, -⟩ := hv.hasWeakLineDerivOn_gelfandDual_and_memLp hd' hf hBv
  refine ⟨hd', ((hDu.sub hDv).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
    (.of_forall fun t ↦ ?_), (hDu₂.sub hDv₂).ae_eq (.of_forall fun t ↦ ?_)⟩ <;>
  simp only [Pi.sub_apply, map_sub] <;> abel

/-- The pointwise estimate behind the stability of planar weak solutions: with `z = u - v`,
`2 (-ν A z - (B(u, u) - B(v, v))) z = -2ν ‖∇z‖² - 2 B(z, v) z ≤ (2ν)⁻¹ ‖∇v‖² ‖z‖²`, by
Ladyzhenskaya's inequality `|B(z, v) z| ≤ ‖z‖₂ ‖∇z‖₂ ‖∇v‖₂` and Young's inequality. -/
private theorem two_mul_neg_smul_gradientForm_sub_convectiveFormL_apply_le (hd : finrank ℝ E = 2)
    (hd' : finrank ℝ E ∈ Icc 2 4) (hν : 0 < ν) (u v : SolenoidalW1p E 2 (volume : Measure E)) :
    2 * (-(ν • gradientForm volume) (u - v) -
        (convectiveFormL hd' u u - convectiveFormL hd' v v)) (u - v) ≤
      (2 * ν)⁻¹ * gradientForm volume v v * ‖toLpL E 2 volume (u - v)‖ ^ 2 := by
  obtain ⟨z, rfl⟩ : ∃ z, u = z + v := ⟨u - v, (sub_add_cancel u v).symm⟩
  rw [add_sub_cancel_right]
  -- The convective terms reduce to `B(z, v) z`, since `B(w, z) z = 0` for every `w`.
  have hB : (convectiveFormL hd' (z + v) (z + v) - convectiveFormL hd' v v) z =
      convectiveFormL hd' z v z := by
    simp only [map_add, add_apply, sub_apply, convectiveFormL_apply_apply_self]
    ring
  -- Ladyzhenskaya: `|B(z, v) z| ≤ ‖z‖₂ ‖∇z‖₂ ‖∇v‖₂`.
  set X := ‖toLpL E 2 volume z‖
  set N := ‖weakFDerivL E 2 volume z‖
  set G := ‖weakFDerivL E 2 volume v‖
  have hBle : ‖convectiveFormL hd' z v z‖ ≤ X * N * G := by
    refine (norm_convectiveFormL_apply_apply_apply_le_of_finrank_eq_two hd' z v z hd).trans_eq ?_
    rw [mul_right_comm, Real.mul_self_sqrt (by positivity)]
  -- Young: `2 X N G ≤ 2ν N² + (2ν)⁻¹ G² X²`.
  have hY : 2 * (X * N * G) ≤ 2 * ν * N ^ 2 + (2 * ν)⁻¹ * G ^ 2 * X ^ 2 := by
    have h : 2 * ν * N ^ 2 + (2 * ν)⁻¹ * G ^ 2 * X ^ 2 - 2 * (X * N * G) =
        (2 * ν)⁻¹ * (2 * ν * N - X * G) ^ 2 := by
      field_simp
      ring
    linarith [h, mul_nonneg (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * ν))
      (sq_nonneg (2 * ν * N - X * G))]
  have hN := norm_weakFDerivL_sq_le_gradientForm (μ := volume) z
  have hG := norm_weakFDerivL_sq_le_gradientForm (μ := volume) v
  have hGX : (2 * ν)⁻¹ * G ^ 2 * X ^ 2 ≤ (2 * ν)⁻¹ * gradientForm volume v v * X ^ 2 := by
    gcongr
  simp only [sub_apply, hB, neg_apply, smul_apply, smul_eq_mul]
  nlinarith [neg_abs_le (convectiveFormL hd' z v z), Real.norm_eq_abs (convectiveFormL hd' z v z)]

/-- **Stability of weak solutions in the plane.** In dimension two, let `u` and `v` be weak
solutions with the same force `f ∈ L¹(a, b; L²)` and viscosity `ν > 0`, and let `wᵤ` and `wᵥ` be
continuous on `[a, b]` and equal almost everywhere on `(a, b)` to `u` and `v` in `L²_σ(E)`, as given
by `TauCeti.IsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_finrank_eq_two`. Then for
`a ≤ s ≤ t ≤ b`,
`‖wᵤ t - wᵥ t‖² ≤ ‖wᵤ s - wᵥ s‖² exp ((2ν)⁻¹ ∫ₛᵗ ‖∇v‖²)`,
where `‖∇v‖²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal, the integral of the squared
pointwise Hilbert–Schmidt norm of `∇v`. -/
theorem norm_sub_sq_le_mul_exp_of_finrank_eq_two (hd : finrank ℝ E = 2) (hν : 0 < ν)
    {v₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)} (hu : IsNavierStokesWeakSolution ν f u₀ a b u)
    (hv : IsNavierStokesWeakSolution ν f v₀ a b v) (hf : IntegrableOn f (Ioo a b))
    {wᵤ wᵥ : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hwᵤ : ContinuousOn wᵤ (Icc a b)) (hwᵥ : ContinuousOn wᵥ (Icc a b))
    (huw : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] wᵤ)
    (hvw : (fun t ↦ toLpL E 2 volume (v t)) =ᵐ[volume.restrict (Ioo a b)] wᵥ) {s t : ℝ}
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    ‖wᵤ t - wᵥ t‖ ^ 2 ≤
      ‖wᵤ s - wᵥ s‖ ^ 2 * Real.exp ((2 * ν)⁻¹ * ∫ r in s..t, gradientForm volume (v r) (v r)) := by
  obtain ⟨hd', hD, hD₂⟩ := hu.exists_hasWeakLineDerivOn_gelfandDual_sub_of_finrank_eq_two hd hv hf
  have hz : MemLp (fun r ↦ u r - v r) 2 (volume.restrict (Ioo a b)) := hu.memLp.sub hv.memLp
  have hw : ContinuousOn (fun r ↦ wᵤ r - wᵥ r) (Icc a b) := hwᵤ.sub hwᵥ
  have hzw : (fun r ↦ toLpL E 2 volume (u r - v r)) =ᵐ[volume.restrict (Ioo a b)]
      fun r ↦ wᵤ r - wᵥ r := by
    filter_upwards [huw, hvw] with r hur hvr
    rw [map_sub, hur, hvr]
  have hsb : s ∈ Icc a b := ⟨hs, hst.trans ht⟩
  -- The rate `β = (2ν)⁻¹ ‖∇v‖²` and the energy `y = ‖wᵤ - wᵥ‖²`.
  set β : ℝ → ℝ := fun r ↦ (2 * ν)⁻¹ * gradientForm volume (v r) (v r)
  set y : ℝ → ℝ := fun r ↦ ‖wᵤ r - wᵥ r‖ ^ 2
  have hβ : IntegrableOn β (Icc a b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact hv.memLp.integrable_gradientForm_self.const_mul _
  have hy : ContinuousOn y (Icc a b) := hw.norm.pow 2
  have hβy : IntegrableOn (fun r ↦ β r * y r) (Icc a b) := hβ.mul_continuousOn hy isCompact_Icc
  have hDz : IntegrableOn (fun r ↦ (-(ν • gradientForm volume) (u r - v r) -
      (convectiveFormL hd' (u r) (u r) - convectiveFormL hd' (v r) (v r))) (u r - v r))
      (Ioo a b) := hD₂.integrable_apply hz
  -- The energy identity and the pointwise estimate give `y r ≤ y s + ∫ₛʳ β y` on `[s, b]`.
  have hgr : ∀ r ∈ Icc s b, y r ≤ y s + ∫ q in s..r, β q * y q := by
    intro r hr
    have hrb : r ∈ Icc a b := ⟨hs.trans hr.1, hr.2⟩
    have hE := hD.norm_sq_sub_norm_sq_eq_of_gelfandDual hz hD₂ hw hzw hsb hrb
    have hle : ∫ q in s..r, 2 * (-(ν • gradientForm volume) (u q - v q) -
          (convectiveFormL hd' (u q) (u q) - convectiveFormL hd' (v q) (v q))) (u q - v q) ≤
        ∫ q in s..r, β q * y q := by
      refine intervalIntegral.integral_mono_ae_restrict hr.1
        (IntegrableOn.intervalIntegrable_of_mem_Icc (hDz.const_mul 2) hsb hrb)
        ((hβy.mono_set Ioo_subset_Icc_self).intervalIntegrable_of_mem_Icc hsb hrb) ?_
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs hr.2) hzw] with q hq
      simp only [β, y, ← hq]
      exact two_mul_neg_smul_gradientForm_sub_convectiveFormL_apply_le hd hd' hν (u q) (v q)
    rw [intervalIntegral.integral_const_mul] at hle
    simp only [y]
    linarith
  -- Grönwall's inequality on `[s, b]`.
  have h := le_mul_exp_integral_of_le_add_integral_mul (hβ.mono_set (Icc_subset_Icc_left hs))
    (ae_restrict_of_forall_mem measurableSet_Icc fun r _ ↦
      mul_nonneg (inv_nonneg.2 (by positivity)) (gradientForm_self_nonneg _))
    (hβy.mono_set (Icc_subset_Icc_left hs))
    (ae_restrict_of_forall_mem measurableSet_Icc hgr) ⟨hst, ht⟩ (hgr t ⟨hst, ht⟩)
  rwa [intervalIntegral.integral_const_mul] at h

/-- **Stability of weak solutions in the plane, from the initial values.** In dimension two, let
`u` and `v` be weak solutions with viscosity `ν > 0`, the same force `f ∈ L¹(a, b; L²)` and initial
values `u₀` and `v₀`. Then for almost every `t ∈ (a, b)`,
`‖u t - v t‖² ≤ ‖u₀ - v₀‖² exp ((2ν)⁻¹ ∫ₐᵗ ‖∇v‖²)`
in `L²`, where `‖∇v‖²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal, the integral of the
squared pointwise Hilbert–Schmidt norm of `∇v`. -/
theorem ae_norm_sub_sq_le_mul_exp_of_finrank_eq_two (hd : finrank ℝ E = 2) (hν : 0 < ν)
    {v₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)} (hu : IsNavierStokesWeakSolution ν f u₀ a b u)
    (hv : IsNavierStokesWeakSolution ν f v₀ a b v) (hf : IntegrableOn f (Ioo a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ‖toLpL E 2 volume (u t) - toLpL E 2 volume (v t)‖ ^ 2 ≤
      ‖u₀ - v₀‖ ^ 2 * Real.exp ((2 * ν)⁻¹ * ∫ r in a..t, gradientForm volume (v r) (v r)) := by
  obtain ⟨wᵤ, hwᵤ, huw, hwᵤa⟩ := hu.exists_continuousOn_ae_eq_of_finrank_eq_two hd hf
  obtain ⟨wᵥ, hwᵥ, hvw, hwᵥa⟩ := hv.exists_continuousOn_ae_eq_of_finrank_eq_two hd hf
  filter_upwards [ae_restrict_mem measurableSet_Ioo, huw, hvw] with t ht hut hvt
  rw [hut, hvt, ← hwᵤa, ← hwᵥa]
  exact hu.norm_sub_sq_le_mul_exp_of_finrank_eq_two hd hν hv hf hwᵤ hwᵥ huw hvw le_rfl ht.1.le
    ht.2.le

/-- **Uniqueness of weak solutions in the plane.** In dimension two, two weak solutions with
viscosity `ν > 0`, the same force `f ∈ L¹(a, b; L²)` and the same initial value agree almost
everywhere on `(a, b)`. -/
theorem ae_eq_of_finrank_eq_two (hd : finrank ℝ E = 2) (hν : 0 < ν)
    {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)} (hu : IsNavierStokesWeakSolution ν f u₀ a b u)
    (hv : IsNavierStokesWeakSolution ν f u₀ a b v) (hf : IntegrableOn f (Ioo a b)) :
    u =ᵐ[volume.restrict (Ioo a b)] v := by
  filter_upwards [hu.ae_norm_sub_sq_le_mul_exp_of_finrank_eq_two hd hν hv hf] with t ht
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_mul] at ht
  exact toLpL_injective (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm ht (sq_nonneg _)))))

/-! ### The Prodi–Serrin class -/

section ProdiSerrin

open scoped NNReal

variable {r : ℝ≥0∞} [Fact (1 ≤ r)] {q : ℝ≥0} {v : ℝ → Lp E r (volume : Measure E)}

/-- **The convective term in the Prodi–Serrin class.** In dimension `d ∈ {2, 3, 4}`, let
`d < r ≤ ∞` and `2 / q + d / r = 1`. If a weak solution agrees almost everywhere on `(a, b)` with a
function `v ∈ L^q(a, b; Lʳ)`, then its convective term `B(u, u)` lies in `L²(a, b; (H¹_σ)*)`, not
only in `L^{4/d}(a, b; (H¹_σ)*)` as in
`TauCeti.IsNavierStokesWeakSolution.memLp_convectiveFormL`. -/
theorem memLp_convectiveFormL_two_of_memLp (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hr : (finrank ℝ E : ℝ≥0∞) < r)
    (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) (hv : MemLp v q (volume.restrict (Ioo a b)))
    (huv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] v t) :
    MemLp (fun t ↦ convectiveFormL hd (u t) (u t)) 2 (volume.restrict (Ioo a b)) :=
  memLp_convectiveFormL_comp_of_memLp hd hr hqr h.memLp.aestronglyMeasurable h.memLp_top
    ((weakFDerivL E 2 volume).comp_memLp' h.memLp) hv huv

/-- **Weak solutions in the Prodi–Serrin class are continuous in time.** In dimension
`d ∈ {2, 3, 4}`, let `d < r ≤ ∞` and `2 / q + d / r = 1`, and let `f ∈ L¹(a, b; L²)`. A weak
solution that agrees almost everywhere on `(a, b)` with a function `v ∈ L^q(a, b; Lʳ)` agrees almost
everywhere on `(a, b)` with a function `w` continuous on `[a, b]` with values in `L²_σ(E)`, and
`w a = u₀`. -/
theorem exists_continuousOn_ae_eq_of_memLp (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1)
    (hv : MemLp v q (volume.restrict (Ioo a b)))
    (huv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] v t) :
    ∃ w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule, ContinuousOn w (Icc a b) ∧
      (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧ w a = u₀ :=
  h.exists_continuousOn_ae_eq_of_memLp_convectiveFormL hd hf
    (h.memLp_convectiveFormL_two_of_memLp hd hr hqr hv huv)

/-- **The energy equality in the Prodi–Serrin class.** In dimension `d ∈ {2, 3, 4}`, let
`d < r ≤ ∞` and `2 / q + d / r = 1`, and let `f ∈ L¹(a, b; L²)`. Let `u` be a weak solution that
agrees almost everywhere on `(a, b)` with a function `v ∈ L^q(a, b; Lʳ)`, and let `w` be continuous
on `[a, b]` and equal almost everywhere on `(a, b)` to `u`, as given by
`TauCeti.IsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_memLp`. Then for all
`s, t ∈ [a, b]`, `‖w t‖² + 2ν ∫ₛᵗ ‖∇u‖² = ‖w s‖² + 2 ∫ₛᵗ ⟪f, w⟫`, where `‖∇u‖²` is
`TauCeti.SolenoidalW1p.gradientForm` on the diagonal. -/
theorem norm_sq_add_two_mul_integral_eq_of_memLp (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1)
    (hv : MemLp v q (volume.restrict (Ioo a b)))
    (huv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] v t)
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule} (hw : ContinuousOn w (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + 2 * ν * ∫ r in s..t, gradientForm volume (u r) (u r) =
      ‖w s‖ ^ 2 + 2 * ∫ r in s..t, ⟪f r, (w r : Lp E 2 (volume : Measure E))⟫_ℝ :=
  h.norm_sq_add_two_mul_integral_eq_of_memLp_convectiveFormL hd hf
    (h.memLp_convectiveFormL_two_of_memLp hd hr hqr hv huv) hw hwu hs ht

/-- **Weak solutions in the Prodi–Serrin class are Leray–Hopf solutions.** In dimension
`d ∈ {2, 3, 4}`, let `d < r ≤ ∞` and `2 / q + d / r = 1`, and let `f ∈ L¹(a, b; L²)`. A weak
solution that agrees almost everywhere on `(a, b)` with a function `v ∈ L^q(a, b; Lʳ)` satisfies
the energy inequality, and in fact the energy equality
`TauCeti.IsNavierStokesWeakSolution.norm_sq_add_two_mul_integral_eq_of_memLp`. -/
theorem isLerayHopfSolution_of_memLp (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1)
    (hv : MemLp v q (volume.restrict (Ioo a b)))
    (huv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] v t) :
    IsLerayHopfSolution ν f u₀ a b u :=
  h.isLerayHopfSolution_of_memLp_convectiveFormL hd hf
    (h.memLp_convectiveFormL_two_of_memLp hd hr hqr hv huv)

end ProdiSerrin

end IsNavierStokesWeakSolution

end Volume

end TauCeti

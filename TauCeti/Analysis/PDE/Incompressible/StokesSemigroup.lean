/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakLaplacianLp
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Identity
public import TauCeti.Topology.Algebra.Module.ClosedSubmodule
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.PDE.HeatKernel.GradientEnergy
import TauCeti.Analysis.PDE.HeatKernel.SobolevDomain
import TauCeti.Analysis.PDE.Incompressible.Convolution
import TauCeti.Analysis.Semigroups.Rescale
import TauCeti.Analysis.Semigroups.Restrict

/-!
# The Stokes semigroup on the whole space

Let `E` be a finite-dimensional real inner product space, `1 ≤ p < ∞` and `ν ≥ 0` a viscosity. The
heat semigroup on `Lᵖ(E; E)` consists of convolutions with scalar kernels, so it maps the closed
subspace `Lᵖ_σ(E)` of solenoidal fields (`TauCeti.solenoidalLp`) into itself. The **Stokes
semigroup** `S_ν(t) = e^{νtΔ}|_{Lᵖ_σ}` is its restriction, run at speed `ν`. It is a strongly
continuous contraction semigroup. It describes the linear Stokes system `∂ₜu = νΔu - ∇q`,
`div u = 0` without a force, in which no pressure is needed on the whole space: `Δu` is solenoidal
when `u` is.

For `ν > 0` the generator of `S_ν` is `ν` times the Laplacian in the sense of distributions
(`TauCeti.weakLaplacianLp`), on the solenoidal fields `u ∈ Lᵖ` with `Δu ∈ Lᵖ`. For `1 < p < ∞`
these are the solenoidal fields all of whose components lie in `H^{2,p}(E)`; for `p = 2` this is the
space `H²_σ(E)`. Thus, up to sign, the Stokes operator `-ℙΔ` of the whole space is the Laplacian
restricted to solenoidal fields.

On `L²_σ(E)` the Stokes semigroup is self-adjoint. For `ν, t > 0` and `u₀ ∈ L²_σ(E)`,

`‖∇S_ν(t)u₀‖₂ ≤ (2eνt)^{-1/2} ‖u₀‖₂` and `∫₀^∞ ‖∇S_ν(t)u₀‖₂² dt = ‖u₀‖₂² / (2ν)`,

where the second statement needs `E` to have dimension at least one, and `‖∇u‖₂` is the `L²` norm of
the pointwise Hilbert–Schmidt norm of a weak derivative of `u`. A weak derivative of `S_ν(t)u₀` in
`L²` exists by `TauCeti.exists_hasWeakFDerivOn_stokesSemigroup`.

## Main declarations

* `TauCeti.stokesSemigroup E hp ν`: the Stokes semigroup on `Lᵖ_σ(E)`, as a
  `ContractionSemigroup`, and `TauCeti.coe_stokesSemigroup_apply`: `S_ν(t) u = e^{νtΔ} u`. For
  `ν = 0` it is the identity (`TauCeti.stokesSemigroup_zero`).
* `TauCeti.coe_realOperator_stokesSemigroup_apply_eq_heatSemigroup`: in real time,
  `S_ν(t) u = e^{ν t⁺ Δ} u` with `t⁺ = max t 0`.
* `TauCeti.mem_graph_generator_stokesSemigroup_iff`,
  `TauCeti.mem_domain_stokesSemigroup_iff` and `TauCeti.coe_generator_stokesSemigroup_apply`: the
  generator is `νΔ`.
* `TauCeti.mem_domain_stokesSemigroup_iff_forall_memSobolev`: its domain is `H^{2,p}_σ(E)` for
  `1 < p < ∞`.
* `TauCeti.mem_solenoidalLp_of_mem_graph_weakLaplacianLp` and
  `TauCeti.lerayProjection_eq_self_of_mem_graph_weakLaplacianLp`: the Laplacian of a solenoidal
  field is solenoidal, so `ℙΔu = Δu`.
* `TauCeti.isSelfAdjoint_stokesSemigroup`: self-adjointness on `L²_σ(E)`.
* `TauCeti.eLpNorm_hilbertSchmidtNorm_le_of_hasWeakFDerivOn_stokesSemigroup`: the gradient
  estimate.
* `TauCeti.lintegral_eLpNorm_hilbertSchmidtNorm_sq_eq_of_hasWeakFDerivOn_stokesSemigroup`: the
  energy identity.

## References

* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a
  modern review of Sur le mouvement d'un liquide visqueux emplissant l'espace*,
  arXiv:1708.09787, Sections 1 and 2 (the Stokes equations on the whole space).
* C. Wang, *Introduction of the Navier–Stokes equations*, lecture notes, Beijing Normal
  University, 2013 (the Stokes semigroup on the whole space).
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Section II.2.3 (subspace semigroups).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Semigroups Set TemperedDistribution
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The heat flow preserves solenoidality**: the heat semigroup maps `Lᵖ_σ(E)` into itself. -/
theorem heatSemigroup_mem_solenoidalLp (hp : p ≠ ∞) (t : ℝ≥0) {u : Lp E p (volume : Measure E)}
    (hu : u ∈ solenoidalLp E p volume) : heatSemigroup hp t u ∈ solenoidalLp E p volume := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using hu
  rw [heatSemigroup_apply hp ht]
  exact convolutionLp_mem_solenoidalLp hp _ hu

variable (E) in
/-- The **Stokes semigroup** `S_ν(t) = e^{νtΔ}|_{Lᵖ_σ}` with viscosity `ν`: the restriction to the
solenoidal fields `Lᵖ_σ(E)`, `1 ≤ p < ∞`, of the heat semigroup on `Lᵖ(E; E)` run at speed `ν`. -/
def stokesSemigroup (hp : p ≠ ∞) (ν : ℝ≥0) :
    ContractionSemigroup (solenoidalLp E p (volume : Measure E)).toSubmodule :=
  ((heatSemigroup hp).rescale ν).restrict fun t u hu ↦ by
    rw [ClosedSubmodule.mem_toSubmodule_iff] at hu ⊢
    rw [ContractionSemigroup.rescale_apply]
    exact heatSemigroup_mem_solenoidalLp hp _ hu

/-- The Stokes semigroup is the heat flow: `S_ν(t) u = e^{νtΔ} u`. -/
@[simp]
theorem coe_stokesSemigroup_apply (hp : p ≠ ∞) (ν t : ℝ≥0)
    (u : (solenoidalLp E p (volume : Measure E)).toSubmodule) :
    (stokesSemigroup E hp ν t u : Lp E p (volume : Measure E)) = heatSemigroup hp (ν * t) u := by
  rw [stokesSemigroup, ContractionSemigroup.coe_restrict_apply, ContractionSemigroup.rescale_apply]

/-- In real time the Stokes semigroup is the heat flow as well: `S_ν(t) u = e^{νtΔ} u`. -/
@[simp]
theorem coe_realOperator_stokesSemigroup_apply (hp : p ≠ ∞) (ν : ℝ≥0) (t : ℝ)
    (u : (solenoidalLp E p (volume : Measure E)).toSubmodule) :
    ((stokesSemigroup E hp ν).realOperator t u : Lp E p (volume : Measure E)) =
      (heatSemigroup hp).realOperator (ν * t) u := by
  rw [stokesSemigroup, ContractionSemigroup.toStronglyContinuousSemigroup_restrict,
    StronglyContinuousSemigroup.coe_realOperator_restrict_apply,
    ContractionSemigroup.toStronglyContinuousSemigroup_rescale,
    StronglyContinuousSemigroup.realOperator_rescale]

/-- In real time the Stokes semigroup is the heat semigroup at the nonnegative time `ν t⁺`:
`S_ν(t) u = e^{ν t⁺ Δ} u`, where `t⁺ = max t 0`. -/
theorem coe_realOperator_stokesSemigroup_apply_eq_heatSemigroup (hp : p ≠ ∞) (ν : ℝ≥0) (t : ℝ)
    (u : (solenoidalLp E p (volume : Measure E)).toSubmodule) :
    ((stokesSemigroup E hp ν).realOperator t u : Lp E p (volume : Measure E)) =
      heatSemigroup hp (ν * t.toNNReal) u := by
  rw [coe_realOperator_stokesSemigroup_apply, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, Real.toNNReal_mul ν.coe_nonneg,
    Real.toNNReal_coe]

/-- **Without viscosity the Stokes semigroup is the identity:** `S_0(t) = 1`. Its generator is
therefore `0`, on all of `Lᵖ_σ(E)`. -/
@[simp]
theorem stokesSemigroup_zero (hp : p ≠ ∞) :
    stokesSemigroup E hp 0 = ContractionSemigroup.id _ :=
  ContractionSemigroup.ext fun t ↦ ContinuousLinearMap.ext fun u ↦ Subtype.ext <| by
    rw [coe_stokesSemigroup_apply, zero_mul, ContractionSemigroup.id_apply_apply]
    simp

/-! ### The generator -/

/-- **The Laplacian of a solenoidal field is solenoidal.** If `u, w ∈ Lᵖ(E; E)`, `1 ≤ p < ∞`,
satisfy `Δu = w` in the sense of distributions and `u` is solenoidal, then so is `w`. -/
theorem mem_solenoidalLp_of_mem_graph_weakLaplacianLp (hp : p ≠ ∞)
    {u w : Lp E p (volume : Measure E)} (h : (u, w) ∈ (weakLaplacianLp E E p).graph)
    (hu : u ∈ solenoidalLp E p volume) : w ∈ solenoidalLp E p volume := by
  rw [← generator_heatSemigroup_eq_weakLaplacianLp hp] at h
  exact (heatSemigroup hp).mem_of_mem_graph_generator
    (K := (solenoidalLp E p (volume : Measure E)).toSubmodule)
    (fun t _ ↦ heatSemigroup_mem_solenoidalLp hp t) (solenoidalLp E p volume).isClosed h hu

/-- **The Leray projection fixes the Laplacian of a solenoidal field**: if `u ∈ L²_σ(E)` and
`Δu = w ∈ L²` in the sense of distributions, then `ℙ w = w`. So on solenoidal fields the Stokes
operator `-ℙΔ` is `-Δ`. -/
theorem lerayProjection_eq_self_of_mem_graph_weakLaplacianLp {u w : Lp E 2 (volume : Measure E)}
    (h : (u, w) ∈ (weakLaplacianLp E E 2).graph) (hu : u ∈ solenoidalLp E 2 volume) :
    lerayProjection volume w = w :=
  lerayProjection_eq_self_iff.2
    (mem_solenoidalLp_of_mem_graph_weakLaplacianLp ENNReal.ofNat_ne_top h hu)

/-- **The generator of the Stokes semigroup is `νΔ`.** For `ν > 0` and `u, w ∈ Lᵖ_σ(E)`, the
generator sends `u` to `w` if and only if `νΔu = w` in the sense of distributions. -/
theorem mem_graph_generator_stokesSemigroup_iff (hp : p ≠ ∞) {ν : ℝ≥0} (hν : ν ≠ 0)
    {u w : (solenoidalLp E p (volume : Measure E)).toSubmodule} :
    (u, w) ∈ (stokesSemigroup E hp ν).generator.graph ↔
      ((u : Lp E p (volume : Measure E)), (w : Lp E p (volume : Measure E))) ∈
        ((ν : ℝ) • weakLaplacianLp E E p).graph := by
  rw [stokesSemigroup, ContractionSemigroup.toStronglyContinuousSemigroup_restrict,
    StronglyContinuousSemigroup.mem_graph_generator_restrict_iff,
    ContractionSemigroup.toStronglyContinuousSemigroup_rescale,
    StronglyContinuousSemigroup.rescale_generator _ hν, generator_heatSemigroup_eq_weakLaplacianLp]

/-- **The domain of the generator of the Stokes semigroup.** For `ν > 0` it consists of the
solenoidal fields `u ∈ Lᵖ` whose Laplacian in the sense of distributions lies in `Lᵖ`. -/
theorem mem_domain_stokesSemigroup_iff (hp : p ≠ ∞) {ν : ℝ≥0} (hν : ν ≠ 0)
    {u : (solenoidalLp E p (volume : Measure E)).toSubmodule} :
    u ∈ (stokesSemigroup E hp ν).domain ↔
      (u : Lp E p (volume : Measure E)) ∈ (weakLaplacianLp E E p).domain := by
  rw [stokesSemigroup, ContractionSemigroup.toStronglyContinuousSemigroup_restrict,
    StronglyContinuousSemigroup.mem_domain_restrict_iff _ _ (solenoidalLp E p volume).isClosed,
    ContractionSemigroup.toStronglyContinuousSemigroup_rescale,
    StronglyContinuousSemigroup.rescale_domain _ hν,
    ← StronglyContinuousSemigroup.generator_domain, generator_heatSemigroup_eq_weakLaplacianLp]

/-- **The generator of the Stokes semigroup acts as `νΔ`** on its domain, for `ν > 0`. -/
theorem coe_generator_stokesSemigroup_apply (hp : p ≠ ∞) {ν : ℝ≥0} (hν : ν ≠ 0)
    (u : (stokesSemigroup E hp ν).domain) :
    ((stokesSemigroup E hp ν).generator ⟨u, by
        rw [StronglyContinuousSemigroup.generator_domain]; exact u.property⟩ :
          Lp E p (volume : Measure E)) =
      (ν : ℝ) • weakLaplacianLp E E p
        ⟨u, (mem_domain_stokesSemigroup_iff hp hν).1 u.property⟩ := by
  rw [← LinearPMap.smul_apply]
  exact (LinearPMap.image_iff _).2 ((mem_graph_generator_stokesSemigroup_iff hp hν).1
    (LinearPMap.mem_graph _ ⟨(u : (solenoidalLp E p (volume : Measure E)).toSubmodule), _⟩))

/-- **The domain of the generator of the Stokes semigroup is `H^{2,p}_σ(E)`.** For `ν > 0` and
`1 < p < ∞`, a field `u ∈ Lᵖ_σ(E)` lies in the domain if and only if every component `ℓ ∘ u`,
`ℓ ∈ E*`, lies in `H^{2,p}(E)`. For `p = 2` the domain is `H²_σ(E)`. -/
theorem mem_domain_stokesSemigroup_iff_forall_memSobolev (hp₁ : 1 < p) (hp : p ≠ ∞) {ν : ℝ≥0}
    (hν : ν ≠ 0) {u : (solenoidalLp E p (volume : Measure E)).toSubmodule} :
    u ∈ (stokesSemigroup E hp ν).domain ↔ ∀ ℓ : StrongDual ℝ E, MemSobolev 2 p
      (Lp.toTemperedDistribution
        ((Complex.ofRealCLM ∘L ℓ).compLp (u : Lp E p (volume : Measure E)))) := by
  rw [mem_domain_stokesSemigroup_iff hp hν, ← generator_heatSemigroup_eq_weakLaplacianLp hp,
    StronglyContinuousSemigroup.generator_domain,
    mem_domain_heatSemigroup_iff_forall_memSobolev hp₁ hp]

/-! ### Energy estimates on `L²_σ` -/

/-- **The Stokes semigroup is self-adjoint** on `L²_σ(E)`. -/
theorem isSelfAdjoint_stokesSemigroup (ν t : ℝ≥0) :
    IsSelfAdjoint (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν t) := by
  rw [stokesSemigroup, ContractionSemigroup.restrict_apply]
  refine IsSelfAdjoint.restrict ?_ _
  rw [ContractionSemigroup.rescale_apply]
  exact isSelfAdjoint_heatSemigroup (ν * t)

/-- **The weak gradient of the Stokes flow.** For `ν, t > 0` the Stokes flow `S_ν(t) u` of
`u ∈ Lᵖ_σ(E)`, `1 ≤ p < ∞`, has a weak derivative in `Lᵖ` on the whole space. -/
theorem exists_hasWeakFDerivOn_stokesSemigroup (hp : p ≠ ∞) {ν t : ℝ≥0} (hν : ν ≠ 0) (ht : t ≠ 0)
    (u : (solenoidalLp E p (volume : Measure E)).toSubmodule) :
    ∃ D : E → E →L[ℝ] E, MemLp D p volume ∧ HasWeakFDerivOn volume ⊤
      (stokesSemigroup E hp ν t u : Lp E p (volume : Measure E)) D := by
  rw [coe_stokesSemigroup_apply]
  exact exists_hasWeakFDerivOn_heatSemigroup hp (mul_ne_zero hν ht) _

/-- **The gradient estimate for the Stokes semigroup.** For `ν, t > 0` and `u₀ ∈ L²_σ(E)`, every
weak derivative of `S_ν(t)u₀` satisfies `‖∇S_ν(t)u₀‖₂ ≤ (2eνt)^{-1/2} ‖u₀‖₂`, with the pointwise
Hilbert–Schmidt norm. -/
theorem eLpNorm_hilbertSchmidtNorm_le_of_hasWeakFDerivOn_stokesSemigroup {ν t : ℝ≥0} (hν : ν ≠ 0)
    (ht : t ≠ 0) {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    {D : E → E →L[ℝ] E}
    (hD : HasWeakFDerivOn volume ⊤ (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν t u₀ :
      Lp E 2 (volume : Measure E)) D) :
    eLpNorm (fun x ↦ (D x).hilbertSchmidtNorm) 2 volume ≤
      ENNReal.ofReal ((2 * exp 1 * ν * t) ^ (-(1 / 2) : ℝ)) * ‖u₀‖ₑ := by
  rw [coe_stokesSemigroup_apply] at hD
  have h := eLpNorm_hilbertSchmidtNorm_le_of_hasWeakFDerivOn_heatSemigroup (mul_ne_zero hν ht) hD
  rwa [NNReal.coe_mul, ← mul_assoc] at h

/-- **The energy identity of the Stokes semigroup.** Let `ν > 0` and `u₀ ∈ L²_σ(E)`, in dimension
at least one. If `D t` is a weak derivative of `S_ν(t)u₀` for every `t > 0`, then
`∫₀^∞ ‖D t‖₂² dt = ‖u₀‖₂² / (2ν)`, with the pointwise Hilbert–Schmidt norm. -/
theorem lintegral_eLpNorm_hilbertSchmidtNorm_sq_eq_of_hasWeakFDerivOn_stokesSemigroup [Nontrivial E]
    {ν : ℝ≥0} (hν : ν ≠ 0) {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    {D : ℝ → E → E →L[ℝ] E}
    (hD : ∀ t, 0 < t → HasWeakFDerivOn volume ⊤
      ((stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator t u₀ :
        Lp E 2 (volume : Measure E)) (D t)) :
    ∫⁻ t in Ioi 0, eLpNorm (fun x ↦ (D t x).hilbertSchmidtNorm) 2 volume ^ 2 =
      ENNReal.ofReal (2 * ν)⁻¹ * ‖u₀‖ₑ ^ 2 := by
  refine lintegral_eLpNorm_hilbertSchmidtNorm_sq_eq_of_hasWeakFDerivOn_heatSemigroup
    (f := (u₀ : Lp E 2 (volume : Measure E))) (by positivity) fun t ht ↦ ?_
  have h := hD t ht
  rwa [coe_realOperator_stokesSemigroup_apply, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply] at h

end TauCeti

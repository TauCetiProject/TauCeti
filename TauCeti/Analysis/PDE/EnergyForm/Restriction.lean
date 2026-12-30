/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.LowerOrder
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.SmallDrift
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# The energy form under restriction to a smaller domain

Let `U ⊆ Ω` be open sets. Testing the restriction `u|_U ∈ H¹(U)` of `u ∈ H¹(Ω)` against
`v ∈ H¹₀(U)` is the same as testing `u` against the zero extension of `v` to `Ω`: both jets of
the extension vanish off `U`, and on `U` the jets of `u` and `u|_U` agree. Consequently a weak
subsolution or supersolution on `Ω` restricts to one on `U`, and a weak solution of `L u = f` on
`Ω` restricts to a weak solution of `L u = f` on `U`. This lets local estimates for weak
subsolutions and supersolutions be proved on a ball, which has finite measure, without global
integrability hypotheses on `Ω`.

## Main declarations

* `TauCeti.PDE.energyFormH1_restrictL`: `a(u|_U, v) = a(u, v₀)` for `v ∈ H¹₀(U)` with zero
  extension `v₀ ∈ H¹₀(Ω)`.
* `TauCeti.PDE.energyFormH1_extendByZeroL`: `a(u₀, v₀) = a(u, v)` for `u, v ∈ H¹₀(U)` with zero
  extensions `u₀, v₀ ∈ H¹₀(Ω)`.
* `TauCeti.PDE.energyFormH1_extendByZeroL_left`: `a(u₀, w) = a(u, w|_U)` for `u ∈ H¹₀(U)` with
  zero extension `u₀ ∈ H¹₀(Ω)` and any `w ∈ H¹(Ω)`.
* `TauCeti.PDE.isCoercive_energyFormH1L0_of_domain_le`: coercivity passes to smaller domains.
* `TauCeti.PDE.energyFormH1_restrictL_nonpos`: weak subsolutions restrict to weak subsolutions.
* `TauCeti.PDE.energyFormH1_restrictL_nonneg`: weak supersolutions restrict to weak
  supersolutions.
* `TauCeti.PDE.energyFormH1_restrictL_add_setIntegral_flux_nonneg`: the same for weak
  supersolutions of an equation with a flux term `-∂ᵢ(eⁱ u)` inside the divergence.
* `TauCeti.PDE.energyFormH1_restrictL_max_nonneg`: a weak supersolution that is nonnegative on
  `U` restricts to a weak supersolution with the mass coefficient `c` replaced by `max c 0`.
* `TauCeti.PDE.energyFormH1_restrictL_add_const_nonpos`,
  `TauCeti.PDE.energyFormH1_restrictL_add_const_nonneg`: the restriction of a weak subsolution
  or supersolution with no mass term, shifted by a constant, is again one.
* `TauCeti.PDE.energyFormH1_restrictL_add_const_nonneg_of_mul_nonneg`: with a mass term `c`, the
  same for a weak supersolution and a shift `δ` with `c δ ≥ 0`.
* `TauCeti.PDE.energyFormH1_restrictL_add_const_nonneg_mass`: with a mass term, the restriction
  of a nonnegative weak supersolution shifted by `δ > 0` is a weak supersolution of the equation
  with the modified mass coefficient `c u⁺ / (u⁺ + δ)`, still bounded by `|c|`.
* `TauCeti.PDE.aestronglyMeasurable_mass_add_const`, `TauCeti.PDE.norm_mass_add_const_le`: that
  mass coefficient is measurable, and bounded by `|c|`.
* `TauCeti.PDE.exists_energyFormH1_restrictL_add_const_nonneg`: the same shift with the mass
  coefficient packaged existentially, as a measurable coefficient bounded by `|c|`.
* `TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral`: weak solutions restrict to weak solutions.
* `TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral_restrictL`: the same for data in `W^{k,2}(Ω)`,
  restricted with it.
* `TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral_of_eqOn`: the same after replacing the
  principal coefficient by one that agrees with it on the subdomain.
* `TauCeti.PDE.exists_energyFormH1_restrictL_eq_setIntegral`: a weak solution with data in
  `W^{k,2}(Ω)` restricts to a weak solution on an open set between a compactly contained `V` and
  `Ω`, with compact closure in `Ω`.
* `TauCeti.PDE.exists_forcing_restrictL_of_eqOn`: for `b, c ∈ L∞(Ω)`, the restriction of a weak
  solution to a set where the principal coefficient is replaced by an essentially bounded one
  solves the equation without lower-order terms, with an `L²` forcing bounded by
  `‖f‖₂ + ‖b‖_∞ ‖∇u‖₂ + ‖c‖_∞ ‖u‖₂` (`TauCeti.PDE.eLpNorm_sub_inner_gradient_sub_mul_value_le`).
* `TauCeti.PDE.energyFormH1_restrictL_eq_neg_setIntegral_inner`: weak solutions of `L u = div F`
  restrict to weak solutions of the same equation.
* `TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_inner`: weak solutions of
  `L u = f + div F` restrict to weak solutions of the same equation.
* `TauCeti.PDE.setIntegral_sub_setIntegral_inner_le_energyFormH1_restrictL`: weak supersolutions
  of `L u ≥ f + div F` restrict to weak supersolutions of the same inequality.
* `TestFunction.setIntegral_mul_monoCLM`, `TestFunction.setIntegral_inner_gradient_monoCLM`: for a
  test function `φ` on `B ⊆ Ω`, regarded as one on `Ω`, the data integrals `∫_Ω k φ` and
  `∫_Ω ⟨G, ∇φ⟩` equal those over `B`.
* `TauCeti.PDE.energyFormH1_restrictL_ofTestFunctionₗ`: `a(u|_B, φ) = a(u, φ)` for a test function
  `φ` on `B ⊆ Ω`.
* `TauCeti.PDE.energyFormH1_restrictL_eq_of_forall_testFunction`: if a continuous functional
  `ℓ` on `H¹(B)` agrees with `a(u, ·)` on test functions on `B ⊆ Ω`, then `a(u|_B, v) = ℓ(v)`
  for every `v ∈ H¹₀(B)`.
* `TauCeti.PDE.forall_energyFormH1_restrictL_eq_inner`: if `u` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G`
  weakly on `Ω`, tested against test functions, then on every open `B ⊆ Ω` on which `a` is
  essentially bounded it satisfies `a(u, v) = ⟪G - c, ∇v⟫_{L²(B)}` for every `v ∈ H¹₀(B)` and
  every constant `c` with `G - c ∈ L²(B)`, since constants have zero divergence. This is the
  hypothesis of the energy estimate for the replacement on a ball.
* `TauCeti.PDE.forall_energyFormH1_restrictL_eq_inner_add_inner`: the same for
  `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` with `f ∈ L²(B)`, which gives
  `a(u, v) = ⟪G - c, ∇v⟫_{L²(B)} + ⟪f, v⟫_{L²(B)}`.
* `TauCeti.PDE.energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral`: the
  same equation for the restriction of `u` to `B`, tested against test functions on `B`.
* `energyFormH1_restrictL_extendByZeroL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral`:
  the zero extension of a weak solution `u ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` to an open
  `W ⊇ Ω`, restricted to `W ∩ Ω`, solves the same equation there, tested against test functions.
* `TauCeti.PDE.forall_energyFormH1_restrictL_eq_setIntegral`: if `u` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = f`
  weakly on `Ω`, tested against test functions, then on every open `B ⊆ Ω` on which `a` is
  essentially bounded and `f` is square integrable it satisfies `a(u, v) = ∫_B f v` for every
  `v ∈ H¹₀(B)`, with no integrability of `f` on all of `Ω`.
* `TauCeti.PDE.forall_energyFormH1_restrictL_eq_setIntegral_of_continuousOn`: the same for `a` and
  `f` continuous on `Ω`, on every open `B` with compact closure in `Ω`.
* `TauCeti.PDE.forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner`: the
  same for `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` with `f, G - c ∈ L²(B)` for a constant `c`, in the integral
  form `a(u, v) = ∫_B f v - ∫_B ⟪-(G - c), ∇v⟫`.
* `forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner_of_memLp`, in the
  `TauCeti.PDE` namespace: the same on `B` of finite measure for `f ∈ Lʳ(B)` with
  `r > 2n/(n + 2)`.
* `TauCeti.PDE.forall_energyFormH1_restrictL_eq_of_eqOn`: if `u` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G`
  on `Ω`, tested against test functions, then `u|_B` solves `-∂ᵢ(a'ⁱʲ ∂ⱼu) = -div G` on an open
  `B ⊆ Ω`, tested against test functions, for every `a'` equal to `a` on `B`.
* `TauCeti.PDE.inner_toLp_gradient_ofTestFunctionₗ`: the test-function case,
  `⟪G - c, ∇φ⟫_{L²(B)} = ∫_B ⟨G, ∇φ⟩`.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_of_forall_w1p0`: an equation
  `a(u, v) = ∫_B ⟨G, ∇v⟩` tested against `H¹₀(B)` holds for test functions on `B`.
* `TauCeti.PDE.setIntegral_matrixBilinearForm_eq_of_energyFormH1_eq`: an equation
  `a(u, φ) = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` at a test function `φ`, in the integral form
  `∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ + ∫_Ω ⟨G, ∇φ⟩`.
* `TauCeti.PDE.forall_energyFormH1_restrictL_top_eq_setIntegral`: if `v ∈ H¹(ℝⁿ)` solves `Δv = G`
  weakly, tested against compactly supported smooth functions, and `G = -F` on an open `Ω` with
  `F ∈ L²(Ω)`, then `v|_Ω` solves `-Δv = F` weakly on `Ω`, tested against `H¹₀(Ω)`.
* `TauCeti.PDE.energyFormH1_one_zero_zero_restrictL_eq_restrictL`: the Dirichlet forms of the
  restrictions of two functions whose weak gradients agree almost everywhere on `U` coincide.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega U : Opens (EuclideanSpace ℝ ι)}

/-- The jet field of the zero extension of `v ∈ H¹₀(U)` to `Ω ⊇ U` is the zero extension of the
jet field of `v`. -/
private theorem jetField_extendByZeroL_ae (hU : U ≤ Omega) (v : W1p0 mu U 2) :
    jetField (W1p0.extendByZeroL hU v : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
      (U : Set (EuclideanSpace ℝ ι)).indicator (jetField (v : W1p mu U 2)) := by
  have hUn := U.isOpen.nullMeasurableSet (μ := mu)
  have hUO : (U : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hU
  filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ hUn hUO (W1p.value (v : W1p mu U 2)),
    coeFn_extendByZeroLpₗᵢ ℝ hUn hUO (W1p.gradient (v : W1p mu U 2))] with x hx hy
  rw [jetField_apply, W1p0.value_extendByZeroL, W1p0.gradient_extendByZeroL, hx, hy]
  by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
  · rw [indicator_of_mem hxU, indicator_of_mem hxU, indicator_of_mem hxU, jetField_apply]
  · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, indicator_of_notMem hxU]
    rfl

/-- On `U ⊆ Ω`, the jet field of the restriction `w|_U` of `w ∈ H¹(Ω)` is that of `w`. -/
private theorem jetField_restrictL_ae (hU : U ≤ Omega) (w : W1p mu Omega 2) :
    jetField (W1p.restrictL hU w) =ᵐ[mu.restrict U] jetField w := by
  filter_upwards [W1p.value_restrictL_ae hU w, W1p.gradient_restrictL_ae hU w] with x hx hy
  rw [jetField_apply, jetField_apply, hx, hy]

/-- **The energy form of a restriction.** For open sets `U ⊆ Ω`, `u ∈ H¹(Ω)` and `v ∈ H¹₀(U)`,
the energy form on `U` of the restriction `u|_U` against `v` equals the energy form on `Ω` of `u`
against the zero extension of `v`. -/
theorem energyFormH1_restrictL (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ) (hU : U ≤ Omega)
    (u : W1p mu Omega 2) (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      energyFormH1 a b c u (W1p0.extendByZeroL hU v : W1p mu Omega 2) := by
  have hUm := U.isOpen.measurableSet
  have hUO : (U : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hU
  have hjet := jetField_extendByZeroL_ae (mu := mu) hU v
  have hjetU := jetField_restrictL_ae hU u
  rw [energyFormH1_def, energyFormH1_def]
  calc ∫ x in U, energyIntegrand (a x) (b x) (c x) (jetField (W1p.restrictL hU u) x)
          (jetField (v : W1p mu U 2) x) ∂mu
      = ∫ x in U, energyIntegrand (a x) (b x) (c x) (jetField u x)
          (jetField (v : W1p mu U 2) x) ∂mu :=
        integral_congr_ae (by filter_upwards [hjetU] with x hx; rw [hx])
    _ = ∫ x in Omega, (U : Set (EuclideanSpace ℝ ι)).indicator (fun x => energyIntegrand (a x)
          (b x) (c x) (jetField u x) (jetField (v : W1p mu U 2) x)) x ∂mu := by
        rw [integral_indicator hUm, Measure.restrict_restrict hUm, inter_eq_left.2 hUO]
    _ = ∫ x in Omega, energyIntegrand (a x) (b x) (c x) (jetField u x)
          (jetField (W1p0.extendByZeroL hU v : W1p mu Omega 2) x) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [hjet] with x hx
        by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
        · rw [hx, indicator_of_mem hxU, indicator_of_mem hxU]
        · rw [hx, indicator_of_notMem hxU, indicator_of_notMem hxU, map_zero]

/-- **The energy form of zero extensions.** For open sets `U ⊆ Ω` and `u, v ∈ H¹₀(U)`, the energy
form on `Ω` of the zero-extensions of `u` and `v` equals the energy form of `u` and `v` on `U`. -/
theorem energyFormH1_extendByZeroL (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ) (hU : U ≤ Omega)
    (u v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p0.extendByZeroL hU u : W1p mu Omega 2)
        (W1p0.extendByZeroL hU v : W1p mu Omega 2) =
      energyFormH1 a b c (u : W1p mu U 2) (v : W1p mu U 2) := by
  have h := energyFormH1_restrictL a b c hU (W1p0.extendByZeroL hU u : W1p mu Omega 2) v
  rw [W1p0.restrictL_extendByZeroL] at h
  exact h.symm

/-- **The energy form of a zero extension against an arbitrary function.** For open sets
`U ⊆ Ω`, `u ∈ H¹₀(U)` and `w ∈ H¹(Ω)`, the energy form on `Ω` of the zero extension of `u`
against `w` equals the energy form on `U` of `u` against the restriction `w|_U`: the jet of the
extension vanishes off `U`, and the energy density is linear in it. -/
theorem energyFormH1_extendByZeroL_left (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ) (hU : U ≤ Omega)
    (u : W1p0 mu U 2) (w : W1p mu Omega 2) :
    energyFormH1 a b c (W1p0.extendByZeroL hU u : W1p mu Omega 2) w =
      energyFormH1 a b c (u : W1p mu U 2) (W1p.restrictL hU w) := by
  have hUm := U.isOpen.measurableSet
  have hUO : (U : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hU
  have hjet := jetField_extendByZeroL_ae (mu := mu) hU u
  have hjetU := jetField_restrictL_ae hU w
  rw [energyFormH1_def, energyFormH1_def]
  calc ∫ x in Omega, energyIntegrand (a x) (b x) (c x)
          (jetField (W1p0.extendByZeroL hU u : W1p mu Omega 2) x) (jetField w x) ∂mu
      = ∫ x in Omega, (U : Set (EuclideanSpace ℝ ι)).indicator (fun x => energyIntegrand (a x)
          (b x) (c x) (jetField (u : W1p mu U 2) x) (jetField w x)) x ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [hjet] with x hx
        by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
        · rw [hx, indicator_of_mem hxU, indicator_of_mem hxU]
        · rw [hx, indicator_of_notMem hxU, indicator_of_notMem hxU, map_zero, zero_apply]
    _ = ∫ x in U, energyIntegrand (a x) (b x) (c x) (jetField (u : W1p mu U 2) x)
          (jetField w x) ∂mu := by
        rw [integral_indicator hUm, Measure.restrict_restrict hUm, inter_eq_left.2 hUO]
    _ = ∫ x in U, energyIntegrand (a x) (b x) (c x) (jetField (u : W1p mu U 2) x)
          (jetField (W1p.restrictL hU w) x) ∂mu :=
        integral_congr_ae (by filter_upwards [hjetU] with x hx; rw [hx])

/-- **Coercivity passes to smaller domains.** Zero extension preserves both the Sobolev norm
and the energy, so the same coercivity constant works on every smaller open set. -/
theorem isCoercive_energyFormH1L0_of_domain_le {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hU : U ≤ Omega)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    IsCoercive (energyFormH1L0
      (hcoeff.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hU) le_rfl))) := by
  obtain ⟨C, hC, hbound⟩ := hcoercive
  refine ⟨C, hC, fun u ↦ ?_⟩
  simpa only [W1p0.norm_extendByZeroL, energyFormH1L0_apply, energyFormH1_extendByZeroL]
    using hbound (W1p0.extendByZeroL hU u)

/-- **Weak subsolutions restrict to weak subsolutions.** If `u ∈ H¹(Ω)` satisfies `a(u, v) ≤ 0`
for every nonnegative `v ∈ H¹₀(Ω)`, then for every open `U ⊆ Ω` its restriction `u|_U` satisfies
`a(u|_U, v) ≤ 0` for every nonnegative `v ∈ H¹₀(U)`. -/
theorem energyFormH1_restrictL_nonpos {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0)
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) ≤ 0 := by
  rw [energyFormH1_restrictL]
  exact hu _ (W1p0.ae_nonneg_value_extendByZeroL hU hv)

/-- **Weak supersolutions restrict to weak supersolutions.** If `u ∈ H¹(Ω)` satisfies
`a(u, v) ≥ 0` for every nonnegative `v ∈ H¹₀(Ω)`, then for every open `U ⊆ Ω` its restriction
`u|_U` satisfies `a(u|_U, v) ≥ 0` for every nonnegative `v ∈ H¹₀(U)`. -/
theorem energyFormH1_restrictL_nonneg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) := by
  have hneg := energyFormH1_restrictL_nonpos hU (u := (-1 : ℝ) • u)
    (fun v hv => by rw [energyFormH1_smul_left]; linarith [hu v hv]) v hv
  rw [map_smul, energyFormH1_smul_left] at hneg
  linarith

open scoped InnerProductSpace in
/-- **Weak supersolutions with a flux term restrict.** If `u ∈ H¹(Ω)` is a weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu + eⁱ u) + bⁱ ∂ᵢu + c u ≥ 0` on `Ω`, that is,
`a(u, v) + ∫_Ω u ⟪e, ∇v⟫ ≥ 0` for every nonnegative `v ∈ H¹₀(Ω)`, then for every open `U ⊆ Ω` its
restriction `u|_U` is one on `U`: a nonnegative `v ∈ H¹₀(U)` is tested through its zero extension
to `Ω`. -/
theorem energyFormH1_restrictL_add_setIntegral_flux_nonneg
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b e : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2) +
          ∫ x in Omega, W1p.value u x * ⟪e x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu)
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) +
      ∫ x in U, W1p.value (W1p.restrictL hU u) x *
        ⟪e x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ ∂mu := by
  have hUm : MeasurableSet (U : Set (EuclideanSpace ℝ ι)) := U.isOpen.measurableSet
  have hv₀ : ∀ᵐ x ∂mu.restrict Omega,
      0 ≤ W1p.value (W1p0.extendByZeroL hU v : W1p mu Omega 2) x := by
    filter_upwards [W1p0.value_extendByZeroL_ae hU v,
      ae_restrict_of_ae ((ae_restrict_iff' hUm).1 hv)] with x h1 h2
    rw [h1]
    by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
    · rw [indicator_of_mem hxU]
      exact h2 hxU
    · rw [indicator_of_notMem hxU]
  have hflux : ∫ x in Omega, W1p.value u x *
      ⟪e x, W1p.gradient (W1p0.extendByZeroL hU v : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in U, W1p.value (W1p.restrictL hU u) x *
          ⟪e x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ ∂mu := by
    have h := W1p0.setIntegral_gradient_restrictL_extendByZeroL hU le_rfl v
      (fun x g => W1p.value u x * ⟪e x, g⟫_ℝ) fun x => by rw [inner_zero_right, mul_zero]
    rw [W1p.restrictL_self, inter_eq_right.2 (SetLike.coe_subset_coe.2 hU)] at h
    refine h.trans (integral_congr_ae ?_)
    filter_upwards [W1p.value_restrictL_ae hU u] with x hx
    rw [hx]
  rw [energyFormH1_restrictL a b c hU u v, ← hflux]
  exact hu _ hv₀

/-- **Dropping the negative part of the mass coefficient.** Let `u ∈ H¹(Ω)` be a weak
supersolution, `a(u, v) ≥ 0` for every nonnegative `v ∈ H¹₀(Ω)`, with an essentially bounded
energy density for the principal and drift coefficients and an essentially bounded mass
coefficient `c` on an open `U ⊆ Ω`. If `u ≥ 0` almost everywhere on `U`, then the restriction
`u|_U` is a weak supersolution in `U` of the equation with mass coefficient `c⁺ = max c 0`. -/
theorem energyFormH1_restrictL_max_nonneg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    (hab : MemLp (fun x => energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict U))
    (hc : MemLp c ⊤ (mu.restrict U)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    (hu0 : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value u x)
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ energyFormH1 a b (fun x => max (c x) 0) (W1p.restrictL hU u) (v : W1p mu U 2) := by
  have hc' : MemLp (fun x => max (c x) 0) ⊤ (mu.restrict U) :=
    hc.mono (hc.aestronglyMeasurable.sup aestronglyMeasurable_const) (.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have h := energyFormH1_restrictL_nonneg hU hu v hv
  rw [energyFormH1_eq_energyFormH1_zero_add_setIntegral hab hc] at h
  rw [energyFormH1_eq_energyFormH1_zero_add_setIntegral hab hc']
  have hint {f : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f ⊤ (mu.restrict U)) :
      Integrable (fun x => f x * W1p.value (W1p.restrictL hU u) x *
        W1p.value (v : W1p mu U 2) x) (mu.restrict U) :=
    (show MemLp (fun x => f x * W1p.value (W1p.restrictL hU u) x) 2 (mu.restrict U) from
      hf.fun_mul (Lp.memLp _)).integrable_mul (Lp.memLp _)
  refine h.trans (add_le_add_right (integral_mono_ae (hint hc) (hint hc') ?_) _)
  filter_upwards [W1p.value_restrictL_ae hU u, hu0, hv] with x h1 h2 h3
  rw [h1]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h2) h3

/-- **Shifted weak subsolutions.** If `u ∈ H¹(Ω)` satisfies `a(u, v) ≤ 0` for every nonnegative
`v ∈ H¹₀(Ω)`, for an energy form with no mass term, then for every open `U ⊆ Ω` of finite measure
and every constant `δ`, the shifted restriction `u|_U + δ ∈ H¹(U)` satisfies `a(u|_U + δ, v) ≤ 0`
for every nonnegative `v ∈ H¹₀(U)`. -/
theorem energyFormH1_restrictL_add_const_nonpos {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hU : U ≤ Omega)
    [IsFiniteMeasure (mu.restrict U)] {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b 0 u (v : W1p mu Omega 2) ≤ 0)
    (δ : ℝ) (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    energyFormH1 a b 0 (W1p.restrictL hU u + W1p.const δ) (v : W1p mu U 2) ≤ 0 := by
  rw [energyFormH1_add_const_left]
  exact energyFormH1_restrictL_nonpos hU hu v hv

/-- **Shifted weak supersolutions.** If `u ∈ H¹(Ω)` satisfies `a(u, v) ≥ 0` for every nonnegative
`v ∈ H¹₀(Ω)`, for an energy form with no mass term, then for every open `U ⊆ Ω` of finite measure
and every constant `δ`, the shifted restriction `u|_U + δ ∈ H¹(U)` satisfies `a(u|_U + δ, v) ≥ 0`
for every nonnegative `v ∈ H¹₀(U)`. -/
theorem energyFormH1_restrictL_add_const_nonneg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hU : U ≤ Omega)
    [IsFiniteMeasure (mu.restrict U)] {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b 0 u (v : W1p mu Omega 2))
    (δ : ℝ) (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ energyFormH1 a b 0 (W1p.restrictL hU u + W1p.const δ) (v : W1p mu U 2) := by
  rw [energyFormH1_add_const_left]
  exact energyFormH1_restrictL_nonneg hU hu v hv

/-- **Shifted weak supersolutions with a mass term.** Let `u ∈ H¹(Ω)` satisfy `a(u, v) ≥ 0` for
every nonnegative `v ∈ H¹₀(Ω)`, for an energy form with drift `b` and mass coefficient `c`, and let
`U ⊆ Ω` be open of finite measure, with an essentially bounded energy density for `a` and `b` and a
bounded `c` on `U`. Then for every constant `δ` with `c δ ≥ 0` almost everywhere on `U`, the
shifted restriction `u|_U + δ ∈ H¹(U)` satisfies `a(u|_U + δ, v) ≥ 0` for every nonnegative
`v ∈ H¹₀(U)`, since `a(u|_U + δ, v) = a(u|_U, v) + ∫_U c δ v`. Without a mass term this is
`TauCeti.PDE.energyFormH1_restrictL_add_const_nonneg`, for every `δ`. -/
theorem energyFormH1_restrictL_add_const_nonneg_of_mul_nonneg
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega) [IsFiniteMeasure (mu.restrict U)]
    (hab : MemLp (fun x => energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict U))
    (hc : MemLp c ⊤ (mu.restrict U)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    {δ : ℝ} (hcδ : ∀ᵐ x ∂mu.restrict U, 0 ≤ c x * δ) (v : W1p0 mu U 2)
    (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ energyFormH1 a b c (W1p.restrictL hU u + W1p.const δ) (v : W1p mu U 2) := by
  rw [energyFormH1_add_const_left_eq_add_setIntegral hab hc]
  refine add_nonneg (energyFormH1_restrictL_nonneg hU hu v hv) (integral_nonneg_of_ae ?_)
  filter_upwards [hcδ, hv] with x hxc hx
  exact mul_nonneg hxc hx

/-- **Shifted nonnegative supersolutions with a mass coefficient.** Let `u` be a weak
supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ 0` on `Ω`, let `U ⊆ Ω` be open of finite measure
with `u ≥ 0` almost everywhere on `U`, and let `δ > 0`. Then `u|_U + δ` is a weak supersolution
on `U` of the equation with the mass coefficient `c u⁺ / (u⁺ + δ)`, whose product with `u + δ` is
`c u`. Unlike `c`, this coefficient depends on `u`, but it is bounded by `|c|`. -/
theorem energyFormH1_restrictL_add_const_nonneg_mass
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    [IsFiniteMeasure (mu.restrict U)] {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    (hu0 : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value u x) {δ : ℝ} (hδ : 0 < δ)
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ energyFormH1 a b (fun x => c x * (max (W1p.value u x) 0 / (max (W1p.value u x) 0 + δ)))
      (W1p.restrictL hU u + W1p.const δ) (v : W1p mu U 2) := by
  refine (energyFormH1_restrictL_nonneg hU hu v hv).trans_eq
    (energyFormH1_add_const_left_eq_of_ae_mul_eq _ _ ?_).symm
  filter_upwards [W1p.value_restrictL_ae hU u, hu0] with x h2 h3
  have hne : W1p.value u x + δ ≠ 0 := by linarith
  rw [h2, max_eq_left h3]
  field_simp

/-- The mass coefficient `c u⁺ / (u⁺ + δ)` of `energyFormH1_restrictL_add_const_nonneg_mass` is
almost everywhere strongly measurable on every open `U ⊆ Ω` when `c` is on `Ω`. -/
theorem aestronglyMeasurable_mass_add_const {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    (u : W1p mu Omega 2) (hc : AEStronglyMeasurable c (mu.restrict Omega)) (δ : ℝ) :
    AEStronglyMeasurable (fun x => c x * (max (W1p.value u x) 0 / (max (W1p.value u x) 0 + δ)))
      (mu.restrict U) := by
  have hum : AEMeasurable (W1p.value u) (mu.restrict Omega) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  exact (hc.mul ((hum.max aemeasurable_const).div ((hum.max aemeasurable_const).add_const δ)
    ).aestronglyMeasurable).mono_measure (Measure.restrict_mono hU le_rfl)

/-- The mass coefficient `c u⁺ / (u⁺ + δ)` of `energyFormH1_restrictL_add_const_nonneg_mass`,
`δ ≥ 0`, is bounded by `|c|` everywhere. -/
theorem norm_mass_add_const_le (c : EuclideanSpace ℝ ι → ℝ) (u : W1p mu Omega 2) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ ι) :
    ‖c x * (max (W1p.value u x) 0 / (max (W1p.value u x) 0 + δ))‖ ≤ ‖c x‖ := by
  have hq : ‖max (W1p.value u x) 0 / (max (W1p.value u x) 0 + δ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [le_max_right (W1p.value u x) 0]) (by positivity)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hq

/-- **Shifted nonnegative weak supersolutions with a mass term.** Let `u ∈ H¹(Ω)` satisfy
`a(u, v) ≥ 0` for every nonnegative `v ∈ H¹₀(Ω)`, for an energy form with drift `b` and a
measurable mass coefficient `c` of either sign, and let `U ⊆ Ω` be open of finite measure with
`u ≥ 0` almost everywhere on `U`. Then for every `δ > 0` the shifted restriction
`u|_U + δ ∈ H¹(U)` is again a weak supersolution on `U`, for the same `a` and `b` and a measurable
mass coefficient `c'` with `|c'| ≤ |c|` everywhere
(`energyFormH1_restrictL_add_const_nonneg_mass` names `c'`). -/
theorem exists_energyFormH1_restrictL_add_const_nonneg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    [IsFiniteMeasure (mu.restrict U)] (hc : AEStronglyMeasurable c (mu.restrict Omega))
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    (hu0 : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value u x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c' : EuclideanSpace ℝ ι → ℝ, AEStronglyMeasurable c' (mu.restrict U) ∧
      (∀ x, ‖c' x‖ ≤ ‖c x‖) ∧ ∀ v : W1p0 mu U 2,
        (∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) →
          0 ≤ energyFormH1 a b c' (W1p.restrictL hU u + W1p.const δ) (v : W1p mu U 2) :=
  ⟨_, aestronglyMeasurable_mass_add_const hU u hc δ, norm_mass_add_const_le c u hδ.le,
    energyFormH1_restrictL_add_const_nonneg_mass hU hu hu0 hδ⟩

/-- **Weak solutions restrict to weak solutions.** If `u ∈ H¹(Ω)` satisfies
`a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`, then for every open `U ⊆ Ω` its restriction `u|_U`
satisfies `a(u|_U, v) = ∫_U f v` for every `v ∈ H¹₀(U)`. -/
theorem energyFormH1_restrictL_eq_setIntegral {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      ∫ x in U, f x * W1p.value (v : W1p mu U 2) x ∂mu := by
  rw [energyFormH1_restrictL, hu, W1p0.value_extendByZeroL]
  exact setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => f x * y) (fun _ => mul_zero _) _

/-- **Weak solutions restrict to weak solutions for a coefficient field agreeing on the
subdomain.** If `u ∈ H¹(Ω)` satisfies `a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)` and `a'` agrees
with `a` on an open `U ⊆ Ω`, then `a'(u|_U, v) = ∫_U f v` for every `v ∈ H¹₀(U)`, where `a'(·, ·)`
is the energy form with principal coefficient `a'` and the same lower-order coefficients. -/
theorem energyFormH1_restrictL_eq_setIntegral_of_eqOn {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    (haa' : EqOn a' a U) {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a' b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      ∫ x in U, f x * W1p.value (v : W1p mu U 2) x ∂mu := by
  rw [energyFormH1_congr_ae (ae_restrict_of_forall_mem U.isOpen.measurableSet haa') .rfl .rfl]
  exact energyFormH1_restrictL_eq_setIntegral hU hu v

/-- Restrict a weak solution to an open subdomain where the principal coefficients agree.
The restricted scalar L² forcing is the restriction of the original forcing, so its norm is at
most the norm of the original forcing. -/
theorem exists_forcing_restrictL_and_norm_le_of_eqOn {W : Opens (EuclideanSpace ℝ ι)}
    {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hW : W ≤ Omega) (haa' : EqOn a' a W)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ f' : Lp ℝ 2 (mu.restrict W), f' =ᵐ[mu.restrict W] f ∧ ‖f'‖ ≤ ‖f‖ ∧
      ∀ v : W1p0 mu W 2, energyFormH1 a' b c (W1p.restrictL hW u) (v : W1p mu W 2) =
        ∫ x in W, f' x * W1p.value (v : W1p mu W 2) x ∂mu := by
  have hWΩ : (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hW
  have hf := Lp.coeFn_restrictOfSubsetL hWΩ f
  refine ⟨Lp.restrictOfSubsetL hWΩ f, hf, ?_, fun v => ?_⟩
  · exact ((Lp.restrictOfSubsetL hWΩ).le_of_opNorm_le (Lp.norm_restrictOfSubsetL_le hWΩ)
      f).trans_eq (one_mul _)
  · rw [energyFormH1_restrictL_eq_setIntegral_of_eqOn hW haa' hu v]
    exact integral_congr_ae (hf.mono fun x hx => congrArg (· * _) hx.symm)

/-- **Weak solutions with Sobolev data restrict to weak solutions.** If `u ∈ H¹(Ω)` satisfies
`a(u, v) = ∫_Ω F v` for every `v ∈ H¹₀(Ω)`, with `F ∈ W^{k,2}(Ω)`, then for every open `U ⊆ Ω`
its restriction `u|_U` satisfies `a(u|_U, v) = ∫_U F|_U v` for every `v ∈ H¹₀(U)`, with the
restricted datum `F|_U ∈ W^{k,2}(U)`. -/
theorem energyFormH1_restrictL_eq_setIntegral_restrictL {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    {k : ℕ} {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      ∫ x in U, Wkp.value k (Wkp.restrictL hU k F) x * W1p.value (v : W1p mu U 2) x ∂mu := by
  rw [energyFormH1_restrictL_eq_setIntegral hU hu v]
  refine integral_congr_ae ?_
  filter_upwards [Wkp.value_restrictL_ae hU k F] with x hx
  rw [hx]

/-- A weak solution restricts to an intermediate open set: for `V` with compact closure inside
`Ω` there is an open `W` with `closure V ⊆ W`, `closure W` compact and contained in `Ω`, on which
the restriction of `u` solves the same equation with the restricted data. -/
theorem exists_energyFormH1_restrictL_eq_setIntegral
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {k : ℕ} {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ (W : Opens (EuclideanSpace ℝ ι)) (hWΩ : W ≤ Omega),
      closure (V : Set (EuclideanSpace ℝ ι)) ⊆ W ∧
      closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega ∧
      IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) ∧
      ∀ v : W1p0 mu W 2, energyFormH1 a b c (W1p.restrictL hWΩ u) (v : W1p mu W 2) =
        ∫ x in W, Wkp.value k (Wkp.restrictL hWΩ k F) x * W1p.value (v : W1p mu W 2) x ∂mu := by
  obtain ⟨W₀, hW₀, hVW₀, hWΩ₀, hWc⟩ :=
    exists_open_between_and_isCompact_closure hV Omega.isOpen hVΩ
  have hWΩ : (⟨W₀, hW₀⟩ : Opens (EuclideanSpace ℝ ι)) ≤ Omega :=
    SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ₀)
  exact ⟨⟨W₀, hW₀⟩, hWΩ, hVW₀, hWΩ₀, hWc, energyFormH1_restrictL_eq_setIntegral_restrictL hWΩ hu⟩

/-- If `a'` agrees with `a` on an open `U ≤ Ω`, is essentially bounded on `U`, `b, c ∈ L∞(Ω)`, and
`u ∈ H¹(Ω)` solves the equation with coefficients `a, b, c` and right-hand side `f`, then the
restriction of `u` to `U` solves the equation with principal part `a'` and no lower-order terms,
with a forcing `g ∈ L²(U)` bounded by

`‖g‖_{L²(U)} ≤ ‖f‖_{L²(U)} + ‖b‖_{L∞(U)} ‖∇u‖_{L²(U)} + ‖c‖_{L∞(U)} ‖u‖_{L²(U)}`.

The forcing is `f - ⟪b, ∇u⟫ - c u`. -/
theorem exists_forcing_restrictL_of_eqOn {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hU : U ≤ Omega) (haa' : EqOn a' a U)
    (ha' : MemLp (fun x => energyIntegrand (a' x) 0 0) ⊤ (mu.restrict U))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ g : Lp ℝ 2 (mu.restrict U), (∀ v : W1p0 mu U 2,
      energyFormH1 a' 0 0 (W1p.restrictL hU u) (v : W1p mu U 2) =
        ∫ x in U, g x * W1p.value (v : W1p mu U 2) x ∂mu) ∧
      ‖g‖ ≤ (eLpNorm f 2 (mu.restrict U)).toReal +
        (eLpNorm b ⊤ (mu.restrict U)).toReal * ‖W1p.gradient (W1p.restrictL hU u)‖ +
        (eLpNorm c ⊤ (mu.restrict U)).toReal * ‖W1p.value (W1p.restrictL hU u)‖ := by
  set uU := W1p.restrictL hU u
  have hle : mu.restrict U ≤ mu.restrict Omega :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hU) le_rfl
  have hbU := hb.mono_measure hle
  have hcU := hc.mono_measure hle
  obtain ⟨f', hf', -, hu₁⟩ := exists_forcing_restrictL_and_norm_le_of_eqOn hU haa' hu
  obtain ⟨g, hg, hgle⟩ := exists_forcing_energyFormH1_principal_eq ha' hbU hcU hu₁
  exact ⟨g, hg, hgle.trans_eq (by rw [Lp.norm_def, eLpNorm_congr_ae hf'])⟩

open scoped InnerProductSpace in
/-- **Weak solutions with a datum in divergence form restrict to weak solutions.** If
`u ∈ H¹(Ω)` satisfies `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`, that is, `u` solves
`L u = div F` weakly, then for every open `U ⊆ Ω` its restriction `u|_U` satisfies
`a(u|_U, v) = -∫_U ⟪F, ∇v⟫` for every `v ∈ H¹₀(U)`. -/
theorem energyFormH1_restrictL_eq_neg_setIntegral_inner {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    {u : W1p mu Omega 2} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      -∫ x in U, ⟪F x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ ∂mu := by
  rw [energyFormH1_restrictL, hu, W1p0.gradient_extendByZeroL, neg_inj]
  exact setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => ⟪F x, y⟫_ℝ) (fun _ => inner_zero_right _) _

open scoped InnerProductSpace in
/-- **Weak solutions with a datum `f + div F` restrict to weak solutions.** If `u ∈ H¹(Ω)`
satisfies `a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`, that is, `u` solves
`L u = f + div F` weakly, then for every open `U ⊆ Ω` its restriction `u|_U` satisfies
`a(u|_U, v) = ∫_U f v - ∫_U ⟪F, ∇v⟫` for every `v ∈ H¹₀(U)`. -/
theorem energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_inner
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega) {u : W1p mu Omega 2}
    {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
        ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      ∫ x in U, f x * W1p.value (v : W1p mu U 2) x ∂mu -
        ∫ x in U, ⟪F x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ ∂mu := by
  rw [energyFormH1_restrictL, hu, W1p0.value_extendByZeroL, W1p0.gradient_extendByZeroL,
    setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => f x * y) (fun _ => mul_zero _),
    setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => ⟪F x, y⟫_ℝ) (fun _ => inner_zero_right _)]

open scoped InnerProductSpace in
/-- **Weak supersolutions with a datum `f + div F` restrict to weak supersolutions.** If
`u ∈ H¹(Ω)` satisfies `∫_Ω f v - ∫_Ω ⟪F, ∇v⟫ ≤ a(u, v)` for every nonnegative `v ∈ H¹₀(Ω)`, that
is, `L u ≥ f + div F` weakly, then for every open `U ⊆ Ω` its restriction `u|_U` satisfies
`∫_U f v - ∫_U ⟪F, ∇v⟫ ≤ a(u|_U, v)` for every nonnegative `v ∈ H¹₀(U)`. -/
theorem setIntegral_sub_setIntegral_inner_le_energyFormH1_restrictL
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega) {u : W1p mu Omega 2}
    {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu ≤
            energyFormH1 a b c u (v : W1p mu Omega 2))
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    ∫ x in U, f x * W1p.value (v : W1p mu U 2) x ∂mu -
        ∫ x in U, ⟪F x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ ∂mu ≤
      energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) := by
  have h := hu _ (W1p0.ae_nonneg_value_extendByZeroL hU hv)
  rwa [W1p0.value_extendByZeroL, W1p0.gradient_extendByZeroL,
    setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => f x * y) (fun _ => mul_zero _),
    setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => ⟪F x, y⟫_ℝ) (fun _ => inner_zero_right _),
    ← energyFormH1_restrictL] at h

/-- **The Dirichlet form of restrictions only sees the gradients.** If `f ∈ H¹(Ω)` and
`g ∈ H¹(Ω')` have weak gradients agreeing almost everywhere on an open set `U` contained in both,
then their restrictions to `U` have the same Dirichlet form `∫_U ⟨∇·, ∇v⟩` against every
`v ∈ H¹(U)`. -/
theorem energyFormH1_one_zero_zero_restrictL_eq_restrictL [DecidableEq ι]
    {Omega' : Opens (EuclideanSpace ℝ ι)} (hU : U ≤ Omega) (hU' : U ≤ Omega')
    {f : W1p mu Omega 2} {g : W1p mu Omega' 2}
    (hfg : W1p.gradient f =ᵐ[mu.restrict U] W1p.gradient g) (v : W1p mu U 2) :
    energyFormH1 (fun _ => 1) 0 0 (W1p.restrictL hU f) v =
      energyFormH1 (fun _ => 1) 0 0 (W1p.restrictL hU' g) v := by
  rw [energyFormH1_one_zero_zero_apply, energyFormH1_one_zero_zero_apply]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_restrictL_ae hU f, W1p.gradient_restrictL_ae hU' g, hfg]
    with x h1 h2 h3
  rw [h1, h2, h3]

section Transfer

open InnerProductSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

/-- A test function `φ` on `B ⊆ Ω`, regarded as a test function on `Ω`, vanishes off `B`, so
integrating `k φ` over `Ω` is the same as integrating it over `B`. -/
theorem _root_.TestFunction.setIntegral_mul_monoCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E} {B Ω : Opens E}
    (φ : 𝓓(B, ℝ)) (hB : B ≤ Ω) (k : E → ℝ) :
    ∫ x in Ω, k x * (TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) x ∂μ = ∫ x in B, k x * φ x ∂μ := by
  have hint {U : Opens E} (χ : 𝓓(U, ℝ)) : ∫ x in U, k x * χ x ∂μ = ∫ x, k x * χ x ∂μ := by
    simpa only [smul_eq_mul, mul_comm] using setIntegral_smul_eq_integral_smul (μ := μ) (w := k) χ
  rw [hint, hint, TestFunction.coe_monoCLM_of_le le_rfl hB]

/-- The gradient of a test function `φ` on `B ⊆ Ω`, regarded as a test function on `Ω`, vanishes
off `B`, so pairing a field `G` with it over `Ω` is the same as over `B`. -/
theorem _root_.TestFunction.setIntegral_inner_gradient_monoCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] {μ : Measure E} {B Ω : Opens E}
    (φ : 𝓓(B, ℝ)) (hB : B ≤ Ω) (G : E → E) :
    ∫ x in Ω, ⟪G x, ∇ ((TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) : E → ℝ) x⟫_ℝ ∂μ =
      ∫ x in B, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ := by
  rw [TestFunction.coe_monoCLM_of_le le_rfl hB,
    φ.setIntegral_inner_gradient_eq_integral_inner_gradient G (φ.tsupport_subset.trans hB),
    φ.setIntegral_inner_gradient_eq_integral_inner_gradient G φ.tsupport_subset]

/-- Subtracting a constant `c` from a square-integrable field `G` on `B` does not change its
pairing with gradients of test functions on `B`. -/
theorem inner_toLp_gradient_ofTestFunctionₗ {B : Opens (EuclideanSpace ℝ ι)}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι}
    (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B)) (φ : 𝓓(B, ℝ)) :
    ⟪hGc.toLp, W1p.gradient (W1p.ofTestFunctionₗ mu B 2 φ)⟫_ℝ =
      ∫ x in B, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  -- The constant `c` integrates to zero against `∇φ`.
  have hpt : ∀ x, ⟪c, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ = lineDeriv ℝ (φ : _ → ℝ) x c :=
    fun x => by
      rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply,
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hcint : IntegrableOn (fun x => ⟪c, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) B mu := by
    simpa [hpt] using (integrable_lineDeriv_smul_of_locallyIntegrableOn
      (locallyIntegrableOn_const (1 : ℝ) (μ := mu) (s := B)) φ c).integrableOn
  have hc : ∫ x in B, ⟪c, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu = 0 := by
    rw [φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset]
    simpa only [hpt] using TestFunction.integral_lineDeriv_eq_zero (μ := mu) φ le_top c
  have hGint : IntegrableOn (fun x => ⟪G x - c, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) B mu := by
    refine (L2.integrable_inner hGc.toLp
      (gradientTestFunctionLp (mu := mu) (Omega := B) 2 φ)).congr ?_
    filter_upwards [hGc.coeFn_toLp,
      gradientTestFunctionLp_apply_ae (mu := mu) (Omega := B) 2 φ] with x hx hφx
    rw [hx, hφx]
  rw [L2.inner_def]
  calc ∫ x in B, ⟪MemLp.toLp _ hGc x, W1p.gradient (W1p.ofTestFunctionₗ mu B 2 φ) x⟫_ℝ ∂mu
      = ∫ x in B, (⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ -
          ⟪c, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [hGc.coeFn_toLp,
          gradientTestFunctionLp_apply_ae (mu := mu) (Omega := B) 2 φ] with x hx hφx
        rw [W1p.gradient_ofTestFunctionₗ, hx, hφx, inner_sub_left]
    _ = ∫ x in B, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
        rw [integral_sub ((hGint.add hcint).congr (ae_of_all _ fun x => by simp)) hcint, hc,
          sub_zero]

/-- An equation `a(u, v) = ∫_B ⟨G, ∇v⟩` tested against `v ∈ H¹₀(B)` holds in particular for test
functions `φ` on `B`, with the classical gradient `∇φ`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_of_forall_w1p0
    {B : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu B 2}
    (hu : ∀ v : W1p0 mu B 2, energyFormH1 a b c u (v : W1p mu B 2) =
      ∫ x in B, ⟪G x, W1p.gradient (v : W1p mu B 2) x⟫_ℝ ∂mu) (φ : 𝓓(B, ℝ)) :
    energyFormH1 a b c u (W1p.ofTestFunctionₗ mu B 2 φ) =
      ∫ x in B, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  rw [hu ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) (Omega := B) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx]

/-- An equation `a(u, φ) = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for the drift- and mass-free energy form at a
test function `φ` on `Ω`, written as integrals over `Ω` with the classical gradient `∇φ`:
`∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ + ∫_Ω ⟨G, ∇φ⟩`. -/
theorem setIntegral_matrixBilinearForm_eq_of_energyFormH1_eq
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ} {u : W1p mu Omega 2} {φ : 𝓓(Omega, ℝ)}
    (hu : energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in Omega, f x * φ x ∂mu) :
    ∫ x in Omega, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) ∂mu =
      (∫ x in Omega, f x * φ x ∂mu) + ∫ x in Omega, ⟪G x, ∇ φ x⟫_ℝ ∂mu := by
  rw [add_comm, ← hu, energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx]

/-- Testing the restriction `u|_B` of `u ∈ H¹(Ω)` against a test function `φ` on `B ⊆ Ω` is testing
`u` against `φ`, regarded as a test function on `Ω`. No integrability of the coefficients is
needed. -/
theorem energyFormH1_restrictL_ofTestFunctionₗ (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    {B : Opens (EuclideanSpace ℝ ι)} (hB : B ≤ Omega) (u : W1p mu Omega 2) (φ : 𝓓(B, ℝ)) :
    energyFormH1 a b c (W1p.restrictL hB u) (W1p.ofTestFunctionₗ mu B 2 φ) =
      energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 (TestFunction.monoCLM ℝ φ)) := by
  -- The zero extension of `φ` from `B` to `Ω` is `φ` regarded as a test function on `Ω`.
  have hext : ((W1p0.extendByZeroL hB
      (⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : W1p0 mu B 2) : W1p0 mu Omega 2) :
      W1p mu Omega 2) = W1p.ofTestFunctionₗ mu Omega 2 (TestFunction.monoCLM ℝ φ) := by
    apply Subtype.ext
    rw [W1p0.coe_extendByZeroL]
    exact Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ hB φ
  rw [← hext]
  exact energyFormH1_restrictL a b c hB u ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩

/-- **Weak equations restrict to smaller domains.** Let `B ⊆ Ω` be open, let the coefficients
be essentially bounded on `B`, and let `ℓ` be a continuous linear functional on `H¹(B)`. If
`a(u, ψ) = ℓ(φ)` whenever the test function `ψ` on `Ω` is a test function `φ` on `B`, then
`a(u|_B, v) = ℓ(v)` for every `v ∈ H¹₀(B)`. -/
theorem energyFormH1_restrictL_eq_of_forall_testFunction {B : Opens (EuclideanSpace ℝ ι)}
    (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B)) {u : W1p mu Omega 2}
    (ℓ : W1p mu B 2 →L[ℝ] ℝ)
    (hℓ : ∀ (φ : 𝓓(B, ℝ)) (ψ : 𝓓(Omega, ℝ)), (ψ : EuclideanSpace ℝ ι → ℝ) = φ →
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 ψ) = ℓ (W1p.ofTestFunctionₗ mu B 2 φ))
    (v : W1p0 mu B 2) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p mu B 2) = ℓ v := by
  set L : W1p mu B 2 →L[ℝ] ℝ := energyFormH1L ha (W1p.restrictL hB u) - ℓ
  have hL : ∀ w, L w = energyFormH1 a 0 0 (W1p.restrictL hB u) w - ℓ w := fun w => by
    simp only [L, sub_apply, energyFormH1L_apply, Pi.zero_def]
  -- The functional `L` is continuous, so it suffices that it vanishes on test functions.
  suffices hzero : (w1p0Submodule mu B 2 : Set (W1p mu B 2)) ⊆ {w | L w = 0} by
    have := hzero v.property
    simp only [mem_ofPred_eq, hL] at this
    linarith
  refine w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous continuous_const) fun φ => ?_
  simp only [mem_ofPred_eq, hL, sub_eq_zero]
  rw [energyFormH1_restrictL_ofTestFunctionₗ]
  exact hℓ φ _ (by rw [TestFunction.monoCLM_apply]; simp [hB])

/-- The weak equation `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` on `Ω`, tested against test functions, holds on
every open `B ⊆ Ω` against all of `H¹₀(B)` once `G` is replaced by `G - c` for a constant `c`,
provided `G - c` and `f` are square integrable on `B` and the coefficients are essentially bounded
on `B`: constants have zero divergence. -/
theorem forall_energyFormH1_restrictL_eq_inner_add_inner {B : Opens (EuclideanSpace ℝ ι)}
    (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B)) {u : W1p mu Omega 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in Omega, f x * φ x ∂mu)
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B))
    (hf : MemLp f 2 (mu.restrict B)) (v : W1p0 mu B 2) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p mu B 2) =
      ⟪hGc.toLp, W1p.gradient (v : W1p mu B 2)⟫_ℝ + ⟪hf.toLp, W1p.value (v : W1p mu B 2)⟫_ℝ := by
  refine (energyFormH1_restrictL_eq_of_forall_testFunction hB ha
    ((innerSL ℝ hGc.toLp).comp W1p.gradient + (innerSL ℝ hf.toLp).comp W1p.value)
    (fun φ ψ hψ => ?_) v).trans (by
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply])
  obtain rfl : ψ = TestFunction.monoCLM ℝ φ :=
    DFunLike.coe_injective (hψ.trans (TestFunction.coe_monoCLM_of_le le_rfl hB φ).symm)
  -- `a(u, φ) = ∫_Ω ⟪G, ∇φ⟫ + ∫_Ω f φ = ∫_B ⟪G, ∇φ⟫ + ∫_B f φ`.
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_toLp_gradient_ofTestFunctionₗ hGc φ, hf.inner_toLp_value_ofTestFunctionₗ φ]
  rw [hu, φ.setIntegral_inner_gradient_monoCLM hB, φ.setIntegral_mul_monoCLM hB]

/-- **Restricting a weak solution, tested against test functions.** The weak equation
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` on `Ω`, tested against test functions, holds for the restriction of `u`
to every open `B ⊆ Ω`, tested against test functions on `B`. No integrability of the coefficients
or of the data is needed, since a test function on `B` is one on `Ω`. -/
theorem energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral
    {B : Opens (EuclideanSpace ℝ ι)} (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {u : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in Omega, f x * φ x ∂mu)
    (φ : 𝓓(B, ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (W1p.ofTestFunctionₗ mu B 2 φ) =
      ∫ x in B, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in B, f x * φ x ∂mu := by
  rw [energyFormH1_restrictL_ofTestFunctionₗ, hu, φ.setIntegral_inner_gradient_monoCLM hB,
    φ.setIntegral_mul_monoCLM hB]

/-- **Zero extensions of weak solutions.** The zero extension of a weak solution `u ∈ H¹₀(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` to an open `W ⊇ Ω`, restricted to `W ∩ Ω`, solves the same equation
there, tested against test functions: it is the restriction of `u` itself. This is the form of a
zero boundary condition, a function vanishing off `Ω` and solving the equation on `Ω`, that
boundary regularity estimates take. -/
theorem energyFormH1_restrictL_extendByZeroL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral
    {W : Opens (EuclideanSpace ℝ ι)} (hΩW : Omega ≤ W) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ} {u : W1p0 mu Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 (u : W1p mu Omega 2)
        (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu +
        ∫ x in Omega, f x * φ x ∂mu)
    (φ : 𝓓(W ⊓ Omega, ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL inf_le_left (W1p0.extendByZeroL hΩW u : W1p mu W 2))
        (W1p.ofTestFunctionₗ mu (W ⊓ Omega) 2 φ) =
      ∫ x in W ⊓ Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu +
        ∫ x in W ⊓ Omega, f x * φ x ∂mu := by
  have hres : W1p.restrictL (inf_le_left : W ⊓ Omega ≤ W)
      (W1p0.extendByZeroL hΩW u : W1p mu W 2) =
      W1p.restrictL inf_le_right (u : W1p mu Omega 2) := by
    conv_rhs => rw [← W1p0.restrictL_extendByZeroL hΩW u]
    rw [W1p.restrictL_restrictL]
  rw [hres]
  exact energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral inf_le_right
    hu φ

/-- The weak equation `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` on `Ω`, tested against test functions, holds on
every open `B ⊆ Ω` against all of `H¹₀(B)` once `G` is replaced by `G - c` for a constant `c`,
provided `G - c` is square integrable on `B` and the coefficients are essentially bounded on `B`:
constants have zero divergence. This is the case `f = 0` of
`forall_energyFormH1_restrictL_eq_inner_add_inner`. -/
theorem forall_energyFormH1_restrictL_eq_inner {B : Opens (EuclideanSpace ℝ ι)}
    (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B)) {u : W1p mu Omega 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B))
    (v : W1p0 mu B 2) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p mu B 2) =
      ⟪hGc.toLp, W1p.gradient (v : W1p mu B 2)⟫_ℝ := by
  simpa [MemLp.toLp_zero] using forall_energyFormH1_restrictL_eq_inner_add_inner hB ha (f := 0)
    (fun φ => by simp [hu φ]) hGc MemLp.zero v

/-- The weak equation `-∂ᵢ(aⁱʲ ∂ⱼu) = f` on `Ω`, tested against test functions, holds on every
open `B ⊆ Ω` against all of `H¹₀(B)`, provided `f` is square integrable on `B` and the
coefficients are essentially bounded on `B`. Nothing is assumed about `f` outside `B`, so this
applies to right-hand sides that are only locally integrable on `Ω`. This is the case `G = 0` of
`forall_energyFormH1_restrictL_eq_inner_add_inner`. -/
theorem forall_energyFormH1_restrictL_eq_setIntegral {B : Opens (EuclideanSpace ℝ ι)}
    (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B)) {u : W1p mu Omega 2}
    {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu)
    (hf : MemLp f 2 (mu.restrict B)) (v : W1p0 mu B 2) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p mu B 2) =
      ∫ x in B, f x * W1p.value (v : W1p mu B 2) x ∂mu := by
  have hGc : MemLp (fun x => (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x - 0) 2
      (mu.restrict B) := MemLp.zero.ae_eq (ae_of_all _ fun x => by simp)
  have hG0 : hGc.toLp = 0 :=
    (hGc.toLp_congr MemLp.zero (ae_of_all _ fun x => by simp)).trans (MemLp.toLp_zero _)
  rw [forall_energyFormH1_restrictL_eq_inner_add_inner hB ha (fun φ => by simp [hu φ]) hGc hf v,
    hG0, inner_zero_left, zero_add, L2.inner_def]
  -- On `B`, the `L²` inner product with `f` is the integral against `f`.
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by
    simp [hx, RCLike.inner_apply, mul_comm])

/-- If `a` and `f` are continuous on `Ω`, the weak equation `-∂ᵢ(aⁱʲ ∂ⱼu) = f` on `Ω`, tested
against test functions, holds against all of `H¹₀(B)` on every open `B` with compact closure in `Ω`.
This is `forall_energyFormH1_restrictL_eq_setIntegral` with its integrability hypotheses on `B`
replaced by continuity on `Ω`. -/
theorem forall_energyFormH1_restrictL_eq_setIntegral_of_continuousOn
    {B : Opens (EuclideanSpace ℝ ι)} (hB : IsCompact (closure (B : Set (EuclideanSpace ℝ ι))))
    (hBΩ : closure (B : Set (EuclideanSpace ℝ ι)) ⊆ Omega)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (ha : ∀ i j, ContinuousOn (fun x => a x i j) Omega)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContinuousOn f Omega) {u : W1p mu Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu) (v : W1p0 mu B 2) :
    energyFormH1 a 0 0 (W1p.restrictL (SetLike.coe_subset_coe.1 (subset_closure.trans hBΩ)) u)
        (v : W1p mu B 2) = ∫ x in B, f x * W1p.value (v : W1p mu B 2) x ∂mu :=
  forall_energyFormH1_restrictL_eq_setIntegral _
    (memLp_energyIntegrand_of_continuousOn hB
      ((continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ha i j).mono hBΩ)
      continuousOn_const continuousOn_const) hu
    ((hf.mono hBΩ).memLp_restrict_of_subset_isCompact hB B.isOpen.measurableSet subset_closure 2) v

/-- The weak equation `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` on `Ω`, tested against test functions, holds on
every open `B ⊆ Ω` against all of `H¹₀(B)` in integral form, with `G` shifted by any constant `c`:
`a(u, v) = ∫_B f v - ∫_B ⟪-(G - c), ∇v⟫`, provided `G - c` and `f` are square integrable on `B` and
the coefficients are essentially bounded on `B`. This is the equation `L u = f + div (-(G - c))`
(constants have zero divergence), and `forall_energyFormH1_restrictL_eq_inner_add_inner` written
with integrals. -/
theorem forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner
    {B : Opens (EuclideanSpace ℝ ι)} (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B)) {u : W1p mu Omega 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in Omega, f x * φ x ∂mu)
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B))
    (hf : MemLp f 2 (mu.restrict B)) (v : W1p0 mu B 2) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p mu B 2) =
      ∫ x in B, f x * W1p.value (v : W1p mu B 2) x ∂mu -
        ∫ x in B, ⟪-(G x - c), W1p.gradient (v : W1p mu B 2) x⟫_ℝ ∂mu := by
  rw [forall_energyFormH1_restrictL_eq_inner_add_inner hB ha hu hGc hf v, L2.inner_def,
    L2.inner_def, sub_eq_add_neg, ← integral_neg, add_comm]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  · refine integral_congr_ae ?_
    filter_upwards [hGc.coeFn_toLp] with x hx
    rw [hx, inner_neg_left, neg_neg]

/-- The weak equation `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` on `Ω`, tested against test functions, holds on
every open `B ⊆ Ω` of finite measure against all of `H¹₀(B)` in the integral form of
`forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner`, for a datum
`f ∈ Lʳ(B)` with `1 ≤ r ≤ ∞` and `2 n < r (n + 2)`, where `n ≥ 1` is the dimension: such an `f`
need not be square integrable, but `v ↦ ∫_B f v` is still continuous on `H¹₀(B)`
(`TauCeti.W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp`). -/
theorem forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner_of_memLp
    [Nonempty ι] {B : Opens (EuclideanSpace ℝ ι)} (hB : B ≤ Omega) (hBfin : mu B ≠ ⊤)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B)) {u : W1p mu Omega 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in Omega, f x * φ x ∂mu)
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B)) {r : ℝ≥0∞}
    (hr : 1 ≤ r) (hrn : 2 * (Fintype.card ι : ℝ≥0∞) < r * (Fintype.card ι + 2))
    (hf : MemLp f r (mu.restrict B)) (v : W1p0 mu B 2) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p mu B 2) =
      ∫ x in B, f x * W1p.value (v : W1p mu B 2) x ∂mu -
        ∫ x in B, ⟪-(G x - c), W1p.gradient (v : W1p mu B 2) x⟫_ℝ ∂mu := by
  obtain ⟨ℓ₀, hℓ₀⟩ := W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp hBfin hr
    (by simpa using hrn) hf
  -- Extend `v ↦ ∫_B f v` from `H¹₀(B)` to a continuous functional on `H¹(B)`.
  obtain ⟨ℓ, hℓ, -⟩ := exists_extension_norm_eq (w1p0Submodule mu B 2).toSubmodule ℓ₀
  have hvalue (φ : 𝓓(B, ℝ)) : ℓ (W1p.ofTestFunctionₗ mu B 2 φ) = ∫ x in B, f x * φ x ∂mu := by
    rw [hℓ ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, hℓ₀]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) φ] with x hx
    rw [hx]
  have hψ (φ : 𝓓(B, ℝ)) (ψ : 𝓓(Omega, ℝ)) (h : (ψ : EuclideanSpace ℝ ι → ℝ) = φ) :
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 ψ) =
        ((innerSL ℝ hGc.toLp).comp W1p.gradient + ℓ) (W1p.ofTestFunctionₗ mu B 2 φ) := by
    obtain rfl : ψ = TestFunction.monoCLM ℝ φ := DFunLike.coe_injective (h.trans (by
      rw [TestFunction.monoCLM_apply]; simp [hB]))
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      inner_toLp_gradient_ofTestFunctionₗ hGc φ, hvalue]
    rw [← energyFormH1_restrictL_ofTestFunctionₗ a 0 0 hB u φ]
    exact energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral hB hu φ
  rw [energyFormH1_restrictL_eq_of_forall_testFunction hB ha _ hψ v]
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hℓ v, hℓ₀ v]
  rw [L2.inner_def, sub_eq_add_neg, ← integral_neg, add_comm]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hGc.coeFn_toLp] with x hx
  rw [hx, inner_neg_left, neg_neg]

/-- On an open `B ⊆ Ω`, the restriction of a weak solution `u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G`
in `Ω` solves `-∂ᵢ(a'ⁱʲ ∂ⱼu) = -div G` weakly in `B` for every coefficient `a'` equal to `a` on
`B`, provided `a` is bounded on `B` and `G ∈ L²(B)`. -/
theorem forall_energyFormH1_restrictL_eq_of_eqOn {B : Opens (EuclideanSpace ℝ ι)} (hB : B ≤ Omega)
    {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (haa' : EqOn a' a B) {M : ℝ} (hM : 0 ≤ M)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hbd : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), ‖matrixBilinearForm (a x)‖ ≤ M)
    {u : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    (hG : MemLp G 2 (mu.restrict B)) (φ : 𝓓(B, ℝ)) :
    energyFormH1 a' 0 0 (W1p.restrictL hB u) (W1p.ofTestFunctionₗ mu B 2 φ) =
      ∫ x in B, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  rw [energyFormH1_congr_ae (ae_restrict_of_forall_mem B.isOpen.measurableSet haa') .rfl .rfl,
    forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner hB
      (memLp_energyIntegrand_zero_zero_of_norm_le hM ha hbd) (G := G) (f := 0)
      (fun φ => by simp [hu φ]) (c := 0) (by simp only [sub_zero]; exact hG) MemLp.zero
      ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩]
  simp only [Pi.zero_apply, zero_mul, integral_zero, sub_zero, inner_neg_left, integral_neg,
    neg_neg, zero_sub]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) (Omega := B) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx]

/-- **Global weak solutions of Poisson's equation restrict to weak solutions.** If `v ∈ H¹(ℝⁿ)`
solves `Δv = G` weakly, tested against compactly supported smooth functions, and `G` agrees on an
open set `Ω` with `-F` for some `F ∈ L²(Ω)`, then the restriction of `v` to `Ω` is a weak solution
of `-Δv = F` on `Ω`, tested against `H¹₀(Ω)`. -/
theorem forall_energyFormH1_restrictL_top_eq_setIntegral [DecidableEq ι] {v : W1p mu ⊤ 2}
    {G F : EuclideanSpace ℝ ι → ℝ} (hF : MemLp F 2 (mu.restrict Omega))
    (hGF : G =ᵐ[mu.restrict Omega] fun x => -F x)
    (hv : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪W1p.gradient v x, ∇ φ x⟫_ℝ ∂mu) + ∫ x, G x * φ x ∂mu = 0) :
    ∀ w : W1p0 mu Omega 2, energyFormH1 (fun _ => 1) 0 0 (W1p.restrictL le_top v)
      (w : W1p mu Omega 2) = ∫ x in Omega, F x * W1p.value (w : W1p mu Omega 2) x ∂mu := by
  have hcoeff := memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega) 1
  intro w
  refine ((forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff (hF.toLp F)
    (W1p.restrictL le_top v)).2 (fun φ => ?_) w).trans (integral_congr_ae ?_)
  · -- Both sides vanish off the support of `φ`, which lies in `Ω`.
    have hglob := hv φ φ.contDiff φ.hasCompactSupport
    have e2 : ∫ x in Omega, G x * φ x ∂mu = ∫ x, G x * φ x ∂mu :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [φ.zero_on_compl hx]
    rw [← φ.setIntegral_inner_gradient_eq_integral_inner_gradient (W1p.gradient v)
      φ.tsupport_subset, ← e2] at hglob
    rw [energyFormH1_zero_zero_eq_setIntegral]
    have h1 : ∫ x in Omega, (matrixBilinearForm ((fun _ => (1 : Matrix ι ι ℝ)) x))
        (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x)
        (W1p.gradient (W1p.restrictL (show Omega ≤ ⊤ from le_top) v) x) ∂mu =
        ∫ x in Omega, ⟪W1p.gradient v x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ,
        W1p.gradient_restrictL_ae (show Omega ≤ ⊤ from le_top) v] with x hx hx'
      rw [W1p.gradient_ofTestFunctionₗ, hx, hx', matrixBilinearForm_one_apply,
        real_inner_comm]
      exact ((EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)).symm
    have h2 : ∫ x in Omega, G x * φ x ∂mu = -∫ x in Omega, (hF.toLp F) x * φ x ∂mu := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hGF, hF.coeFn_toLp] with x hx hx'
      rw [hx, hx']
      ring
    rw [h1]
    linarith
  · filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]

end Transfer

end PDE

end TauCeti

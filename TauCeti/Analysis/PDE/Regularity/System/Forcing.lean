/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.System.Basic
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# Interior smoothness for elliptic systems with smooth forcing

A finite weakly coupled elliptic system on an arbitrary open Euclidean domain has smooth
representatives for all of its `W¹,²` solution components when the shared scalar principal
part is uniformly elliptic with smooth coefficients, the lower-order couplings are smooth,
and the forcing is smooth. The weak formulation uses every `W¹,²₀` test function. Each
representative agrees almost everywhere with its solution component and is smooth throughout
the domain, which may be unbounded and need not have a regular boundary. This supplies
interior regularity in local trivializations of elliptic equations on vector bundles.

For the proof, on a ball of finite measure, adjoining the constant Sobolev function `1` puts
each forcing term into the smooth zeroth-order couplings. Interior smoothness for homogeneous
systems then gives a smooth representative on that ball. The local representatives agree on
overlaps.
-/

public section

open MeasureTheory Metric TopologicalSpace
open scoped ContDiff InnerProductSpace Topology

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]

local notation "X" => EuclideanSpace ℝ ι

/-- Each weak solution of a uniformly elliptic system with smooth principal coefficients,
smooth lower-order couplings, and smooth forcing has a smooth representative in the interior. -/
theorem UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_system_of_forcing
    {Ω : Opens X}
    {a : X → Matrix ι ι ℝ} {lam Lam : ℝ} (ha : UniformlyEllipticOn (Ω : Set X) a lam Lam)
    (haSmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω)
    {b : κ → κ → X → X} {c : κ → κ → X → ℝ} {f : κ → X → ℝ}
    (hb : ∀ α β, ContDiffOn ℝ ∞ (b α β) Ω) (hc : ∀ α β, ContDiffOn ℝ ∞ (c α β) Ω)
    (hf : ∀ β, ContDiffOn ℝ ∞ (f β) Ω) {u : κ → W1p volume Ω 2}
    (hu : ∀ β (v : W1p0 volume Ω 2), energyFormH1 a 0 0 (u β) (v : W1p volume Ω 2) =
      ∫ x in Ω, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
        c α β x * W1p.value (u α) x)) * W1p.value (v : W1p volume Ω 2) x)
    (β : κ) : ∃ g : X → ℝ, ContDiffOn ℝ ∞ g Ω ∧
      W1p.value (u β) =ᵐ[volume.restrict Ω] g := by
  refine exists_contDiffOn_ae_eq_of_locally fun x hx ↦ ?_
  obtain ⟨r, hr, hball⟩ := nhds_basis_ball.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  let U : Opens X := ⟨ball x r, isOpen_ball⟩
  have hU : U ≤ Ω := hball
  have : IsFiniteMeasure (volume.restrict (U : Set X)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let u' (i : Option κ) := i.elim (W1p.const (Omega := U) 1) (fun α ↦ W1p.restrictL hU (u α))
  let b' (α β : Option κ) : X → X := β.elim 0 fun β ↦ α.elim 0 fun α ↦ b α β
  let c' (α β : Option κ) : X → ℝ := β.elim 0 fun β ↦ α.elim (f β) fun α ↦ c α β
  have hb' (i j : Option κ) : ContDiffOn ℝ ∞ (b' i j) U := by
    cases i <;> cases j
    all_goals first | exact contDiffOn_const | exact (hb _ _).mono hU
  have hc' (i j : Option κ) : ContDiffOn ℝ ∞ (c' i j) U := by
    cases i <;> cases j
    all_goals first | exact contDiffOn_const | exact (hf _).mono hU | exact (hc _ _).mono hU
  have hsol := (ha.mono_set hU).exists_contDiffOn_ae_eq_of_system (u := u')
    (fun i j ↦ (haSmooth i j).mono hU) hb' hc' (β := some β)
  obtain ⟨g, hg, heg⟩ := hsol fun i v ↦ by
    cases i with
    | none =>
      simp only [u', Option.elim_none]
      rw [energyFormH1_eq_zero_of_gradient_eq_zero a 0 (W1p.gradient_const 1)]
      simp [b', c']
    | some j =>
      refine (energyFormH1_restrictL_eq_setIntegral hU (hu j) v).trans (integral_congr_ae ?_)
      filter_upwards [W1p.value_const_ae (mu := volume) (Omega := U) (p := 2) 1,
        ae_all_iff.2 fun α ↦ W1p.value_restrictL_ae hU (u α),
        ae_all_iff.2 fun α ↦ W1p.gradient_restrictL_ae hU (u α)] with y h₁ h₂ h₃
      rw [Fintype.sum_option]
      simp only [b', c', u', Option.elim_none, Option.elim_some, Pi.zero_apply, inner_zero_left,
        zero_add, h₁, h₂, h₃, mul_one]
  exact ⟨U, ball_mem_nhds x hr, g, hg, (W1p.value_restrictL_ae hU (u β)).symm.trans heg⟩

end TauCeti.PDE

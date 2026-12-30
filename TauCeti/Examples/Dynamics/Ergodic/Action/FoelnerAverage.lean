/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Pi.Interval
public import TauCeti.Analysis.InnerProductSpace.MeanErgodic.Foelner
public import TauCeti.Dynamics.Ergodic.Action.FoelnerAverage
public import TauCeti.MeasureTheory.Group.Foelner.Int

/-!
# Checks for the Følner mean ergodic theorem

* For an action of `ℤᵈ` on a probability space and rectangular windows `∏ j, {a j, …, b j}` all of
  whose side lengths tend to infinity, the rectangular Cesàro averages converge in `L²` to the
  conditional expectation onto the invariant σ-algebra (`tendsto_rectangular_average`). The side
  lengths need not be comparable.
* For an ergodic action of `ℤ` on a probability space, the averages over the positive intervals
  `{1, …, n}` converge in `L²` to the integral (`tendsto_average_Icc_one`).
* The trivial representation has every average over a nonempty set equal to its input, in agreement
  with the projection onto its invariant vectors, which is the identity
  (`average_trivial`, `starProjection_invariants_trivial`).
-/

public section

open Filter Finset MeasureTheory Topology

namespace TauCeti.Examples.FoelnerAverage

section Windows

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : X → E}

/-- For a measure-preserving action of `ℤᵈ` on a probability space, the averages of `f ∈ L²` over
rectangles `∏ j, {a i j, …, b i j}` all of whose side lengths tend to infinity converge in `L²` to
the conditional expectation of `f` onto the invariant σ-algebra. -/
theorem tendsto_rectangular_average {d : ℕ} [AddAction (Fin d → ℤ) X]
    [MeasurableConstVAdd (Fin d → ℤ) X] [VAddInvariantMeasure (Fin d → ℤ) X μ] {ι : Type*}
    {l : Filter ι} {a b : ι → Fin d → ℤ} (h : ∀ j, Tendsto (fun i ↦ b i j - a i j) l atTop)
    (hf : MemLp f 2 μ) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦
      (#(Icc (a i) (b i)) : ℝ)⁻¹ • ∑ g ∈ Icc (a i) (b i), f (g +ᵥ x) -
        (μ[f | aeVAddInvariants (Fin d → ℤ) μ]) x) 2 μ) l (𝓝 0) :=
  (isAddFoelner_pi_int_Icc h).tendsto_eLpNorm_average_vadd_sub_condExp hf
    (hf.integrable one_le_two)

/-- For an ergodic action of `ℤ` on a probability space, the averages of `f ∈ L²` over the positive
intervals `{1, …, n}` converge in `L²` to `∫ f`. -/
theorem tendsto_average_Icc_one [AddAction ℤ X] [MeasurableConstVAdd ℤ X] [ErgodicVAdd ℤ X μ]
    (hf : MemLp f 2 μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ (n : ℝ)⁻¹ • ∑ k ∈ Icc (1 : ℤ) n, f (k +ᵥ x) -
      ∫ y, f y ∂μ) 2 μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℤ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1) tendsto_natCast_atTop_atTop
  simpa using (isAddFoelner_int_Icc_of_tendsto h).tendsto_eLpNorm_average_vadd_sub_integral hf

end Windows

section Trivial

variable (𝕜 G : Type*) {H : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- Every average of the trivial representation over a nonempty finite set equals its input. -/
theorem average_trivial {F : Finset G} (hF : F.Nonempty) (v : H) :
    (#F : 𝕜)⁻¹ • ∑ g ∈ F, ContRepresentation.trivial 𝕜 G H g⁻¹ v = v := by
  have h : (#F : 𝕜) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  simp [← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ h]

/-- The projection onto the invariant vectors of the trivial representation is the identity. -/
theorem starProjection_invariants_trivial [CompleteSpace H] (v : H) :
    (ContRepresentation.trivial 𝕜 G H).invariants.starProjection v = v :=
  Submodule.starProjection_eq_self_iff.2 ((ContRepresentation.mem_invariants _).2 fun _ ↦ by simp)

end Trivial

end TauCeti.Examples.FoelnerAverage

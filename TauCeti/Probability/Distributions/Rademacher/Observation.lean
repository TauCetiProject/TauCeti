/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
public import TauCeti.Probability.Distributions.Rademacher.Int
public import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Independent real signs as a Boolean observation

The first-order Walsh characters on the uniform Boolean cube have the product Rademacher
law. Conversely, every finite family of independent real Rademacher variables can be read
off a single uniform Boolean observation, up to a common null set. This lets statements
about conditional expectations on a cube apply to signs that are only a.e. measurable.

The forward law uses the integer sign realization
`TauCeti.Probability.uniformOfFinset_univ_map_pi_val_eq_pi_rademacherMeasure`.
The converse uses `MeasurableEmbedding.mod0MeasureIso` to invert the Walsh map almost everywhere.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The vector of singleton Walsh characters sends the uniform Boolean cube to the product
of the real Rademacher laws. -/
theorem TauCeti.measurePreserving_walsh_singleton [Fintype ι] :
    MeasurePreserving (fun (x : ι → ZMod 2) i ↦ walsh {i} x) (uniformOn Set.univ)
      (Measure.pi fun _ : ι ↦ rademacherMeasure) := by
  classical
  refine ⟨.of_discrete, ?_⟩
  have he := (signCubeEquiv ι).measurePreserving_uniformOn_univ Measurable.of_discrete
  rw [← he.map_eq, Measure.map_map Measurable.of_discrete he.measurable]
  simpa only [Function.comp_def, walsh_singleton_signCubeEquiv,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ] using
    (uniformOfFinset_univ_map_pi_val_eq_pi_rademacherMeasure (ι := ι))

/-- Independent fair real signs are the singleton Walsh characters of a uniform Boolean
observation. The observation is measurable even if the original signs are only a.e. measurable. -/
theorem ProbabilityTheory.iIndepFun.exists_measurePreserving_walsh_singleton [Finite ι]
    {ξ : ι → Ω → ℝ}
    (hi : iIndepFun ξ μ) (hξ : ∀ i, HasLaw (ξ i) rademacherMeasure μ) :
    ∃ r : Ω → (ι → ZMod 2), MeasurePreserving r μ (uniformOn Set.univ) ∧
      ∀ᵐ ω ∂μ, ∀ i, ξ i ω = walsh {i} (r ω) := by
  let := Fintype.ofFinite ι
  let W := fun (x : ι → ZMod 2) i ↦ walsh {i} x
  have he : MeasurableEmbedding W := by
    refine ⟨fun x y h ↦ funext fun i ↦ walsh_singleton_eq_walsh_singleton_iff.mp
      (congrFun h i), .of_discrete, fun s _ ↦ ?_⟩
    exact (Set.toFinite s).image W |>.measurableSet
  let e := he.mod0MeasureIso (measurePreserving_walsh_singleton (ι := ι)).map_eq
  have hX := hi.hasLaw_pi hξ
  have hY := (hX.congr hX.aemeasurable.ae_eq_mk.symm).measurePreserving
    hX.aemeasurable.measurable_mk
  refine ⟨_, e.measurePreserving_invFun.comp hY, ?_⟩
  filter_upwards [hX.aemeasurable.ae_eq_mk, hY.quasiMeasurePreserving.ae_eq_comp e.right_inv_ae]
    with ω hω hinv i
  have heW : e.toFun = W := he.mod0MeasureIso_toFun _
  rw [heW] at hinv
  exact (congrFun hω i).trans (congrFun hinv i).symm

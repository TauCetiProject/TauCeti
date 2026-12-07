/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Analysis.Sobolev.GraphStep.Translation
import TauCeti.Analysis.PDE.Incompressible.Convolution
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient

/-!
# Translation of solenoidal fields and of weak solutions

Translation `u ↦ u (· + h)` by a vector `h` is a linear isometric equivalence of `Lᵖ(E; E)`
(`MeasureTheory.Measure.translateLp`) that preserves `Lᵖ_σ(E)`, and translation on the Sobolev
space `W^{1,p}(E; E)` (`TauCeti.WeakDerivStep.translateLIE`) translates the field and its weak
derivative. These restrict to translations of `Lᵖ_σ(E)` (`TauCeti.translateSolenoidalLpL`) and of
`W^{1,p}_σ(E)` (`TauCeti.SolenoidalW1p.translateL`), which are actions of `E` by isometries.
The bound `‖u (· + h) - u‖_p ≤ ‖h‖ ‖∇u‖_p` is the translation estimate for weak derivatives
(`TauCeti.HasWeakLineDerivOn.eLpNorm_comp_add_sub_le`). For `p = 2` the forms of the linear
Stokes system satisfy `∫ ⟪τ_h u, v⟫ = ∫ ⟪u, τ_{-h} v⟫`, `∫ ⟪τ_h F, ∇v⟫ = ∫ ⟪F, ∇τ_{-h} v⟫` and
`∫ ⟪∇τ_h u, ∇v⟫ = ∫ ⟪∇u, ∇τ_{-h} v⟫`.

Testing the linear Stokes system against `τ_{-h} v` shows that translates of its weak solutions are
weak solutions for the translated forces (`TauCeti.IsLinearStokesSolution.translate`). The
convective force `-(u ⊗ u)` is translated with `u`, so translates of weak solutions of the
Navier–Stokes equations that are continuous in `L²` are again weak solutions, with the translated
initial value (`TauCeti.IsNavierStokesWeakSolution.translate`). Comparing a solution with its
translates bounds its difference quotients, which is how the regularity of Fujita–Kato solutions
with initial values in `H¹` is proved.

## Main declarations

* `TauCeti.translateSolenoidalLpL`: translation on `Lᵖ_σ(E)`.
* `TauCeti.SolenoidalW1p.translateL`: translation on `W^{1,p}_σ(E)`, with
  `TauCeti.SolenoidalW1p.coe_toLpL_translateL` and `TauCeti.SolenoidalW1p.weakFDerivL_translateL`.
* `TauCeti.translateSolenoidalLpL_add`, `TauCeti.SolenoidalW1p.translateL_add`: translations
  compose, and they preserve norms.
* `TauCeti.SolenoidalW1p.norm_translateLp_toLpL_sub_le`: `‖u (· + h) - u‖_p ≤ ‖h‖ ‖∇u‖_p`.
* `TauCeti.IsLinearStokesSolution.translate`: translates of weak solutions of the linear Stokes
  system are weak solutions.
* `TauCeti.IsNavierStokesWeakSolution.translate`: translates of weak solutions of the Navier–Stokes
  equations with a continuous representative are weak solutions.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (E p) in
/-- **Translation on `Lᵖ_σ(E)`.** Translation by `h` sends a solenoidal field `u` to the solenoidal
field `x ↦ u (x + h)`. -/
def translateSolenoidalLpL (h : E) :
    (solenoidalLp E p (volume : Measure E)).toSubmodule →L[ℝ]
      (solenoidalLp E p (volume : Measure E)).toSubmodule :=
  (((volume : Measure E).translateLp p h).toLinearIsometry.toContinuousLinearMap.comp
    (solenoidalLp E p (volume : Measure E)).toSubmodule.subtypeL).codRestrict _
    fun u ↦ translateLp_mem_solenoidalLp_iff.2 u.property

/-- Translation on `Lᵖ_σ(E)` is translation in `Lᵖ`. -/
@[simp]
theorem coe_translateSolenoidalLpL_apply (h : E)
    (u : (solenoidalLp E p (volume : Measure E)).toSubmodule) :
    (translateSolenoidalLpL E p h u : Lp E p (volume : Measure E)) =
      (volume : Measure E).translateLp p h u :=
  (rfl)

/-- Translation by zero on `Lᵖ_σ(E)` is the identity. -/
@[simp]
theorem translateSolenoidalLpL_zero (u : (solenoidalLp E p (volume : Measure E)).toSubmodule) :
    translateSolenoidalLpL E p 0 u = u :=
  Subtype.ext (by rw [coe_translateSolenoidalLpL_apply, Measure.translateLp_zero])

/-- Translating by `h₁ + h₂` on `Lᵖ_σ(E)` is translating by `h₂` and then by `h₁`. -/
theorem translateSolenoidalLpL_add (h₁ h₂ : E)
    (u : (solenoidalLp E p (volume : Measure E)).toSubmodule) :
    translateSolenoidalLpL E p (h₁ + h₂) u =
      translateSolenoidalLpL E p h₁ (translateSolenoidalLpL E p h₂ u) :=
  Subtype.ext (by simp only [coe_translateSolenoidalLpL_apply, Measure.translateLp_add,
    LinearIsometryEquiv.trans_apply])

/-- Translation on `Lᵖ_σ(E)` preserves the norm. -/
theorem norm_translateSolenoidalLpL (h : E)
    (u : (solenoidalLp E p (volume : Measure E)).toSubmodule) :
    ‖translateSolenoidalLpL E p h u‖ = ‖u‖ := by
  rw [← Submodule.norm_coe, coe_translateSolenoidalLpL_apply, LinearIsometryEquiv.norm_map,
    Submodule.norm_coe]

namespace SolenoidalW1p

/-- Translation preserves the solenoidal subspace of `W^{1,p}(E; E)`. -/
theorem translateLIE_mem_solenoidalW1pSubmodule (h : E) (u : SolenoidalW1p E p volume) :
    WeakDerivStep.translateLIE h (subtypeₗᵢ E p volume u) ∈ solenoidalW1pSubmodule E p volume := by
  rw [mem_solenoidalW1pSubmodule_iff, WeakDerivStep.topBaseL_translateLIE,
    translateLp_mem_solenoidalLp_iff]
  exact mem_solenoidalW1pSubmodule_iff.1 u.subtypeₗᵢ_mem

variable (E p) in
/-- **Translation on `W^{1,p}_σ(E)`.** Translation by `h` sends `u` to `x ↦ u (x + h)`, whose weak
derivative is `x ↦ ∇u (x + h)` (`TauCeti.SolenoidalW1p.coe_toLpL_translateL`,
`TauCeti.SolenoidalW1p.weakFDerivL_translateL`). -/
def translateL (h : E) : SolenoidalW1p E p volume →L[ℝ] SolenoidalW1p E p volume :=
  LinearMap.mkContinuous
    { toFun u := mk _ (translateLIE_mem_solenoidalW1pSubmodule h u)
      map_add' u v := ext (by simp only [subtypeₗᵢ_mk, map_add])
      map_smul' c u := ext (by simp only [subtypeₗᵢ_mk, map_smul, RingHom.id_apply]) }
    1 fun u ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, ← (subtypeₗᵢ E p volume).norm_map,
        subtypeₗᵢ_mk, LinearIsometryEquiv.norm_map, (subtypeₗᵢ E p volume).norm_map]

/-- Translation on `W^{1,p}_σ(E)` is translation on `W^{1,p}(E; E)`. -/
theorem subtypeₗᵢ_translateL (h : E) (u : SolenoidalW1p E p volume) :
    subtypeₗᵢ E p volume (translateL E p h u) =
      WeakDerivStep.translateLIE h (subtypeₗᵢ E p volume u) := by
  rw [translateL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, subtypeₗᵢ_mk]

/-- Translation on `W^{1,p}_σ(E)` translates the field in `Lᵖ`. -/
theorem coe_toLpL_translateL (h : E) (u : SolenoidalW1p E p volume) :
    (toLpL E p volume (translateL E p h u) : Lp E p (volume : Measure E)) =
      (volume : Measure E).translateLp p h (toLpL E p volume u) := by
  rw [coe_toLpL_apply, coe_toLpL_apply, subtypeₗᵢ_translateL, WeakDerivStep.topBaseL_translateLIE]

/-- Translation on `W^{1,p}_σ(E)` translates the weak derivative in `Lᵖ`. -/
theorem weakFDerivL_translateL (h : E) (u : SolenoidalW1p E p volume) :
    weakFDerivL E p volume (translateL E p h u) =
      (volume : Measure E).translateLp p h (weakFDerivL E p volume u) := by
  rw [weakFDerivL_apply, weakFDerivL_apply, subtypeₗᵢ_translateL,
    WeakDerivStep.topWeakFDerivL_translateLIE]

/-- Translation by zero on `W^{1,p}_σ(E)` is the identity. -/
@[simp]
theorem translateL_zero (u : SolenoidalW1p E p volume) : translateL E p 0 u = u :=
  ext (WeakDerivStep.ext_prev_weakFDeriv (by
    rw [subtypeₗᵢ_translateL, WeakDerivStep.prev_translateLIE, Measure.translateLp_zero]) (by
    rw [subtypeₗᵢ_translateL, WeakDerivStep.weakFDeriv_translateLIE, Measure.translateLp_zero]))

/-- Translating by `h₁ + h₂` on `W^{1,p}_σ(E)` is translating by `h₂` and then by `h₁`. -/
theorem translateL_add (h₁ h₂ : E) (u : SolenoidalW1p E p volume) :
    translateL E p (h₁ + h₂) u = translateL E p h₁ (translateL E p h₂ u) :=
  ext (WeakDerivStep.ext_prev_weakFDeriv (by
    simp only [subtypeₗᵢ_translateL, WeakDerivStep.prev_translateLIE, Measure.translateLp_add,
      LinearIsometryEquiv.trans_apply]) (by
    simp only [subtypeₗᵢ_translateL, WeakDerivStep.weakFDeriv_translateLIE,
      Measure.translateLp_add, LinearIsometryEquiv.trans_apply]))

/-- Translation on `W^{1,p}_σ(E)` preserves the norm. -/
@[simp]
theorem norm_translateL (h : E) (u : SolenoidalW1p E p volume) : ‖translateL E p h u‖ = ‖u‖ := by
  rw [← (subtypeₗᵢ E p volume).norm_map, subtypeₗᵢ_translateL, LinearIsometryEquiv.norm_map,
    (subtypeₗᵢ E p volume).norm_map]

/-- **Translation differences are controlled by the gradient.** For `u ∈ W^{1,p}_σ(E)`,
`‖u (· + h) - u‖_p ≤ ‖h‖ ‖∇u‖_p`. -/
theorem norm_translateLp_toLpL_sub_le (h : E) (u : SolenoidalW1p E p volume) :
    ‖(volume : Measure E).translateLp p h (toLpL E p volume u) -
        (toLpL E p volume u : Lp E p (volume : Measure E))‖ ≤
      ‖h‖ * ‖weakFDerivL E p volume u‖ := by
  have key : ‖(volume : Measure E).translateLp p h (toLpL E p volume u) -
      (toLpL E p volume u : Lp E p (volume : Measure E))‖ₑ ≤
      ENNReal.ofReal ‖h‖ * ‖weakFDerivL E p volume u‖ₑ := by
    rw [Measure.enorm_translateLp_sub, Lp.eNorm_def]
    refine (((hasWeakFDerivOn u).hasWeakLineDerivOn h).eLpNorm_comp_add_sub_le
      Fact.out).trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((Lp.aestronglyMeasurable _).apply_continuousLinearMap h) (ae_of_all _ fun x ↦ ?_) p)
    rw [mul_comm]
    exact (weakFDerivL E p volume u x).le_opNorm h
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg h)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-- Pairing a translated field in `L²` with `v ∈ H¹_σ(E)` is pairing the field with the translate
of `v` in the opposite direction. -/
theorem inner_translateLp_toLpL (h : E) (x : Lp E 2 (volume : Measure E))
    (v : SolenoidalW1p E 2 volume) :
    ⟪(volume : Measure E).translateLp 2 h x, (toLpL E 2 volume v : Lp E 2 (volume : Measure E))⟫_ℝ =
      ⟪x, (toLpL E 2 volume (translateL E 2 (-h) v) : Lp E 2 (volume : Measure E))⟫_ℝ := by
  rw [coe_toLpL_translateL, LinearIsometryEquiv.inner_map_eq_flip, Measure.translateLp_symm]

/-- The change of variables `x ↦ x + h` in `∫ ⟪F, G⟫` for the Hilbert–Schmidt inner product. -/
private theorem integral_hilbertSchmidtInner_translateLp (h : E)
    (F G : Lp (E →L[ℝ] E) 2 (volume : Measure E)) :
    ∫ x, ((volume : Measure E).translateLp 2 h F x).hilbertSchmidtInner (G x) =
      ∫ x, (F x).hilbertSchmidtInner ((volume : Measure E).translateLp 2 (-h) G x) := by
  refine (Measure.integral_translateLp (mu := volume)
    (fun x (A : E →L[ℝ] E) ↦ A.hilbertSchmidtInner (G x)) h F).trans (integral_congr_ae ?_)
  filter_upwards [Measure.coeFn_translateLp (mu := volume) (-h) G] with x hx
  rw [hx, Function.comp_apply, sub_eq_add_neg]

/-- The divergence of a translated matrix field, tested against `v`, is the divergence of the field
tested against the translate of `v` in the opposite direction. -/
theorem divergenceL_translateLp (h : E) (F : Lp (E →L[ℝ] E) 2 (volume : Measure E))
    (v : SolenoidalW1p E 2 volume) :
    divergenceL volume ((volume : Measure E).translateLp 2 h F) v =
      divergenceL volume F (translateL E 2 (-h) v) := by
  rw [divergenceL_apply_apply, divergenceL_apply_apply, weakFDerivL_translateL,
    integral_hilbertSchmidtInner_translateLp]

/-- The gradient form of a translated field, tested against `v`, is the gradient form of the field
tested against the translate of `v` in the opposite direction. -/
theorem gradientForm_translateL (h : E) (u v : SolenoidalW1p E 2 volume) :
    gradientForm volume (translateL E 2 h u) v = gradientForm volume u (translateL E 2 (-h) v) := by
  rw [gradientForm_apply_apply, gradientForm_apply_apply, weakFDerivL_translateL h u,
    weakFDerivL_translateL (-h) v, integral_hilbertSchmidtInner_translateLp]

end SolenoidalW1p

open SolenoidalW1p

/-- The tensor product of translated fields is the translate of the tensor product. -/
theorem tensorLpL_translateLp (h : E) (x y : Lp E 4 (volume : Measure E)) :
    tensorLpL 2 ((volume : Measure E).translateLp 4 h x) ((volume : Measure E).translateLp 4 h y) =
      (volume : Measure E).translateLp 2 h (tensorLpL 2 x y) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tensorLpL (p := 2) ((volume : Measure E).translateLp 4 h x)
      ((volume : Measure E).translateLp 4 h y),
    Measure.coeFn_translateLp (mu := volume) h x, Measure.coeFn_translateLp (mu := volume) h y,
    Measure.coeFn_translateLp (mu := volume) h (tensorLpL 2 x y),
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      (coeFn_tensorLpL (p := 2) x y)] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄]
  exact h₅.symm

/-- **Translates of weak solutions of the linear Stokes system.** If `u` is a weak solution of the
linear Stokes system on `(a, b)` with the forces `f` and `div F`, then its translate
`u (· + h)` is a weak solution with the forces `f (· + h)` and `div F (· + h)`. -/
theorem IsLinearStokesSolution.translate {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
    {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} {u : ℝ → SolenoidalW1p E 2 volume} (h : E)
    (hu : IsLinearStokesSolution ν f F a b u) :
    IsLinearStokesSolution ν (fun t ↦ (volume : Measure E).translateLp 2 h (f t))
      (fun t ↦ (volume : Measure E).translateLp 2 h (F t)) a b
      (fun t ↦ translateL E 2 h (u t)) where
  memLp := (translateL E 2 h).comp_memLp' hu.memLp
  hasWeakLineDerivOn v := by
    refine ((hu.hasWeakLineDerivOn (translateL E 2 (-h) v)).congr_ae
      (.of_forall fun t ↦ ?_)).congr_ae_deriv (.of_forall fun t ↦ ?_)
    · dsimp only
      rw [coe_toLpL_translateL h (u t), inner_translateLp_toLpL]
    · dsimp only
      rw [inner_translateLp_toLpL, divergenceL_translateLp, gradientForm_translateL]

namespace IsNavierStokesWeakSolution

variable {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule} {u : ℝ → SolenoidalW1p E 2 volume}

/-- **Translates of weak solutions of the Navier–Stokes equations.** In dimension `d ∈ {2, 3, 4}`,
let `a < b`, `f ∈ L¹(a, b; L²)` and let `u` be a weak solution of the Navier–Stokes equations on
`(a, b)` with initial value `u₀`, which agrees almost everywhere with a path `w` continuous on
`[a, b]` with values in `L²_σ(E)`. Then the translate `u (· + h)` is a weak solution with the force
`f (· + h)` and the initial value `u₀ (· + h)`. -/
theorem translate (hd : finrank ℝ E ∈ Icc 2 4) (hab : a < b) (h : E)
    (hu : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule} (hw : ContinuousOn w (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (hw₀ : w a = u₀) :
    IsNavierStokesWeakSolution ν (fun t ↦ (volume : Measure E).translateLp 2 h (f t))
      (translateSolenoidalLpL E 2 h u₀) a b (fun t ↦ translateL E 2 h (u t)) := by
  set U : ℝ → Lp E 4 (volume : Measure E) :=
    fun t ↦ WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume (u t))
  have hL := (hu.isLinearStokesSolution hd hf
    (.of_forall fun t ↦ coeFn_toLpL_ae_eq_toLpFourL hd (u t))).translate h
  have hF : (fun t ↦ (volume : Measure E).translateLp 2 h (-tensorLpL 2 (U t) (U t))) =
      fun t ↦ -tensorLpL 2 ((volume : Measure E).translateLp 4 h (U t))
        ((volume : Measure E).translateLp 4 h (U t)) :=
    funext fun t ↦ by rw [map_neg, tensorLpL_translateLp]
  rw [hF] at hL
  refine hL.isNavierStokesWeakSolution hd hab (.of_forall fun t ↦ ?_)
    (((translateSolenoidalLpL E 2 h).continuous.comp_continuousOn hw)) ?_ (by simp only
      [Function.comp_apply, hw₀])
  · rw [coe_toLpL_translateL]
    exact Measure.coeFn_translateLp_ae_eq h (coeFn_toLpL_ae_eq_toLpFourL hd (u t))
  · filter_upwards [hwu] with t ht
    refine Subtype.ext ?_
    rw [Function.comp_apply, coe_translateSolenoidalLpL_apply, ← ht, coe_toLpL_translateL]

end IsNavierStokesWeakSolution

end TauCeti

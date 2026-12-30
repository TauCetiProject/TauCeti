/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import TauCeti.Analysis.Normed.Operator.AntilinearPart
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Cayley.Defect
public import TauCeti.Geometry.Symplectic.SkewEndomorphism
public import TauCeti.MeasureTheory.Function.Lp.Operator.BoundedContinuousMultiplication
import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction.Parameter
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Geometry.Symplectic.Floer.Linearization.ZeroLeft
import TauCeti.MeasureTheory.Function.Lp.Deriv

/-!
# The universal Floer section over a linear space of perturbations of the complex structure

Let `J_t` be a family of complex structures compatible with a symplectic form `ω` on a
finite-dimensional real vector space `V`, `H_t` a time-dependent Hamiltonian and `K` a compact
subset of `ℝ × V`. Perturbations of `J` are parametrized by the separable Banach space
`TauCeti.SymplecticForm.CayleyCarrier` of smooth functions `B(t, y)` supported in `K`, with values
in the endomorphisms that are skew for `ω`. The perturbation `B` has the Cayley coordinate
`C = (B + J B J) / 2` (`TauCeti.SymplecticForm.carrierCayleyCoord`), and corresponds to the family
`J'` with `(1 + C) J' = (1 - C) J`.

Fix a bounded reference map `w` of the cylinder and `2 < p`, so that the elements `ξ` of `W^{1,p}`
are continuous. For `u = w + ξ`, multiplying the Floer operator of `J'` by `1 + C` removes the
inverse in the definition of `J'`. The result is the **universal Floer section**

`𝓕(ξ, B) = (1 + C(t, u)) ∂_s u + (1 - C(t, u)) J(t, u) (∂_t u - X_{H_t}(u))`,

a map `W^{1,p} × CayleyCarrier → Lᵖ` on a whole Banach space, without restriction on the size of
`B`. It takes `S` for `∂_s w` and `T` for `∂_t w - X_{H_t}(w)`, which have to be in `Lᵖ`; the
difference `X_{H_t}(w + ξ) - X_{H_t}(w)` is a bounded multiplier applied to `ξ`. The section is
smooth, because superposition is smooth on bounded continuous functions, and its derivative at a
solution is the linearized Floer operator, up to the factor `1 + C`, in the direction of `ξ`, and a
first-order change of the complex structure in the direction of `B`.

## Main definitions

* `TauCeti.SymplecticForm.CayleyCarrier`: the separable Banach space of perturbations.
* `TauCeti.SymplecticForm.carrierCayleyCoord`: the Cayley coordinate of a perturbation.
* `TauCeti.SymplecticForm.cayleyFloerSection`: the universal Floer section.

## Main results

* `TauCeti.SymplecticForm.contDiff_cayleyFloerSection`: the universal section is smooth.
* `TauCeti.SymplecticForm.cayleyFloerSection_eq_zero_of_floerOperator_eq_zero`: solutions of the
  Floer equation are zeros of the universal section.
* `TauCeti.SymplecticForm.fderiv_cayleyFloerSection_apply_inl_ae` and
  `TauCeti.SymplecticForm.fderiv_cayleyFloerSection_apply_inr_ae`: its two partial derivatives at a
  solution.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, Section 5.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2.
-/

public section

noncomputable section

open MeasureTheory Set Function Filter Topology TopologicalSpace TauCeti.CylinderSobolev
open TauCeti.StripSobolev (stripMeasure)
open BoundedContinuousFunction (operatorMulLpL coeFn_operatorMulLpL)
open scoped ENNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

open ContinuousLinearMap (antilinearPart antilinearPart_add antilinearPart_smul
  antilinearPart_zero)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ}
  {K : Compacts (ℝ × V)} {p : ℝ≥0∞}

/-! ### Perturbations of the complex structure -/

variable (ω K) in
/-- The separable Banach space of perturbations of a family of `ω`-compatible structures: it maps
injectively, continuously and with dense image to the smooth functions on `ℝ × V` supported in `K`
with values in the `ω`-skew endomorphisms. -/
abbrev CayleyCarrier : Type := SupportedInCarrier (ℝ × V) ω.skewEndomorphisms ⊤ K

/-- The Cayley coordinate `C = (B + J B J) / 2` at `(t, y)` of the perturbation `B` of `J`. -/
def carrierCayleyCoord (J : ℝ → V → AlmostComplexStructure V) (b : ω.CayleyCarrier K)
    (q : ℝ × V) : V →L[ℝ] V :=
  antilinearPart (J q.1 q.2).toLinearMap.toContinuousLinearMap
    (J q.1 q.2).toLinearMap.toContinuousLinearMap
    (supportedInCarrierMap (ℝ × V) ω.skewEndomorphisms ⊤ K b q : V →L[ℝ] V)

/-- The definition of the Cayley coordinate. -/
theorem carrierCayleyCoord_def (b : ω.CayleyCarrier K) (q : ℝ × V) :
    carrierCayleyCoord J b q = antilinearPart (J q.1 q.2).toLinearMap.toContinuousLinearMap
      (J q.1 q.2).toLinearMap.toContinuousLinearMap
      (supportedInCarrierMap (ℝ × V) ω.skewEndomorphisms ⊤ K b q : V →L[ℝ] V) := (rfl)

/-- The Cayley coordinate of a perturbation supported in `K` vanishes off `K`. -/
theorem carrierCayleyCoord_eq_zero_of_notMem (b : ω.CayleyCarrier K) {q : ℝ × V} (hq : q ∉ K) :
    carrierCayleyCoord J b q = 0 := by
  rw [carrierCayleyCoord_def, ContDiffMapSupportedIn.zero_on_compl _ hq, Pi.zero_apply,
    Submodule.coe_zero, antilinearPart_zero]

/-- The zero perturbation has the Cayley coordinate zero. -/
@[simp]
theorem carrierCayleyCoord_zero (q : ℝ × V) :
    carrierCayleyCoord J (0 : ω.CayleyCarrier K) q = 0 := by
  simp [carrierCayleyCoord_def]

/-- The Cayley coordinate is additive in the perturbation. -/
theorem carrierCayleyCoord_add (b c : ω.CayleyCarrier K) (q : ℝ × V) :
    carrierCayleyCoord J (b + c) q = carrierCayleyCoord J b q + carrierCayleyCoord J c q := by
  simp only [carrierCayleyCoord_def, map_add, add_apply, Submodule.coe_add, antilinearPart_add]

/-- The Cayley coordinate is homogeneous in the perturbation. -/
theorem carrierCayleyCoord_smul (r : ℝ) (b : ω.CayleyCarrier K) (q : ℝ × V) :
    carrierCayleyCoord J (r • b) q = r • carrierCayleyCoord J b q := by
  simp only [carrierCayleyCoord_def, map_smul, smul_apply, Submodule.coe_smul,
    antilinearPart_smul]

/-- The Cayley coordinate depends smoothly on the perturbation and the point together. -/
theorem contDiff_carrierCayleyCoord
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) :
    ContDiff ℝ (⊤ : ℕ∞) fun r : ω.CayleyCarrier K × (ℝ × V) ↦ carrierCayleyCoord J r.1 r.2 :=
  (hJ.comp contDiff_snd).antilinearPart (hJ.comp contDiff_snd)
    (B := fun r : ω.CayleyCarrier K × (ℝ × V) ↦
      (supportedInCarrierMap (ℝ × V) ω.skewEndomorphisms ⊤ K r.1 r.2 : V →L[ℝ] V))
    (ContDiff.comp (g := ω.skewEndomorphisms.subtypeL) (ContinuousLinearMap.contDiff _)
      (contDiff_supportedInCarrierMap_apply (ℝ × V) ω.skewEndomorphisms ⊤ K))

/-! ### The section -/

/-- The bounded continuous map `(s, t) ↦ (t̂, w(s, t), 0)`, where `t̂` is the time `t` clamped to
`[0, 1]`. -/
private def graphBase (w : ℝ × ℝ →ᵇ V) : ℝ × ℝ →ᵇ ℝ × V × V :=
  .ofNormedAddCommGroup (fun z : ℝ × ℝ ↦ (max 0 (min z.2 1), w z, (0 : V)))
    ((continuous_const.max (continuous_snd.min continuous_const)).prodMk
      (w.continuous.prodMk continuous_const)) (max 1 ‖w‖) fun z ↦ by
    refine norm_prod_le_iff.2 ⟨le_max_of_le_left ?_, norm_prod_le_iff.2
      ⟨le_max_of_le_right (w.norm_coe_le_norm z), by simp⟩⟩
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_right _ _)

variable [Fact (1 ≤ p)]

/-- The bounded continuous map `(s, t) ↦ (t̂, w(s, t), ξ(s, t))`. It is affine in `ξ`. -/
private def graphMap (w ξ : ℝ × ℝ →ᵇ V) : ℝ × ℝ →ᵇ ℝ × V × V :=
  graphBase w + ((ContinuousLinearMap.inr ℝ ℝ (V × V)).comp
    (ContinuousLinearMap.inr ℝ V V)).compLeftContinuousBounded (ℝ × ℝ) ξ

omit [FiniteDimensional ℝ V] in
private theorem graphMap_apply (w ξ : ℝ × ℝ →ᵇ V) (z : ℝ × ℝ) :
    graphMap w ξ z = (max 0 (min z.2 1), w z, ξ z) := by
  simp [graphMap, graphBase]

omit [FiniteDimensional ℝ V] in
private theorem contDiff_graphMap (w : ℝ × ℝ →ᵇ V) {n : WithTop ℕ∞} : ContDiff ℝ n (graphMap w) :=
  contDiff_const.add (ContinuousLinearMap.contDiff _)

/-- Superposition of a smooth function of `(b, t, y, v)` along the graph of `(w, ξ)` depends
smoothly on `ξ`, itself given linearly by an element of a normed space, and on `b`. -/
private theorem contDiff_compLeft_graphMap {X B G : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : B × (ℝ × V × V) → G}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (w : ℝ × ℝ →ᵇ V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) :
    ContDiff ℝ (⊤ : ℕ∞) fun r : X × B ↦
      BoundedContinuousFunction.compLeft (fun y ↦ f (r.2, y)) (graphMap w (e r.1)) :=
  (BoundedContinuousFunction.contDiff_compLeft_prodMk hf).comp
    (contDiff_snd.prodMk ((contDiff_graphMap w).comp (e.contDiff.comp contDiff_fst)))

/-- On the strip, superposition along the graph of `(w, ξ)` is `f(b, t, w, ξ)`. -/
private theorem compLeft_graphMap_ae {G : Type*} [NormedAddCommGroup G]
    {f : ℝ × V × V → G} (hf : Continuous f) (w ξ : ℝ × ℝ →ᵇ V) :
    ∀ᵐ z ∂stripMeasure, BoundedContinuousFunction.compLeft f (graphMap w ξ) z =
      f (z.2, w z, ξ z) := by
  filter_upwards [StripSobolev.ae_mem_openStrip] with z hz
  rw [BoundedContinuousFunction.compLeft_apply_of_isCompact
    (isCompact_closedBall (0 : ℝ × V × V) ‖graphMap w ξ‖) hf.continuousOn
    fun t ↦ mem_closedBall_zero_iff.2 ((graphMap w ξ).norm_coe_le_norm t), graphMap_apply,
    min_eq_left hz.2.2.le, max_eq_right hz.2.1.le]

private theorem contDiff_hamiltonianVectorField_top (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ ω.hamiltonianVectorField (H q.1) q.2 :=
  ω.contDiff_hamiltonianVectorField_uncurry (by simpa using hH)

/-- The multiplier `1 + C(t, w + ξ)` of the universal section. -/
private def sCoeff (J : ℝ → V → AlmostComplexStructure V) (b : ω.CayleyCarrier K)
    (w ξ : ℝ × ℝ →ᵇ V) : ℝ × ℝ →ᵇ V →L[ℝ] V :=
  .compLeft (fun y ↦ 1 + carrierCayleyCoord J b (y.1, y.2.1 + y.2.2)) (graphMap w ξ)

/-- The multiplier `(1 - C(t, w + ξ)) J(t, w + ξ)` of the universal section. -/
private def tCoeff (J : ℝ → V → AlmostComplexStructure V) (b : ω.CayleyCarrier K)
    (w ξ : ℝ × ℝ →ᵇ V) : ℝ × ℝ →ᵇ V →L[ℝ] V :=
  .compLeft (fun y ↦ (1 - carrierCayleyCoord J b (y.1, y.2.1 + y.2.2)) *
    (J y.1 (y.2.1 + y.2.2)).toLinearMap.toContinuousLinearMap) (graphMap w ξ)

variable (ω) in
/-- The average of the derivative of `X_{H_t}` on the segment from `w` to `w + ξ`. -/
private def xCoeff (H : ℝ → V → ℝ) (w ξ : ℝ × ℝ →ᵇ V) : ℝ × ℝ →ᵇ V →L[ℝ] V :=
  .compLeft (fun y ↦ hadamardFactor (ω.hamiltonianVectorField (H y.1)) y.2.1 (y.2.1 + y.2.2))
    (graphMap w ξ)

/-- **The universal Floer section** around the reference map `w`, for the Hamiltonian `H` and the
complex structures near `J` in Cayley coordinates. For `S = ∂_s w` and `T = ∂_t w - X_{H_t}(w)` it
sends `(ξ, b)` to `(1 + C) ∂_s u + (1 - C) J (∂_t u - X_{H_t}(u))`, where `u = w + ξ` and `C` is the
Cayley coordinate of `b` along the graph `(t, u)`; see `cayleyFloerSection_apply_ae`. -/
def cayleyFloerSection (J : ℝ → V → AlmostComplexStructure V) (H : ℝ → V → ℝ) (w : ℝ × ℝ →ᵇ V)
    (S T : Lp V p stripMeasure) (r : W1p V p × ω.CayleyCarrier K) : Lp V p stripMeasure :=
  operatorMulLpL stripMeasure p (sCoeff J r.2 w (continuousValue p r.1)) (S + derivSL p r.1) +
    operatorMulLpL stripMeasure p (tCoeff J r.2 w (continuousValue p r.1)) (T + derivTL p r.1 -
      operatorMulLpL stripMeasure p (ω.xCoeff H w (continuousValue p r.1)) (valueL p r.1))

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
  (w : ℝ × ℝ →ᵇ V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
include hJ

private theorem contDiff_carrierCayleyCoord_add :
    ContDiff ℝ (⊤ : ℕ∞) fun q : ω.CayleyCarrier K × (ℝ × V × V) ↦
      carrierCayleyCoord J q.1 (q.2.1, q.2.2.1 + q.2.2.2) :=
  (contDiff_carrierCayleyCoord hJ).comp (g := fun r : ω.CayleyCarrier K × (ℝ × V) ↦
    carrierCayleyCoord J r.1 r.2)
    (f := fun q : ω.CayleyCarrier K × (ℝ × V × V) ↦ (q.1, (q.2.1, q.2.2.1 + q.2.2.2))) (by fun_prop)

private theorem contDiff_sCoeff :
    ContDiff ℝ (⊤ : ℕ∞) fun r : X × ω.CayleyCarrier K ↦ sCoeff J r.2 w (e r.1) :=
  contDiff_compLeft_graphMap (contDiff_const.add (contDiff_carrierCayleyCoord_add hJ)) w e

private theorem contDiff_tCoeff :
    ContDiff ℝ (⊤ : ℕ∞) fun r : X × ω.CayleyCarrier K ↦ tCoeff J r.2 w (e r.1) :=
  contDiff_compLeft_graphMap ((contDiff_const.sub (contDiff_carrierCayleyCoord_add hJ)).mul
    (hJ.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun q : ω.CayleyCarrier K × (ℝ × V × V) ↦
      (q.2.1, q.2.2.1 + q.2.2.2)))) w e

omit hJ in
private theorem contDiff_xCoeff (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) fun r : X × ω.CayleyCarrier K ↦ ω.xCoeff H w (e r.1) := by
  have h := (ContDiff.contDiff_hadamardFactor_param
    (f := fun t ↦ ω.hamiltonianVectorField (H t)) (contDiff_hamiltonianVectorField_top hH)).comp
      (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun q : ω.CayleyCarrier K × (ℝ × V × V) ↦
        (q.2.1, q.2.2.1, q.2.2.1 + q.2.2.2))
  exact contDiff_compLeft_graphMap h w e

/-- Smoothness of the universal section, with `W^{1,p}` replaced by a normed space `X`. -/
private theorem contDiff_sectionAux (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (S T : Lp V p stripMeasure) (ds dt v : X →L[ℝ] Lp V p stripMeasure) :
    ContDiff ℝ (⊤ : ℕ∞) fun r : X × ω.CayleyCarrier K ↦
      operatorMulLpL stripMeasure p (sCoeff J r.2 w (e r.1)) (S + ds r.1) +
        operatorMulLpL stripMeasure p (tCoeff J r.2 w (e r.1)) (T + dt r.1 -
          operatorMulLpL stripMeasure p (ω.xCoeff H w (e r.1)) (v r.1)) := by
  have hM := (operatorMulLpL (𝕜 := ℝ) (E := V) (E' := V) stripMeasure p).contDiff (n := (⊤ : ℕ∞))
  have h₁ := hM.comp (contDiff_sCoeff (ω := ω) (K := K) hJ w e)
  have h₂ := hM.comp (contDiff_tCoeff (ω := ω) (K := K) hJ w e)
  have h₃ := hM.comp (contDiff_xCoeff (ω := ω) (K := K) w e hH)
  have h (l : X →L[ℝ] Lp V p stripMeasure) :
      ContDiff ℝ (⊤ : ℕ∞) fun r : X × ω.CayleyCarrier K ↦ l r.1 := l.contDiff.comp contDiff_fst
  exact (h₁.clm_apply (contDiff_const.add (h ds))).add
    (h₂.clm_apply ((contDiff_const.add (h dt)).sub (h₃.clm_apply (h v))))

end Smooth

/-- **The universal Floer section is smooth.** -/
theorem contDiff_cayleyFloerSection
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (w : ℝ × ℝ →ᵇ V) (S T : Lp V p stripMeasure) :
    ContDiff ℝ (⊤ : ℕ∞) (cayleyFloerSection (ω := ω) (K := K) J H w S T) :=
  contDiff_sectionAux hJ w (continuousValue p) hH S T (derivSL p) (derivTL p) (valueL p)

private theorem sCoeff_ae
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (b : ω.CayleyCarrier K) (w ξ : ℝ × ℝ →ᵇ V) :
    ∀ᵐ z ∂stripMeasure, sCoeff J b w ξ z = 1 + carrierCayleyCoord J b (z.2, w z + ξ z) :=
  compLeft_graphMap_ae (f := fun y ↦ 1 + carrierCayleyCoord J b (y.1, y.2.1 + y.2.2))
    (continuous_const.add ((contDiff_carrierCayleyCoord_add hJ).continuous.comp
      (Continuous.prodMk_right b))) w ξ

private theorem tCoeff_ae
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (b : ω.CayleyCarrier K) (w ξ : ℝ × ℝ →ᵇ V) :
    ∀ᵐ z ∂stripMeasure, tCoeff J b w ξ z = (1 - carrierCayleyCoord J b (z.2, w z + ξ z)) *
      (J z.2 (w z + ξ z)).toLinearMap.toContinuousLinearMap :=
  compLeft_graphMap_ae (f := fun y ↦ (1 - carrierCayleyCoord J b (y.1, y.2.1 + y.2.2)) *
      (J y.1 (y.2.1 + y.2.2)).toLinearMap.toContinuousLinearMap)
    ((continuous_const.sub ((contDiff_carrierCayleyCoord_add hJ).continuous.comp
      (Continuous.prodMk_right b))).mul (hJ.continuous.comp
        (by fun_prop : Continuous fun y : ℝ × V × V ↦ (y.1, y.2.1 + y.2.2)))) w ξ

/-- The multiplier `xCoeff` applied to `ξ` is `X_{H_t}(w + ξ) - X_{H_t}(w)`. -/
private theorem xCoeff_ae (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (w ξ : ℝ × ℝ →ᵇ V) :
    ∀ᵐ z ∂stripMeasure, ω.xCoeff H w ξ z (ξ z) =
      ω.hamiltonianVectorField (H z.2) (w z + ξ z) - ω.hamiltonianVectorField (H z.2) (w z) := by
  have hX := contDiff_hamiltonianVectorField_top (ω := ω) hH
  have h := compLeft_graphMap_ae
    (f := fun y ↦ hadamardFactor (ω.hamiltonianVectorField (H y.1)) y.2.1 (y.2.1 + y.2.2))
    ((ContDiff.contDiff_hadamardFactor_param
      (f := fun t ↦ ω.hamiltonianVectorField (H t)) hX).continuous.comp (by fun_prop :
        Continuous fun y : ℝ × V × V ↦ (y.1, y.2.1, y.2.1 + y.2.2))) w ξ
  filter_upwards [h] with z hz
  rw [ContDiff.sub_eq_hadamardFactor_apply (ω.hamiltonianVectorField (H z.2))
    ((hX.comp (contDiff_prodMk_right z.2)).of_le (by exact_mod_cast le_top)) (w z) (w z + ξ z),
    add_sub_cancel_left]
  exact DFunLike.congr_fun hz (ξ z)

/-- **The universal section pointwise.** For `u = w + ξ`, it is
`(1 + C) ∂_s u + (1 - C) J (∂_t u - X_{H_t}(u))`, with `C` and `J` taken at `(t, u(s, t))`. -/
theorem cayleyFloerSection_apply_ae
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hp : 2 < p) (hpt : p ≠ ∞) (w : ℝ × ℝ →ᵇ V)
    {S T : Lp V p stripMeasure}
    (hS : S =ᵐ[stripMeasure] fun z ↦ fderiv ℝ w z (1, 0))
    (hT : T =ᵐ[stripMeasure] fun z ↦
      fderiv ℝ w z (0, 1) - ω.hamiltonianVectorField (H z.2) (w z))
    (x : W1p V p) (b : ω.CayleyCarrier K) :
    cayleyFloerSection J H w S T (x, b) =ᵐ[stripMeasure] fun z ↦
      (1 + carrierCayleyCoord J b (z.2, w z + continuousValue p x z))
          (fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p stripMeasure) z).2.1) +
        (1 - carrierCayleyCoord J b (z.2, w z + continuousValue p x z))
          (J z.2 (w z + continuousValue p x z)
            (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2) (w z + continuousValue p x z))) := by
  set ξ := continuousValue p x
  rw [cayleyFloerSection]
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [coeFn_operatorMulLpL stripMeasure p (sCoeff J b w ξ) (S + derivSL p x),
    coeFn_operatorMulLpL stripMeasure p (tCoeff J b w ξ)
      (T + derivTL p x - operatorMulLpL stripMeasure p (ω.xCoeff H w ξ) (valueL p x)),
    coeFn_operatorMulLpL stripMeasure p (ω.xCoeff H w ξ) (valueL p x),
    sCoeff_ae hJ b w ξ, tCoeff_ae hJ b w ξ, xCoeff_ae (ω := ω) hH w ξ,
    Lp.coeFn_add S (derivSL p x), Lp.coeFn_add T (derivTL p x),
    Lp.coeFn_sub (T + derivTL p x) (operatorMulLpL stripMeasure p (ω.xCoeff H w ξ) (valueL p x)),
    hS, hT, coeFn_derivSL x, coeFn_derivTL x, valueL_ae_eq_continuousValue hp hpt x]
    with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hS hT hs ht hv
  rw [Pi.add_apply, h₁, h₂, h₄, h₅, h₇, h₉, Pi.add_apply, Pi.sub_apply, h₈, Pi.add_apply, h₃,
    hS, hT, hs, ht, hv, h₆]
  simp only [mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap']
  congr 3
  abel

/-! ### The derivative at a solution -/

/-- The pointwise computation behind the derivative of the universal section at a solution: the
factor `1 + C` is not differentiated, because the Floer operator vanishes. -/
private theorem hasDerivAt_one_add_apply {J' : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJ' : ContDiff ℝ 1 fun q : ℝ × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (b : ω.CayleyCarrier K) {u : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hF : fderiv ℝ u z (1, 0) + J' z.2 (u z) (fderiv ℝ u z (0, 1) -
      ω.hamiltonianVectorField (H z.2) (u z)) = 0) (v : V × V × V) :
    HasDerivAt (fun r : ℝ ↦ (1 + carrierCayleyCoord J b (z.2, u z + r • v.1))
      (fderiv ℝ u z (1, 0) + r • v.2.1 + J' z.2 (u z + r • v.1)
        (fderiv ℝ u z (0, 1) + r • v.2.2 -
          ω.hamiltonianVectorField (H z.2) (u z + r • v.1))))
      ((1 + carrierCayleyCoord J b (z.2, u z)) (ω.floerJetCoeff
        (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun z ↦ H z.2) u
          z v)) 0 := by
  have hline {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ℝ × V → G}
      (hg : ContDiff ℝ 1 g) : HasDerivAt (fun r : ℝ ↦ g (z.2, u z + r • v.1))
        (fderiv ℝ (fun y ↦ g (z.2, y)) (u z) v.1) 0 :=
    (((hg.comp (contDiff_prodMk_right z.2)).differentiable one_ne_zero (u z)).hasFDerivAt
      |>.hasLineDerivAt v.1)
  have hlin (a c : V) : HasDerivAt (fun r : ℝ ↦ a + r • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add a
  have hC := (hline (((contDiff_carrierCayleyCoord (K := K) (ω := ω) hJ).comp
    (contDiff_prodMk_right b)).of_le (by exact_mod_cast le_top))).const_add 1
  have hT := (hline hJ').clm_apply ((hlin (fderiv ℝ u z (0, 1)) v.2.2).sub
    (hline ((contDiff_hamiltonianVectorField_top (ω := ω) hH).of_le (by exact_mod_cast le_top))))
  have h := hC.clm_apply ((hlin (fderiv ℝ u z (1, 0)) v.2.1).add hT)
  refine (h.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)).congr_deriv ?_
  · simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply,
      LinearMap.coe_toContinuousLinearMap']
  simp only [zero_smul, add_zero, Function.comp_apply, Pi.add_apply, Pi.sub_apply,
    LinearMap.coe_toContinuousLinearMap']
  rw [hF, map_zero, zero_add, floerJetCoeff_apply, floerLinearizationCoeff_apply]
  simp only [stdComplexLineImag_eq, hamiltonianVectorField_const, fderiv_zero, Pi.zero_apply,
    zero_apply, sub_zero, LinearMap.coe_toContinuousLinearMap', map_sub]
  congr 1
  abel

section Derivative

variable
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hp : 2 < p) (hpt : p ≠ ∞) {w : ℝ × ℝ →ᵇ V}
    (hw : ContDiff ℝ 1 w) {S T : Lp V p stripMeasure}
    (hS : S =ᵐ[stripMeasure] fun z ↦ fderiv ℝ w z (1, 0))
    (hT : T =ᵐ[stripMeasure] fun z ↦
      fderiv ℝ w z (0, 1) - ω.hamiltonianVectorField (H z.2) (w z))
    {x : W1p V p} {b : ω.CayleyCarrier K} {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hux : ∀ z, u z = w z + continuousValue p x z)
include hJ hH hp hpt hw hS hT hu hux

/-- The universal section along the line through `(x, b)` in the direction `(η, c)`, when
`u = w + ξ` is `C¹`. -/
private theorem cayleyFloerSection_add_smul_ae (η : W1p V p) (c : ω.CayleyCarrier K) (r : ℝ) :
    cayleyFloerSection J H w S T ((x, b) + r • (η, c)) =ᵐ[stripMeasure] fun z ↦
      (1 + carrierCayleyCoord J (b + r • c) (z.2, u z + r • continuousValue p η z))
          (fderiv ℝ u z (1, 0) + r • ((η : Lp (V × V × V) p stripMeasure) z).2.1) +
        (1 - carrierCayleyCoord J (b + r • c) (z.2, u z + r • continuousValue p η z))
          (J z.2 (u z + r • continuousValue p η z)
            (fderiv ℝ u z (0, 1) + r • ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2) (u z + r • continuousValue p η z))) := by
  have hξ : (continuousValue p x : ℝ × ℝ → V) = u - w := by
    funext z
    simp [hux z]
  have hj := ae_eq_jet_continuousValue hp hpt x (by rw [hξ]; exact hu.sub hw)
  have h := cayleyFloerSection_apply_ae hJ hH hp hpt w hS hT (x + r • η) (b + r • c)
  rw [Prod.smul_mk, Prod.mk_add_mk]
  filter_upwards [h, hj, coeFn_W1p_add x (r • η), coeFn_W1p_smul r η] with z h₁ h₂ h₃ h₄
  have hd (e : ℝ × ℝ) : fderiv ℝ (u - ⇑w) z e = fderiv ℝ u z e - fderiv ℝ w z e := by
    rw [fderiv_sub (hu.differentiable one_ne_zero z) (hw.differentiable one_ne_zero z), sub_apply]
  have hv : w z + continuousValue p (x + r • η) z = u z + r • continuousValue p η z := by
    simp [hux z, add_assoc]
  rw [h₁, hv, h₃, h₄, h₂, hξ, StripSobolev.jet_apply]
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, hd, ← add_assoc,
    add_sub_cancel]

/-- **The derivative of the universal section in the perturbation.** At `(ξ, b)`, with `u = w + ξ`
of class `C¹`, the derivative in the direction `c` is the Cayley coordinate of `c` applied to the
Cayley defect `∂_s u - J (∂_t u - X_{H_t}(u))`. -/
theorem fderiv_cayleyFloerSection_apply_inr_ae (c : ω.CayleyCarrier K) :
    fderiv ℝ (cayleyFloerSection J H w S T) (x, b) (0, c) =ᵐ[stripMeasure] fun z ↦
      carrierCayleyCoord J c (z.2, u z) (ω.cayleyDefect J H u z) := by
  have hd := ((contDiff_cayleyFloerSection (K := K) hJ hH w S T).differentiable (by simp)
    (x, b)).hasFDerivAt.hasLineDerivAt (0, c)
  -- The coordinate `C` is affine in the perturbation, so the section is affine along the line.
  let f' (_ : ℝ) (z : ℝ × ℝ) : V := carrierCayleyCoord J c (z.2, u z) (ω.cayleyDefect J H u z)
  refine ae_eq_of_hasDerivAt_Lp (f' := f') (f := fun r z ↦
    (1 + carrierCayleyCoord J b (z.2, u z)) (fderiv ℝ u z (1, 0)) +
      (1 - carrierCayleyCoord J b (z.2, u z)) (J z.2 (u z)
        (fderiv ℝ u z (0, 1) - ω.hamiltonianVectorField (H z.2) (u z))) + r • f' 0 z)
    hd (.of_forall fun r ↦ ?_) (.of_forall fun z ↦ ?_)
  · filter_upwards [cayleyFloerSection_add_smul_ae hJ hH hp hpt hw hS hT hu hux 0 c r,
      Lp.coeFn_zero (V × V × V) p stripMeasure] with z h₁ h₂
    rw [h₁, Submodule.coe_zero, h₂]
    simp only [map_zero, FunLike.coe_zero, Pi.zero_apply, Prod.snd_zero,
      Prod.fst_zero, smul_zero, add_zero, carrierCayleyCoord_add, carrierCayleyCoord_smul,
      add_apply, sub_apply, smul_apply, one_apply_eq_self, f', cayleyDefect_def, map_sub,
      smul_sub]
    abel
  · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (f' 0 z)).const_add
      ((1 + carrierCayleyCoord J b (z.2, u z)) (fderiv ℝ u z (1, 0)) +
        (1 - carrierCayleyCoord J b (z.2, u z)) (J z.2 (u z)
          (fderiv ℝ u z (0, 1) - ω.hamiltonianVectorField (H z.2) (u z))))

variable {J' : ℝ → V → AlmostComplexStructure V}
    (hJ' : ContDiff ℝ 1 fun q : ℝ × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hrel : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, (1 + carrierCayleyCoord J b (t, y)) *
      (J' t y).toLinearMap.toContinuousLinearMap = (1 - carrierCayleyCoord J b (t, y)) *
        (J t y).toLinearMap.toContinuousLinearMap)
    (hF : ∀ z, ω.floerOperator (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u z = 0)
    (hM : MemLp (ω.floerJetCoeff (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u) ∞ stripMeasure)
include hrel hF

/-- **Solutions are zeros of the universal section.** If `u = w + ξ` solves the Floer equation of
`(J', H)`, where `(1 + C) J' = (1 - C) J` for the Cayley coordinate `C` of `b`, then the universal
section vanishes at `(ξ, b)`. -/
theorem cayleyFloerSection_eq_zero_of_floerOperator_eq_zero :
    cayleyFloerSection J H w S T (x, b) = 0 := by
  refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero V p stripMeasure).symm)
  have h := cayleyFloerSection_add_smul_ae (b := b) hJ hH hp hpt hw hS hT hu hux 0 0 0
  rw [zero_smul, add_zero] at h
  filter_upwards [h, StripSobolev.ae_mem_openStrip] with z hz hzS
  have hr := DFunLike.congr_fun (hrel z.2 ⟨hzS.2.1.le, hzS.2.2.le⟩ (u z))
    (fderiv ℝ u z (0, 1) - ω.hamiltonianVectorField (H z.2) (u z))
  have hF' : fderiv ℝ u z (1, 0) + J' z.2 (u z) (fderiv ℝ u z (0, 1) -
      ω.hamiltonianVectorField (H z.2) (u z)) = 0 := by
    simpa only [floerOperator_zero_left, LinearMap.coe_toContinuousLinearMap'] using hF z
  simp only [mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap'] at hr
  rw [hz]
  simp only [zero_smul, smul_zero, add_zero, Pi.zero_apply]
  rw [← hr, ← map_add, hF', map_zero]

include hJ' hM

/-- **The derivative of the universal section in `W^{1,p}` at a solution** is the linearized
operator, up to the factor `1 + C`, when the coefficients of the linearized operator are essentially
bounded on the cylinder. Where `1 + C` is invertible, the two operators differ by an invertible one
(`TauCeti.SymplecticForm.exists_isInvertible_fderiv_cayleyFloerSection_comp_inl_eq`). -/
theorem fderiv_cayleyFloerSection_apply_inl_ae (η : W1p V p) :
    fderiv ℝ (cayleyFloerSection J H w S T) (x, b) (η, 0) =ᵐ[stripMeasure] fun z ↦
      (1 + carrierCayleyCoord J b (z.2, u z)) (ω.floerSobolevOperator p
        (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun z ↦ H z.2) u
          η z) := by
  have hd := ((contDiff_cayleyFloerSection (K := K) hJ hH w S T).differentiable (by simp)
    (x, b)).hasFDerivAt.hasLineDerivAt (η, 0)
  refine ae_eq_of_hasDerivAt_Lp (f' := fun _ z ↦ (1 + carrierCayleyCoord J b (z.2, u z))
    (ω.floerSobolevOperator p (fun z y ↦ (J' z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u η z)) hd (.of_forall fun r ↦
        cayleyFloerSection_add_smul_ae hJ hH hp hpt hw hS hT hu hux η 0 r) ?_
  filter_upwards [StripSobolev.ae_mem_openStrip, ω.coeFn_floerSobolevOperator hM η,
    fst_ae_eq_continuousValue hp hpt η] with z hz hη hv
  rw [hη, ← hv]
  generalize (η : Lp (V × V × V) p stripMeasure) z = v
  -- The relation between `J` and `J'` turns the section into `(1 + C)` times the Floer operator.
  have hfac (r : ℝ) (y a c : V) : (1 + carrierCayleyCoord J (b + r • 0) (z.2, y)) a +
      (1 - carrierCayleyCoord J (b + r • 0) (z.2, y)) (J z.2 y c) =
        (1 + carrierCayleyCoord J b (z.2, y)) (a + J' z.2 y c) := by
    have h := DFunLike.congr_fun (hrel z.2 ⟨hz.2.1.le, hz.2.2.le⟩ y) c
    simp only [mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap'] at h
    rw [smul_zero, add_zero, map_add, ← h]
  simp only [hfac]
  exact hasDerivAt_one_add_apply hJ hJ' hH b
    (by simpa only [floerOperator_zero_left, LinearMap.coe_toContinuousLinearMap'] using hF z) v

end Derivative

end TauCeti.SymplecticForm

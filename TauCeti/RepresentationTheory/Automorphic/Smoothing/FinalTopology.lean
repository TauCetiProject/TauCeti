/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Convolution
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.DerivedAction
public import TauCeti.RepresentationTheory.Automorphic.Smoothing.Stage
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.FinalTopology.Operations
import TauCeti.RepresentationTheory.Automorphic.Smoothing.Convolution
import TauCeti.RepresentationTheory.Automorphic.Smoothing.Deriv

/-!
# Smoothing on the space of functions of uniform moderate growth

Let `G` be a second countable real Lie group and `Gf` a Hausdorff topological group, for instance
the archimedean and the finite adelic points of a reductive group, with left-invariant measures `μ`
and `m`, where `m` is s-finite and finite on compact sets. Let `K` be a height on `G × Gf` such that
some negative power of `K (·, 1)` is `μ`-integrable, and `Γ` a subgroup of `G × Gf`. The space
`UniformModerateGrowth I K Γ` of left `Γ`-invariant functions of uniform moderate growth carries the
locally convex final topology of its stages, and so does the space of adelic Schwartz functions.
This file proves that the operators `(R(Φ) f) x = ∫ p, Φ p * f (x * p) ∂(μ.prod m)` are continuous
on `UniformModerateGrowth I K Γ`, and that `R(Φ) f` also depends continuously on `Φ`. If `Gf` is
second countable, the convolution algebra of adelic Schwartz functions thus acts by continuous
operators.

Joint continuity in `Φ` and `f` is proved on the stages, for `Φ` of fixed support and level in the
finite variable and `f` of fixed level and exponent. It is not claimed for the final topologies.

## Main definitions

* `TauCeti.UniformModerateGrowth.toModerateGrowth`: a function of uniform moderate growth as a
  measurable function of moderate growth.
* `TauCeti.UniformModerateGrowth.smoothing hK`: the continuous operators `R(Φ)`, linear in `Φ`.

## Main results

* `TauCeti.UniformModerateGrowth.continuous_smoothing_left`: continuity in `Φ`.
* `TauCeti.UniformModerateGrowth.continuous_smoothing_ofStage`: joint continuity on the stages.
* `TauCeti.UniformModerateGrowth.smoothing_convolution`: `R(Φ * Φ') = R(Φ) R(Φ')`, if
  `Gf` is second countable.
* `TauCeti.UniformModerateGrowth.representation_smoothing`: `R(u) R(Φ) = R(u · Φ)` for `u` in the
  enveloping algebra.
* `TauCeti.UniformModerateGrowth.contRepresentation_smoothing`,
  `TauCeti.UniformModerateGrowth.smoothing_contRepresentation`: `R(y) R(Φ) = R(Φ (y⁻¹ ·))`, and
  `R(Φ) R(y) = R(Φ (· y⁻¹))` if the measures are also right invariant.
* `TauCeti.UniformModerateGrowth.smoothing_inclusion`: compatibility with a change of the height and
  of the group `Γ`.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.8, eq. (2.5.8.6), p. 18.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.UniformModerateGrowth

open adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf]
  [MeasurableSpace Gf] [BorelSpace Gf]
  {K K' : GroupHeight (G × Gf)} {Γ Γ' : Subgroup (G × Gf)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable (I K Γ) in
/-- The measurable function of moderate growth underlying a function of uniform moderate growth. -/
def toModerateGrowth [CompleteSpace E] (ν : Measure (G × Gf)) :
    UniformModerateGrowth I K Γ →ₗ[ℂ] K.moderateGrowthSubmodule ℂ ℂ ν :=
  LinearMap.codRestrict _ ((adelicSmoothFunctions I G Gf).val.toLinearMap ∘ₗ toSmooth I K Γ)
    fun f ↦ val_mem_moderateGrowthSubmodule_of_mem_uniformModerateGrowth ν (toSmooth_mem f)

@[simp]
theorem coe_toModerateGrowth [CompleteSpace E] (ν : Measure (G × Gf))
    (f : UniformModerateGrowth I K Γ) :
    (toModerateGrowth I K Γ ν f).val = (toSmooth I K Γ f).val :=
  (rfl)

/-- The inclusion of a stage does not change the underlying measurable function of moderate
growth. -/
@[simp]
theorem toModerateGrowth_ofStage [CompleteSpace E] (ν : Measure (G × Gf)) {J : OpenSubgroup Gf}
    {N : ℝ} (f : UniformGrowthStage I K Γ J.toSubgroup N) :
    toModerateGrowth I K Γ ν (ofStage I K Γ J N f) =
      UniformGrowthStage.toModerateGrowth I K Γ J.toSubgroup N ν f :=
  Subtype.ext <| by
    rw [coe_toModerateGrowth, toSmooth_ofStage, UniformGrowthStage.coe_toModerateGrowth]

variable [FiniteDimensional ℝ E] [I.Boundaryless] {μ : Measure G} [μ.IsMulLeftInvariant]
  {m : Measure Gf} [SFinite m] [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant]
  (hK : K.restrictFst.HasIntegrableInvPow μ)

variable [T2Space Gf]

/-- **Smoothing by adelic Schwartz functions** as continuous operators on the space of functions of
uniform moderate growth: `(R(Φ) f) x = ∫ p, Φ p * f (x * p) ∂(μ.prod m)`. -/
def smoothing : AdelicSchwartzFunction I K.restrictFst Gf →ₗ[ℂ]
    UniformModerateGrowth I K Γ →L[ℂ] UniformModerateGrowth I K Γ where
  toFun Φ := codRestrictL
    (AdelicSchwartzFunction.smoothing hK Φ ∘ₗ toModerateGrowth I K Γ (μ.prod m)) fun J N ↦ by
      obtain ⟨C, J', φ, rfl⟩ := Φ.exists_ofStage_eq
      exact ⟨J', N, ⟨UniformGrowthStage.smoothing Γ hK C J.toSubgroup J' N (m := m) φ,
        (UniformGrowthStage.continuous_smoothing Γ hK C J.toSubgroup J' N (m := m)).comp
          (.prodMk_right φ)⟩, fun f ↦ by simp [UniformGrowthStage.toSmooth_smoothing]⟩
  map_add' Φ Ψ := ContinuousLinearMap.ext fun f ↦ ext <| by simp
  map_smul' c Φ := ContinuousLinearMap.ext fun f ↦ ext <| by simp

variable (Φ Φ' : AdelicSchwartzFunction I K.restrictFst Gf) (f : UniformModerateGrowth I K Γ)

/-- On the underlying smooth functions `R(Φ)` is `TauCeti.AdelicSchwartzFunction.smoothing`. -/
theorem toSmooth_smoothing :
    toSmooth I K Γ (smoothing (m := m) hK Φ f) = AdelicSchwartzFunction.smoothing hK Φ
      (toModerateGrowth I K Γ (μ.prod m) f) := by
  simp [smoothing]

/-- `(R(Φ) f) x = ∫ p, Φ p * f (x * p) ∂(μ.prod m)`. -/
@[simp]
theorem toSmooth_smoothing_apply (x : G × Gf) :
    (toSmooth I K Γ (smoothing (m := m) hK Φ f)).val x =
      ∫ p, Φ p * (toSmooth I K Γ f).val (x * p) ∂μ.prod m := by
  simp [toSmooth_smoothing]

/-! ### Continuity in both variables -/

/-- On the stages `R(Φ) f` is the smoothing of the stages. In particular the level of `R(Φ) f` is
that of `Φ`, and its exponent is that of `f`. -/
theorem smoothing_ofStage {C : Compacts Gf} {J J' : OpenSubgroup Gf} {N : ℝ}
    (φ : adelicSchwartzStage I K.restrictFst (C : Set Gf) (J' : Subgroup Gf))
    (f : UniformGrowthStage I K Γ J.toSubgroup N) :
    smoothing (m := m) hK (.ofStage C J' φ) (ofStage I K Γ J N f) =
      ofStage I K Γ J' N (UniformGrowthStage.smoothing Γ hK C J.toSubgroup J' N (m := m) φ f) :=
  ext <| by
    rw [toSmooth_smoothing, toModerateGrowth_ofStage, toSmooth_ofStage,
      UniformGrowthStage.toSmooth_smoothing]

variable (Γ) in
/-- `R(Φ) f` depends continuously on the pair of `Φ` in a stage of adelic Schwartz functions and `f`
in a stage of functions of uniform moderate growth. -/
theorem continuous_smoothing_ofStage (C : Compacts Gf) (J J' : OpenSubgroup Gf) (N : ℝ) :
    Continuous fun p : adelicSchwartzStage I K.restrictFst (C : Set Gf) (J' : Subgroup Gf) ×
      UniformGrowthStage I K Γ J.toSubgroup N ↦
        smoothing (m := m) hK (.ofStage C J' p.1) (ofStage I K Γ J N p.2) := by
  simp only [smoothing_ofStage]
  exact (ofStage I K Γ J' N).continuous.comp
    (UniformGrowthStage.continuous_smoothing Γ hK C J.toSubgroup J' N)

/-- **For fixed `f`, the function `R(Φ) f` depends continuously on `Φ`** in the space of adelic
Schwartz functions. -/
theorem continuous_smoothing_left : Continuous fun Φ ↦ smoothing (m := m) hK Φ f := by
  obtain ⟨J, N, g, rfl⟩ := exists_ofStage_eq f
  have h := (AdelicSchwartzFunction.continuous_iff_continuous_comp
    ((ContinuousLinearMap.coeLM ℂ ∘ₗ smoothing (m := m) hK).flip (ofStage I K Γ J N g))).2
      fun C J' ↦ by
        simpa [Function.comp_def] using
          (continuous_smoothing_ofStage Γ hK C J J' N).comp (.prodMk_left g)
  exact h.congr fun Φ ↦ by simp

/-! ### Convolution, derivatives and translations -/

/-- **The convolution algebra of adelic Schwartz functions acts by continuous operators** on the
functions of uniform moderate growth, if `Gf` is second countable: `R(Φ * Φ') = R(Φ) R(Φ')`. -/
theorem smoothing_convolution [SecondCountableTopology Gf] :
    smoothing (m := m) hK
        (AdelicSchwartzFunction.convolution hK (.ofMeasureRCLike ℂ m) Φ Φ') =
      (smoothing (m := m) hK Φ ∘L smoothing (m := m) hK Φ' :
        UniformModerateGrowth I K Γ →L[ℂ] UniformModerateGrowth I K Γ) :=
  ContinuousLinearMap.ext fun f ↦ ext <| by
    rw [toSmooth_smoothing, AdelicSchwartzFunction.smoothing_convolution,
      ContinuousLinearMap.comp_apply, toSmooth_smoothing]
    congr 1
    exact Subtype.ext (by rw [coe_toModerateGrowth, toSmooth_smoothing])

/-- **Derivatives fall on the Schwartz function**: `R(u) (R(Φ) f) = R(u · Φ) f`, where `u` acts on
`Φ` by the derivative of left translation. -/
theorem representation_smoothing
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    UniformModerateGrowth.representation I K Γ u (smoothing (m := m) hK Φ f) =
      smoothing (m := m) hK (UniversalEnvelopingAlgebra.lift ℂ
        (AdelicSchwartzFunction.leftDerivedAction I Gf _) u Φ) f :=
  ext <| by
    rw [toSmooth_representation, toSmooth_smoothing, toSmooth_smoothing,
      AdelicSchwartzFunction.representation_smoothing]

/-- **Right translation of `R(Φ) f`** by `y` is the left translation of `Φ`:
`R(y) (R(Φ) f) = R(Φ (y⁻¹ ·)) f`. -/
theorem contRepresentation_smoothing (y : G × Gf) :
    contRepresentation I K Γ y (smoothing (m := m) hK Φ f) =
      smoothing (m := m) hK (AdelicSchwartzFunction.leftTranslate y Φ) f :=
  ext <| by
    rw [toSmooth_contRepresentation, toSmooth_smoothing, toSmooth_smoothing,
      AdelicSchwartzFunction.rightTranslate_smoothing]

/-- **Smoothing of a right translate**: `R(Φ) (R(y) f) = R(Φ (· y⁻¹)) f`, if the measures are also
right invariant, for instance if they are Haar measures on unimodular groups. -/
theorem smoothing_contRepresentation [μ.IsMulRightInvariant] [m.IsMulRightInvariant]
    (y : G × Gf) :
    smoothing (m := m) hK Φ (contRepresentation I K Γ y f) =
      smoothing (m := m) hK (AdelicSchwartzFunction.rightTranslate y⁻¹ Φ) f :=
  ext <| Subtype.ext <| funext fun x ↦ by
    have := hK.sigmaFinite
    have := topologicalGroup_of_lieGroup I ∞ (G := G)
    have h := integral_mul_right_eq_self (μ := μ.prod m)
      (fun p ↦ Φ (p * y⁻¹) * (toSmooth I K Γ f).val (x * p)) y
    simp only [toSmooth_smoothing_apply, toSmooth_contRepresentation, rightTranslate_apply,
      ← Prod.mul_def, AdelicSchwartzFunction.rightTranslate_apply]
    simpa [mul_assoc] using h

/-- **Change of the height and of the group.** If the height `K'` is polynomially dominated by `K`
and `Γ` is contained in `Γ'`, then the operators `R(Φ)` relative to `K` and `K'` agree on the
functions of uniform moderate growth relative to `K'` and `Γ'`. -/
theorem smoothing_inclusion (h : HasModerateGrowth K K') (hΓ : Γ ≤ Γ')
    (hK' : K'.restrictFst.HasIntegrableInvPow μ) (f : UniformModerateGrowth I K' Γ') :
    smoothing (m := m) hK Φ (inclusion hΓ h f) =
      inclusion hΓ h (smoothing (m := m) hK'
        (.changeHeight (GroupHeight.hasModerateGrowth_restrictFst h) Φ) f) :=
  ext <| Subtype.ext <| funext fun x ↦ by simp

end TauCeti.UniformModerateGrowth

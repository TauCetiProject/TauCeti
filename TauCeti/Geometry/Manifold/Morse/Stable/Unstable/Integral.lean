/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.FiniteVolume
public import TauCeti.Geometry.Manifold.Morse.Stable.OrbitIntegral
public import TauCeti.Geometry.Manifold.Morse.Stable.Unstable.Param
public import TauCeti.LinearAlgebra.Orientation.Basis
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Alternating
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Integrals of forms over the unstable manifolds

Let `X` be an adapted pseudo-gradient of a Morse function `f` on a compact manifold `M`, and `x` a
critical point of index `k`. This file defines the integral over the unstable manifold `W^u(x)` of a
`k`-form `θ` on `M`, for an orientation `o` of `W^u(x)`. The manifold `M` need not be orientable.

**The definition.** Take a Morse chart `φ` at `x` in which `X` is linear. The space `V` of
coordinates of negative weight parametrizes `W^u(x)`, by the map `u` of
`TauCeti.IsAdaptedPseudoGradient.unstableParam`, and an orientation of `W^u(x)` is given by an
orientation `o` of `V`, as in the integral Morse complex (`TauCeti.MorseOrientation`). The integral
is that of `u^* θ` over `V`: the integral of the function `(u^* θ)(b)` for the Haar measure of a
positively oriented basis `b` of `V`. The definition uses one basis, with its sign; every basis
gives the same value (`TauCeti.IsAdaptedPseudoGradient.unstableIntegral_eq_signBasis_mul`).

**Convergence.** Under the Morse–Smale condition the integrand is integrable for every continuous
form (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.integrable_mpullback_unstableParam`), since
`W^u(x)` closes up to a compact cell with corners. So the integral is additive. It depends only on
the values of `θ` at the points of `W^u(x)`.

**Low index.** When `x` has index `0`, the integral is the value `θ(x)`, up to the sign of the
orientation. When it has index `1`, `W^u(x)` is made of `x` and of two trajectories leaving `x` in
opposite directions, and the integral is a difference of two orbit integrals
(`TauCeti.IsAdaptedPseudoGradient.orbitIntegral`).

**Forms with nonzero integral.** For every neighbourhood `U` of `x` there is a smooth form which
vanishes off `U` and has a nonzero integral over `W^u(x)`: the form `ρ · g^* det`, where `g` is a
smooth map from `M` to `V` inverting `u` near `x`, `det` is the determinant form of a basis of `V`,
and `ρ ≥ 0` is a bump function at `x`. Its pullback to `V` is `(ρ ∘ u) det`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.unstableIntegral`: the integral of a `k`-form over the unstable
  manifold of a critical point of index `k`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `unstableIntegral_eq_integral` and `unstableIntegral_eq_integral_unstableFrame`: the integral in a
  positively oriented basis, and in terms of the unstable frame.
* `unstableIntegral_neg_orientation`: reversing the orientation reverses the sign.
* `abs_unstableIntegral`: the absolute value of the integral, in any basis.
* `IsMorseSmale.unstableIntegral_add`, `unstableIntegral_smul`: linearity.
* `unstableIntegral_congr`: the integral depends only on the values of the form on `W^u(x)`.
* `unstableIntegral_mpullback_flow`: the integral is invariant under the flow.
* `unstableIntegral_of_morseIndex_eq_zero`, `unstableIntegral_of_morseIndex_eq_one`: the integral
  over the unstable manifold of a critical point of index `0` and `1`.
* `exists_unstableIntegral_ne_zero`: a form concentrated near `x` with nonzero integral.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the Witten complex with the Morse complex by integration over the unstable
  manifolds).
-/

public section

noncomputable section

open Function Manifold MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {x : M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {k : ℕ}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {φ : MorseChart E f x}
  (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
  (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = k)

/-- **The integral of a form over an unstable manifold.** For a critical point `x` of index `k`, a
Morse chart `φ` at `x` and an orientation `o` of its coordinates of negative weight, the integral
over `W^u(x)`, oriented by `o`, of a `k`-form `θ` on `M`: the integral of the pullback of `θ` along
the parametrization `TauCeti.IsAdaptedPseudoGradient.unstableParam` of `W^u(x)`, against any
positively oriented basis (`TauCeti.IsAdaptedPseudoGradient.unstableIntegral_eq_integral`). It is
an integral over `W^u(x)` only when `X` is linear in `φ` (the hypothesis `hφ`, satisfied for
instance by the chart of orientation data); for other charts it is just a formula. -/
def unstableIntegral (θ : RoughForm 𝓘(ℝ, E) M ℝ k) : ℝ :=
  letI b := finBasisOfFinrankEq ℝ ({i // φ.weight i < 0} → ℝ)
    (φ.finrank_negativeWeight_fun.trans hk)
  ((o.reindex ℝ _ (finCongr hk)).signBasis b : ℝ) *
    ∫ c, mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) (hX.unstableParam φ) θ c b ∂b.addHaar

variable {hX o hk}

/-- The integral over an unstable manifold in an arbitrary basis of the coordinates of negative
weight, with the sign of the basis relative to the orientation. -/
theorem unstableIntegral_eq_signBasis_mul (θ : RoughForm 𝓘(ℝ, E) M ℝ k)
    (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ)) :
    hX.unstableIntegral o hk θ = ((o.reindex ℝ _ (finCongr hk)).signBasis b : ℝ) *
      ∫ c, mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) (hX.unstableParam φ) θ c b
        ∂b.addHaar :=
  Basis.integral_signed_apply_eq _ _ b _

/-- The absolute value of the integral over an unstable manifold does not depend on the orientation:
it is that of the integral of the pullback in any basis. -/
theorem abs_unstableIntegral (θ : RoughForm 𝓘(ℝ, E) M ℝ k)
    (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ)) :
    |hX.unstableIntegral o hk θ| =
      |∫ c, mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) (hX.unstableParam φ) θ c b
        ∂b.addHaar| := by
  rw [unstableIntegral_eq_signBasis_mul θ b, abs_mul]
  rcases Int.units_eq_one_or ((o.reindex ℝ _ (finCongr hk)).signBasis b) with h | h <;> simp [h]

/-- The integral over an unstable manifold is the integral of the pullback along its
parametrization, against any positively oriented basis. -/
theorem unstableIntegral_eq_integral (θ : RoughForm 𝓘(ℝ, E) M ℝ k)
    (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ))
    (hb : b.orientation = o.reindex ℝ _ (finCongr hk)) :
    hX.unstableIntegral o hk θ =
      ∫ c, mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) (hX.unstableParam φ) θ c b
        ∂b.addHaar := by
  rw [unstableIntegral_eq_signBasis_mul θ b, ← hb]
  simp

/-- **Reversing the orientation of an unstable manifold reverses the integral over it.** -/
@[simp]
theorem unstableIntegral_neg_orientation (θ : RoughForm 𝓘(ℝ, E) M ℝ k) :
    hX.unstableIntegral (-o) hk θ = -hX.unstableIntegral o hk θ := by
  simp only [unstableIntegral, Orientation.reindex_neg, Orientation.signBasis_neg]
  simp

/-- The integral over an unstable manifold is homogeneous. -/
@[simp]
theorem unstableIntegral_smul (a : ℝ) (θ : RoughForm 𝓘(ℝ, E) M ℝ k) :
    hX.unstableIntegral o hk (a • θ) = a * hX.unstableIntegral o hk θ := by
  rw [unstableIntegral, unstableIntegral, mul_left_comm, ← integral_const_mul a]
  congr 1
  refine integral_congr_ae (.of_forall fun c ↦ ?_)
  exact (mpullback_apply _ (a • θ) c _).trans (congrArg (a * ·) (mpullback_apply _ θ c _).symm)

variable (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
  fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
include hφ

/-- **The integral over an unstable manifold, on the unstable frame.** The coefficient of the form
is its value on the frame of `W^u(x)` given by the unstable frame on a positively oriented
basis. -/
theorem unstableIntegral_eq_integral_unstableFrame (θ : RoughForm 𝓘(ℝ, E) M ℝ k)
    (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ))
    (hb : b.orientation = o.reindex ℝ _ (finCongr hk)) :
    hX.unstableIntegral o hk θ = ∫ c, θ (hX.unstableParam φ c) (fun i ↦
      hX.unstableFrame φ (hX.unstableParam φ c) (b i)) ∂b.addHaar := by
  rw [unstableIntegral_eq_integral θ b hb]
  refine integral_congr_ae (.of_forall fun c ↦ (mpullback_apply _ θ c b).trans ?_)
  rw [hX.mfderiv_unstableParam hφ]
  -- Up to a beta reduction on the right, the two sides print identically. They differ only in
  -- instance arguments: on the left `b i` is a tangent vector at `c`, the argument of the
  -- derivative, and on the right an element of the model space, the domain of the unstable frame.
  -- The instances of the tangent space are those of the model space, and `rfl` unfolds them.
  rfl

/-- The integral over an unstable manifold depends only on the values of the form there. -/
theorem unstableIntegral_congr (hf : IsMorse 𝓘(ℝ, E) f) {θ η : RoughForm 𝓘(ℝ, E) M ℝ k}
    (h : ∀ y ∈ hX.flow.unstableSet x, θ y = η y) :
    hX.unstableIntegral o hk θ = hX.unstableIntegral o hk η := by
  rw [unstableIntegral, unstableIntegral]
  congr 1
  refine integral_congr_ae (.of_forall fun c ↦ ?_)
  exact congrArg (fun α : ({i // φ.weight i < 0} → ℝ) [⋀^Fin k]→L[ℝ] ℝ ↦ α _)
    (mpullback_apply_congr (h _ (hX.unstableParam_mem_unstableSet hφ hf c)))

/-- The integral over an unstable manifold of a form which vanishes there is zero. -/
theorem unstableIntegral_eq_zero (hf : IsMorse 𝓘(ℝ, E) f) {θ : RoughForm 𝓘(ℝ, E) M ℝ k}
    (h : ∀ y ∈ hX.flow.unstableSet x, θ y = 0) : hX.unstableIntegral o hk θ = 0 := by
  rw [unstableIntegral_congr hφ hf (η := (0 : ℝ) • θ) fun y hy ↦ by simp [h y hy],
    unstableIntegral_smul, zero_mul]

/-- **The integral over an unstable manifold is invariant under the flow**, which acts on `W^u(x)`
by the scalings `c ↦ e^t c` of the parameters. -/
theorem unstableIntegral_mpullback_flow (hf : IsMorse 𝓘(ℝ, E) f) (t : ℝ)
    (θ : RoughForm 𝓘(ℝ, E) M ℝ k) :
    hX.unstableIntegral o hk (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flow t) θ) =
      hX.unstableIntegral o hk θ := by
  have hu := (hX.isSmoothEmbedding_unstableParam hφ hf).isImmersion.contMDiff
  let L : ({i // φ.weight i < 0} → ℝ) →L[ℝ] ({i // φ.weight i < 0} → ℝ) :=
    Real.exp t • .id ℝ _
  have hcomp : hX.flow t ∘ hX.unstableParam φ = hX.unstableParam φ ∘ L :=
    funext fun c ↦ hX.flow_unstableParam hφ t c
  have hdim := φ.finrank_negativeWeight_fun.trans hk
  rw [unstableIntegral, unstableIntegral]
  set b := finBasisOfFinrankEq ℝ ({i // φ.weight i < 0} → ℝ) hdim
  set F : ({i // φ.weight i < 0} → ℝ) → ℝ := fun c ↦
    mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) (hX.unstableParam φ) θ c b
  have hval (c : {i // φ.weight i < 0} → ℝ) :
      mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) (hX.unstableParam φ)
        (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flow t) θ) c b =
          Real.exp t ^ k * F (Real.exp t • c) := by
    rw [← mpullback_comp_at (hu.mdifferentiable (by simp) c)
      ((hX.contMDiff_flow_apply t).mdifferentiable (by simp) _), hcomp,
      mpullback_comp_apply_of_hasFDerivAt L.hasFDerivAt (hu.mdifferentiable (by simp) _)]
    refine (ContinuousAlternatingMap.map_smul_univ
      (mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) (hX.unstableParam φ) θ (L c) :
        ({i // φ.weight i < 0} → ℝ) [⋀^Fin k]→L[ℝ] ℝ)
      (fun _ ↦ Real.exp t) b).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    -- `L c` is `e^t • c` by definition. It cannot be rewritten as the base point of the form,
    -- whose value at a point lies in the tangent space at that point, a type depending on it.
    rfl
  simp only [hval]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ F _ (hR := (Real.exp_pos t).le),
    hdim, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]

/-- **The integral over the unstable manifold of a critical point of index `0`** is the value at the
point, with the sign of the orientation. -/
theorem unstableIntegral_of_morseIndex_eq_zero {hk : manifoldMorseIndex 𝓘(ℝ, E) f x = 0}
    (θ : RoughForm 𝓘(ℝ, E) M ℝ 0) (b : Basis (Fin 0) ℝ ({i // φ.weight i < 0} → ℝ)) :
    hX.unstableIntegral o hk θ = ((o.reindex ℝ _ (finCongr hk)).signBasis b : ℝ) * θ x 0 := by
  rw [unstableIntegral_eq_signBasis_mul θ b, b.addHaar_eq_dirac, integral_dirac]
  congr 1
  refine (mpullback_apply _ θ 0 b).trans ?_
  rw [hX.unstableParam_zero hφ]
  exact congrArg (θ x) (Subsingleton.elim _ _)

/-- **The orbit integral on a ray of parameters.** The trajectory of `u(c)` is the image of the ray
through `c`, and the substitution `r = e^s` turns the orbit integral of a `1`-form `θ` into its
integral along the ray. -/
private theorem integrableOn_and_orbitIntegral_unstableParam (hf : IsMorse 𝓘(ℝ, E) f)
    (θ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (c : {i // φ.weight i < 0} → ℝ) :
    IntegrableOn (fun r : ℝ ↦ θ.val (hX.unstableParam φ (r • c)) fun _ ↦
        hX.unstableFrame φ (hX.unstableParam φ (r • c)) c) (Ioi 0) ∧
      hX.orbitIntegral θ (hX.unstableParam φ c) =
        ∫ r in Ioi (0 : ℝ), θ.val (hX.unstableParam φ (r • c)) fun _ ↦
          hX.unstableFrame φ (hX.unstableParam φ (r • c)) c := by
  have h : hX.orbitIntegrand θ (hX.unstableParam φ c) = fun s ↦ Real.exp s •
      θ.val (hX.unstableParam φ (Real.exp s • c)) fun _ ↦
        hX.unstableFrame φ (hX.unstableParam φ (Real.exp s • c)) c := by
    funext s
    rw [orbitIntegrand_apply, hX.flow_unstableParam hφ, ← hX.unstableFrame_unstableParam_self hφ hf]
    simp only [map_smul]
    exact ((θ.val _).map_smul_univ (fun _ ↦ Real.exp s) _).trans (by simp)
  have hi := integrable_orbitIntegrand (hX := hX) hf θ (hX.unstableParam φ c)
  rw [h] at hi
  exact ⟨(integrable_comp_exp _).1 hi, by
    rw [orbitIntegral_def, h]
    exact integral_comp_exp (E := ℝ) fun r ↦ θ.val (hX.unstableParam φ (r • c)) fun _ ↦
      hX.unstableFrame φ (hX.unstableParam φ (r • c)) c⟩

/-- **The integral over the unstable manifold of a critical point of index `1`** is a difference of
two orbit integrals. For a basis `b` of the line of coordinates of negative weight, `W^u(x)` is made
of `x` and of the trajectories of the points of parameters `b 0` and `-b 0`; an orientation of
`W^u(x)` agrees with the direction of the flow along one of them, and not along the other. -/
theorem unstableIntegral_of_morseIndex_eq_one (hf : IsMorse 𝓘(ℝ, E) f)
    {hk : manifoldMorseIndex 𝓘(ℝ, E) f x = 1} (θ : SmoothForm 𝓘(ℝ, E) M ℝ 1)
    (b : Basis (Fin 1) ℝ ({i // φ.weight i < 0} → ℝ)) :
    hX.unstableIntegral o hk θ.val = ((o.reindex ℝ _ (finCongr hk)).signBasis b : ℝ) *
      (hX.orbitIntegral θ (hX.unstableParam φ (b 0)) -
        hX.orbitIntegral θ (hX.unstableParam φ (-b 0))) := by
  set G : ℝ → ℝ := fun r ↦ θ.val (hX.unstableParam φ (r • b 0)) fun _ ↦
    hX.unstableFrame φ (hX.unstableParam φ (r • b 0)) (b 0)
  obtain ⟨hi, h⟩ := integrableOn_and_orbitIntegral_unstableParam (hX := hX) hφ hf θ (b 0)
  obtain ⟨hi', h'⟩ := integrableOn_and_orbitIntegral_unstableParam (hX := hX) hφ hf θ (-b 0)
  -- On the opposite ray the frame changes sign.
  have hneg : (fun r : ℝ ↦ θ.val (hX.unstableParam φ (r • -b 0)) fun _ ↦
      hX.unstableFrame φ (hX.unstableParam φ (r • -b 0)) (-b 0)) = fun r ↦ -G (-r) := by
    funext r
    simp only [G, map_neg]
    rw [show r • -b 0 = -r • b 0 by simp]
    generalize hX.unstableParam φ (-r • b 0) = y
    have h := (θ.val y).map_smul_univ (fun _ ↦ -1) fun _ ↦ hX.unstableFrame φ y (b 0)
    simpa using h
  rw [hneg] at hi' h'
  have hG' : IntegrableOn G (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio, ← (Measure.measurePreserving_neg
      (volume : Measure ℝ)).integrableOn_comp_preimage measurableEmbedding_neg]
    simpa [Function.comp_def] using hi'.neg
  rw [unstableIntegral_eq_signBasis_mul _ b, h, h', integral_neg, sub_neg_eq_add,
    integral_comp_neg_Ioi, neg_zero, add_comm (∫ r in Ioi (0 : ℝ), _),
    intervalIntegral.integral_Iic_add_Ioi hG' hi]
  congr 1
  let A : ℝ ≃L[ℝ] ({i // φ.weight i < 0} → ℝ) :=
    ((Basis.singleton (Fin 1) ℝ).equiv b (.refl _)).toContinuousLinearEquiv
  have hA (r : ℝ) : A r = r • b 0 := by
    rw [← mul_one r, ← smul_eq_mul, map_smul, smul_eq_mul, mul_one]
    exact congrArg (r • ·) (by simpa using (Basis.singleton (Fin 1) ℝ).equiv_apply 0 b (.refl _) :
      (Basis.singleton (Fin 1) ℝ).equiv b (.refl _) 1 = b 0)
  have hmap : b.addHaar = volume.map A := by
    rw [← Basis.addHaar_singleton (ι := Fin 1), Basis.map_addHaar]
    congr 1
    exact Basis.eq_of_apply_eq fun j ↦ by simp [A]
  rw [hmap]
  refine (A.toHomeomorph.measurableEmbedding.integral_map _).trans
    (integral_congr_ae (.of_forall fun r ↦ ?_))
  refine (mpullback_apply _ θ.val (A r) b).trans ?_
  rw [hX.mfderiv_unstableParam hφ, hA]
  -- After `i = 0` the two sides print identically. As in
  -- `unstableIntegral_eq_integral_unstableFrame`, they differ only in instance arguments, where
  -- `b 0` is a tangent vector of the parameter space on the left and an element of the model space
  -- on the right. `rfl` unfolds these instances, which the reducible `rfl` run by `rw` does not.
  exact congrArg (θ.val _) (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)

/-- Under the Morse–Smale condition, the pullback of a continuous form of degree `k` to the
unstable manifold of a critical point of index `k` is integrable. -/
theorem IsMorseSmale.integrable_mpullback_unstableParam (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = k)
    {θ : RoughForm 𝓘(ℝ, E) M ℝ k} (hθ : IsSmoothForm 𝓘(ℝ, E) 0 θ)
    (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ)) :
    Integrable (fun c ↦ mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E)
      (hX.unstableParam φ) θ c b) b.addHaar :=
  h.integrable_mpullback_of_range_eq_unstableSet hf
    (x := ⟨x, mem_criticalPoints_iff_mfderiv_eq_zero.2 φ.mfderiv_self⟩) hk
    ((hX.isSmoothEmbedding_unstableParam hφ hf).of_le (by simp)) (hX.range_unstableParam hφ hf) hθ b

/-- **The integral over an unstable manifold is additive** on continuous forms, under the
Morse–Smale condition, which makes these integrals converge absolutely. -/
theorem IsMorseSmale.unstableIntegral_add (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    {θ η : RoughForm 𝓘(ℝ, E) M ℝ k} (hθ : IsSmoothForm 𝓘(ℝ, E) 0 θ)
    (hη : IsSmoothForm 𝓘(ℝ, E) 0 η) :
    hX.unstableIntegral o hk (θ + η) =
      hX.unstableIntegral o hk θ + hX.unstableIntegral o hk η := by
  rw [unstableIntegral, unstableIntegral, unstableIntegral, ← mul_add,
    ← integral_add (h.integrable_mpullback_unstableParam hφ hf hk hθ _)
      (h.integrable_mpullback_unstableParam hφ hf hk hη _)]
  congr 1
  refine integral_congr_ae (.of_forall fun c ↦ ?_)
  exact (mpullback_apply _ (θ + η) c _).trans
    (congrArg₂ (· + ·) (mpullback_apply _ θ c _) (mpullback_apply _ η c _)).symm

/-- **A smooth inverse of the parametrization near the critical point.** There are a smooth map `g`
from `M` to the coordinates of negative weight and a neighbourhood `O` of `x` such that the
parameters of the points of `O` are bounded, and `g ∘ u` is the identity near each of them. -/
private theorem exists_contMDiffMap_comp_unstableParam_eventuallyEq_id (hf : IsMorse 𝓘(ℝ, E) f) :
    ∃ g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, {i // φ.weight i < 0} → ℝ), {i // φ.weight i < 0} → ℝ⟯,
      ∃ O ∈ 𝓝 x, ∃ r : ℝ, ∀ c, hX.unstableParam φ c ∈ O →
        c ∈ Metric.ball 0 r ∧ g ∘ hX.unstableParam φ =ᶠ[𝓝 c] id := by
  have hemb := (hX.isSmoothEmbedding_unstableParam hφ hf).isEmbedding
  have hu0 := hX.unstableParam_zero hφ
  -- The negative coordinates of the chart, extended to a smooth map on `M`.
  obtain ⟨g, hg⟩ := ((φ.negativeCoord.toContinuousLinearMap.contMDiff.comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas φ.mem_maximalAtlas)).exists_contMDiffMap_eventuallyEq
      (φ.toChart.open_source.mem_nhds φ.mem_source))
  have hgu : ∀ᶠ c in 𝓝 0, g (hX.unstableParam φ c) = c := by
    filter_upwards [(hemb.continuous.tendsto' 0 x hu0).eventually hg,
      hX.eventually_unstableParam_eq hφ] with c hc hc'
    rw [hc]
    simp [hc'.2, φ.toChart.right_inv hc'.1]
  obtain ⟨r, hr, hrg⟩ := Metric.eventually_nhds_iff_ball.1 hgu
  -- The parameters near `0` are those of the points near `x`, since `u` is an embedding.
  have h := Metric.ball_mem_nhds (0 : {i // φ.weight i < 0} → ℝ) hr
  rw [hemb.isInducing.nhds_eq_comap, hu0, Filter.mem_comap] at h
  obtain ⟨O, hO, hOr⟩ := h
  exact ⟨g, O, hO, r, fun c hc ↦
    ⟨hOr hc, Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hOr hc)) hrg⟩⟩

/-- **A form concentrated near the critical point.** For every neighbourhood `U` of `x` there is a
smooth `k`-form on `M` which vanishes off `U` and whose integral over `W^u(x)` is not zero. -/
theorem exists_unstableIntegral_ne_zero (hf : IsMorse 𝓘(ℝ, E) f)
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = k) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ θ : SmoothForm 𝓘(ℝ, E) M ℝ k, (∀ y ∉ U, θ.val y = 0) ∧
      hX.unstableIntegral o hk θ.val ≠ 0 := by
  let b := finBasisOfFinrankEq ℝ ({i // φ.weight i < 0} → ℝ)
    (φ.finrank_negativeWeight_fun.trans hk)
  set u := hX.unstableParam φ
  have hu : ContMDiff 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) ∞ u :=
    (hX.isSmoothEmbedding_unstableParam hφ hf).isImmersion.contMDiff
  obtain ⟨g, O, hO, r, hOr⟩ :=
    exists_contMDiffMap_comp_unstableParam_eventuallyEq_id (hX := hX) hφ hf
  -- A bump function supported in `U ∩ O`, and the form `ρ g^* det`.
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, E)
    isOpen_interior.isClosed_compl isClosed_singleton (disjoint_singleton_right.2
      (not_not.2 (mem_interior_iff_mem_nhds.2 (Filter.inter_mem hU hO))))
  have hρ (y : M) (hy : ρ y ≠ 0) : y ∈ U ∩ O :=
    interior_subset (not_not.1 fun h ↦ hy (hρ0 h))
  set κ := SmoothForm.const (F := ℝ) b.continuousDet
  refine ⟨SmoothForm.funSMulₗ ρ (SmoothForm.mpullback g g.contMDiff κ), fun y hy ↦ ?_, ?_⟩
  · have : ρ y = 0 := by_contra fun h ↦ hy (hρ y h).1
    simp [this]
  -- The coefficient of the pullback is `ρ ∘ u`.
  have hval (c : {i // φ.weight i < 0} → ℝ) :
      mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) u
        (SmoothForm.funSMulₗ ρ (SmoothForm.mpullback g g.contMDiff κ)).val c b = ρ (u c) := by
    refine (mpullback_apply u _ c b).trans ?_
    rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_mpullback]
    by_cases hc : ρ (u c) = 0
    · simp [hc]
    -- Where `ρ ∘ u` does not vanish, `g ∘ u` is the identity near `c`.
    have h1 : mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) u
        (mpullback 𝓘(ℝ, E) 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) g κ.val) c b = 1 := by
      rw [← mpullback_comp_at (hu.mdifferentiable (by simp) c)
        (g.contMDiff.mdifferentiable (by simp) (u c)), (hOr c (hρ _ hc).2).2.mpullback_eq,
        mpullback_id]
      exact (SmoothForm.const_apply _ c b).trans b.continuousDet_self
    exact (congrArg (ρ (u c) * ·) ((mpullback_apply u _ c b).symm.trans h1)).trans (mul_one _)
  rw [unstableIntegral_eq_signBasis_mul _ b, integral_congr_ae (.of_forall hval)]
  refine mul_ne_zero (by exact_mod_cast (Orientation.signBasis _ b).ne_zero) (ne_of_gt ?_)
  have hcont : Continuous fun c ↦ ρ (u c) := ρ.contMDiff.continuous.comp hu.continuous
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero ?_ (fun c ↦ (hρI _).1) (x := 0)
    (by simp [u, hX.unstableParam_zero hφ, hρ1 rfl])
  exact .of_support_subset_isCompact (isCompact_closedBall 0 r) fun c hc ↦
    Metric.ball_subset_closedBall (hOr c (hρ _ hc).2).1

end IsAdaptedPseudoGradient

end TauCeti

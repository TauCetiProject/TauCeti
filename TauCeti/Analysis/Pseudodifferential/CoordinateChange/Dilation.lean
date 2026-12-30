/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Expansion
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Extension
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.IteratedFDeriv.ScaledDirections

/-!
# Frequency dilations and the terms of a change of coordinates

The `k`-th term `Tₖ(f) = TauCeti.kuranishiTerm κ ψ f k` of the expansion of a symbol under a change
of coordinates `κ` contains `k` frequency derivatives, and `κ` acts linearly on the frequencies. So
the terms are compatible with frequency dilations: if `g(z, t η) = c f(z, η)` for `(z, η)` near the
image `(κ x, (Dκ(x)*)⁻¹ ξ)` of `(x, ξ)` under the cotangent map of `κ`, then
`t ^ k Tₖ(g)(x, t ξ) = c Tₖ(f)(x, ξ)` (`TauCeti.pow_smul_kuranishiTerm_smul`).

For `g = f` this says that `Tₖ` maps functions homogeneous of degree `μ` to functions homogeneous of
degree `μ - k`. Two different functions `f` and `g` occur for symbols depending on a parameter which
is dilated together with the frequency.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- The dilation `(x, y, η) ↦ (x, y, t η)` of the frequency variable of an amplitude. -/
private def frequencyDilation (n : ℕ) (t : ℝ) :
    (CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) →L[ℝ]
      CoordinateSpace n × CoordinateSpace n × CoordinateSpace n :=
  (ContinuousLinearMap.id ℝ _).prodMap
    ((ContinuousLinearMap.id ℝ _).prodMap (t • ContinuousLinearMap.id ℝ _))

private theorem frequencyDilation_apply (t : ℝ) (x y η : CoordinateSpace n) :
    frequencyDilation n t (x, y, η) = (x, y, t • η) := by
  simp [frequencyDilation]

/-- Each frequency derivative of a smooth function on `ℝⁿ × ℝⁿ × ℝⁿ` contributes a factor `t` under
the frequency dilation by `t`. -/
private theorem iteratedFDerivAlong_comp_frequencyDilation
    {F : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (hF : ContDiff ℝ ∞ F) (t : ℝ) (γ β : List (Fin n)) (x y ξ : CoordinateSpace n) :
    iteratedFDerivAlong ℝ (amplitudeDirections [] γ β) (fun q ↦ F (frequencyDilation n t q))
        (x, y, ξ) =
      t ^ β.length • iteratedFDerivAlong ℝ (amplitudeDirections [] γ β) F (x, y, t • ξ) := by
  have hdir : (amplitudeDirections [] γ β).map (frequencyDilation n t) =
      γ.map (fun j ↦ (0, EuclideanSpace.single j 1, 0)) ++
        β.map (fun j ↦ t • (0, 0, EuclideanSpace.single j 1)) := by
    simp [amplitudeDirections_def, Function.comp_def, frequencyDilation_apply]
  rw [iteratedFDerivAlong_comp_of_hasFDerivAt (fun z ↦ (frequencyDilation n t).hasFDerivAt) hF _
      (by simp), hdir, iteratedFDerivAlong_append,
    iteratedFDerivAlong_map_smul hF (fun _ ↦ t) _ _ (by simp),
    iteratedFDerivAlong_const_smul (n := ∞) (hF.iteratedFDerivAlong _ (by simp)) _ _ (by simp),
    ← iteratedFDerivAlong_append, frequencyDilation_apply]
  simp [amplitudeDirections_def]

/-- **The terms of a change of coordinates under a frequency dilation.** Let `κ` be a diffeomorphism
between open sets of `ℝⁿ` and `x` a point of its source. If `g(z, t η) = c f(z, η)` for all `(z, η)`
near the image `(κ x, (Dκ(x)*)⁻¹ ξ)` of `(x, ξ)` under the cotangent map of `κ`, then the `k`-th
terms of the expansions of `g` and `f` satisfy `t ^ k Tₖ(g)(x, t ξ) = c Tₖ(f)(x, ξ)`: each of the
`k` frequency derivatives contributes a factor `t`. -/
theorem pow_smul_kuranishiTerm_smul
    {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)}
    (hκ : ContDiffOn ℝ ∞ κ κ.source) (hκ' : ContDiffOn ℝ ∞ κ.symm κ.target)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {f g : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {x ξ : CoordinateSpace n} (hx : x ∈ κ.source) {t c : ℝ}
    (h : ∀ᶠ p in 𝓝 (κ x, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ x)) ξ),
      g (p.1, t • p.2) = c • f p) (k : ℕ) :
    t ^ k • kuranishiTerm κ ψ g k (x, t • ξ) = c • kuranishiTerm κ ψ f k (x, ξ) := by
  -- Near `x`, `κ` agrees with a global diffeomorphism `κ'`, whose Kuranishi amplitudes are smooth.
  obtain ⟨N, hN, hxN, -, κ', hκ'c, -, hκ'Φ, hNκ⟩ :=
    κ.exists_eqOn_homeomorph_isUnit_hadamardFactor hκ hκ' le_top hx
  have hev : (κ : CoordinateSpace n → CoordinateSpace n) =ᶠ[𝓝 x] κ' :=
    eventually_of_mem (hN.mem_nhds hxN) fun y hy ↦ (hNκ hy).symm
  rw [hev.eq_of_nhds, hev.fderiv_eq] at h
  rw [(hev.kuranishiCoefficient ψ g _).kuranishiTerm_eq k,
    (hev.kuranishiCoefficient ψ f _).kuranishiTerm_eq k]
  -- The substitution `(x', y, η) ↦ (κ' x', (Φ(x', y)⁻¹)* η)` is continuous at `(x, x, ξ)`.
  have hN' : ContDiff ℝ ∞ fun w : CoordinateSpace n × CoordinateSpace n ↦
      ContinuousLinearMap.adjoint (Ring.inverse (hadamardFactor κ' w.2 w.1)) :=
    contDiff_iff_contDiffAt.2 fun w ↦ (((ContDiff.contDiff_hadamardFactor_uncurry κ' hκ'c).comp
      (contDiff_snd.prodMk contDiff_fst)).contDiffAt.inverse (hκ'Φ _ _)).clm_adjoint
  have hθ : Continuous fun q : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n ↦
      (κ' q.1, ContinuousLinearMap.adjoint (Ring.inverse (hadamardFactor κ' q.2.1 q.1)) q.2.2) :=
    (κ'.continuous.comp continuous_fst).prodMk
      ((hN'.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).clm_apply
        (continuous_snd.comp continuous_snd))
  have hd : (fun q ↦ kuranishiCoefficient κ' ψ g (frequencyDilation n t q)) =ᶠ[𝓝 (x, x, ξ)]
      c • kuranishiCoefficient κ' ψ f := by
    have h' := (hθ.tendsto' (x, x, ξ) _ (by rw [hadamardFactor_self])).eventually h
    filter_upwards [h'] with ⟨x', y, η⟩ hq
    rw [frequencyDilation_apply, kuranishiCoefficient_apply, map_smul, hq, Pi.smul_apply,
      kuranishiCoefficient_apply, smul_comm]
  have hF := contDiff_kuranishiCoefficient hκ'c hκ'Φ hψ hg
  rw [kuranishiTerm_apply, kuranishiTerm_apply, smul_comm (t ^ k), smul_comm c,
    Finset.smul_sum (r := t ^ k), Finset.smul_sum (r := c)]
  refine congrArg (((-Complex.I) ^ k / k.factorial : ℂ) • ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
  have key := (hd.iteratedFDerivAlong (𝕜 := ℝ)
    (amplitudeDirections [] (List.ofFn w) (List.ofFn w))).eq_of_nhds
  rw [iteratedFDerivAlong_comp_frequencyDilation hF, List.length_ofFn,
    iteratedFDerivAlong_const_smul (n := ∞) (contDiff_kuranishiCoefficient hκ'c hκ'Φ hψ hf) _ _
      (by simp)] at key
  exact key

end TauCeti

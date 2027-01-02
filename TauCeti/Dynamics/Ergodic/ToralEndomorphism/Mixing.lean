/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ToralEndomorphism.Ergodic
public import TauCeti.Dynamics.Ergodic.MixingOfOrder
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Equicontinuity
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.InnerProductSpace.Orthonormal.WeakSpace
import TauCeti.Dynamics.PeriodicPts.Preperiodic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Ergodic toral endomorphisms are mixing

Let `T = toralEndomorphism A` be ergodic for the Haar probability on `UnitAddTorus ι`. By the
Fourier criterion (`TauCeti.ergodic_toralEndomorphism_iff`) every nonzero frequency `m` has an
infinite orbit under the frequency map `F : n ↦ Aᵀ *ᵥ n`, that is, it is not preperiodic, so the
frequencies `F^[k] m` leave every finite set
(`Function.tendsto_iterate_cofinite_of_not_isPreperiodicPt`).

The Koopman operator of `T^[k]` sends the monomial `mFourier m` to `mFourier (F^[k] m)`
(`TauCeti.mFourier_iterate_toralEndomorphism`). For `f ∈ L²` the inner products
`⟪f, mFourier (F^[k] m)⟫` are conjugates of the coefficients of `f` along the orthonormal
monomials, which tend to `0` along the cofinite filter by Bessel's inequality
(`Orthonormal.tendsto_inner_cofinite`), so `⟪f, U^k mFourier m⟫ → ⟪f, 1⟫ ⟪1, mFourier m⟫` for
every `m`. Both sides are linear in the second argument, and the correlations `g ↦ ⟪f, U^k g⟫` are
`‖f‖`-Lipschitz for all `k`, hence equicontinuous, so the convergence passes from the span of the
monomials to its closure, all of `L²`
(`TauCeti.tendsto_inner_compMeasurePreserving_iterate_toralEndomorphism`). Indicators of measurable
sets give strong mixing (`TauCeti.mixingAlong_iterateMulAct_toralEndomorphism`,
`TauCeti.isMixingOfOrder_one_toralEndomorphism`).

## Main results

* `TauCeti.tendsto_inner_compMeasurePreserving_iterate_toralEndomorphism`: correlations of `L²`
  functions under an ergodic toral endomorphism converge to the product of the conjugate of the
  first mean and the second mean (the inner product is conjugate linear in the first argument).
* `TauCeti.mixingAlong_iterateMulAct_toralEndomorphism`,
  `TauCeti.isMixingOfOrder_one_toralEndomorphism`: an ergodic toral endomorphism is strongly
  mixing.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, Chapter 1, §1.7 (mixing: an ergodic endomorphism of a compact abelian group is strongly
  mixing). We follow its argument: the frequencies along an infinite orbit leave every finite set,
  so the Fourier coefficients at them tend to `0`, and the convergence passes from the characters to
  all of `L²`.
* M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*, Graduate Texts in
  Mathematics 259, Springer, 2011, Chapter 2, §2.7 (strong mixing, and its verification on a
  dense set of functions).
-/

public section

open MeasureTheory Matrix Set Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℤ}

/-- The pullback of the monomial `mFourier n` by the `k`-th iterate of the toral endomorphism of
`A` is the monomial at `(Aᵀ *ᵥ ·)^[k] n`. -/
theorem mFourier_iterate_toralEndomorphism (A : Matrix ι ι ℤ) (n : ι → ℤ) (k : ℕ)
    (x : UnitAddTorus ι) :
    mFourier n ((toralEndomorphism A)^[k] x) = mFourier ((Aᵀ *ᵥ ·)^[k] n) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply', toralEndomorphism_def,
      mFourier_smulVecHom]

/-- The Koopman operator of the `k`-th iterate of a measure-preserving toral endomorphism sends
the monomial `mFourierLp 2 n` to `mFourierLp 2 ((Aᵀ *ᵥ ·)^[k] n)`. -/
theorem compMeasurePreserving_iterate_toralEndomorphism_mFourierLp
    (hT : MeasurePreserving (toralEndomorphism A) (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)
      (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) (n : ι → ℤ) (k : ℕ) :
    Lp.compMeasurePreserving _ (hT.iterate k) (mFourierLp 2 n) =
      mFourierLp 2 ((Aᵀ *ᵥ ·)^[k] n) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (mFourierLp 2 n) (hT.iterate k),
    (hT.iterate k).quasiMeasurePreserving.ae_eq_comp (coeFn_mFourierLp 2 n),
    coeFn_mFourierLp 2 ((Aᵀ *ᵥ ·)^[k] n)] with x h₁ h₂ h₃
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁, h₃, h₂, mFourier_iterate_toralEndomorphism]

/-- **Correlations with a monomial.** If the toral endomorphism `T` of `A` preserves the product
of the Haar probabilities on the circle factors and every nonzero frequency has an infinite orbit
under `n ↦ Aᵀ *ᵥ n`, then `⟪f, mFourier m ∘ T^[k]⟫ → ⟪f, 1⟫ ⟪1, mFourier m⟫` for `f ∈ L²`: for
`m ≠ 0` the left side is the conjugate of the Fourier coefficient of `f` at the frequency
`(Aᵀ *ᵥ ·)^[k] m`, and these frequencies leave every finite set. -/
theorem tendsto_inner_compMeasurePreserving_iterate_toralEndomorphism_mFourierLp
    (hT : MeasurePreserving (toralEndomorphism A) (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)
      (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle))
    (horb : ∀ n : ι → ℤ, n ≠ 0 → (range fun k : ℕ ↦ (Aᵀ *ᵥ ·)^[k] n).Infinite)
    (f : Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) (m : ι → ℤ) :
    Tendsto (fun k : ℕ ↦ ⟪f, Lp.compMeasurePreserving _ (hT.iterate k) (mFourierLp 2 m)⟫_ℂ)
      atTop (𝓝 (⟪f, mFourierLp 2 0⟫_ℂ * ⟪mFourierLp 2 0, mFourierLp 2 m⟫_ℂ)) := by
  classical
  simp only [compMeasurePreserving_iterate_toralEndomorphism_mFourierLp hT]
  have hon := orthonormal_iff_ite.1 (orthonormal_mFourier (d := ι))
  by_cases hm : m = 0
  · subst hm
    have h0 (k : ℕ) : (Aᵀ *ᵥ ·)^[k] (0 : ι → ℤ) = 0 :=
      Function.iterate_fixed (mulVec_zero _) k
    simp only [h0, hon, ite_true, mul_one]
    exact tendsto_const_nhds
  -- the coefficients of `f` along the orthonormal monomials tend to zero
  have hcoeff : Tendsto (fun j ↦ ⟪f, mFourierLp 2 j⟫_ℂ) cofinite (𝓝 0) := by
    simpa only [Function.comp_def, inner_conj_symm, map_zero] using
      (Complex.continuous_conj.tendsto 0).comp (orthonormal_mFourier.tendsto_inner_cofinite f)
  have hwand : ¬Function.IsPreperiodicPt (Aᵀ *ᵥ ·) m := fun hp ↦
    horb m hm (Function.forwardOrbit_def _ m ▸ hp.finite_forwardOrbit)
  simp only [hon, Ne.symm hm, ite_false, mul_zero]
  exact hcoeff.comp (Function.tendsto_iterate_cofinite_of_not_isPreperiodicPt hwand)

/-- **Correlations of an ergodic toral endomorphism.** If the toral endomorphism `T` of `A`
preserves the product `ν` of the Haar probabilities on the circle factors and every nonzero
frequency has an infinite orbit under `n ↦ Aᵀ *ᵥ n` (that is, `T` is ergodic,
`TauCeti.ergodic_toralEndomorphism_iff`), then for all `f, g ∈ L²(ν)`,
`⟪f, g ∘ T^[k]⟫ → ⟪f, 1⟫ ⟪1, g⟫` as `k → ∞`. The measure `ν` is the volume
(`TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle`); it is the measure of Mathlib's Fourier basis
`UnitAddTorus.mFourierBasis`. -/
theorem tendsto_inner_compMeasurePreserving_iterate_toralEndomorphism
    (hT : MeasurePreserving (toralEndomorphism A) (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)
      (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle))
    (horb : ∀ n : ι → ℤ, n ≠ 0 → (range fun k : ℕ ↦ (Aᵀ *ᵥ ·)^[k] n).Infinite)
    (f g : Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) :
    Tendsto (fun k : ℕ ↦ ⟪f, Lp.compMeasurePreserving _ (hT.iterate k) g⟫_ℂ) atTop
      (𝓝 (⟪f, mFourierLp 2 0⟫_ℂ * ⟪mFourierLp 2 0, g⟫_ℂ)) := by
  set U : ℕ → Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) →ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) :=
    fun k ↦ Lp.compMeasurePreservingₗᵢ ℂ _ (hT.iterate k)
  have hU (k : ℕ) (g) : Lp.compMeasurePreserving _ (hT.iterate k) g = U k g :=
    (Lp.compMeasurePreservingₗᵢ_apply ℂ _ _).symm
  simp only [hU]
  set e0 := mFourierLp (d := ι) 2 0
  set Φ : ℕ → Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) → ℂ := fun k g ↦ ⟪f, U k g⟫_ℂ
  set φ : Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) → ℂ :=
    fun g ↦ ⟪f, e0⟫_ℂ * ⟪e0, g⟫_ℂ
  -- the correlations are uniformly Lipschitz, hence equicontinuous
  have hLip (k : ℕ) : LipschitzWith ‖f‖₊ (Φ k) := by
    refine LipschitzWith.of_dist_le_mul fun g g' ↦ ?_
    simp only [Φ, dist_eq_norm, ← inner_sub_right, ← map_sub]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map, coe_nnNorm])
  have hEq : Equicontinuous Φ :=
    (LipschitzWith.uniformEquicontinuous Φ _ hLip).equicontinuous
  have hφ : Continuous φ := continuous_const.mul (continuous_const.inner continuous_id)
  have hclosed := hEq.isClosed_setOfPred_tendsto (l := atTop) hφ
  -- the set of good `g` contains the span of the monomials, hence its closure
  have hspan : (Submodule.span ℂ (range (mFourierLp (d := ι) 2)) : Set _) ⊆
      {g | Tendsto (fun k ↦ Φ k g) atTop (𝓝 (φ g))} := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      exact tendsto_inner_compMeasurePreserving_iterate_toralEndomorphism_mFourierLp hT horb f m
    | zero => simp [Φ, φ]
    | add x y _ _ hx hy =>
      simpa [Φ, φ, inner_add_right, mul_add] using hx.add hy
    | smul c x _ hx =>
      simpa [Φ, φ, inner_smul_right, mul_left_comm _ c] using hx.const_mul c
  have hall : (Submodule.span ℂ (range (mFourierLp (d := ι) 2))).topologicalClosure = ⊤ :=
    span_mFourierLp_closure_eq_top (by simp)
  have hg : g ∈ closure (Submodule.span ℂ (range (mFourierLp (d := ι) 2)) : Set _) := by
    rw [← Submodule.topologicalClosure_coe, hall]
    trivial
  exact closure_minimal hspan hclosed hg

/-- **Ergodic toral endomorphisms are mixing.** If the toral endomorphism `T` of `A` is ergodic
for the Haar probability, then `μ (s ∩ T^[k] ⁻¹' t) → μ s * μ t` for all measurable `s`, `t`. -/
theorem mixingAlong_iterateMulAct_toralEndomorphism (h : Ergodic (toralEndomorphism A) volume) :
    MixingAlong (IterateMulAct (toralEndomorphism A)) (UnitAddTorus ι) volume
      (map IterateMulAct.mk atTop) := by
  rw [mixingAlong_iterateMulAct_iff, UnitAddTorus.volume_eq_pi_haarAddCircle]
  intro s t hs ht
  have hT := h.toMeasurePreserving
  rw [UnitAddTorus.volume_eq_pi_haarAddCircle] at hT
  have key := tendsto_inner_compMeasurePreserving_iterate_toralEndomorphism hT
    (ergodic_toralEndomorphism_iff.1 h)
    (indicatorConstLp 2 hs (measure_ne_top _ s) (1 : ℂ))
    (indicatorConstLp 2 ht (measure_ne_top _ t) (1 : ℂ))
  -- `UnitAddTorus.mFourierLp_zero` is stated for the volume of `instMeasureSpaceUnitAddCircle`,
  -- which is by definition `Measure.pi fun _ ↦ AddCircle.haarAddCircle`. The global volume used
  -- in this file only equals that measure propositionally (`volume_eq_pi_haarAddCircle`, used
  -- above to restate the goal), so the lemma is applied directly at the product measure.
  have hone : mFourierLp (d := ι) 2 0 =
      indicatorConstLp (μ := Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) 2 MeasurableSet.univ
        (measure_ne_top _ _) (1 : ℂ) :=
    UnitAddTorus.mFourierLp_zero 2
  simp only [Lp.indicatorConstLp_compMeasurePreserving, hone,
    L2.inner_indicatorConstLp_indicatorConstLp, inter_univ, univ_inter] at key
  have := (Complex.continuous_re.tendsto _).comp key
  simpa [Function.comp_def] using this

/-- **Ergodic toral endomorphisms are mixing of order one.** -/
theorem isMixingOfOrder_one_toralEndomorphism (h : Ergodic (toralEndomorphism A) volume) :
    IsMixingOfOrder (toralEndomorphism A) volume 1 :=
  isMixingOfOrder_one_iff.2 ⟨h.toMeasurePreserving, mixingAlong_iterateMulAct_toralEndomorphism h⟩

end TauCeti

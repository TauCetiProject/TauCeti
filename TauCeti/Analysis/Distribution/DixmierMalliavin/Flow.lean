/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Distribution.DixmierMalliavin.Parametrix
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.LocallyConvex.SmallProduct
import TauCeti.Topology.Algebra.Group.Baire

/-!
# Factorization along a flow with a given generator

Let `W` be a complete space whose topology is given by a sequence of seminorms, `A` a linear
endomorphism of `W` and `v : W`. For every `ε > 0` there are smooth functions `g`, `h` supported in
`[0, ε]` and a vector `η` such that

`L 0 v = ∫ g(t) L t η dt - ∫ h(t) L t v dt`

for every family of continuous linear maps `L t : W → F` to a Banach space whose derivative in `t`
is `L t ∘ A`, for instance `L t = T ∘ exp (t A)` with a continuous linear map `T`. Such a family is
jointly continuous by the Banach–Steinhaus theorem. The data `g`, `h` and `η` do not depend on `L`.

This is the one-variable step of the Dixmier–Malliavin theorem. The vector `η` is the limit of the
products `∏_{j < n} (1 - b j A) A² v` for small coefficients `b j`.

## Main results

* `WithSeminorms.exists_forall_eq_integral_sub_integral`: the factorization.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, Theorem 3.3.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace TauCeti.DixmierMalliavin

universe u

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

section Flow

variable [TopologicalSpace W] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : W →ₗ[ℝ] W}
  {L : ℝ → W →L[ℝ] F}
  (hd : ∀ w t, HasDerivAt (fun s ↦ L s w) (L t (A w)) t)
include hd

/-- Applying the products `∏_{j < n} (1 - b j D)` to the second derivative of `t ↦ L t v` gives the
curve of `∏_{j < n} (1 - b j A) A² v`. -/
private theorem prodOneSubSmulDeriv_flow (b : ℕ → ℝ) (v : W) {w : ℕ → W} (h0 : w 0 = A (A v))
    (hw : ∀ n, w (n + 1) = w n - b n • A (w n)) (n : ℕ) :
    prodOneSubSmulDeriv b (deriv (deriv fun t ↦ L t v)) n = fun t ↦ L t (w n) := by
  have hd' (u : W) : deriv (fun t ↦ L t u) = fun t ↦ L t (A u) := funext fun t ↦ (hd u t).deriv
  induction n with
  | zero => rw [prodOneSubSmulDeriv_zero, hd', hd', h0]
  | succ n ih =>
    rw [prodOneSubSmulDeriv_succ, ih, hd']
    funext t
    simp [hw]

end Flow

/-- **Factorization along a flow with generator `A`.** Let `W` be a complete space whose topology is
given by a sequence of seminorms, `A` a linear endomorphism of `W`, not assumed continuous, `v : W`
and `ε > 0`. There are smooth functions `g`, `h` supported in `[0, ε]` and a vector `η` such that
`L 0 v = ∫ g(t) L t η dt - ∫ h(t) L t v dt` for every family of continuous linear maps `L t` to a
Banach space with `d/dt L t w = L t (A w)`. -/
theorem _root_.WithSeminorms.exists_forall_eq_integral_sub_integral [UniformSpace W]
    [IsUniformAddGroup W] [CompleteSpace W] {p : SeminormFamily ℝ W ℕ} (hp : WithSeminorms p)
    (A : W →ₗ[ℝ] W) (v : W) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g h : ℝ → ℝ) (η : W), ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧
      tsupport g ⊆ Icc 0 ε ∧ tsupport h ⊆ Icc 0 ε ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        (L : ℝ → W →L[ℝ] F), (∀ w t, HasDerivAt (fun s ↦ L s w) (L t (A w)) t) →
        L 0 v = (∫ t, g t • L t η) - ∫ t, h t • L t v := by
  obtain ⟨τ, hτ, hconv⟩ := hp.exists_pos_forall_exists_tendsto_of_eq_sub_smul A (A (A v))
  obtain ⟨β, g, h, hβ, hg, hh, hgs, hhs, hmain⟩ := exists_parametrix.{u} hε hτ
  let w : ℕ → W := fun n ↦ Nat.rec (A (A v)) (fun n u ↦ u - β n • A u) n
  obtain ⟨η, hη⟩ := hconv β w
    (fun n ↦ by rw [Real.norm_of_nonneg (hβ n).1.le]; exact (hβ n).2) rfl fun _ ↦ rfl
  refine ⟨g, h, η, hg, hh, hgs, hhs, fun {F} _ _ _ L hd ↦ ?_⟩
  have : FirstCountableTopology W := hp.firstCountableTopology
  have : ContinuousSMul ℝ W := hp.continuousSMul
  have : BaireSpace W := baireSpace_of_complete_isUniformAddGroup
  have hc : Continuous fun q : ℝ × W ↦ L q.1 q.2 :=
    ContinuousLinearMap.continuous_uncurry_of_barrelledSpace fun w ↦
      continuous_iff_continuousAt.2 fun t ↦ (hd w t).continuousAt
  have hprod := prodOneSubSmulDeriv_flow hd β v (w := w) rfl fun _ ↦ rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ε)).prod hη.isCompact_insert_range
    |>.exists_bound_of_continuousOn hc.continuousOn
  have hsmooth : ContDiff ℝ ∞ fun t ↦ L t v :=
    contDiff_of_derivative_tower (fun k t ↦ L t (A^[k] v)) fun k t ↦ by
      simpa only [Function.iterate_succ_apply'] using hd (A^[k] v) t
  have key := hmain (fun t ↦ L t v) (fun t ↦ L t η) M hsmooth
    (fun n t ht ↦ by
      rw [hprod n]
      exact hM (t, w n) ⟨ht, mem_insert_of_mem _ (mem_range_self n)⟩)
    fun t _ ↦ by
      simp only [hprod]
      exact ((hc.comp (.prodMk_right t)).tendsto η).comp hη
  rw [key, add_sub_cancel_right]

end TauCeti.DixmierMalliavin

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-!
# Continuity of the functional calculus at elements of finite spectrum

Mathlib's `tendsto_cfc_fun` passes uniform convergence on the spectrum, among functions continuous
on the spectrum, to the continuous functional calculus. When the spectrum of `a` is finite, every
function is continuous on it and pointwise convergence on it is uniform, so pointwise convergence
on the spectrum alone gives `cfc (F x) a → cfc f a`. Consequently, for a real function `f`
continuous at the nonzero points of the spectrum of `a`, `cfc f (c • a) → cfc f a` as `c → 1`.
This applies, for example, to every matrix.

## Main results

* `TauCeti.tendsto_cfc_fun_of_finite_spectrum` — at an element of finite spectrum, pointwise
  convergence of functions on the spectrum gives convergence of their functional calculi.
* `TauCeti.tendsto_cfc_smul_nhds_one_of_finite_spectrum` — at an element `a` of finite real
  spectrum, `cfc f (c • a) → cfc f a` as `c → 1` for `f` continuous at the nonzero points of the
  spectrum.

An algebra carrying a continuous functional calculus over `R` has a continuous algebra map from `R`.
If addition is separately continuous, scalar shifts are continuous without `ContinuousSMul R A`:

* `TauCeti.continuous_algebraMap_of_cfc` — `algebraMap R A` is continuous.
* `TauCeti.continuous_add_smul_one_of_cfc` — `r ↦ a + r • 1` is continuous.
* `TauCeti.tendsto_add_smul_one` — `a + ε • 1` tends to `a` as `ε` decreases to zero.
-/

public section

open Filter Topology

namespace TauCeti

variable {X R A : Type*} {p : A → Prop} [CommSemiring R] [StarRing R] [MetricSpace R]
  [IsTopologicalSemiring R] [ContinuousStar R] [Ring A] [StarRing A] [TopologicalSpace A]
  [Algebra R A] [ContinuousFunctionalCalculus R A p]

/-- In an algebra carrying a continuous functional calculus over `R`, the algebra map from `R` is
continuous. -/
theorem continuous_algebraMap_of_cfc {p : A → Prop} [ContinuousFunctionalCalculus R A p] :
    Continuous (algebraMap R A) := by
  obtain ⟨φ, hφ, -⟩ :=
    ContinuousFunctionalCalculus.exists_cfc_of_predicate (R := R) (0 : A) (cfc_predicate_zero R)
  refine (hφ.comp ContinuousMap.continuous_const').congr fun r ↦ ?_
  have hr : ContinuousMap.const (spectrum R (0 : A)) r = algebraMap R _ r := by ext; simp
  rw [Function.comp_apply, hr, AlgHomClass.commutes]

/-- In an algebra carrying a continuous functional calculus over `R` with separately continuous
addition, the shift `a + r • 1` depends continuously on `r` without `ContinuousSMul R A`. -/
theorem continuous_add_smul_one_of_cfc {p : A → Prop} [ContinuousFunctionalCalculus R A p]
    [SeparatelyContinuousAdd A] (a : A) : Continuous fun r : R ↦ a + r • (1 : A) := by
  simpa only [← Algebra.algebraMap_eq_smul_one] using
    (continuous_algebraMap_of_cfc (R := R) (p := p)).const_add a

/-- The regularizations `a + ε • 1` tend to `a` as `ε > 0` tends to `0`. -/
theorem tendsto_add_smul_one [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    [SeparatelyContinuousAdd A] (a : A) :
    Tendsto (fun ε : ℝ ↦ a + ε • (1 : A)) (𝓝[>] 0) (𝓝 a) := by
  simpa using ((continuous_add_smul_one_of_cfc (R := ℝ) (p := IsSelfAdjoint) a).tendsto 0).mono_left
    nhdsWithin_le_nhds

/-- If the spectrum of `a` is finite and `F x → f` pointwise on it along a filter `l`, then
`cfc (F x) a → cfc f a`. No continuity of `F x` or `f` is needed. -/
theorem tendsto_cfc_fun_of_finite_spectrum {l : Filter X} {F : X → R → R} {f : R → R} {a : A}
    (ha : (spectrum R a).Finite) (hFf : ∀ t ∈ spectrum R a, Tendsto (fun x ↦ F x t) l (𝓝 (f t))) :
    Tendsto (fun x ↦ cfc (F x) a) l (𝓝 (cfc f a)) :=
  tendsto_cfc_fun (fun _ hu ↦ ha.eventually_all.2 fun t ht ↦
    Uniform.tendsto_nhds_right.1 (hFf t ht) hu) (.of_forall fun _ ↦ ha.continuousOn _)

/-- If the real spectrum of `a` is finite and `f` is continuous at each of its nonzero points, then
`cfc f (c • a) → cfc f a` as `c → 1`. No continuity at `0` is needed, since scaling fixes the
spectral value `0`. (If `a` does not satisfy the predicate `p` of the functional calculus, both
sides are the junk value `0` near `c = 1`.) -/
theorem tendsto_cfc_smul_nhds_one_of_finite_spectrum {A : Type*} {p : A → Prop} [Ring A]
    [StarRing A] [TopologicalSpace A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A p]
    [ContinuousMap.UniqueHom ℝ A] {f : ℝ → ℝ} {a : A} (ha : (spectrum ℝ a).Finite)
    (hf : ∀ t ∈ spectrum ℝ a, t ≠ 0 → ContinuousAt f t) :
    Tendsto (fun c : ℝ ↦ cfc f (c • a)) (𝓝 1) (𝓝 (cfc f a)) := by
  by_cases hpa : p a
  swap
  · -- Near `c = 1`, `c • a` does not satisfy `p` either, since `a = c⁻¹ • (c • a)`.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_nhds one_ne_zero] with c hc0
    have hpca : ¬p (c • a) := fun h ↦ hpa <| by
      have h' := cfc_predicate (p := p) (fun t : ℝ ↦ c⁻¹ • t) (c • a)
      rwa [cfc_smul_id c⁻¹ (c • a) h, inv_smul_smul₀ hc0] at h'
    rw [cfc_apply_of_not_predicate a hpa, cfc_apply_of_not_predicate _ hpca]
  have heq (c : ℝ) : cfc f (c • a) = cfc (fun t ↦ f (c * t)) a :=
    (cfc_comp_const_mul c f a ((ha.image _).continuousOn _) hpa).symm
  simp_rw [heq]
  refine tendsto_cfc_fun_of_finite_spectrum ha fun t ht ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · exact (hf t ht ht0).tendsto.comp
      (by simpa using (tendsto_id (x := 𝓝 (1 : ℝ))).mul_const t)

end TauCeti

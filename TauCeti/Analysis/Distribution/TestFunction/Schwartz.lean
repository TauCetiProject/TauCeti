/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Analysis.LocallyConvex.Bounded
import TauCeti.Topology.Algebra.Support

/-!
# Test functions are Schwartz functions

A smooth function with compact support decays faster than every power together with all its
derivatives, so it is a Schwartz function (`HasCompactSupport.toSchwartzMap`). This file shows
that the inclusion is continuous for the natural topologies on the two sides: on smooth functions
supported in a fixed compact set `K`, the Schwartz seminorm `sup_x ‖x‖ ^ k ‖D^l f(x)‖` is at most
`R ^ k` times the sup norm of `D^l f` for any `R` with `K ⊆ closedBall 0 R`
(`ContDiffMapSupportedIn.toSchwartzMapCLM`), and by the universal property of the inductive limit
topology this gives a continuous linear map on all test functions
(`TestFunction.toSchwartzMapCLM`).

Restricting along this inclusion turns a tempered distribution into a distribution on any open
set, which is how tempered distributions, and in particular the Bessel-potential spaces `H^s`, are
compared with distributions on open sets.

## Main declarations

* `ContDiffMapSupportedIn.toSchwartzMapCLM`: smooth functions supported in a compact set as
  Schwartz functions, as a continuous linear map, with the seminorm bound
  `ContDiffMapSupportedIn.seminorm_toSchwartzMapCLM_le`.
* `TestFunction.toSchwartzMapCLM`: test functions on an open set as Schwartz functions, as a
  continuous linear map, with `TestFunction.coe_toSchwartzMapCLM`; it commutes with directional
  derivatives (`TestFunction.toSchwartzMapCLM_lineDerivOp`), also iterated
  (`TestFunction.toSchwartzMapCLM_iteratedLineDerivOp`), and with postcomposition by continuous
  linear maps (`TestFunction.toSchwartzMapCLM_postcompCLM`); postcomposition with an injective one
  keeps the support (`TestFunction.tsupport_postcompCLM_toSchwartzMapCLM`), and continuous
  `ℂ`-linear maps on `ℂ` evaluate on a real test function lifted to `ℂ` by
  `TestFunction.clm_apply_postcompCLM_ofRealCLM_toSchwartzMapCLM`.
* `TestFunction.exists_disjoint_tsupport_schwartzMap`: if `χ = 1` near the support of `φ`, then
  `(1 - χ) θ` and a Schwartz cutoff equal to one on the support of `φ` have disjoint supports.
  This allows one to treat `(1 - χ) θ Op(a) φ` as a composition between separated cutoffs.
* `TestFunction.integral_bilinear_iteratedLineDerivOp_left_eq_neg_one_pow_smul_right`: iterated
  integration by parts `∫ L (∂^{m} u) φ = (-1) ^ k ∫ L u (∂^{m ∘ rev} φ)` for test functions,
  from the Schwartz-space identity.
* `SchwartzMap.toTestFunction`: a compactly supported Schwartz function as a test function, sent
  back to itself by `TestFunction.toSchwartzMapCLM` (`SchwartzMap.toSchwartzMapCLM_toTestFunction`).
* `TestFunction.smulSchwartzMap`: the product `ψ • u` of a real test function `ψ` and a Schwartz
  function `u`, as a test function. It depends continuously on `u`
  (`TestFunction.smulSchwartzMapCLM`): by the Leibniz rule, the `i`-th derivative of `ψ • u` is
  bounded by the first `i` derivatives of `u`, with constants given by the sup norms of the
  derivatives of `ψ`. So an operator which is continuous on Schwartz space, followed by a cutoff,
  lands continuously in the test functions on `Ω`.
* `TestFunction.fourierSchwartzCLM`: the Fourier transform of test functions, as a continuous
  linear map into the Schwartz functions; so `ψ ↦ 𝓕 ψ η` is continuous
  (`TestFunction.continuous_fourier_apply`), and the Fourier transforms of the test functions of a
  compact set decay rapidly, uniformly
  (`TestFunction.exists_forall_one_add_norm_pow_mul_norm_fourier_le`).
* `TestFunction.exists_forall_norm_iteratedFDeriv_le_of_isVonNBounded`: the derivatives of each
  order of the members of a von Neumann bounded set of test functions are bounded uniformly, since
  their supremum norms are Schwartz seminorms.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §7.1 (the inclusion
  `C_c^∞ ⊆ 𝓢`, by which `𝓢'` is a space of distributions).
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Distributions ContDiff SchwartzMap LineDeriv FourierTransform

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

namespace ContDiffMapSupportedIn

variable {K : Compacts E}

/-- On smooth functions supported in `K ⊆ closedBall 0 R`, the Schwartz seminorm of orders `k`
and `l` is at most `R ^ k` times the sup norm of the `l`-th derivative. -/
private theorem seminorm_toSchwartzMap_le {R : ℝ} (hR : 0 ≤ R)
    (hKR : ∀ x ∈ K, ‖x‖ ≤ R) (k l : ℕ) (f : 𝓓_{K}(E, F)) :
    SchwartzMap.seminorm 𝕜 k l (f.hasCompactSupport.toSchwartzMap f.contDiff) ≤
      R ^ k * N[𝕜]_{K, l} f := by
  refine SchwartzMap.seminorm_le_bound 𝕜 k l _ (by positivity) fun x ↦ ?_
  have hf : ⇑(f.hasCompactSupport.toSchwartzMap f.contDiff) = f :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  rw [hf]
  by_cases hx : x ∈ K
  · gcongr
    · exact hKR x hx
    · exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top 𝕜
  · simpa [f.iteratedFDeriv_zero_on_compl hx] using
      mul_nonneg (pow_nonneg hR k) (apply_nonneg _ f)

/-- The inclusion `𝓓_{K}(E, F) → 𝓢(E, F)` as a linear map. -/
private def toSchwartzMapLM : 𝓓_{K}(E, F) →ₗ[𝕜] 𝓢(E, F) where
  toFun f := f.hasCompactSupport.toSchwartzMap f.contDiff
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable (𝕜) in
/-- A smooth function supported in a compact set `K` is a Schwartz function, and the inclusion
`𝓓_{K}(E, F) → 𝓢(E, F)` is a continuous linear map. -/
def toSchwartzMapCLM : 𝓓_{K}(E, F) →L[𝕜] 𝓢(E, F) where
  toLinearMap := toSchwartzMapLM
  cont := by
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
    have hKR (x : E) (hx : x ∈ K) : ‖x‖ ≤ max R 0 :=
      (mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left _ _)
    refine (schwartz_withSeminorms 𝕜 E F).continuous_of_continuous_comp _ fun i ↦ ?_
    set C : NNReal := (max R 0 ^ i.1).toNNReal
    refine Seminorm.continuous_of_le (q := C • N[𝕜]_{K, i.2}) ?_ fun f ↦ ?_
    · exact ((ContDiffMapSupportedIn.withSeminorms 𝕜 E F ⊤ K).continuous_seminorm i.2).const_smul C
    · exact (seminorm_toSchwartzMap_le (le_max_right R 0) hKR i.1 i.2 f).trans_eq (by
        rw [smul_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (by positivity)])

@[simp]
theorem coe_toSchwartzMapCLM (f : 𝓓_{K}(E, F)) : ⇑(toSchwartzMapCLM 𝕜 f) = f :=
  -- `HasCompactSupport.toSchwartzMap` keeps the underlying function.
  (rfl)

/-- **Quantitative inclusion of test functions in Schwartz space.** On smooth functions supported
in `K ⊆ closedBall 0 R`, the Schwartz seminorm of orders `k` and `l` is at most `R ^ k` times the
sup norm of the `l`-th derivative. -/
theorem seminorm_toSchwartzMapCLM_le {R : ℝ} (hKR : ∀ x ∈ K, ‖x‖ ≤ R) (k l : ℕ)
    (f : 𝓓_{K}(E, F)) :
    SchwartzMap.seminorm 𝕜 k l (toSchwartzMapCLM 𝕜 f) ≤ R ^ k * N[𝕜]_{K, l} f := by
  by_cases hK : ∃ x, x ∈ K
  · obtain ⟨x, hx⟩ := hK
    -- `toSchwartzMapCLM 𝕜 f` is `HasCompactSupport.toSchwartzMap` applied to `f` by definition.
    exact seminorm_toSchwartzMap_le ((norm_nonneg x).trans (hKR x hx)) hKR k l f
  · -- If `K` is empty, every `f` vanishes.
    have hf : f = 0 := by
      ext x
      exact f.zero_on_compl fun hx ↦ hK ⟨x, hx⟩
    simp [hf]

end ContDiffMapSupportedIn

namespace TestFunction

variable {Ω : Opens E} [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F]

variable (𝕜) in
/-- **Test functions are Schwartz functions.** A smooth function with compact support in an open
set `Ω` is a Schwartz function, and the inclusion `𝓓(Ω, F) → 𝓢(E, F)` is a continuous linear map
for the inductive limit topology on test functions. -/
def toSchwartzMapCLM : 𝓓(Ω, F) →L[𝕜] 𝓢(E, F) :=
  TestFunction.limitCLM 𝕜 (fun φ ↦ φ.hasCompactSupport.toSchwartzMap φ.contDiff)
    (fun _ _ ↦ ContDiffMapSupportedIn.toSchwartzMapCLM 𝕜) fun _ _ _ ↦ (rfl)

@[simp]
theorem coe_toSchwartzMapCLM (φ : 𝓓(Ω, F)) : ⇑(toSchwartzMapCLM 𝕜 φ) = φ :=
  -- `HasCompactSupport.toSchwartzMap` keeps the underlying function.
  (rfl)

theorem toSchwartzMapCLM_apply (φ : 𝓓(Ω, F)) (x : E) : toSchwartzMapCLM 𝕜 φ x = φ x :=
  (rfl)

/-- A test function, read as a Schwartz function, still has compact support. -/
theorem hasCompactSupport_toSchwartzMapCLM (φ : 𝓓(Ω, F)) :
    HasCompactSupport (toSchwartzMapCLM 𝕜 φ) :=
  φ.hasCompactSupport

theorem toSchwartzMapCLM_injective : Function.Injective (toSchwartzMapCLM 𝕜 : 𝓓(Ω, F) → _) :=
  fun _ _ h ↦ TestFunction.ext fun x ↦ by
    simpa using congrArg (fun f : 𝓢(E, F) ↦ f x) h

/-- The inclusion of test functions in Schwartz space commutes with directional derivatives. -/
@[simp]
theorem toSchwartzMapCLM_lineDerivOp (v : E) (φ : 𝓓(Ω, F)) :
    toSchwartzMapCLM 𝕜 (∂_{v} φ) = ∂_{v} (toSchwartzMapCLM 𝕜 φ) := by
  ext x
  simp [lineDerivOp_eq_lineDerivCLM ℝ, SchwartzMap.lineDerivOp_apply]

/-- The inclusion of test functions in Schwartz space commutes with iterated directional
derivatives. -/
@[simp]
theorem toSchwartzMapCLM_iteratedLineDerivOp {k : ℕ} (m : Fin k → E) (φ : 𝓓(Ω, F)) :
    toSchwartzMapCLM 𝕜 (∂^{m} φ) = ∂^{m} (toSchwartzMapCLM 𝕜 φ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      toSchwartzMapCLM_lineDerivOp, ih]

/-- The inclusion of test functions in Schwartz space commutes with postcomposition by continuous
linear maps. -/
@[simp]
theorem toSchwartzMapCLM_postcompCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace 𝕜 G] [SMulCommClass ℝ 𝕜 G] [IsScalarTower ℝ 𝕜 G] (L : F →L[ℝ] G)
    (φ : 𝓓(Ω, F)) :
    toSchwartzMapCLM 𝕜 (postcompCLM L φ) = (toSchwartzMapCLM 𝕜 φ).postcompCLM L := by
  ext x
  simp

/-- Postcomposing a test function, read as a Schwartz function, with an injective continuous
linear map keeps its topological support. For instance, lifting a real test function to `ℂ`
through `Complex.ofRealCLM` does. -/
theorem tsupport_postcompCLM_toSchwartzMapCLM {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {L : F →L[ℝ] G} (hL : Function.Injective L) (φ : 𝓓(Ω, F)) :
    tsupport ((toSchwartzMapCLM ℝ φ).postcompCLM L) = tsupport φ := by
  have hcoe : ⇑((toSchwartzMapCLM ℝ φ).postcompCLM L) = L ∘ φ := by
    ext x
    simp
  rw [hcoe]
  exact tsupport_comp_eq (fun {_} ↦ map_eq_zero_iff L hL) φ

/-- A continuous `ℂ`-linear map `k` on `ℂ`, applied to the lift `(ψ x : ℂ)` of a real test
function `ψ` read as a Schwartz function, gives `ψ x` times its value at `1`. -/
theorem clm_apply_postcompCLM_ofRealCLM_toSchwartzMapCLM {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (k : ℂ →L[ℂ] G) (ψ : 𝓓(Ω, ℝ)) (x : E) :
    k ((toSchwartzMapCLM ℝ ψ).postcompCLM Complex.ofRealCLM x) = ψ x • k 1 := by
  rw [SchwartzMap.postcompCLM_apply, toSchwartzMapCLM_apply, Complex.ofRealCLM_apply,
    ← Complex.coe_smul, ← map_smul, smul_eq_mul, mul_one]

open Filter Topology in
/-- **Separated Schwartz cutoffs.** If `χ = 1` near the support of a test function `φ`, then for
every cutoff `θ` the compactly supported Schwartz function `κ = (1 - χ) θ` and some compactly
supported Schwartz cutoff `χ₂` equal to `1` on the support of `φ` have disjoint supports. -/
theorem exists_disjoint_tsupport_schwartzMap {m : ℕ∞} {φ : 𝓓^{m}(Ω, F)} {χ θ : 𝓓(Ω, ℝ)}
    (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1) :
    ∃ κ χ₂ : 𝓢(E, ℂ), HasCompactSupport κ ∧ HasCompactSupport χ₂ ∧
      Disjoint (tsupport κ) (tsupport χ₂) ∧ (∀ y, κ y = ((1 - χ y) * θ y : ℝ)) ∧
      ∀ y ∈ tsupport φ, χ₂ y = 1 := by
  obtain ⟨χ₂, -, hχ₂φ, hχχ₂⟩ := φ.exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤)
    (W := {y | χ y = 1}) hχφ
  let κ := smulLeftCLM Ω ℝ ⊤ (fun y ↦ 1 - χ y) θ
  have hκ (y : E) : κ y = (1 - χ y) * θ y :=
    smulLeftCLM_apply_apply (contDiff_const.sub χ.contDiff) θ y
  refine ⟨toSchwartzMapCLM ℝ (postcompCLM Complex.ofRealCLM κ),
    toSchwartzMapCLM ℝ (postcompCLM Complex.ofRealCLM χ₂),
    hasCompactSupport_toSchwartzMapCLM _, hasCompactSupport_toSchwartzMapCLM _, ?_,
    fun y ↦ by simp [hκ], fun y hy ↦ by simp [hχ₂φ.self_of_nhdsSet y hy]⟩
  -- The factor `1 - χ` vanishes near the support of the inner cutoff.
  rw [coe_toSchwartzMapCLM, coe_toSchwartzMapCLM, disjoint_comm]
  refine Disjoint.mono (tsupport_postcompCLM_subset _ _) (tsupport_postcompCLM_subset _ _)
    (TauCeti.disjoint_tsupport_iff_eventuallyEq.2 ?_)
  filter_upwards [hχχ₂] with y hy
  simp [hκ, Set.mem_ofPred.1 hy]

open MeasureTheory in
/-- **Iterated integration by parts for test functions.** For a continuous bilinear map `L`,
`∫ L (∂^{m} u) φ = (-1) ^ k ∫ L u (∂^{m ∘ rev} φ)`: the `k` derivatives move to `φ` in reverse
order, each with a minus sign. -/
theorem integral_bilinear_iteratedLineDerivOp_left_eq_neg_one_pow_smul_right [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] G →L[ℝ] H) {k : ℕ} (m : Fin k → E) (u : 𝓓(Ω, F)) (φ : 𝓓(Ω, G)) :
    ∫ x, L ((∂^{m} u) x) (φ x) ∂μ = (-1 : ℝ) ^ k • ∫ x, L (u x) ((∂^{m ∘ Fin.rev} φ) x) ∂μ := by
  have h := SchwartzMap.integral_bilinear_iteratedLineDerivOp_left_eq_neg_one_pow_smul_right
    (μ := μ) L m (toSchwartzMapCLM ℝ u) (toSchwartzMapCLM ℝ φ)
  rw [← toSchwartzMapCLM_iteratedLineDerivOp, ← toSchwartzMapCLM_iteratedLineDerivOp] at h
  simpa only [toSchwartzMapCLM_apply] using h

/-- The test function `ψ • u` on `Ω`, the product of a real test function `ψ` on `Ω` and a Schwartz
function `u`. -/
def smulSchwartzMap (ψ : 𝓓(Ω, ℝ)) (u : 𝓢(E, F)) : 𝓓(Ω, F) where
  toFun x := ψ x • u x
  contDiff' := ψ.contDiff.smul (u.smooth ⊤)
  hasCompactSupport' := ψ.hasCompactSupport.smul_right
  tsupport_subset' := (tsupport_smul_subset_left _ _).trans ψ.tsupport_subset

@[simp]
theorem smulSchwartzMap_apply (ψ : 𝓓(Ω, ℝ)) (u : 𝓢(E, F)) (x : E) :
    ψ.smulSchwartzMap u x = ψ x • u x :=
  (rfl)

/-- The product `ψ • u` of a test function `ψ` and a Schwartz function `u`, as a smooth function
supported in the compact set `tsupport ψ`, depending continuously on `u`. -/
private def smulSchwartzMapSupportedInCLM (ψ : 𝓓(Ω, ℝ)) :
    𝓢(E, F) →L[ℝ] 𝓓_{⟨tsupport ψ, ψ.hasCompactSupport⟩}(E, F) :=
  letI P : 𝓢(E, F) →ₗ[ℝ] 𝓓_{⟨tsupport ψ, ψ.hasCompactSupport⟩}(E, F) :=
    { toFun u := ContDiffMapSupportedIn.of_support_subset (ψ.contDiff.smul (u.smooth ⊤))
        ((Function.support_smul_subset_left _ _).trans (subset_tsupport _))
      map_add' u v := ContDiffMapSupportedIn.ext fun x ↦ smul_add (ψ x) (u x) (v x)
      map_smul' c u := ContDiffMapSupportedIn.ext fun x ↦ smul_comm (ψ x) c (u x) }
  { toLinearMap := P
    cont := by
      -- Leibniz: the `i`-th derivative is controlled by the first `i` derivatives of `u`, with
      -- constants given by bounds for the derivatives of `ψ`.
      choose M hM using fun j : ℕ ↦
        (ψ.contDiff.continuous_iteratedFDeriv (m := j) (mod_cast le_top)).norm
          |>.bddAbove_range_of_hasCompactSupport (ψ.hasCompactSupport.iteratedFDeriv j).norm
      refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℝ E F)
        (ContDiffMapSupportedIn.withSeminorms ..) _ (.of_real fun i ↦ ?_)
      refine ⟨{0} ×ˢ Finset.range (i + 1), ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * |M j|,
        fun u ↦ ((P u).seminorm_le_iff ℝ (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (apply_nonneg _ _)) i).2 fun _ x _ ↦ ?_⟩
      refine TauCeti.norm_iteratedFDeriv_smul_le_of_forall_le ψ.contDiff (u.smooth ⊤) x
        (mod_cast le_top) (fun j _ ↦ (hM j ⟨x, rfl⟩).trans (le_abs_self _)) fun j hj ↦ ?_
      exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ u j x).trans
        (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ E F) (i := (0, j))
          (Finset.mem_product.2 ⟨Finset.mem_singleton_self 0, Finset.mem_range.2 (by omega)⟩)) }

/-- **Cutting off Schwartz functions.** The product `ψ • u` of a real test function `ψ` on `Ω`
and a Schwartz function `u` (`TestFunction.smulSchwartzMap`), as a continuous linear map from
Schwartz functions to test functions on `Ω`. -/
def smulSchwartzMapCLM (ψ : 𝓓(Ω, ℝ)) : 𝓢(E, F) →L[ℝ] 𝓓(Ω, F) :=
  (ofSupportedInCLM ℝ ψ.tsupport_subset).comp (smulSchwartzMapSupportedInCLM ψ)

@[simp]
theorem smulSchwartzMapCLM_apply (ψ : 𝓓(Ω, ℝ)) (u : 𝓢(E, F)) (x : E) :
    smulSchwartzMapCLM ψ u x = ψ x • u x :=
  (rfl)

/-- The continuous linear map `smulSchwartzMapCLM ψ` is `TestFunction.smulSchwartzMap ψ`. -/
theorem smulSchwartzMapCLM_eq_smulSchwartzMap (ψ : 𝓓(Ω, ℝ)) (u : 𝓢(E, F)) :
    smulSchwartzMapCLM ψ u = ψ.smulSchwartzMap u :=
  TestFunction.ext fun x ↦ by simp

end TestFunction

namespace SchwartzMap

variable {Ω : Opens E}

/-- A compactly supported Schwartz function whose support lies in the open set `Ω` is a test
function on `Ω`. -/
def toTestFunction (f : 𝓢(E, F)) (hf : HasCompactSupport f) (hΩ : tsupport f ⊆ Ω) :
    𝓓(Ω, F) :=
  ⟨f, f.smooth ⊤, hf, hΩ⟩

@[simp]
theorem coe_toTestFunction (f : 𝓢(E, F)) (hf : HasCompactSupport f) (hΩ : tsupport f ⊆ Ω) :
    ⇑(f.toTestFunction hf hΩ) = f :=
  (rfl)

variable [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] in
@[simp]
theorem toSchwartzMapCLM_toTestFunction (f : 𝓢(E, F)) (hf : HasCompactSupport f)
    (hΩ : tsupport f ⊆ Ω) : TestFunction.toSchwartzMapCLM 𝕜 (f.toTestFunction hf hΩ) = f :=
  -- `TestFunction.toSchwartzMapCLM` is `TestFunction.limitCLM` of
  -- `HasCompactSupport.toSchwartzMap`, which unfolds to that map; it keeps the underlying
  -- function, and `SchwartzMap` has structure eta.
  (rfl)

end SchwartzMap

namespace TestFunction

section Fourier

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Ω : Opens E}

/-- The Fourier transform of test functions on `Ω`, as a continuous linear map into the Schwartz
functions. -/
def fourierSchwartzCLM : 𝓓(Ω, F) →L[ℂ] 𝓢(E, F) :=
  (FourierTransform.fourierCLM ℂ 𝓢(E, F)).comp (toSchwartzMapCLM ℂ)

@[simp]
theorem coe_fourierSchwartzCLM (ψ : 𝓓(Ω, F)) : ⇑(fourierSchwartzCLM ψ) = 𝓕 (ψ : E → F) := by
  simp [fourierSchwartzCLM, SchwartzMap.fourier_coe]

/-- The value `𝓕 ψ η` of the Fourier transform at a fixed frequency depends continuously on the
test function `ψ`. -/
theorem continuous_fourier_apply (η : E) : Continuous fun ψ : 𝓓(Ω, F) ↦ 𝓕 (ψ : E → F) η := by
  have h := (BoundedContinuousFunction.evalCLM ℂ η).continuous.comp
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ E F).continuous.comp
      (fourierSchwartzCLM (Ω := Ω) (F := F)).continuous)
  simpa [Function.comp_def] using h

/-- The Fourier transforms of the test functions of a compact set decay rapidly, uniformly: for
every order `M`, `(1 + ‖η‖) ^ M ‖𝓕 ψ η‖` is bounded uniformly in `η` and in `ψ ∈ Q`. -/
theorem exists_forall_one_add_norm_pow_mul_norm_fourier_le {Q : Set 𝓓(Ω, F)}
    (hQ : IsCompact Q) (M : ℕ) :
    ∃ B, ∀ ψ ∈ Q, ∀ η, (1 + ‖η‖) ^ M * ‖𝓕 (ψ : E → F) η‖ ≤ B := by
  set p : Seminorm ℂ 𝓢(E, F) := ∑ i ∈ Finset.Iic (M, 0), SchwartzMap.seminorm ℂ i.1 i.2
  have hp : Continuous p := Seminorm.continuous_finsetSum fun i _ ↦
    (schwartz_withSeminorms ℂ E F).continuous_seminorm i
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn
    (hp.comp (fourierSchwartzCLM (Ω := Ω) (F := F)).continuous).continuousOn
  refine ⟨2 ^ M * C, fun ψ hψ η ↦ ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M, 0)) le_rfl le_rfl
    (fourierSchwartzCLM ψ) η
  rw [norm_iteratedFDeriv_zero, coe_fourierSchwartzCLM] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ((Finset.Iic (M, 0)).sup fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) (fourierSchwartzCLM ψ)
      ≤ p (fourierSchwartzCLM ψ) := Seminorm.finset_sup_le_sum _ _ _
    _ ≤ C := (Real.le_norm_self _).trans (hC ψ hψ)

end Fourier

variable {Ω : Opens E}

/-- **The derivatives of a bounded set of test functions are uniformly bounded.** For a von
Neumann bounded set `Q` of test functions on `Ω` (for instance a compact one) and an order `k`,
there is `M ≥ 0` with `‖D^j φ x‖ ≤ M` for every `φ ∈ Q`, every `j ≤ k` and every point `x`: the
supremum norms of the derivatives are continuous seminorms of the test functions, through the
inclusion into the Schwartz space. -/
theorem exists_forall_norm_iteratedFDeriv_le_of_isVonNBounded {Q : Set 𝓓(Ω, F)}
    (hQ : Bornology.IsVonNBounded ℝ Q) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ φ ∈ Q, ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ M := by
  let σ : 𝓓(Ω, F) →L[ℝ] SchwartzMap E F := toSchwartzMapCLM ℝ
  let r : Seminorm ℝ (SchwartzMap E F) := ∑ j ∈ Finset.range (k + 1), SchwartzMap.seminorm ℝ 0 j
  have hr : Continuous r := Seminorm.continuous_finsetSum fun j _ ↦
    (schwartz_withSeminorms ℝ E F).continuous_seminorm (0, j)
  obtain ⟨M, hM⟩ := hQ.bddAbove_image_seminorm (p := r.comp σ.toLinearMap) (hr.comp σ.continuous)
  refine ⟨max M 0, le_max_right _ _, fun φ hφ j hj x ↦ ?_⟩
  calc ‖iteratedFDeriv ℝ j φ x‖ = ‖iteratedFDeriv ℝ j (σ φ) x‖ := by
        rw [show (σ φ : E → F) = φ from coe_toSchwartzMapCLM φ]
    _ ≤ SchwartzMap.seminorm ℝ 0 j (σ φ) := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ _ _
    _ ≤ r (σ φ) := by
        simp only [r, FunLike.coe_sum, Finset.sum_apply]
        exact Finset.single_le_sum (fun i _ ↦ apply_nonneg _ _) (Finset.mem_range.2 (by omega))
    _ ≤ max M 0 := (hM ⟨φ, hφ, rfl⟩).trans (le_max_left _ _)

end TestFunction

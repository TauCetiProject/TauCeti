/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Restriction
public import TauCeti.Analysis.Distribution.Support
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.Basis
import TauCeti.Analysis.Calculus.IteratedFDeriv.Cutoff
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.LinearAlgebra.Dual.Codimension

/-!
# Distributions supported at a point

Let `Ω` be an open subset of a finite-dimensional real normed space `E` and let `a ∈ E`. A
distribution on `Ω` with values in a real normed space `F` is supported at `a` exactly when it is a
finite linear combination, with coefficients in `F`, of iterated directional derivatives of the
point mass `δ_a`. This is the analogue on `Ω` of the statement for tempered distributions
(`Distribution.TemperedDistribution.dsupport_subset_singleton_iff_mem_span`), and it has the same
proof. The distribution has finite order near `a`, and its value on `φ` does not change when `φ` is
cut off to a small ball about `a`; so it vanishes on the test functions flat to high order at `a`,
that is, on the common kernel of finitely many derivatives of `δ_a`.

It describes the ambiguity of extending a distribution across a point. Two distributions on `Ω`
agree on `Ω ∖ A`, for a closed set `A`, exactly when their difference is supported in `A`
(`Distribution.restrictCLM_eq_restrictCLM_iff_dsupport_sub_subset`). For `A = {a}` this means that
they differ by a finite linear combination of derivatives of `δ_a`.

## Main results

* `Distribution.exists_apply_eq_zero_of_dsupport_subset_singleton`: a distribution supported at `a`
  vanishes on the test functions whose derivatives of order at most some `N` vanish at `a`.
* `Distribution.dsupport_subset_singleton_iff_mem_span`: distributions supported at `a` are the
  finite linear combinations of derivatives of `δ_a`.
* `Distribution.restrictCLM_eq_restrictCLM_iff_sub_mem_span`: two distributions agree away from `a`
  if and only if they differ by such a combination.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Section 2.3.
-/

public section

noncomputable section

open Filter LineDeriv Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Ω Ω' : Opens E}

section PointSupport

variable [FiniteDimensional ℝ E]

/-- **A distribution supported at a point has finite order there.** If a distribution `T` on `Ω`
with values in a normed space is supported at `a`, there is an `N` such that `T φ = 0` for every
test function `φ` whose iterated derivatives of order at most `N` vanish at `a`. -/
theorem exists_apply_eq_zero_of_dsupport_subset_singleton {T : 𝓓'(Ω, F)} {a : E}
    (hT : dsupport T ⊆ {a}) :
    ∃ N : ℕ, ∀ φ : 𝓓(Ω, ℝ), (∀ i ≤ N, iteratedFDeriv ℝ i φ a = 0) → T φ = 0 := by
  by_cases ha : a ∉ Ω
  · -- Every test function on `Ω` is supported away from `a`, so `T` is zero.
    exact ⟨0, fun φ _ ↦ map_eq_zero_of_disjoint_dsupport T <|
      disjoint_of_subset_right hT <| disjoint_singleton_right.2 fun h ↦ ha (φ.tsupport_subset h)⟩
  rw [not_not] at ha
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds ha)
  -- `T` has some finite order `N` on a closed ball about `a`.
  obtain ⟨N, C, -, -, hN⟩ :=
    T.exists_norm_apply_le (K := ⟨closedBall a r, isCompact_closedBall a r⟩) hrΩ
  refine ⟨N, fun φ hφ ↦ ?_⟩
  set b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hbs : tsupport b ⊆ closedBall 0 1 := b.tsupport_eq.subset
  have hφs : ContDiff ℝ (N + 1 : ℕ) φ := φ.contDiff.of_le (mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn
    (hφs.continuous_iteratedFDeriv le_rfl).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a (mem_closedBall_self zero_le_one))
  obtain ⟨M, hM⟩ : ∃ M, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ i ≤ N, ∀ z,
      ‖iteratedFDeriv ℝ i (fun z ↦ b (ε⁻¹ • (z - a)) • φ z) z‖ ≤ M * ε := by
    obtain ⟨C₀, hC₀, hC₀φ⟩ := TauCeti.exists_norm_iteratedFDeriv_smul_le_mul (F := ℝ) (r := N)
      b.contDiff hbs
    exact ⟨C₀ * B, fun ε hε hε1 i hi z ↦ (hC₀φ hφs hφ hB ε hε hε1 i hi z).trans <|
      mul_le_mul_of_nonneg_left (pow_le_of_le_one hε.le hε1 (by omega)) (mul_nonneg hC₀ hB0)⟩
  -- Cutting `φ` off to the ball of radius `ε` about `a` does not change the value of `T`, and
  -- makes the derivatives of order at most `N` as small as `M ε`.
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖T φ‖ ≤ C * (M * ε) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hr)] with ε ⟨hε, hεr⟩
    have hb : ContDiff ℝ ∞ fun z ↦ b (ε⁻¹ • (z - a)) := b.contDiff.comp (by fun_prop)
    set ψ := TestFunction.smulLeftCLM Ω ℝ ⊤ (fun z ↦ b (ε⁻¹ • (z - a))) φ
    have hψ : (ψ : E → ℝ) = fun z ↦ b (ε⁻¹ • (z - a)) • φ z :=
      TestFunction.smulLeftCLM_apply hb φ
    have hψs : tsupport ψ ⊆ closedBall a r := by
      refine (TestFunction.tsupport_smulLeftCLM_subset_left _ φ).trans <|
        (TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall hbs hε a).trans ?_
      exact closedBall_subset_closedBall (by simpa using (hεr.trans_le (min_le_right _ _)).le)
    have hTψ : T φ = T ψ := by
      refine map_eq_map_of_eventuallyEq T (Eventually.filter_mono (nhdsSet_mono hT) ?_)
      have hcont : Tendsto (fun z ↦ ε⁻¹ • (z - a)) (𝓝 a) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      rw [nhdsSet_singleton]
      filter_upwards [hcont.eventually b.eventuallyEq_one] with z hz
      simp [hψ, hz]
    have hM0 : 0 ≤ M * ε := (norm_nonneg _).trans <|
      hM ε hε (hεr.trans_le (min_le_left _ _)).le 0 (Nat.zero_le N) a
    rw [hTψ]
    refine hN ψ hψs _ hM0 fun i hi z ↦ ?_
    rw [hψ]
    exact hM ε hε (hεr.trans_le (min_le_left _ _)).le i hi z
  have hlim : Tendsto (fun ε : ℝ ↦ C * (M * ε)) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim hle)

/-- **Distributions supported at a point.** A distribution on `Ω` with values in a normed space `F`
is supported at the point `a` if and only if it is a finite sum of terms `φ ↦ (∂^m δ_a) φ • c` with
`c ∈ F`, that is, a finite linear combination of iterated directional derivatives of the point mass
at `a` with coefficients in `F`. If `a ∉ Ω`, both sides say that the distribution is zero. -/
theorem dsupport_subset_singleton_iff_mem_span {T : 𝓓'(Ω, F)} {a : E} :
    dsupport T ⊆ {a} ↔ T ∈ Submodule.span ℝ (⋃ m : ℕ, range fun p : (Fin m → E) × F ↦
      mapCLM (ContinuousLinearMap.toSpanSingleton ℝ p.2) (∂^{p.1} (delta a : 𝓓'(Ω, ℝ)))) := by
  constructor
  · intro hT
    obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_dsupport_subset_singleton hT
    -- Derivatives of `δ_a` along tuples of basis vectors, of order at most `N`.
    let b := Module.finBasis ℝ E
    let D : (Σ m : Fin (N + 1), Fin m → Fin (Module.finrank ℝ E)) → 𝓓'(Ω, ℝ) :=
      fun i ↦ ∂^{b ∘ i.2} (delta a)
    -- `T` vanishes on the common kernel of the `D i`, so it is a combination of them.
    have hker : ⨅ i, LinearMap.ker (D i).toLinearMap ≤ LinearMap.ker T.toLinearMap := by
      intro φ hφ
      have hφ' (i) : D i φ = 0 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hφ i)
      refine LinearMap.mem_ker.2 <| hN φ fun m hm ↦
        ContinuousMultilinearMap.toMultilinearMap_injective
          (Module.Basis.ext_multilinear (fun _ ↦ b) fun v ↦ ?_)
      have := hφ' ⟨⟨m, Nat.lt_succ_of_le hm⟩, v ∘ Fin.rev⟩
      simp only [D, iteratedLineDerivOp_apply_apply, delta_apply,
        TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv, smul_eq_mul, mul_eq_zero] at this
      simpa [Function.comp_def] using this
    obtain ⟨c, hc⟩ := Module.Dual.exists_eq_sum_smulRight_of_iInf_ker_le_ker hker
    have hT : T = ∑ i, mapCLM (ContinuousLinearMap.toSpanSingleton ℝ (c i)) (D i) := by
      ext φ
      have h := LinearMap.congr_fun hc φ
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply] at h
      simp only [_root_.sum_apply, mapCLM_apply, ContinuousLinearMap.toSpanSingleton_apply]
      exact h
    rw [hT]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.subset_span (mem_iUnion.2 ⟨i.1, (b ∘ i.2, c i), rfl⟩)
  · intro hT
    have hvan : IsVanishingOn T {a}ᶜ := by
      induction hT using Submodule.span_induction with
      | mem S hS =>
        obtain ⟨m, p, rfl⟩ := mem_iUnion.1 hS
        intro φ hφ
        rw [mapCLM_apply, (isVanishingOn_delta a).iteratedLineDerivOp p.1 φ hφ, map_zero]
      | zero => intro φ _; simp
      | add S S' _ _ hS hS' => intro φ hφ; simp [hS φ hφ, hS' φ hφ]
      | smul c S _ hS => intro φ hφ; simp [hS φ hφ]
    exact hvan.dsupport_subset isClosed_singleton

/-- **The extensions of a distribution across a point.** Two distributions on `Ω` with values in a
normed space `F` agree away from `a` if and only if they differ by a finite linear combination of
iterated directional derivatives of the point mass at `a` with coefficients in `F`. -/
theorem restrictCLM_eq_restrictCLM_iff_sub_mem_span {S T : 𝓓'(Ω, F)} {a : E}
    (hΩ' : (Ω' : Set E) = (Ω : Set E) \ {a}) :
    (restrictCLM S : 𝓓'(Ω', F)) = restrictCLM T ↔
      S - T ∈ Submodule.span ℝ (⋃ m : ℕ, range fun p : (Fin m → E) × F ↦
        mapCLM (ContinuousLinearMap.toSpanSingleton ℝ p.2) (∂^{p.1} (delta a : 𝓓'(Ω, ℝ)))) := by
  rw [restrictCLM_eq_restrictCLM_iff_dsupport_sub_subset isClosed_singleton hΩ',
    dsupport_subset_singleton_iff_mem_span]

end PointSupport

end Distribution

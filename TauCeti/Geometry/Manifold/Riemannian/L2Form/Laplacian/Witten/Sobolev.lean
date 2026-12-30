/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.WittenLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Sobolev
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.QuadraticPencil

/-!
# Sobolev bounds for the Witten Laplacian, polynomial in the parameter

Let `M` be a compact oriented Riemannian manifold, `f` a smooth function and
`Δ_t = Δ + t K_f + t² |df|²` the Witten Laplacian on `k`-forms. This file bounds the Sobolev norms
of a smooth form by the `L²` norms of its iterated Witten Laplacians, with a constant which grows at
most polynomially in `t`: for every `N` there is `C` with

`‖θ‖_{H^{2N}} ≤ C (1 + t²)^N ∑_{i ≤ N} ‖Δ_tⁱ θ‖_{L²}`

for all real `t` and all smooth `k`-forms `θ`
(`TauCeti.SquareChartPartition.exists_norm_ofContMDiffSection_le_mul_sum_norm_toL2Form`). For
`2N > dim M / 2` the left side controls the values of `θ`, so an `L²` error which is exponentially
small in `t`, together with its iterated Witten Laplacians, is exponentially small uniformly on `M`.

## Main results

* `TauCeti.SquareChartPartition.exists_norm_ofContMDiffSection_le_mul_sum_norm_toL2Form`: the
  Sobolev bound.

## References

* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti

section Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
  (hkl : k + l = m)

/-- The iterates of the Witten Laplacian of sections are those of the Witten Laplacian of forms. -/
theorem wittenLaplacianSection_pow_toContMDiffSection (t : ℝ) (i : ℕ) (θ : SmoothForm I M ℝ k) :
    (wittenLaplacianSection o f t hkl ^ i) (SmoothBundleForm.toContMDiffSection θ) =
      SmoothBundleForm.toContMDiffSection ((wittenLaplacian o f t hkl ^ i) θ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    ext x : 1
    simp

/-- The Witten Laplacian of sections is a quadratic pencil: its coefficients of `t` and `t²` are
differential operators of order `0`. -/
private theorem exists_wittenLaplacianSection_eq_add_smul_add_smul [T2Space M] :
    ∃ Q₁ Q₂, Q₁ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
          Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
          Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
          0 ∧
      Q₂ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
          Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
          Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯
          0 ∧
      ∀ t, wittenLaplacianSection o f t hkl =
        hodgeLaplacianSection o hkl + t • Q₁ + t ^ 2 • Q₂ := by
  -- The coefficients are read off from the values at `t = 1` and `t = -1`.
  have h (t : ℝ) :=
    wittenLaplacianSection_sub_hodgeLaplacianSection_mem_differentialOperators_zero o f t hkl
  refine ⟨(1 / 2 : ℝ) • ((wittenLaplacianSection o f 1 hkl - hodgeLaplacianSection o hkl) -
      (wittenLaplacianSection o f (-1) hkl - hodgeLaplacianSection o hkl)),
    (1 / 2 : ℝ) • ((wittenLaplacianSection o f 1 hkl - hodgeLaplacianSection o hkl) +
      (wittenLaplacianSection o f (-1) hkl - hodgeLaplacianSection o hkl)),
    Submodule.smul_mem _ _ (sub_mem (h 1) (h (-1))),
    Submodule.smul_mem _ _ (add_mem (h 1) (h (-1))), fun t ↦ ?_⟩
  ext s x : 2
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    ContMDiffSection.coe_add, ContMDiffSection.coe_sub, ContMDiffSection.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, wittenLaplacianSection_apply_eq_wittenHessianEnd]
  module

end Section

namespace SquareChartPartition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k l m : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] [CompactSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **A Sobolev bound for the Witten Laplacian, polynomial in the parameter.** Let `Δ_t` be the
Witten Laplacian on the `k`-forms of a compact oriented Riemannian manifold. For every `N` there is
a constant `C` such that `‖θ‖_{H^{2N}} ≤ C (1 + t²)^N ∑_{i ≤ N} ‖Δ_tⁱ θ‖_{L²}` for every real `t`
and every smooth `k`-form `θ`. -/
theorem exists_norm_ofContMDiffSection_le_mul_sum_norm_toL2Form {κ : Type*} [Fintype κ]
    (P : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hkl : k + l = m) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k),
      ‖P.ofContMDiffSection (N * 2) (SmoothBundleForm.toContMDiffSection θ)‖ ≤
        C * (1 + t ^ 2) ^ N * ∑ i ∈ Finset.range (N + 1),
          ‖compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
            (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k
              ((wittenLaplacian o f t hkl ^ i) θ))‖ := by
  obtain ⟨Q₁, Q₂, h₁, h₂, hQ⟩ := exists_wittenLaplacianSection_eq_add_smul_add_smul o f hkl
  obtain ⟨C, hC, hCu⟩ := (isSectionLaplaceType_hodgeLaplacianSection o hkl).isSectionElliptic
    |>.exists_norm_ofContMDiffSection_le_mul_sum_norm_pow P h₁ h₂ N
  obtain ⟨C₀, hC₀⟩ := P.exists_norm_ofContMDiffSection_zero_le_mul_norm_toL2Form
  refine ⟨C * |C₀|, by positivity, fun t θ ↦ ?_⟩
  have h := hCu t (SmoothBundleForm.toContMDiffSection θ)
  simp only [← hQ, wittenLaplacianSection_pow_toContMDiffSection] at h
  refine (by simpa using h : _ ≤ _).trans ?_
  rw [mul_right_comm C |C₀|, mul_assoc _ |C₀|]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ (hC₀ _).trans (by gcongr; exact le_abs_self C₀)

end SquareChartPartition

end TauCeti

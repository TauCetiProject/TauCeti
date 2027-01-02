/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Projecting a smooth form to the low-lying eigenforms of the Witten Laplacian

Let `Δ_t` be the Witten Laplacian on the `k`-forms of a compact oriented Riemannian manifold, and
`ε > 0`. The `L²` orthogonal projection of a smooth form `ψ` to the span of the eigenforms of `Δ_t`
with eigenvalue at most `ε` is a smooth form `α`. The remainder `ψ - α` has only components with
eigenvalue greater than `ε`, and `Δ_t` commutes with the projection, so

`ε ‖ψ - α‖ ≤ ‖Δ_t ψ‖` and `‖Δ_tⁱ (ψ - α)‖ ≤ ‖Δ_tⁱ ψ‖`

in `L²`, for every `i` (`TauCeti.exists_mem_pointSpectralSubspace_wittenLaplacian_norm_sub_le`). So
a form `ψ` with `Δ_t ψ` small is close to a low-lying one in `L²`. The `i`-th iterated Witten
Laplacians of the two forms are close as soon as `Δ_tⁱ ψ` is small too, which does not follow from
the smallness of `Δ_t ψ`.

## Main results

* `TauCeti.exists_mem_pointSpectralSubspace_wittenLaplacian_norm_sub_le`: the projection of a smooth
  form to the low-lying eigenforms.

## References

* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

open compactlySupportedForms

/-- The `L²` class of a smooth form on a compact manifold. -/
local notation "cl(" θ ")" =>
  toL2Form 𝓘(ℝ, CoordinateSpace n) M k (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k θ)

/-- The coefficients of `Δ_tⁱ θ` on an `L²` eigenform `v` with eigenvalue `μ` are `μⁱ` times those
of `θ`. -/
private theorem inner_toL2Form_wittenLaplacian_pow (hkl : k + l = m)
    {v : (L2Form.wittenLaplacian o f t hkl).domain} {μ : ℝ}
    (hv : L2Form.wittenLaplacian o f t hkl v = μ • (v : L2Form 𝓘(ℝ, CoordinateSpace n) M k))
    (i : ℕ) (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    ⟪(v : L2Form 𝓘(ℝ, CoordinateSpace n) M k), cl((wittenLaplacian o f t hkl ^ i) θ)⟫_ℝ =
      μ ^ i * ⟪(v : L2Form 𝓘(ℝ, CoordinateSpace n) M k), cl(θ)⟫_ℝ := by
  have hstep (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
      ⟪(v : L2Form 𝓘(ℝ, CoordinateSpace n) M k), cl(wittenLaplacian o f t hkl θ)⟫_ℝ =
        μ * ⟪(v : L2Form 𝓘(ℝ, CoordinateSpace n) M k), cl(θ)⟫_ℝ := by
    have h := (L2Form.isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
      |>.inner_apply_eq_mul_inner hv ⟨_, L2Form.toL2Form_mem_domain_wittenLaplacian o f t hkl
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k θ)⟩
    have hθ : compactlySupportedForms.wittenLaplacian o f t hkl
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k θ) =
          ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k (wittenLaplacian o f t hkl θ) :=
      Subtype.ext (by simp)
    rwa [L2Form.wittenLaplacian_toL2Form, hθ] at h
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_apply_eq_comp, hstep, ih, pow_succ', mul_assoc]

/-- **Projection to the low-lying eigenforms.** On a compact oriented Riemannian manifold without
boundary, let `Δ_t` be the Witten Laplacian on `k`-forms and `0 ≤ ε`. For every smooth form `ψ`
there is a sum `α` of eigenforms of `Δ_t` with eigenvalues at most `ε` such that, in `L²`,
`ε ‖ψ - α‖ ≤ ‖Δ_t ψ‖` and `‖Δ_tⁱ (ψ - α)‖ ≤ ‖Δ_tⁱ ψ‖` for every `i`. -/
theorem exists_mem_pointSpectralSubspace_wittenLaplacian_norm_sub_le (hkl : k + l = m) {ε : ℝ}
    (hε : 0 ≤ ε) (ψ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    ∃ α ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Set.Iic ε),
      ε * ‖toL2Form 𝓘(ℝ, CoordinateSpace n) M k
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k (ψ - α))‖ ≤
        ‖toL2Form 𝓘(ℝ, CoordinateSpace n) M k
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k (wittenLaplacian o f t hkl ψ))‖ ∧
      ∀ i : ℕ, ‖toL2Form 𝓘(ℝ, CoordinateSpace n) M k
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k ((wittenLaplacian o f t hkl ^ i) (ψ - α)))‖ ≤
        ‖toL2Form 𝓘(ℝ, CoordinateSpace n) M k
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k ((wittenLaplacian o f t hkl ^ i) ψ))‖ := by
  classical
  obtain ⟨s, b, lam, -, hb, hlam, hfin, hsm⟩ :=
    L2Form.exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  choose a hab ha using hsm
  -- The projection `α`, the sum of the components with eigenvalue at most `ε`.
  set S := (hfin ε).toFinset
  set α := ∑ i ∈ S, ⟪b i, cl(ψ)⟫_ℝ • a i
  have hcl : cl(α) = ∑ i ∈ S, ⟪b i, cl(ψ)⟫_ℝ • b i := by
    simp only [α, map_sum, map_smul, hab]
  -- The coefficients of the remainder.
  have hr (j : s) : ⟪b j, cl(ψ - α)⟫_ℝ = if lam j ≤ ε then 0 else ⟪b j, cl(ψ)⟫_ℝ := by
    have h : ⟪b j, cl(α)⟫_ℝ = if lam j ≤ ε then ⟪b j, cl(ψ)⟫_ℝ else 0 := by
      rw [hcl, inner_sum]
      simp [S, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
    rw [show cl(ψ - α) = cl(ψ) - cl(α) from toL2Form_ofCompactSpace_sub ψ α, inner_sub_right, h]
    split_ifs <;> simp
  have hpow (j : s) (i : ℕ) (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
      ⟪b j, cl((wittenLaplacian o f t hkl ^ i) θ)⟫_ℝ = lam j ^ i * ⟪b j, cl(θ)⟫_ℝ :=
    let ⟨_, hbj⟩ := hb j
    inner_toL2Form_wittenLaplacian_pow o f t hkl hbj i θ
  refine ⟨α, Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Module.End.eigenspace_le_pointSpectralSubspace (by simpa [S] using hi)
      (Module.End.mem_eigenspace_iff.2 (ha i))), ?_, fun i ↦ ?_⟩
  · rw [← abs_of_nonneg hε, ← Real.norm_eq_abs, ← norm_smul]
    refine b.norm_le_norm_of_forall_norm_inner_le fun j ↦ ?_
    have h1 := hpow j 1 ψ
    simp only [pow_one] at h1
    rw [inner_smul_right, h1]
    rw [hr, norm_mul, norm_mul]
    split_ifs with hj
    · simpa using by positivity
    · gcongr
      rw [Real.norm_of_nonneg hε, Real.norm_of_nonneg (hlam j)]
      exact (not_le.1 hj).le
  · refine b.norm_le_norm_of_forall_norm_inner_le fun j ↦ ?_
    have h1 := hpow j i ψ
    have h2 := hpow j i (ψ - α)
    rw [h1, h2, hr, norm_mul, norm_mul]
    gcongr
    split_ifs <;> simp

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Parametrix
public import TauCeti.Analysis.Pseudodifferential.Manifold.SmoothKernel
import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
import TauCeti.Analysis.Pseudodifferential.Manifold.Kernel
import TauCeti.Geometry.Manifold.Algebra.StoneWeierstrass
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.KernelComp
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Inverses of elliptic operators on a compact manifold

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, and `P` an elliptic
classical pseudodifferential operator of order `m` on the complex-valued smooth functions of `M`
(`TauCeti.IsClassicalElliptic`). This file shows that **every left inverse of `P` is a classical
pseudodifferential operator of order `-m`**, with principal symbol `σ_m(P)⁻¹`
(`TauCeti.IsClassicalElliptic.mem_classicalPseudodifferentialOperators_of_comp_eq_id`,
`TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_eq_inv_of_comp_eq_id`). In particular the
inverse of an invertible elliptic operator `A` of order `m` is classical of order `-m`, so every
integer power `A^k`, `k ∈ ℤ`, is classical of order `k m`
(`TauCeti.IsClassicalElliptic.coe_zpow_mem_classicalPseudodifferentialOperators`). Conversely, an
operator with a left inverse of order `-m` is elliptic
(`TauCeti.mem_classicalPseudodifferentialOperators_neg_iff_isClassicalElliptic`), so ellipticity
cannot be dropped.

Only left inverses are pseudodifferential in general: a right inverse of an elliptic `P` with
nonzero kernel may be changed by `u ↦ ℓ(u) v` for any linear functional `ℓ`, continuous or not,
and any `v` with `P v = 0`.

## The argument

Let `Q₀` be a parametrix of `P`
(`TauCeti.IsClassicalElliptic.exists_comp_sub_id_mem_smoothingPseudodifferentialOperators`), so
that `R = 1 - P Q₀` has order `-∞`, and let `Q` be a left inverse, `Q P = 1`. Then
`Q (1 - R) = Q P Q₀ = Q₀`. The difficulty is that `Q` is a mere linear map, without any
continuity, so `Q R` cannot be handled through the calculus. Instead `R` is split.

For a measure `μ` with a smooth positive density (`TauCeti.exists_hasSmoothPositiveDensity`),
`R` is the integral operator of a smooth kernel `K`
(`TauCeti.exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators`).
By the Stone–Weierstrass theorem (`TauCeti.exists_forall_norm_sub_sum_mul_lt`),
`K(x, y) = ∑ᵢ fᵢ(x) gᵢ(y) + K'(x, y)` with smooth `fᵢ`, `gᵢ` and a smooth kernel `K'` so small
that `sup |K'| · μ(M) < 1`. So `R = F + R'`, where `F u = ∑ᵢ (∫ gᵢ u dμ) fᵢ` has finite rank and
`R'` is the integral operator of `K'`.

**Neumann series of a small kernel.** For a smooth kernel `K'` with `sup |K'| · μ(M) < 1`, the
integral equation `s = K' + K' ⋆ s`, where `(a ⋆ b)(x, y) = ∫ a(x, z) b(z, y) dμ(z)`
(`TauCeti.kernelComp`), has a smooth solution `s` (`TauCeti.exists_contMDiff_eq_add_kernelComp`).
Its integral operator `S` has order `-∞` and satisfies `(1 - R') (1 + S) = 1`
(`TauCeti.exists_mem_smoothingPseudodifferentialOperators_sub_comp_add_eq_id`).

Then `Q (1 - R') = Q₀ + Q F`, so

`Q = (Q₀ + Q F) (1 + S) = Q₀ + Q₀ S + Q F (1 + S)`.

Here `Q₀ S` has order `-∞`, and `Q F (1 + S) u = ∑ᵢ (∫ (gᵢ + hᵢ) u dμ) Q fᵢ` with
`hᵢ(y) = ∫ gᵢ(x) s(x, y) dμ(x)`, an integral operator with the smooth kernel
`∑ᵢ (Q fᵢ)(x) (gᵢ + hᵢ)(y)`, since `Q fᵢ` is a smooth function. So `Q - Q₀` has order `-∞`.

## Main results

* `TauCeti.exists_mem_smoothingPseudodifferentialOperators_sub_comp_add_eq_id`: if the kernel of
  `R` is smooth with `sup |K| · μ(M) < 1`, then `1 - R` has a right inverse `1 + S` with `S` of
  order `-∞`.
* `TauCeti.IsClassicalElliptic.mem_classicalPseudodifferentialOperators_of_comp_eq_id`: a left
  inverse of an elliptic operator of order `m` is classical of order `-m`.
* `TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_eq_inv_of_comp_eq_id`: its principal
  symbol is `σ_m(P)⁻¹`.
* `TauCeti.mem_classicalPseudodifferentialOperators_neg_iff_isClassicalElliptic`: an operator with
  a left inverse has a left inverse of order `-m` exactly when it is elliptic.
* `TauCeti.IsClassicalElliptic.coe_zpow_mem_classicalPseudodifferentialOperators`: the integer
  powers `A^k` of an invertible elliptic operator `A` of order `m` are classical of order `k m`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  §8 (the inverse of an invertible elliptic operator on a compact manifold is pseudodifferential).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (operators of
  order `-∞` and their kernels).
* F. Riesz and B. Sz.-Nagy, *Functional Analysis*, Ungar, 1955, §§66–67 (Neumann series of
  integral equations with small kernels).
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [CompactSpace M] [T2Space M]

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {P Q R : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

/-! ### Operators with small smooth kernels -/

/-- **Neumann series for operators with small smooth kernels.** On a compact manifold `M` with a
finite measure `μ` with smooth chart densities, let `R u (x) = ∫ K(x, y) u(y) dμ(y)` for a smooth
kernel `K` with `|K| ≤ c` and `c μ(M) < 1`. Then `1 - R` has a right inverse `1 + S`, with `S` of
order `-∞`. The operator `S` is the integral operator of the solution `s` of the integral equation
`s = K + K ⋆ s`. -/
theorem exists_mem_smoothingPseudodifferentialOperators_sub_comp_add_eq_id [MeasurableSpace M]
    [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    {K : M × M → ℂ}
    (hK : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ K)
    {c : ℝ} (hKc : ∀ p, ‖K p‖ ≤ c) (hc : c * μ.real univ < 1)
    (hR : ∀ u x, R u x = ∫ y, K (x, y) * u y ∂μ) :
    ∃ S ∈ smoothingPseudodifferentialOperators,
      (LinearMap.id - R) ∘ₗ (LinearMap.id + S) = LinearMap.id := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, zero_mem _, by ext u x; exact isEmptyElim x⟩
  let k : C(M × M, ℂ) := ⟨K, hK.continuous⟩
  have hk1 : ‖k‖ * μ.real univ < 1 :=
    (mul_le_mul_of_nonneg_right ((ContinuousMap.norm_le_of_nonempty _).2 hKc)
      measureReal_nonneg).trans_lt hc
  obtain ⟨s, hs, hseq⟩ := exists_contMDiff_eq_add_kernelComp μ (k := k) hK hk1
  have hKcont : Continuous K := hK.continuous
  have hscont : Continuous s := s.continuous
  refine ⟨smoothKernelOperator μ hs (.of_compactSpace _),
    smoothKernelOperator_mem_smoothingPseudodifferentialOperators hμ hs _, ?_⟩
  ext u x
  -- `R (S u) = (K ⋆ s) u` by Fubini, and `s = K + K ⋆ s`.
  have hRS : R (smoothKernelOperator μ hs (.of_compactSpace _) u) x =
      ∫ y, kernelComp μ k s (x, y) * u y ∂μ := by
    simp only [hR, smoothKernelOperator_apply, kernelComp_apply, ← integral_const_mul,
      ← integral_mul_const]
    rw [integral_integral_swap_of_hasCompactSupport
      (f := fun z y ↦ K (x, z) * (s (z, y) * u y)) (by fun_prop) (.of_compactSpace _)]
    simp only [k, ContinuousMap.coe_mk, mul_assoc]
  have hsxy (y : M) : s (x, y) * u y = K (x, y) * u y + kernelComp μ k s (x, y) * u y := by
    rw [← add_mul]
    exact congrArg (· * u y) (congrArg (· (x, y)) hseq)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    map_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_add, Pi.sub_apply, Pi.add_apply, hRS,
    smoothKernelOperator_apply, hR]
  rw [integral_congr_ae (.of_forall hsxy),
    integral_add (Continuous.integrable_of_compactSpace (by fun_prop))
      (Continuous.integrable_of_compactSpace (by fun_prop))]
  ring

/-! ### Left inverses of elliptic operators -/

/-- The algebra behind `IsClassicalElliptic.mem_classicalPseudodifferentialOperators_of_comp_eq_id`:
if `Q P = 1`, `(1 - R') (1 + S) = 1` and `F = 1 - P Q₀ - R'`, then
`Q = Q₀ + Q₀ S + Q F (1 + S)`. -/
private theorem eq_add_mul_add_mul_mul_one_add {A : Type*} [Ring A] {P Q Q₀ F R' S : A}
    (hQP : Q * P = 1) (hRS : (1 - R') * (1 + S) = 1) (hF : F = 1 - P * Q₀ - R') :
    Q = Q₀ + Q₀ * S + Q * F * (1 + S) := by
  have hQR' : Q - Q * R' = Q₀ + Q * F := by
    rw [hF, mul_sub, mul_sub, mul_one, ← mul_assoc, hQP, one_mul]
    abel
  calc Q = Q * ((1 - R') * (1 + S)) := by rw [hRS, mul_one]
    _ = (Q - Q * R') * (1 + S) := by noncomm_ring
    _ = (Q₀ + Q * F) * (1 + S) := by rw [hQR']
    _ = Q₀ + Q₀ * S + Q * F * (1 + S) := by noncomm_ring

/-- An operator `T F (1 + S)`, where `F u = ∑ᵢ (∫ gᵢ u dμ) fᵢ` has finite rank with smooth `fᵢ`,
`gᵢ` and `S` is the integral operator of a smooth kernel `s`, has order `-∞`, whatever the linear
map `T`: it is the integral operator of the smooth kernel `∑ᵢ (T fᵢ)(x) (gᵢ + hᵢ)(y)`, where
`hᵢ(y) = ∫ gᵢ(x) s(x, y) dμ(x)`. -/
private theorem mul_mul_one_add_mem_smoothingPseudodifferentialOperators [MeasurableSpace M]
    [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (T : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) {F S : Module.End ℂ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {r : ℕ}
    (f g : Fin r → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (hF : ∀ v, F v = ∑ i, (∫ y, g i y * v y ∂μ) • f i) {s : M × M → ℂ}
    (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ s)
    (hS : ∀ u x, S u x = ∫ y, s (x, y) * u y ∂μ) :
    T * F * (1 + S) ∈ smoothingPseudodifferentialOperators := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have hscont : Continuous s := hs.continuous
  -- The transposed functions `hᵢ(y) = ∫ gᵢ(x) s(x, y) dμ(x)`.
  let g' (i : Fin r) : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨fun y ↦ ∫ x, g i x * s (x, y) ∂μ, ContMDiff.parametric_integral
      (f := fun (y x : M) ↦ g i x * s (x, y))
      (((g i).contMDiff.comp contMDiff_snd).mul (hs.comp (contMDiff_snd.prodMk contMDiff_fst)))⟩
  have hint (h u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      Integrable (fun y ↦ h y * u y) μ :=
    Continuous.integrable_of_compactSpace (h.contMDiff.continuous.mul u.contMDiff.continuous)
  -- `∫ gᵢ (u + S u) dμ = ∫ (gᵢ + hᵢ) u dμ`, by Fubini.
  have hgS (i : Fin r) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      ∫ y, g i y * (u + S u) y ∂μ = ∫ y, (g i y + g' i y) * u y ∂μ := by
    have hgc := (g i).contMDiff.continuous
    have huc := u.contMDiff.continuous
    have hSu : ∫ y, g i y * S u y ∂μ = ∫ y, g' i y * u y ∂μ := by
      simp only [hS, g', ContMDiffMap.coeFn_mk, ← integral_const_mul, ← integral_mul_const]
      rw [integral_integral_swap_of_hasCompactSupport
        (f := fun x y ↦ g i x * (s (x, y) * u y)) (by fun_prop) (.of_compactSpace _)]
      simp only [mul_assoc]
    simp only [ContMDiffMap.coe_add, Pi.add_apply, mul_add, add_mul]
    rw [integral_add (hint _ _) (hint _ _), integral_add (hint _ _) (hint _ _), hSu]
  refine mem_smoothingPseudodifferentialOperators_of_forall_apply_eq_integral hμ
    (K := fun p ↦ ∑ i, T (f i) p.1 * (g i p.2 + g' i p.2))
    (contMDiff_finsetSum fun i _ ↦ ((T (f i)).contMDiff.comp contMDiff_fst).mul
      (((g i).contMDiff.add (g' i).contMDiff).comp contMDiff_snd)) (.of_compactSpace _)
    fun u x ↦ ?_
  calc (T * F * (1 + S)) u x = ∑ i, T (f i) x * ∫ y, g i y * (u + S u) y ∂μ := by
        simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, hF,
          ContMDiffMap.coe_add, Pi.add_apply, map_sum, map_smul, ContMDiffMap.coe_sum,
          Finset.sum_apply, ContMDiffMap.complex_smul_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = ∫ y, (∑ i, T (f i) x * (g i y + g' i y)) * u y ∂μ := by
        simp only [hgS, Finset.sum_mul, ← integral_const_mul, mul_assoc]
        exact (integral_finsetSum _ fun i _ ↦ by
          simpa [mul_assoc] using (hint (g i + g' i) u).const_mul (T (f i) x)).symm

/-- If `R` is the integral operator of a smooth kernel `K` and `R'` that of
`K - ∑ᵢ fᵢ ⊗ gᵢ`, then `R - R'` is the finite-rank operator `v ↦ ∑ᵢ (∫ gᵢ v dμ) fᵢ`. -/
private theorem sub_smoothKernelOperator_apply_eq_sum [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] {K : M × M → ℂ} (hKc : Continuous K)
    (hR : ∀ u x, R u x = ∫ y, K (x, y) * u y ∂μ) {r : ℕ}
    (f g : Fin r → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (hK' : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p ↦ K p - ∑ i, f i p.1 * g i p.2)
    (v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (R - smoothKernelOperator μ hK' (.of_compactSpace _)) v =
      ∑ i, (∫ y, g i y * v y ∂μ) • f i := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have hvc := v.contMDiff.continuous
  have hfc (i : Fin r) := (f i).contMDiff.continuous
  have hgc (i : Fin r) := (g i).contMDiff.continuous
  ext x
  rw [LinearMap.sub_apply, ContMDiffMap.coe_sub, Pi.sub_apply, hR, smoothKernelOperator_apply,
    ← integral_sub (Continuous.integrable_of_compactSpace (by fun_prop))
      (Continuous.integrable_of_compactSpace (by fun_prop))]
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.complex_smul_apply, sub_mul,
    sub_sub_cancel, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ Continuous.integrable_of_compactSpace (by fun_prop)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_mul_const]
  simp only [mul_assoc, mul_comm (f i x)]

/-- **Left inverses of elliptic operators are pseudodifferential.** On a compact manifold `M` of
positive dimension, let `P` be an elliptic classical pseudodifferential operator of order `m`.
Every left inverse `Q` of `P`, `Q ∘ P = 1`, is a classical pseudodifferential operator of order
`-m`. No continuity of `Q` is assumed. -/
theorem IsClassicalElliptic.mem_classicalPseudodifferentialOperators_of_comp_eq_id [NeZero n]
    (hPe : IsClassicalElliptic m P) (hQP : Q ∘ₗ P = LinearMap.id) :
    Q ∈ classicalPseudodifferentialOperators (-m) := by
  -- A finite measure with a smooth positive density.
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ, _⟩ := exists_hasSmoothPositiveDensity (E := CoordinateSpace n) (M := M)
  rw [hasSmoothPositiveDensity_iff] at hμ
  -- The two forms of the density hypothesis used below.
  have hμne := fun e he ↦ (hμ e he).imp fun _ h ↦
    And.intro h.1 (And.intro (fun y hy ↦ (h.2.1 y hy).ne') h.2.2)
  have hμρ := fun e he ↦ (hμ e he).imp fun _ h ↦ And.intro h.1 h.2.2
  -- A parametrix `Q₀`, and the smooth kernel `K` of `R = 1 - P Q₀`.
  obtain ⟨Q₀, hQ₀, hPQ₀, -⟩ := hPe.exists_comp_sub_id_mem_smoothingPseudodifferentialOperators
    (isProperlySupported_of_compactSpace P)
  have hR : LinearMap.id - P ∘ₗ Q₀ ∈ smoothingPseudodifferentialOperators := by
    simpa using neg_mem hPQ₀
  obtain ⟨K, hK, hRK⟩ :=
    exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators hμne hR
  -- Split `K = ∑ᵢ fᵢ ⊗ gᵢ + K'` with `sup |K'| μ(M) < 1`.
  have hεμ : (μ.real univ + 1)⁻¹ * μ.real univ < 1 := by
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨r, f, g, hfg⟩ := exists_forall_norm_sub_sum_mul_lt (I := 𝓘(ℝ, CoordinateSpace n))
    (J := 𝓘(ℝ, CoordinateSpace n)) hK.continuous (ε := (μ.real univ + 1)⁻¹) (by positivity)
  have hK' : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p ↦ K p - ∑ i, f i p.1 * g i p.2 :=
    hK.sub (contMDiff_finsetSum fun i _ ↦
      ((f i).contMDiff.comp contMDiff_fst).mul ((g i).contMDiff.comp contMDiff_snd))
  set R' := smoothKernelOperator μ hK' (.of_compactSpace _)
  -- `1 - R'` has a right inverse `1 + S`, with `S` the integral operator of a smooth kernel.
  obtain ⟨S, hS, hRS⟩ := exists_mem_smoothingPseudodifferentialOperators_sub_comp_add_eq_id
    (R := R') hμρ hK' (fun p ↦ (hfg p).le) hεμ
    (smoothKernelOperator_apply μ hK' _)
  obtain ⟨s, hs, hSs⟩ :=
    exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators hμne hS
  -- `Q = Q₀ + Q₀ S + Q F (1 + S)`, where `F = 1 - P Q₀ - R'` has finite rank.
  have hQ := eq_add_mul_add_mul_mul_one_add (P := P) (Q := Q) (Q₀ := Q₀) (R' := R') (S := S)
    (F := 1 - P * Q₀ - R') hQP
    (by simpa [Module.End.one_eq_id, Module.End.mul_eq_comp] using hRS) rfl
  rw [hQ, add_assoc]
  refine add_mem hQ₀ (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators
    _ (add_mem (comp_mem_smoothingPseudodifferentialOperators_of_right hQ₀ hS)
      (mul_mul_one_add_mem_smoothingPseudodifferentialOperators
        hμρ Q f g
        (sub_smoothKernelOperator_apply_eq_sum hK.continuous hRK f g hK') hs hSs)))

/-- **The principal symbol of a left inverse.** On a compact manifold of positive dimension, a
left inverse `Q` of an elliptic operator `P` of order `m` has the principal symbol
`σ_{-m}(Q)(x, ξ) = σ_m(P)(x, ξ)⁻¹` of order `-m`. At `ξ = 0` both sides vanish. -/
theorem IsClassicalElliptic.classicalPrincipalSymbol_eq_inv_of_comp_eq_id [NeZero n]
    (hPe : IsClassicalElliptic m P) (hQP : Q ∘ₗ P = LinearMap.id) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol (-m) Q x ξ = (classicalPrincipalSymbol m P x ξ)⁻¹ := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  have hQ := hPe.mem_classicalPseudodifferentialOperators_of_comp_eq_id hQP
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← classicalPrincipalSymbol_comp hQ hP, neg_add_cancel, hQP,
    classicalPrincipalSymbol_id x hξ]

/-- **Ellipticity is necessary.** On a compact manifold of positive dimension, let `P` be a
classical pseudodifferential operator of order `m` with a left inverse `Q`. Then `Q` is a classical
pseudodifferential operator of order `-m` exactly when `P` is elliptic. -/
theorem mem_classicalPseudodifferentialOperators_neg_iff_isClassicalElliptic [NeZero n]
    (hP : P ∈ classicalPseudodifferentialOperators m) (hQP : Q ∘ₗ P = LinearMap.id) :
    Q ∈ classicalPseudodifferentialOperators (-m) ↔ IsClassicalElliptic m P := by
  refine ⟨fun hQ ↦ ?_, fun hPe ↦ hPe.mem_classicalPseudodifferentialOperators_of_comp_eq_id hQP⟩
  have h := isClassicalElliptic_right_of_comp_sub_id_mem hQ (m := -m) (by rwa [neg_neg])
    (by simp [hQP])
  rwa [neg_neg] at h

/-- **Integer powers of an invertible elliptic operator.** On a compact manifold of positive
dimension, let `A` be an invertible operator on the smooth functions which is elliptic of order
`m`. Then every integer power `A^k`, `k ∈ ℤ`, is a classical pseudodifferential operator of order
`k m`; in particular `A⁻¹` has order `-m`. -/
theorem IsClassicalElliptic.coe_zpow_mem_classicalPseudodifferentialOperators [NeZero n]
    {A : (Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)ˣ}
    (hAe : IsClassicalElliptic m (A : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯))
    (k : ℤ) :
    ((A ^ k : (Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)ˣ) :
      Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) ∈
        classicalPseudodifferentialOperators (k * m) := by
  have hA := hAe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace _)
  have hinv : ((A⁻¹ : (Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)ˣ) :
      Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) ∈
        classicalPseudodifferentialOperators (-m) :=
    hAe.mem_classicalPseudodifferentialOperators_of_comp_eq_id (by
      rw [← Module.End.mul_eq_comp, Units.inv_mul, Module.End.one_eq_id])
  cases k with
  | ofNat j => simpa using pow_mem_classicalPseudodifferentialOperators hA j
  | negSucc j =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    convert pow_mem_classicalPseudodifferentialOperators hinv (j + 1) using 2
    push_cast
    ring

end TauCeti

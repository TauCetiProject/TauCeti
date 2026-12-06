/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Parametrix
public import TauCeti.Analysis.Pseudodifferential.Manifold.SmoothKernel
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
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
(`TauCeti.exists_mem_smoothingPseudodifferentialOperators_sub_comp_add_eq_id`). So
`(1 - R) (1 + S) = 1 - F (1 + S)`: `1 - R` is invertible on the right modulo finite rank.

Applying `Q` gives `Q₀ (1 + S) = Q - Q F (1 + S)`, so

`Q = Q₀ + Q₀ S + ∑ᵢ Bᵢ (1 + S)`,

where `Bᵢ u = (∫ gᵢ u dμ) Q fᵢ` is the integral operator of the smooth kernel `(Q fᵢ)(x) gᵢ(y)`,
since `Q fᵢ` is a smooth function. So `Q - Q₀` has order `-∞`.

**Matrices.** The Neumann series also inverts `1 - R'` for a `κ × κ` matrix `R'` of integral
operators with smooth kernels, `κ` finite, when `sup |K'| · #κ · μ(M) < 1`
(`TauCeti.exists_forall_mem_smoothingPseudodifferentialOperators_eq_add_sum_comp`): the matrix of
kernels is a single kernel on `M × κ`, for the product of `μ` and the counting measure
(`TauCeti.exists_contMDiff_eq_add_sum_kernelComp`). Splitting the kernels of a matrix `A` of
operators of order `-∞` as above, `1 - A` is invertible on the right modulo finite rank
(`TauCeti.exists_add_sum_sub_sum_eq_sub_sum_sum_integral_smul`); the argument above uses the case
of `1 × 1` matrices. Operators between vector bundles are matrices of operators on functions in
cut-off frames, and this inverts them
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Inverse`).

## Main results

* `TauCeti.exists_forall_mem_smoothingPseudodifferentialOperators_eq_add_sum_comp`: a matrix `R`
  of integral operators with small smooth kernels has `1 - R` invertible on the right by `1 + S`,
  with the entries of `S` of order `-∞`.
* `TauCeti.exists_mem_smoothingPseudodifferentialOperators_sub_comp_add_eq_id`: if the kernel of
  `R` is smooth with `sup |K| · μ(M) < 1`, then `1 - R` has a right inverse `1 + S` with `S` of
  order `-∞`.
* `TauCeti.exists_add_sum_sub_sum_eq_sub_sum_sum_integral_smul`: for a matrix `A` of operators of
  order `-∞`, `1 - A` is invertible on the right modulo operators of finite rank.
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

/-- **Neumann series for matrices of operators with small smooth kernels.** On a compact manifold
`M` with a finite measure `μ` with smooth chart densities, let `R k l`, for `k` and `l` in a finite
type `κ`, be the integral operators `R k l u (x) = ∫ K k l (x, y) u(y) dμ(y)` of smooth kernels
with `|K k l| ≤ c`, where `c · #κ · μ(M) < 1`. Then the matrix `1 - R` has a right inverse `1 + S`
whose entries `S k l` have order `-∞`: `S k l = R k l + ∑ⱼ R k j ∘ S j l`. The kernels of the
`S k l` are the entries of the solution of the matrix integral equation `s = K + K ⋆ s`, which is
the scalar equation for the kernel on `M × κ` defined by the matrix `K`. -/
theorem exists_forall_mem_smoothingPseudodifferentialOperators_eq_add_sum_comp
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    {κ : Type*} [Fintype κ]
    {R : κ → κ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {K : κ → κ → M × M → ℂ}
    (hK : ∀ k l, ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      (K k l))
    {c : ℝ} (hKc : ∀ k l p, ‖K k l p‖ ≤ c) (hc : c * Fintype.card κ * μ.real univ < 1)
    (hR : ∀ k l u x, R k l u x = ∫ y, K k l (x, y) * u y ∂μ) :
    ∃ S : κ → κ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      (∀ k l, S k l ∈ smoothingPseudodifferentialOperators) ∧
        ∀ k l, S k l = R k l + ∑ j, R k j ∘ₗ S j l := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun _ _ ↦ zero_mem _, fun k l ↦ by ext u x; exact isEmptyElim x⟩
  -- The kernels `s k l` of `S` solve the matrix integral equation `s = K + K ⋆ s`.
  let a (k l : κ) : C(M × M, ℂ) := ⟨K k l, (hK k l).continuous⟩
  obtain ⟨s, hs, hsa⟩ := exists_contMDiff_eq_add_sum_kernelComp μ (a := a) hK
    (fun k l ↦ (ContinuousMap.norm_le_of_nonempty _).2 (hKc k l)) hc
  refine ⟨fun k l ↦ smoothKernelOperator μ (hs k l) (.of_compactSpace _),
    fun k l ↦ smoothKernelOperator_mem_smoothingPseudodifferentialOperators hμ _ _,
    fun k l ↦ ?_⟩
  -- By Fubini, the integral operator of `K k j ⋆ s j l` is `R k j ∘ S j l`.
  ext u x
  have hu := u.contMDiff.continuous
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    ContMDiffMap.coe_add, ContMDiffMap.coe_sum, Pi.add_apply, Finset.sum_apply, hR,
    smoothKernelOperator_apply]
  rw [hsa k l]
  simp only [ContinuousMap.add_apply, ContinuousMap.sum_apply, add_mul, Finset.sum_mul]
  rw [integral_add (Continuous.integrable_of_compactSpace (by fun_prop))
      (Continuous.integrable_of_compactSpace (by fun_prop)),
    integral_finsetSum _ fun d _ ↦ Continuous.integrable_of_compactSpace (by fun_prop)]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact (integral_mul_integral_eq_integral_kernelComp μ (a k j) (s j l) hu x).symm

/-- **Neumann series for operators with small smooth kernels.** On a compact manifold `M` with a
finite measure `μ` with smooth chart densities, let `R u (x) = ∫ K(x, y) u(y) dμ(y)` for a smooth
kernel `K` with `|K| ≤ c` and `c μ(M) < 1`. Then `1 - R` has a right inverse `1 + S`, with `S` of
order `-∞`. This is the case of `1 × 1` matrices of
`TauCeti.exists_forall_mem_smoothingPseudodifferentialOperators_eq_add_sum_comp`. -/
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
  obtain ⟨S, hS, hSR⟩ := exists_forall_mem_smoothingPseudodifferentialOperators_eq_add_sum_comp
    (κ := Unit) (R := fun _ _ ↦ R) hμ (fun _ _ ↦ hK) (fun _ _ ↦ hKc) (by simpa using hc)
    (fun _ _ ↦ hR)
  refine ⟨S () (), hS () (), ?_⟩
  -- `(1 - R) (1 + S) = 1 + S - (R + R S)` and `S = R + R S`.
  conv_lhs => rw [LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_add, LinearMap.comp_id]
  simpa [sub_eq_iff_eq_add, add_assoc] using hSR () ()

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

/-- **Matrices of operators of order `-∞` are invertible modulo finite rank.** On a compact manifold
`M` of positive dimension with a finite measure `μ` having a smooth positive density, let `A k l`,
for `k` and `l` in a finite type `κ`, be operators of order `-∞`. There are operators `S k l` of
order `-∞` and smooth functions `f k l i`, `g k l i` such that `(1 - A) (1 + S) = 1 - F (1 + S)`
for the finite-rank operators `F k l v = ∑ᵢ (∫ g k l i v dμ) f k l i`: for every family `h` of
smooth functions, with `w = h + S h`,
`w k - ∑ₗ A k l (w l) = h k - ∑ₗ ∑ᵢ (∫ g k l i (w l) dμ) f k l i`.
The kernels of the `A k l` are split by the Stone–Weierstrass theorem into finite sums of products
plus small remainders, and the matrix of remainders is inverted by its Neumann series
(`TauCeti.exists_forall_mem_smoothingPseudodifferentialOperators_eq_add_sum_comp`). -/
theorem exists_add_sum_sub_sum_eq_sub_sum_sum_integral_smul [NeZero n] [MeasurableSpace M]
    [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {κ : Type*} [Fintype κ]
    {A : κ → κ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : ∀ k l, A k l ∈ smoothingPseudodifferentialOperators) :
    ∃ (S : κ → κ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
      (r : κ → κ → ℕ) (f g : ∀ k l, Fin (r k l) → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      (∀ k l, S k l ∈ smoothingPseudodifferentialOperators) ∧
        ∀ (h : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) k,
          (h k + ∑ l, S k l (h l)) - ∑ l, A k l (h l + ∑ j, S l j (h j)) =
            h k - ∑ l, ∑ i, (∫ y, g k l i y * (h l + ∑ j, S l j (h j)) y ∂μ) • f k l i := by
  rw [hasSmoothPositiveDensity_iff] at hμ
  have hμne := fun e he ↦ (hμ e he).imp fun _ h ↦
    And.intro h.1 (And.intro (fun y hy ↦ (h.2.1 y hy).ne') h.2.2)
  have hμρ := fun e he ↦ (hμ e he).imp fun _ h ↦ And.intro h.1 h.2.2
  -- The smooth kernels `a k l`, split as `∑ᵢ fᵢ ⊗ gᵢ + a' k l` with `|a' k l| < ε`.
  choose a ha haA using fun k l ↦
    exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators hμne
      (hA k l)
  set ε := (Fintype.card κ * μ.real univ + 1)⁻¹
  have hε : ε * Fintype.card κ * μ.real univ < 1 := by
    rw [mul_assoc, inv_mul_lt_iff₀ (by positivity)]
    linarith
  choose r f g hfg using fun k l ↦ exists_forall_norm_sub_sum_mul_lt
    (I := 𝓘(ℝ, CoordinateSpace n)) (J := 𝓘(ℝ, CoordinateSpace n)) (ha k l).continuous
    (ε := ε) (by positivity)
  have ha' (k l) : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p ↦ a k l p - ∑ i, f k l i p.1 * g k l i p.2 :=
    (ha k l).sub (contMDiff_finsetSum fun i _ ↦
      ((f k l i).contMDiff.comp contMDiff_fst).mul ((g k l i).contMDiff.comp contMDiff_snd))
  -- `1 - A'` has the right inverse `1 + S`, for the integral operators `A'` of the `a' k l`.
  obtain ⟨S, hS, hSA⟩ := exists_forall_mem_smoothingPseudodifferentialOperators_eq_add_sum_comp
    hμρ ha' (fun k l p ↦ (hfg k l p).le) hε
    (fun k l ↦ smoothKernelOperator_apply μ (ha' k l) (.of_compactSpace _))
  refine ⟨S, r, f, g, hS, fun h k ↦ ?_⟩
  -- `A = A' + F`, and `∑ₗ A' k l (w l) = ∑ⱼ S k j (h j)` by `S = A' + A' S`.
  have hAA' (l) (v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      A k l v = smoothKernelOperator μ (ha' k l) (.of_compactSpace _) v +
        ∑ i, (∫ y, g k l i y * v y ∂μ) • f k l i := by
    rw [← sub_smoothKernelOperator_apply_eq_sum (ha k l).continuous (haA k l) (f k l) (g k l)
      (ha' k l) v, LinearMap.sub_apply, add_sub_cancel]
  have hw : ∑ l, smoothKernelOperator μ (ha' k l) (.of_compactSpace _)
      (h l + ∑ j, S l j (h j)) = ∑ j, S k j (h j) := by
    simp only [map_add, map_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun l j ↦ _), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hSA k j]
    simp [LinearMap.sum_apply]
  simp only [hAA', Finset.sum_add_distrib, hw]
  abel

/-! ### Left inverses of elliptic operators -/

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
  -- A parametrix `Q₀`, with `R = 1 - P Q₀` of order `-∞`, and a right inverse `1 + S` of `1 - R`
  -- modulo the finite-rank operator `F (1 + S)`, `F v = ∑ᵢ (∫ gᵢ v dμ) fᵢ`.
  obtain ⟨Q₀, hQ₀, hPQ₀, -⟩ := hPe.exists_comp_sub_id_mem_smoothingPseudodifferentialOperators
    (isProperlySupported_of_compactSpace P)
  obtain ⟨S, r, f, g, hS, hSR⟩ := exists_add_sum_sub_sum_eq_sub_sum_sum_integral_smul hμ
    (κ := Unit) (A := fun _ _ ↦ LinearMap.id - P ∘ₗ Q₀) fun _ _ ↦ by simpa using neg_mem hPQ₀
  -- The operators `u ↦ (∫ gᵢ u dμ) • Q fᵢ` have order `-∞`, since `Q fᵢ` is a smooth function.
  rw [hasSmoothPositiveDensity_iff] at hμ
  let B (i : Fin (r () ())) := smoothKernelOperator μ
    (K := fun p ↦ Q (f () () i) p.1 * g () () i p.2)
    (((Q (f () () i)).contMDiff.comp contMDiff_fst).mul ((g () () i).contMDiff.comp contMDiff_snd))
    (.of_compactSpace _)
  -- Since `Q (1 - R) = Q P Q₀ = Q₀`, applying `Q` to `(1 - R) (1 + S) = 1 - F (1 + S)` gives
  -- `Q = Q₀ (1 + S) + ∑ᵢ Bᵢ (1 + S)`.
  have hQ : Q = Q₀ + Q₀ ∘ₗ S () () + ∑ i, B i ∘ₗ (LinearMap.id + S () ()) := by
    refine LinearMap.ext fun u ↦ ?_
    have h := congrArg Q (hSR (fun _ ↦ u) ())
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, sub_sub_cancel, map_sub,
      map_sum, map_smul] at h
    rw [← LinearMap.comp_apply Q P, hQP, LinearMap.id_apply, eq_sub_iff_add_eq] at h
    rw [← h]
    ext x
    simp only [map_add, ContMDiffMap.coe_add, Pi.add_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, ContMDiffMap.coe_sum,
      Finset.sum_apply, ContMDiffMap.complex_smul_apply, smoothKernelOperator_apply, B]
    have hu := u.contMDiff.continuous
    have hSu := (S () () u).contMDiff.continuous
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hg := (g () () i).contMDiff.continuous
    rw [← integral_add (Continuous.integrable_of_compactSpace (by fun_prop))
      (Continuous.integrable_of_compactSpace (by fun_prop)), ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  rw [hQ]
  refine add_mem (add_mem hQ₀
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _
      (comp_mem_smoothingPseudodifferentialOperators_of_right hQ₀ (hS () ()))))
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _
      (Submodule.sum_mem _ fun i _ ↦ comp_mem_smoothingPseudodifferentialOperators_of_left
        (smoothKernelOperator_mem_smoothingPseudodifferentialOperators
          (fun e he ↦ (hμ e he).imp fun _ h ↦ And.intro h.1 h.2.2) _ _)
        (add_mem id_mem_classicalPseudodifferentialOperators
          (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators 0
            (hS () ())))))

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

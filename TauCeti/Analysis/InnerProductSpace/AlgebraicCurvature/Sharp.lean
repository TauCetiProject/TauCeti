/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.ExteriorSquare
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Bracket
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Trace
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# The sharp product and the operator form of the curvature reaction

Let `V` be a finite-dimensional real inner product space. Identify `⋀² V` with the orthogonal Lie
algebra `so(V)` as in `TauCeti.bivectorAd`, whose bracket is the linear map
`ad : ⋀² (⋀² V) → ⋀² V`. For two endomorphisms `R, S` of `⋀² V`, Böhm and Wilking define the
*sharp product*

`R # S = ad ∘ (R ∧ S) ∘ ad*`,

where `R ∧ S = exteriorPower.symmMap₂ R S` acts on `⋀² (⋀² V)` by
`(R ∧ S)(X ∧ Y) = ½ (R X ∧ S Y + S X ∧ R Y)`; this is `TauCeti.bivectorSharp R S`, and
`R# = R # R = ad ∘ ⋀² R ∘ ad*`. Through the adjoint formula `ad* (u ∧ v) = ∑ₚ (u ∧ eₚ) ∧ (v ∧ eₚ)`
the sharp product becomes a contraction over an orthonormal basis `(eₚ)`
(`TauCeti.inner_bivectorSharp_self_ιMulti`, polarized in `TauCeti.inner_bivectorSharp_ιMulti`):

`⟪R# (u ∧ v), z ∧ w⟫ = ∑ₚ ∑_q (⟪R (u ∧ eₚ), z ∧ e_q⟫ ⟪R (v ∧ eₚ), w ∧ e_q⟫
  - ⟪R (u ∧ eₚ), w ∧ e_q⟫ ⟪R (v ∧ eₚ), z ∧ e_q⟫)`.

For the bivector operator `R = curvatureEndomorphism r` of a bivector-symmetric four-tensor `r`
(in particular of an algebraic curvature tensor) these are exactly the last two sums of the
reaction tensor `Q(r)` of the Ricci-flow curvature equation, while its first sum is the square of
`R`. This gives the operator form of the reaction term
(`TauCeti.FourTensor.IsBivectorSymmetric.curvatureEndomorphism_reactionTensor`),

`curvatureEndomorphism (Q(r)) = 2 (R² + R#)`,

and its polarization `curvatureEndomorphism (Q(r, s)) = R S + S R + 2 R # S`. On the identity
curvature operator `I`, the curvature operator of the unit sphere, this pins the normalization
`I# = (n - 2) I` (`TauCeti.bivectorSharp_id_id`).

In an orthonormal eigenbasis `(φₚ)` of `R` with eigenvalues `μₚ`, the sharp product is a sum over
the structure constants of `so(V)`,
`⟪R# ω, η⟫ = ½ ∑ₚ ∑_q μₚ μ_q ⟪ω, [φₚ, φ_q]⟫ ⟪η, [φₚ, φ_q]⟫`
(`TauCeti.inner_bivectorSharp_self_of_forall_apply_eq_smul`). Since the structure constants
`⟪φ_k, [φₚ, φ_q]⟫` are antisymmetric in all three indices, this gives Hamilton's eigenvalue
inequalities for the reaction term: `R# ≥ 0` when `R ≥ 0`, and
`⟪R# φᵢ, φᵢ⟫ + ⟪R# φⱼ, φⱼ⟫ ≥ 0` when `μᵢ + μⱼ ≥ 0` and all other eigenvalues are nonnegative, as
for the two smallest eigenvalues of a 2-nonnegative operator.

## Main definitions

* `TauCeti.bivectorSharp`: the sharp product `R # S = ad ∘ (R ∧ S) ∘ ad*`.

## Main results

* `TauCeti.inner_bivectorSharp_ιMulti` and `TauCeti.inner_bivectorSharp_self_ιMulti`: the sharp
  product as a contraction in an orthonormal basis.
* `TauCeti.FourTensor.IsBivectorSymmetric.inner_curvatureEndomorphism_mul_ιMulti`: the product of
  two bivector operators in coordinates.
* `TauCeti.FourTensor.IsBivectorSymmetric.curvatureEndomorphism_reactionBilinear` and
  `TauCeti.FourTensor.IsBivectorSymmetric.curvatureEndomorphism_reactionTensor`:
  `Q(r, s) = R S + S R + 2 R # S` and `Q(r) = 2 (R² + R#)` on the operator side.
* `TauCeti.bivectorSharp_id_id`: `I# = (n - 2) I`.
* `TauCeti.inner_bivectorSharp_self_of_forall_apply_eq_smul`: the sharp product in an eigenbasis.
* `TauCeti.inner_bivectorSharp_self_nonneg` and `TauCeti.inner_bivectorSharp_self_add_nonneg`:
  the eigenvalue inequalities for `R#`, for a nonnegative operator and for the two smallest
  eigenvalues of a 2-nonnegative one.
* `TauCeti.FourTensor.IsBivectorSymmetric.inner_curvatureEndomorphism_reactionTensor_nonneg` and
  `TauCeti.FourTensor.IsBivectorSymmetric.inner_curvatureEndomorphism_reactionTensor_add_nonneg`:
  the same inequalities for the reaction tensor `Q(r)`.
* `TauCeti.FourTensor.IsBivectorSymmetric.inner_curvatureEndomorphism_reactionTensor_nonneg_of_nonneg`:
  `Q(R) ≥ 0` when `R ≥ 0`, with no choice of eigenbasis.

## References

* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, Section 2.
* C. Böhm and B. Wilking, *Manifolds with positive curvature operators are space forms*,
  Ann. of Math. 167 (2008), 1079–1097, Section 2.
-/

public section

open exteriorPower
open scoped RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **sharp product** of Böhm and Wilking, `R # S = ad ∘ (R ∧ S) ∘ ad*`, for endomorphisms
`R, S` of `⋀² V ≅ so(V)`. Here `ad = TauCeti.bivectorAd` is the bracket of `so(V)` and
`R ∧ S = exteriorPower.symmMap₂ R S`. Its diagonal `R # R` is the operator `R#` of the
curvature reaction `Q(R) = 2 (R² + R#)`. -/
def bivectorSharp :
    Module.End ℝ (⋀[ℝ]^2 V) →ₗ[ℝ] Module.End ℝ (⋀[ℝ]^2 V) →ₗ[ℝ] Module.End ℝ (⋀[ℝ]^2 V) :=
  symmMap₂.compr₂ (LinearMap.llcomp ℝ _ _ _ bivectorAd ∘ₗ
    LinearMap.lcomp ℝ _ (LinearMap.adjoint bivectorAd))

/-- `R # S = ad ∘ (R ∧ S) ∘ ad*`. -/
theorem bivectorSharp_apply (R S : Module.End ℝ (⋀[ℝ]^2 V)) :
    bivectorSharp R S = bivectorAd ∘ₗ symmMap₂ R S ∘ₗ LinearMap.adjoint bivectorAd :=
  (rfl)

/-- The sharp product is symmetric. -/
theorem bivectorSharp_comm (R S : Module.End ℝ (⋀[ℝ]^2 V)) :
    bivectorSharp R S = bivectorSharp S R := by
  rw [bivectorSharp_apply, bivectorSharp_apply, symmMap₂_comm]

/-- `R# = ad ∘ ⋀² R ∘ ad*`. -/
theorem bivectorSharp_self (R : Module.End ℝ (⋀[ℝ]^2 V)) :
    bivectorSharp R R = bivectorAd ∘ₗ map 2 R ∘ₗ LinearMap.adjoint bivectorAd := by
  rw [bivectorSharp_apply, symmMap₂_self]

/-- **`R#` in an orthonormal basis.** For every orthonormal basis `(eₚ)` of `V`,
`⟪R# (u ∧ v), z ∧ w⟫ = ∑ₚ ∑_q (⟪R (u ∧ eₚ), z ∧ e_q⟫ ⟪R (v ∧ eₚ), w ∧ e_q⟫
  - ⟪R (u ∧ eₚ), w ∧ e_q⟫ ⟪R (v ∧ eₚ), z ∧ e_q⟫)`. -/
theorem inner_bivectorSharp_self_ιMulti {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (R : Module.End ℝ (⋀[ℝ]^2 V)) (u v z w : V) :
    ⟪bivectorSharp R R (ιMulti ℝ 2 ![u, v]), ιMulti ℝ 2 ![z, w]⟫ =
      ∑ p, ∑ q,
        (⟪R (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![z, b q]⟫ *
            ⟪R (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![w, b q]⟫ -
          ⟪R (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![w, b q]⟫ *
            ⟪R (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![z, b q]⟫) := by
  rw [bivectorSharp_self, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.adjoint_inner_right, adjoint_bivectorAd_ιMulti b, adjoint_bivectorAd_ιMulti b,
    map_sum, sum_inner]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_apply_ιMulti_two, inner_ιMulti_two]

/-- **The sharp product in an orthonormal basis.** For every orthonormal basis `(eₚ)` of `V`,
`⟪(R # S)(u ∧ v), z ∧ w⟫` is half the sum over `p, q` of
`⟪R (u ∧ eₚ), z ∧ e_q⟫ ⟪S (v ∧ eₚ), w ∧ e_q⟫ - ⟪R (u ∧ eₚ), w ∧ e_q⟫ ⟪S (v ∧ eₚ), z ∧ e_q⟫` and of
the same expression with `R` and `S` interchanged. -/
theorem inner_bivectorSharp_ιMulti {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (R S : Module.End ℝ (⋀[ℝ]^2 V)) (u v z w : V) :
    ⟪bivectorSharp R S (ιMulti ℝ 2 ![u, v]), ιMulti ℝ 2 ![z, w]⟫ =
      (1 / 2 : ℝ) * ∑ p, ∑ q,
        (⟪R (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![z, b q]⟫ *
            ⟪S (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![w, b q]⟫ -
          ⟪R (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![w, b q]⟫ *
            ⟪S (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![z, b q]⟫ +
          ⟪S (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![z, b q]⟫ *
            ⟪R (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![w, b q]⟫ -
          ⟪S (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![w, b q]⟫ *
            ⟪R (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![z, b q]⟫) := by
  -- Polarize the diagonal formula.
  have hpol : bivectorSharp R S = (1 / 2 : ℝ) •
      (bivectorSharp (R + S) (R + S) - bivectorSharp R R - bivectorSharp S S) := by
    simp only [map_add, LinearMap.add_apply, bivectorSharp_comm S R]
    module
  rw [hpol, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply, real_inner_smul_left,
    inner_sub_left, inner_sub_left, inner_bivectorSharp_self_ιMulti b,
    inner_bivectorSharp_self_ιMulti b, inner_bivectorSharp_self_ιMulti b, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [LinearMap.add_apply, inner_add_left]
  ring

/-! ### The sharp product in an eigenbasis -/

/-- **The sharp product in an eigenbasis.** If `R` is diagonal in the orthonormal basis `(φₚ)` of
`⋀² V` with eigenvalues `μₚ`, then
`⟪R# ω, η⟫ = ½ ∑ₚ ∑_q μₚ μ_q ⟪ω, [φₚ, φ_q]⟫ ⟪η, [φₚ, φ_q]⟫`. -/
theorem inner_bivectorSharp_self_of_forall_apply_eq_smul {ι : Type*} [Fintype ι]
    (φ : OrthonormalBasis ι ℝ (⋀[ℝ]^2 V)) {R : Module.End ℝ (⋀[ℝ]^2 V)} {μ : ι → ℝ}
    (hR : ∀ p, R (φ p) = μ p • φ p) (ω η : ⋀[ℝ]^2 V) :
    ⟪bivectorSharp R R ω, η⟫ = (1 / 2 : ℝ) * ∑ p, ∑ q, μ p * μ q *
      (⟪ω, bivectorAd (ιMulti ℝ 2 ![φ p, φ q])⟫ * ⟪η, bivectorAd (ιMulti ℝ 2 ![φ p, φ q])⟫) := by
  rw [bivectorSharp_self, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.adjoint_inner_right, φ.inner_map_two_of_forall_apply_eq_smul hR]
  simp only [LinearMap.adjoint_inner_left]

/-- The inequality behind Hamilton's eigenvalue inequality for the sharp product. Let `c` be an
array antisymmetric in all three indices, and let `i ≠ j` be two indices with `μᵢ + μⱼ ≥ 0` such
that `μₖ ≥ 0` for every other `k`. Then `∑ₚ ∑_q μₚ μ_q (c p q i ^ 2 + c p q j ^ 2) ≥ 0`: the
terms with `p, q ∉ {i, j}` are nonnegative, and the remaining ones combine, by antisymmetry, into
multiples of `(μᵢ + μⱼ) μₖ (c i j k) ^ 2`. -/
private theorem sum_sum_mul_mul_sq_add_sq_nonneg {ι : Type*} [Fintype ι] {c : ι → ι → ι → ℝ}
    {μ : ι → ℝ} (hanti : ∀ p q k, c p q k = -c q p k) (hswap : ∀ p q k, c p q k = -c p k q)
    {i j : ι} (hij : i ≠ j) (hsum : 0 ≤ μ i + μ j) (hμ : ∀ k, k ≠ i → k ≠ j → 0 ≤ μ k) :
    0 ≤ ∑ p, ∑ q, μ p * μ q * (c p q i ^ 2 + c p q j ^ 2) := by
  classical
  have hself (p k : ι) : c p p k = 0 := by linarith [hanti p p k]
  -- The two rows `i` and `j` of the array are governed by `d p = c i j p`.
  set d : ι → ℝ := fun p ↦ c i j p with hd
  set G : ι → ι → ℝ := fun p q ↦ c p q i ^ 2 + c p q j ^ 2 with hG
  have hGi (q : ι) : G i q = d q ^ 2 := by
    have h₁ : c i q i = 0 := by rw [hswap, hself, neg_zero]
    have h₂ : c i q j = -d q := hswap i q j
    simp only [hG, h₁, h₂]
    ring
  have hGj (q : ι) : G j q = d q ^ 2 := by
    have h₁ : c j q j = 0 := by rw [hswap, hself, neg_zero]
    have h₂ : c j q i = d q := by rw [hswap, hanti, neg_neg]
    simp only [hG, h₁, h₂]
    ring
  have hGsymm (p q : ι) : G p q = G q p := by
    simp only [hG, hanti p q]
    ring
  have hdi : d i = 0 := by simp only [hd]; rw [hswap, hself, neg_zero]
  have hdj : d j = 0 := by simp only [hd]; rw [hanti, hswap, hself, neg_zero, neg_zero]
  have hG0 (p q : ι) : 0 ≤ G p q := by positivity
  -- Split every sum over the indices into `i`, `j` and the rest.
  set s : Finset ι := (Finset.univ.erase i).erase j with hs
  have hsplit (F : ι → ℝ) : ∑ p, F p = F i + F j + ∑ p ∈ s, F p := by
    rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) F
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]
  have hμs {k : ι} (hk : k ∈ s) : 0 ≤ μ k := by
    rw [hs, Finset.mem_erase, Finset.mem_erase] at hk
    exact hμ k hk.2.1 hk.1
  have hrow (p : ι) : ∑ q, μ p * μ q * G p q =
      μ p * μ i * G p i + μ p * μ j * G p j + ∑ q ∈ s, μ p * μ q * G p q := hsplit _
  change 0 ≤ ∑ p, ∑ q, μ p * μ q * G p q
  rw [hsplit, hrow i, hrow j]
  simp only [hGi, hGj, hdi, hdj]
  have h₁ : (∑ q ∈ s, μ i * μ q * d q ^ 2) + ∑ q ∈ s, μ j * μ q * d q ^ 2 =
      ∑ q ∈ s, (μ i + μ j) * (μ q * d q ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have h₂ : 0 ≤ ∑ q ∈ s, (μ i + μ j) * (μ q * d q ^ 2) :=
    Finset.sum_nonneg fun q hq ↦ mul_nonneg hsum (mul_nonneg (hμs hq) (sq_nonneg _))
  have h₃ : 0 ≤ ∑ p ∈ s, ∑ q, μ p * μ q * G p q := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    rw [hrow p, hGsymm p i, hGsymm p j, hGi, hGj]
    have h₄ : 0 ≤ ∑ q ∈ s, μ p * μ q * G p q :=
      Finset.sum_nonneg fun q hq ↦ mul_nonneg (mul_nonneg (hμs hp) (hμs hq)) (hG0 p q)
    have h₅ : 0 ≤ μ p * ((μ i + μ j) * d p ^ 2) :=
      mul_nonneg (hμs hp) (mul_nonneg hsum (sq_nonneg _))
    linarith
  linarith

/-- **The sharp product preserves nonnegativity.** If `R` is diagonal in an orthonormal basis of
`⋀² V` with nonnegative eigenvalues, then `⟪R# ω, ω⟫ ≥ 0` for every bivector `ω`. -/
theorem inner_bivectorSharp_self_nonneg {ι : Type*} [Fintype ι]
    (φ : OrthonormalBasis ι ℝ (⋀[ℝ]^2 V)) {R : Module.End ℝ (⋀[ℝ]^2 V)} {μ : ι → ℝ}
    (hR : ∀ p, R (φ p) = μ p • φ p) (hμ : ∀ p, 0 ≤ μ p) (ω : ⋀[ℝ]^2 V) :
    0 ≤ ⟪bivectorSharp R R ω, ω⟫ := by
  rw [inner_bivectorSharp_self_of_forall_apply_eq_smul φ hR]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
    mul_nonneg (mul_nonneg (hμ p) (hμ q)) (mul_self_nonneg _))

/-- **Hamilton's eigenvalue inequality for the sharp product.** Let `R` be diagonal in the
orthonormal basis `(φₚ)` of `⋀² V` with eigenvalues `μₚ`, and let `i`, `j` be two indices with
`μᵢ + μⱼ ≥ 0` such that every other eigenvalue is nonnegative. Then
`⟪R# φᵢ, φᵢ⟫ + ⟪R# φⱼ, φⱼ⟫ ≥ 0`. -/
theorem inner_bivectorSharp_self_add_nonneg {ι : Type*} [Fintype ι]
    (φ : OrthonormalBasis ι ℝ (⋀[ℝ]^2 V)) {R : Module.End ℝ (⋀[ℝ]^2 V)} {μ : ι → ℝ}
    (hR : ∀ p, R (φ p) = μ p • φ p) {i j : ι} (hsum : 0 ≤ μ i + μ j)
    (hμ : ∀ k, k ≠ i → k ≠ j → 0 ≤ μ k) :
    0 ≤ ⟪bivectorSharp R R (φ i), φ i⟫ + ⟪bivectorSharp R R (φ j), φ j⟫ := by
  -- If `i = j` every eigenvalue is nonnegative, and so is `R#`.
  rcases eq_or_ne i j with rfl | hij
  · have hμ' (k : ι) : 0 ≤ μ k := by
      by_cases hk : k = i
      · rw [hk]
        linarith
      · exact hμ k hk hk
    exact add_nonneg (inner_bivectorSharp_self_nonneg φ hR hμ' _)
      (inner_bivectorSharp_self_nonneg φ hR hμ' _)
  -- The structure constants `c p q k = ⟪φ k, [φ p, φ q]⟫`, antisymmetric in all three indices.
  set c : ι → ι → ι → ℝ := fun p q k ↦ ⟪φ k, bivectorAd (ιMulti ℝ 2 ![φ p, φ q])⟫ with hc
  have hswap (p q k : ι) : c p q k = -c p k q := by
    change ⟪φ k, bivectorAd (ιMulti ℝ 2 ![φ p, φ q])⟫ =
      -⟪φ q, bivectorAd (ιMulti ℝ 2 ![φ p, φ k])⟫
    rw [real_inner_comm, inner_bivectorAd_ιMulti_comm_right, real_inner_comm]
  have hanti (p q k : ι) : c p q k = -c q p k := by
    simp only [hc]
    rw [ιMulti_two_swap, map_neg, inner_neg_right]
  have key := sum_sum_mul_mul_sq_add_sq_nonneg hanti hswap hij hsum hμ
  rw [inner_bivectorSharp_self_of_forall_apply_eq_smul φ hR,
    inner_bivectorSharp_self_of_forall_apply_eq_smul φ hR]
  have hsum' : (∑ p, ∑ q, μ p * μ q * (c p q i * c p q i)) +
      ∑ p, ∑ q, μ p * μ q * (c p q j * c p q j) =
      ∑ p, ∑ q, μ p * μ q * (c p q i ^ 2 + c p q j ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  linarith

namespace FourTensor

/-- **The product of two bivector operators in coordinates.** Let `R` and `S` be the bivector
operators of a bivector-symmetric four-tensor `r` and of a four-tensor `s` antisymmetric in each
pair. For every orthonormal basis `(eₚ)` of `V`,
`⟪R (S (u ∧ v)), z ∧ w⟫ = ½ ∑ₚ ∑_q s(u, v, eₚ, e_q) r(z, w, eₚ, e_q)`. -/
theorem IsBivectorSymmetric.inner_curvatureEndomorphism_mul_ιMulti {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {r s : FourTensor V} (hr : IsBivectorSymmetric r)
    (hs₁ : ∀ u v z w, s ![u, v, z, w] = -s ![v, u, z, w])
    (hs₂ : ∀ u v z w, s ![u, v, z, w] = -s ![u, v, w, z]) (u v z w : V) :
    ⟪(curvatureEndomorphism r * curvatureEndomorphism s) (ιMulti ℝ 2 ![u, v]),
        ιMulti ℝ 2 ![z, w]⟫ =
      (1 / 2 : ℝ) * ∑ p, ∑ q, s ![u, v, b p, b q] * r ![z, w, b p, b q] := by
  have h := b.sum_sum_inner_ιMulti_two_mul_inner_ιMulti_two
    (curvatureEndomorphism s (ιMulti ℝ 2 ![u, v])) (curvatureEndomorphism r (ιMulti ℝ 2 ![z, w]))
  simp only [inner_curvatureEndomorphism_ιMulti_of_antisymm hs₁ hs₂,
    hr.inner_curvatureEndomorphism_ιMulti] at h
  rw [mul_apply_eq_comp, hr.isSymmetric_curvatureEndomorphism, h]
  ring

/-- **The polarized reaction tensor on the operator side.** For bivector-symmetric four-tensors
`r` and `s` with bivector operators `R` and `S`, the bivector operator of `Q(r, s)` is
`R S + S R + 2 R # S`. -/
theorem IsBivectorSymmetric.curvatureEndomorphism_reactionBilinear {r s : FourTensor V}
    (hr : IsBivectorSymmetric r) (hs : IsBivectorSymmetric s) :
    curvatureEndomorphism (FourTensor.reactionBilinear V r s) =
      curvatureEndomorphism r * curvatureEndomorphism s +
        curvatureEndomorphism s * curvatureEndomorphism r +
        (2 : ℝ) • bivectorSharp (curvatureEndomorphism r) (curvatureEndomorphism s) := by
  let b := stdOrthonormalBasis ℝ V
  refine linearMap_ext_inner_ιMulti_two fun u v z w ↦ ?_
  rw [(hr.reactionBilinear hs).inner_curvatureEndomorphism_ιMulti,
    reactionBilinear_apply_orthonormalBasis b, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, inner_add_left, inner_add_left, real_inner_smul_left,
    hr.inner_curvatureEndomorphism_mul_ιMulti b hs.antisymm_first hs.antisymm_last,
    hs.inner_curvatureEndomorphism_mul_ιMulti b hr.antisymm_first hr.antisymm_last,
    inner_bivectorSharp_ιMulti b]
  simp only [hr.inner_curvatureEndomorphism_ιMulti, hs.inner_curvatureEndomorphism_ιMulti,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **The reaction tensor on the operator side**, `Q(R) = 2 (R² + R#)`: for a bivector-symmetric
four-tensor `r`, in particular an algebraic curvature tensor, with bivector operator `R`, the
bivector operator of the reaction tensor `Q(r)` is `2 (R² + R#)`. -/
theorem IsBivectorSymmetric.curvatureEndomorphism_reactionTensor {r : FourTensor V}
    (hr : IsBivectorSymmetric r) :
    curvatureEndomorphism (reactionTensor r) =
      (2 : ℝ) • (curvatureEndomorphism r * curvatureEndomorphism r +
        bivectorSharp (curvatureEndomorphism r) (curvatureEndomorphism r)) := by
  rw [← reactionBilinear_self, hr.curvatureEndomorphism_reactionBilinear hr]
  module

/-- **The reaction preserves nonnegative curvature operators, pointwise.** If the bivector
operator `R` of a bivector-symmetric four-tensor `r` is diagonal in an orthonormal basis of
`⋀² V` with nonnegative eigenvalues, then the bivector operator of the reaction tensor `Q(r)` is
nonnegative: `⟪Q(R) ω, ω⟫ ≥ 0` for every bivector `ω`. -/
theorem IsBivectorSymmetric.inner_curvatureEndomorphism_reactionTensor_nonneg {r : FourTensor V}
    (hr : IsBivectorSymmetric r) {ι : Type*} [Fintype ι] (φ : OrthonormalBasis ι ℝ (⋀[ℝ]^2 V))
    {μ : ι → ℝ} (hR : ∀ p, curvatureEndomorphism r (φ p) = μ p • φ p) (hμ : ∀ p, 0 ≤ μ p)
    (ω : ⋀[ℝ]^2 V) : 0 ≤ ⟪curvatureEndomorphism (reactionTensor r) ω, ω⟫ := by
  rw [hr.curvatureEndomorphism_reactionTensor, LinearMap.smul_apply, LinearMap.add_apply,
    real_inner_smul_left, inner_add_left, mul_apply_eq_comp,
    hr.isSymmetric_curvatureEndomorphism]
  exact mul_nonneg (by norm_num)
    (add_nonneg real_inner_self_nonneg (inner_bivectorSharp_self_nonneg φ hR hμ ω))

/-- **The reaction preserves nonnegative curvature operators, pointwise.** If the bivector
operator `R` of a bivector-symmetric four-tensor `r` is nonnegative, `⟪R ω, ω⟫ ≥ 0` for every
bivector `ω`, then so is the bivector operator of the reaction tensor `Q(r)`. -/
theorem IsBivectorSymmetric.inner_curvatureEndomorphism_reactionTensor_nonneg_of_nonneg
    {r : FourTensor V} (hr : IsBivectorSymmetric r)
    (h : ∀ ω, 0 ≤ ⟪curvatureEndomorphism r ω, ω⟫) (ω : ⋀[ℝ]^2 V) :
    0 ≤ ⟪curvatureEndomorphism (reactionTensor r) ω, ω⟫ := by
  have hT := hr.isSymmetric_curvatureEndomorphism
  refine hr.inner_curvatureEndomorphism_reactionTensor_nonneg (hT.eigenvectorBasis rfl)
    (μ := fun p ↦ hT.eigenvalues rfl p) (fun p ↦ ?_) (fun p ↦ ?_) ω
  · exact hT.apply_eigenvectorBasis rfl p
  · have hp := h (hT.eigenvectorBasis rfl p)
    rw [hT.apply_eigenvectorBasis rfl p] at hp
    simpa [inner_smul_left] using hp

/-- **Hamilton's eigenvalue inequality for the reaction term.** Let the bivector operator `R` of
a bivector-symmetric four-tensor `r` be diagonal in the orthonormal basis `(φₚ)` of `⋀² V` with
eigenvalues `μₚ`, and let `i`, `j` be two indices with `μᵢ + μⱼ ≥ 0` such that every other
eigenvalue is nonnegative, as for the two smallest eigenvalues of a 2-nonnegative curvature
operator. Then the bivector operator of the reaction tensor `Q(r)` satisfies
`⟪Q(R) φᵢ, φᵢ⟫ + ⟪Q(R) φⱼ, φⱼ⟫ ≥ 0`. -/
theorem IsBivectorSymmetric.inner_curvatureEndomorphism_reactionTensor_add_nonneg
    {r : FourTensor V} (hr : IsBivectorSymmetric r) {ι : Type*} [Fintype ι]
    (φ : OrthonormalBasis ι ℝ (⋀[ℝ]^2 V)) {μ : ι → ℝ}
    (hR : ∀ p, curvatureEndomorphism r (φ p) = μ p • φ p) {i j : ι}
    (hsum : 0 ≤ μ i + μ j) (hμ : ∀ k, k ≠ i → k ≠ j → 0 ≤ μ k) :
    0 ≤ ⟪curvatureEndomorphism (reactionTensor r) (φ i), φ i⟫ +
      ⟪curvatureEndomorphism (reactionTensor r) (φ j), φ j⟫ := by
  have hsq (p : ι) : 0 ≤ ⟪(curvatureEndomorphism r * curvatureEndomorphism r) (φ p), φ p⟫ := by
    rw [mul_apply_eq_comp, hr.isSymmetric_curvatureEndomorphism]
    exact real_inner_self_nonneg
  have hsharp := inner_bivectorSharp_self_add_nonneg φ hR hsum hμ
  simp only [hr.curvatureEndomorphism_reactionTensor, LinearMap.smul_apply, LinearMap.add_apply,
    real_inner_smul_left, inner_add_left]
  linarith [hsq i, hsq j]

end FourTensor

/-- **The normalization `I# = (n - 2) I`**: on the identity curvature operator `I` of `⋀² V`, the
curvature operator of the unit sphere, the sharp product is `(n - 2) I` with `n = dim V`. -/
@[simp] theorem bivectorSharp_id_id :
    bivectorSharp (LinearMap.id : Module.End ℝ (⋀[ℝ]^2 V)) LinearMap.id =
      ((Module.finrank ℝ V : ℝ) - 2) • LinearMap.id := by
  have h := (FourTensor.isAlgebraicCurvature_constantCurvature (V := V)).isBivectorSymmetric
    |>.curvatureEndomorphism_reactionTensor
  rw [FourTensor.reactionTensor_constantCurvature, map_smul,
    FourTensor.curvatureEndomorphism_constantCurvature, Module.End.mul_eq_comp,
    LinearMap.id_comp] at h
  linear_combination (norm := module) (-(2 : ℝ)⁻¹) • h

end TauCeti

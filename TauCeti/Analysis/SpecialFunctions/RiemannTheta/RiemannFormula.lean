/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Basic

/-!
# Riemann's theta formula in genus `g`

For `x, y, u, v ∈ ℂ^g` put

  `x₁ = (x + y + u + v)/2`, `y₁ = (x + y − u − v)/2`, `u₁ = (x − y + u − v)/2`,
  `v₁ = (x − y − u + v)/2`.

**Riemann's theta formula** expresses the product of four values of the Riemann theta function
through the theta functions with the `4^g` half-integer characteristics at the transformed
arguments:

  `θ(x)θ(y)θ(u)θ(v) = 2^{−g} ∑_{a,b∈{0,½}^g} θ[a, b](x₁)θ[a, b](y₁)θ[a, b](u₁)θ[a, b](v₁)`,

all at the same `Ω` (`TauCeti.riemannTheta_mul_four`). It holds whenever the quadratic form of
`Im Ω` is positive on nonzero real vectors, in particular on the Siegel upper half space; `Ω` need
not be symmetric. In genus one it is the genus-one Riemann theta formula
`TauCeti.two_mul_jacobiThetaThree_mul_eq_sum` after the translation of characteristics of
`TauCeti.riemannThetaChar_unique_zero_half_eq` and its companions.

The proof is Mumford's. The product `θ(x)θ(y)θ(u)θ(v)` is the absolutely convergent sum over
`N = (n₁, n₂, n₃, n₄) ∈ (ℤ^g)⁴` of `exp(πi ∑ₖ nₖ·Ωnₖ + 2πi ∑ₖ nₖ·xₖ)`, with
`(x₁, x₂, x₃, x₄) = (x, y, u, v)`. The matrix `A = ½[[1,1,1,1],[1,1,−1,−1],[1,−1,1,−1],[1,−1,−1,1]]`
is symmetric and orthogonal, so acting on the four vectors it preserves both
`∑ₖ nₖ·Ωnₖ` and `∑ₖ nₖ·xₖ`, and it sends `(x, y, u, v)` to `(x₁, y₁, u₁, v₁)`. In each coordinate
`i`, the four entries of `AN` are integers when `nᵢ₁ + nᵢ₂ + nᵢ₃ + nᵢ₄` is even and lie in
`½ + ℤ` when it is odd, so `AN = M + a` for a unique `a ∈ {0, ½}^g` and an integral `M` whose
four vectors have a sum in `(2ℤ)^g`; this is a bijection onto all such pairs `(a, M)`. Finally
the sum over `b ∈ {0, ½}^g` of the factors `exp(2πi ∑ₖ (mₖ + a)·b)` that distinguish
`θ[a, b]` from `θ[a, 0]` is `2^g` when `m₁ + m₂ + m₃ + m₄ ∈ (2ℤ)^g` and `0` otherwise.

## Main results

* `TauCeti.riemannTheta_mul_four`: Riemann's theta formula.

## References

* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983, Ch. II §6, Thm. 6.1, p. 211, and
  (R_ch), p. 214; Ch. I §5, pp. 15–16, for the genus-one proof.
* J.-I. Igusa, *Theta Functions*, Springer, 1972, Ch. IV §1, Thm. 1, p. 137.
-/

public section

open Complex Matrix
open scoped Real

namespace TauCeti

variable {ι : Type*}

/-! ### Splitting `(ℤ^g)⁴` by parity -/

/-- The parametrization `(a, p) ↦ (p₁, p₂, p₃, 2p₄ + a − p₁ − p₂ − p₃)` of `(ℤ^g)⁴` by
`{0, 1}^g × (ℤ^g)⁴`, in which `a` is the parity of `n₁ + n₂ + n₃ + n₄`. -/
private def splitE (a : ι → Fin 2) (p : (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :
    (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ) :=
  (p.1, p.2.1, p.2.2.1, fun i ↦ 2 * p.2.2.2 i + (a i : ℕ) - p.1 i - p.2.1 i - p.2.2.1 i)

/-- The integral part `M = AN − a/2` of the image under `A` of `N = splitE a p`. -/
private def splitM (a : ι → Fin 2) (p : (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :
    (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ) :=
  (p.2.2.2, fun i ↦ p.1 i + p.2.1 i - p.2.2.2 i - (a i : ℕ),
    fun i ↦ p.1 i + p.2.2.1 i - p.2.2.2 i - (a i : ℕ), fun i ↦ p.2.2.2 i - p.2.1 i - p.2.2.1 i)

/-- `(a, p) ↦ splitE a p` is a bijection `{0, 1}^g × (ℤ^g)⁴ ≃ (ℤ^g)⁴`. -/
private theorem bijective_splitE :
    Function.Bijective fun q : (ι → Fin 2) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ) ↦
      splitE q.1 q.2 := by
  refine ⟨?_, fun N ↦ ?_⟩
  · rintro ⟨a, p₁, p₂, p₃, p₄⟩ ⟨a', p₁', p₂', p₃', p₄'⟩ h
    simp only [splitE, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, h₄⟩ := h
    have key (i : ι) : a i = a' i ∧ p₄ i = p₄' i := by
      have := congrFun h₄ i
      have := (a i).isLt
      have := (a' i).isLt
      exact ⟨Fin.ext (by omega), by omega⟩
    rw [funext fun i ↦ (key i).1, funext fun i ↦ (key i).2]
  · set s : ι → ℤ := fun i ↦ N.1 i + N.2.1 i + N.2.2.1 i + N.2.2.2 i
    refine ⟨(fun i ↦ ⟨(s i % 2).toNat, by omega⟩, N.1, N.2.1, N.2.2.1, fun i ↦ s i / 2),
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_)))⟩
    simp only [splitE, s]
    omega

/-- The parametrization of `(ℤ^g)⁴` by `{0, 1}^g × (ℤ^g)⁴`. -/
private noncomputable def splitEquiv (ι : Type*) :
    (ι → Fin 2) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ) ≃
      (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ) :=
  Equiv.ofBijective _ bijective_splitE

private theorem splitEquiv_apply (a : ι → Fin 2) (p : (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :
    splitEquiv ι (a, p) = splitE a p := (rfl)

/-- Each `splitM a` is injective. -/
private theorem injective_splitM (a : ι → Fin 2) : Function.Injective (splitM a) := by
  rintro ⟨p₁, p₂, p₃, p₄⟩ ⟨p₁', p₂', p₃', p₄'⟩ h
  simp only [splitM, Prod.mk.injEq] at h
  obtain ⟨rfl, h₂, h₃, h₄⟩ := h
  have key (i : ι) : p₁ i = p₁' i ∧ p₂ i = p₂' i ∧ p₃ i = p₃' i := by
    have := congrFun h₂ i
    have := congrFun h₃ i
    have := congrFun h₄ i
    omega
  rw [funext fun i ↦ (key i).1, funext fun i ↦ (key i).2.1, funext fun i ↦ (key i).2.2]

/-- The range of `splitM a` contains every `M` with `m₁ + m₂ + m₃ + m₄ ∈ (2ℤ)^g`. -/
private theorem mem_range_splitM (a : ι → Fin 2) {M : (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ)}
    (hM : ∀ i, Even (M.1 i + M.2.1 i + M.2.2.1 i + M.2.2.2 i)) : M ∈ Set.range (splitM a) := by
  choose r hr using hM
  refine ⟨(fun i ↦ r i + (a i : ℕ), fun i ↦ M.2.1 i - r i + M.1 i,
    fun i ↦ M.2.2.1 i - r i + M.1 i, M.1), ?_⟩
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_)
    (funext fun i ↦ ?_))) <;>
  · simp only [splitM]
    have := hr i
    omega

variable [Fintype ι]

/-! ### Products of four theta series -/

/-- The term of index `N = (n₁, n₂, n₃, n₄) ∈ (ℤ^g)⁴` of the product of the four theta series
`θ[a, b](x)θ[a, b](y)θ[a, b](u)θ[a, b](v)`. -/
private noncomputable def fourTerm (a b : ι → ℝ) (x y u v : ι → ℂ) (Ω : Matrix ι ι ℂ)
    (N : (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) : ℂ :=
  riemannThetaCharTerm a b x Ω N.1 * riemannThetaCharTerm a b y Ω N.2.1 *
    riemannThetaCharTerm a b u Ω N.2.2.1 * riemannThetaCharTerm a b v Ω N.2.2.2

/-- The product of four theta functions with the same characteristic is the series of
`fourTerm` over `(ℤ^g)⁴`, which converges absolutely when the quadratic form of `Im Ω` is
positive. -/
private theorem summable_norm_fourTerm_and_tsum (a b : ι → ℝ) (x y u v : ι → ℂ)
    {Ω : Matrix ι ι ℂ} (hΩ : ∀ w : ι → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (Ω.map Complex.im *ᵥ w)) :
    Summable (fun N ↦ ‖fourTerm a b x y u v Ω N‖) ∧
      ∑' N, fourTerm a b x y u v Ω N = riemannThetaChar a b x Ω * riemannThetaChar a b y Ω *
        riemannThetaChar a b u Ω * riemannThetaChar a b v Ω := by
  have hx := summable_norm_riemannThetaCharTerm a b x hΩ
  have hy := summable_norm_riemannThetaCharTerm a b y hΩ
  have hu := summable_norm_riemannThetaCharTerm a b u hΩ
  have hv := summable_norm_riemannThetaCharTerm a b v hΩ
  have h₁ := hu.mul_norm hv
  have h₂ := hy.mul_norm h₁
  have h₃ := hx.mul_norm h₂
  have hfun : fourTerm a b x y u v Ω = fun N ↦ riemannThetaCharTerm a b x Ω N.1 *
      (riemannThetaCharTerm a b y Ω N.2.1 *
        (riemannThetaCharTerm a b u Ω N.2.2.1 * riemannThetaCharTerm a b v Ω N.2.2.2)) := by
    funext N
    simp only [fourTerm, mul_assoc]
  refine ⟨hfun ▸ h₃, ?_⟩
  rw [hfun, riemannThetaChar_def, riemannThetaChar_def, riemannThetaChar_def,
    riemannThetaChar_def, mul_assoc, mul_assoc, tsum_mul_tsum_of_summable_norm hu hv,
    tsum_mul_tsum_of_summable_norm hy h₁, tsum_mul_tsum_of_summable_norm hx h₂]

/-! ### Summing over the second characteristic -/

/-- A term with characteristic `(a, b)` is the term with characteristic `(a, 0)` times
`∏ᵢ exp(2πi (nᵢ + aᵢ) bᵢ)`. -/
private theorem riemannThetaCharTerm_eq_prod_exp_mul (a b : ι → ℝ) (z : ι → ℂ)
    (Ω : Matrix ι ι ℂ) (n : ι → ℤ) :
    riemannThetaCharTerm a b z Ω n =
      (∏ i, cexp (2 * π * I * (((n i : ℂ) + a i) * b i))) * riemannThetaCharTerm a 0 z Ω n := by
  rw [riemannThetaCharTerm_def, riemannThetaCharTerm_def, ← exp_sum, ← exp_add]
  congr 1
  simp only [dotProduct, Pi.zero_apply, ofReal_zero, add_zero, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  ring

/-- For half-integer characteristics `(a/2, b/2)`, the term of the product of four theta series is
the term with characteristic `(a/2, 0)` times `∏ᵢ ((−1)^{sᵢ})^{bᵢ}`, where `s = m₁ + m₂ + m₃ + m₄`.
-/
private theorem fourTerm_half_half (a b : ι → Fin 2) (x y u v : ι → ℂ) (Ω : Matrix ι ι ℂ)
    (M : (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :
    fourTerm (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2) x y u v Ω M =
      (∏ i, ((-1 : ℂ) ^ (M.1 i + M.2.1 i + M.2.2.1 i + M.2.2.2 i)) ^ (b i : ℕ)) *
        fourTerm (fun i ↦ (a i : ℝ) / 2) 0 x y u v Ω M := by
  have key (P₁ P₂ P₃ P₄ T₁ T₂ T₃ T₄ Q : ℂ) (h : P₁ * P₂ * P₃ * P₄ = Q) :
      P₁ * T₁ * (P₂ * T₂) * (P₃ * T₃) * (P₄ * T₄) = Q * (T₁ * T₂ * T₃ * T₄) := by
    rw [← h]
    ring
  simp only [fourTerm]
  rw [riemannThetaCharTerm_eq_prod_exp_mul _ (fun i ↦ (b i : ℝ) / 2) x,
    riemannThetaCharTerm_eq_prod_exp_mul _ (fun i ↦ (b i : ℝ) / 2) y,
    riemannThetaCharTerm_eq_prod_exp_mul _ (fun i ↦ (b i : ℝ) / 2) u,
    riemannThetaCharTerm_eq_prod_exp_mul _ (fun i ↦ (b i : ℝ) / 2) v]
  refine key _ _ _ _ _ _ _ _ _ ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  -- `∑ₖ 2πi (mₖᵢ + aᵢ/2) bᵢ/2 = πi sᵢ bᵢ + 2πi aᵢbᵢ`
  rw [← exp_add, ← exp_add, ← exp_add, ← zpow_natCast, ← _root_.zpow_mul, ← exp_pi_mul_I,
    ← exp_intCast_mul, exp_eq_exp_iff_exists_int]
  refine ⟨(a i : ℕ) * (b i : ℕ), ?_⟩
  push_cast
  ring

/-- The sum over `b ∈ {0, 1}^g` of the terms with characteristic `(a/2, b/2)` is
`∏ᵢ (1 + (−1)^{sᵢ})` times the term with characteristic `(a/2, 0)`, where
`s = m₁ + m₂ + m₃ + m₄`: it is `2^g` times that term when `s ∈ (2ℤ)^g`, and `0` otherwise. -/
private theorem sum_fourTerm_half_half [DecidableEq ι] (a : ι → Fin 2) (x y u v : ι → ℂ)
    (Ω : Matrix ι ι ℂ) (M : (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :
    ∑ b : ι → Fin 2, fourTerm (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2) x y u v Ω M =
      (∏ i, (1 + (-1 : ℂ) ^ (M.1 i + M.2.1 i + M.2.2.1 i + M.2.2.2 i))) *
        fourTerm (fun i ↦ (a i : ℝ) / 2) 0 x y u v Ω M := by
  simp only [fourTerm_half_half, ← Finset.sum_mul]
  rw [← Fintype.prod_sum fun i (c : Fin 2) ↦
    ((-1 : ℂ) ^ (M.1 i + M.2.1 i + M.2.2.1 i + M.2.2.2 i)) ^ (c : ℕ)]
  simp [Fin.sum_univ_two]

/-! ### The change of summation variables -/

/-- The orthogonal change of variables `A` acting on four vectors preserves the sum of the
quadratic forms `wₖ·Ωwₖ` and the pairing `∑ₖ wₖ·tₖ`, for any matrix `Ω`. -/
private theorem sum_quadratic_add_pairing_eq (Ω : Matrix ι ι ℂ)
    {v₁ v₂ v₃ v₄ w₁ w₂ w₃ w₄ z₁ z₂ z₃ z₄ t₁ t₂ t₃ t₄ : ι → ℂ}
    (hw₁ : w₁ = (2⁻¹ : ℂ) • (v₁ + v₂ + v₃ + v₄)) (hw₂ : w₂ = (2⁻¹ : ℂ) • (v₁ + v₂ - v₃ - v₄))
    (hw₃ : w₃ = (2⁻¹ : ℂ) • (v₁ - v₂ + v₃ - v₄)) (hw₄ : w₄ = (2⁻¹ : ℂ) • (v₁ - v₂ - v₃ + v₄))
    (ht₁ : t₁ = (2⁻¹ : ℂ) • (z₁ + z₂ + z₃ + z₄)) (ht₂ : t₂ = (2⁻¹ : ℂ) • (z₁ + z₂ - z₃ - z₄))
    (ht₃ : t₃ = (2⁻¹ : ℂ) • (z₁ - z₂ + z₃ - z₄)) (ht₄ : t₄ = (2⁻¹ : ℂ) • (z₁ - z₂ - z₃ + z₄)) :
    π * I * (w₁ ⬝ᵥ (Ω *ᵥ w₁)) + 2 * π * I * (w₁ ⬝ᵥ t₁) +
        (π * I * (w₂ ⬝ᵥ (Ω *ᵥ w₂)) + 2 * π * I * (w₂ ⬝ᵥ t₂)) +
        (π * I * (w₃ ⬝ᵥ (Ω *ᵥ w₃)) + 2 * π * I * (w₃ ⬝ᵥ t₃)) +
        (π * I * (w₄ ⬝ᵥ (Ω *ᵥ w₄)) + 2 * π * I * (w₄ ⬝ᵥ t₄)) =
      π * I * (v₁ ⬝ᵥ (Ω *ᵥ v₁)) + 2 * π * I * (v₁ ⬝ᵥ z₁) +
        (π * I * (v₂ ⬝ᵥ (Ω *ᵥ v₂)) + 2 * π * I * (v₂ ⬝ᵥ z₂)) +
        (π * I * (v₃ ⬝ᵥ (Ω *ᵥ v₃)) + 2 * π * I * (v₃ ⬝ᵥ z₃)) +
        (π * I * (v₄ ⬝ᵥ (Ω *ᵥ v₄)) + 2 * π * I * (v₄ ⬝ᵥ z₄)) := by
  subst hw₁ hw₂ hw₃ hw₄ ht₁ ht₂ ht₃ ht₄
  simp only [mulVec_smul, mulVec_add, mulVec_sub, smul_dotProduct, dotProduct_smul,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_eq_mul]
  ring

/-- **The change of variables `N ↦ AN`.** The term of index `N = splitE a p` of the product
`θ(x)θ(y)θ(u)θ(v)` is the term of index `splitM a p` of the product of the theta series with
characteristic `(a/2, 0)` at `(x₁, y₁, u₁, v₁)`. -/
private theorem fourTerm_splitM (a : ι → Fin 2) (x y u v : ι → ℂ) (Ω : Matrix ι ι ℂ)
    (p : (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :
    fourTerm (fun i ↦ (a i : ℝ) / 2) 0 ((2⁻¹ : ℂ) • (x + y + u + v))
        ((2⁻¹ : ℂ) • (x + y - u - v)) ((2⁻¹ : ℂ) • (x - y + u - v))
        ((2⁻¹ : ℂ) • (x - y - u + v)) Ω (splitM a p) =
      fourTerm 0 0 x y u v Ω (splitE a p) := by
  simp only [fourTerm, riemannThetaCharTerm_def, ← exp_add]
  congr 1
  refine sum_quadratic_add_pairing_eq Ω ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · funext i
    simp only [splitM, splitE, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
      smul_eq_mul]
    push_cast
    ring

/-! ### Riemann's theta formula -/

/-- **Riemann's theta formula** in genus `g`: with `x₁ = (x + y + u + v)/2`,
`y₁ = (x + y − u − v)/2`, `u₁ = (x − y + u − v)/2` and `v₁ = (x − y − u + v)/2`,
`θ(x)θ(y)θ(u)θ(v) = 2^{−g} ∑_{a,b∈{0,½}^g} θ[a, b](x₁)θ[a, b](y₁)θ[a, b](u₁)θ[a, b](v₁)`, all at
the same `Ω`, whenever the quadratic form of `Im Ω` is positive on nonzero real vectors, in
particular on the Siegel upper half space (Mumford, Ch. II §6, Thm. 6.1; Igusa, Ch. IV §1,
Thm. 1). The half-integer characteristics are written `a/2`, `b/2` with `a, b ∈ {0, 1}^g`. -/
theorem riemannTheta_mul_four [DecidableEq ι] (x y u v : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ w : ι → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (Ω.map Complex.im *ᵥ w)) :
    riemannTheta x Ω * riemannTheta y Ω * riemannTheta u Ω * riemannTheta v Ω =
      (2 ^ Fintype.card ι : ℂ)⁻¹ * ∑ a : ι → Fin 2, ∑ b : ι → Fin 2,
        riemannThetaChar (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2)
            ((2⁻¹ : ℂ) • (x + y + u + v)) Ω *
          riemannThetaChar (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2)
            ((2⁻¹ : ℂ) • (x + y - u - v)) Ω *
          riemannThetaChar (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2)
            ((2⁻¹ : ℂ) • (x - y + u - v)) Ω *
          riemannThetaChar (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2)
            ((2⁻¹ : ℂ) • (x - y - u + v)) Ω := by
  obtain ⟨hF, hFsum⟩ := summable_norm_fourTerm_and_tsum 0 0 x y u v hΩ
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ two_ne_zero), riemannTheta_def, riemannTheta_def,
    riemannTheta_def, riemannTheta_def, ← hFsum]
  -- split `(ℤ^g)⁴` by the parity `a` of `n₁ + n₂ + n₃ + n₄`
  have hS : Summable fun q ↦ fourTerm 0 0 x y u v Ω (splitEquiv ι q) :=
    (splitEquiv ι).summable_iff.2 hF.of_norm
  rw [← (splitEquiv ι).tsum_eq, hS.tsum_prod, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  -- for each `a`, change variables to `M = splitM a p` and sum over `b`
  have hpt (p : (ι → ℤ) × (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :
      2 ^ Fintype.card ι * fourTerm 0 0 x y u v Ω (splitEquiv ι (a, p)) =
        ∑ b : ι → Fin 2, fourTerm (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2)
          ((2⁻¹ : ℂ) • (x + y + u + v)) ((2⁻¹ : ℂ) • (x + y - u - v))
          ((2⁻¹ : ℂ) • (x - y + u - v)) ((2⁻¹ : ℂ) • (x - y - u + v)) Ω (splitM a p) := by
    rw [sum_fourTerm_half_half, fourTerm_splitM, splitEquiv_apply]
    have hs (i : ι) : (splitM a p).1 i + (splitM a p).2.1 i + (splitM a p).2.2.1 i +
        (splitM a p).2.2.2 i = 2 * (p.1 i - (a i : ℕ)) := by
      simp only [splitM]
      ring
    simp only [hs, (even_two_mul _).neg_one_zpow, Finset.prod_const, Finset.card_univ]
    norm_num
  have hsupp : Function.support (fun M ↦ ∑ b : ι → Fin 2,
      fourTerm (fun i ↦ (a i : ℝ) / 2) (fun i ↦ (b i : ℝ) / 2)
        ((2⁻¹ : ℂ) • (x + y + u + v)) ((2⁻¹ : ℂ) • (x + y - u - v))
        ((2⁻¹ : ℂ) • (x - y + u - v)) ((2⁻¹ : ℂ) • (x - y - u + v)) Ω M) ⊆
        Set.range (splitM a) := by
    intro M hM
    rw [Function.mem_support] at hM
    refine mem_range_splitM a fun i ↦ ?_
    by_contra hi
    refine hM ?_
    rw [sum_fourTerm_half_half, Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [(Int.not_even_iff_odd.1 hi).neg_one_zpow, add_neg_cancel]), zero_mul]
  rw [← tsum_mul_left, tsum_congr hpt, (injective_splitM a).tsum_eq hsupp,
    Summable.tsum_finsetSum fun b _ ↦ (summable_norm_fourTerm_and_tsum _ _ _ _ _ _ hΩ).1.of_norm]
  exact Finset.sum_congr rfl fun b _ ↦ (summable_norm_fourTerm_and_tsum _ _ _ _ _ _ hΩ).2

end TauCeti

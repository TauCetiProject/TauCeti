/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.Expansion
public import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# The Dirichlet form of a step measure on a group

A real function `μ` on a group `G` (a step measure, with arbitrary support) makes `G` a network:
the edge `{x, sx}` carries the conductance `μ(s)`. The Dirichlet form of a real function `f` on
`G` is the energy
`E(f) = (1/2) ∑ₛ μ(s) ∑ₓ (f(sx) - f(x))²`,
a `tsum` over the steps `s` of `μ(s)` times the squared `ℓ²` distance between `f` and its
translate `x ↦ f(sx)`.

It links the walk operator `f ↦ μ ⋆ᵣ f` to the edge boundary of finite sets:

* for summable `μ` with sum `m` and square-summable `f`,
  `E(f) = m ‖f‖₂² - ⟨μ ⋆ᵣ f, f⟩`, so that for a probability `μ` the form measures how far the
  Rayleigh quotient `⟨μ ⋆ᵣ f, f⟩ / ‖f‖₂²` falls short of `1`; the companion identity
  `(1/2) ∑ₛ μ(s) ∑ₓ (f(sx) + f(x))² = m ‖f‖₂² + ⟨μ ⋆ᵣ f, f⟩` holds under the same hypotheses;
* the indicator of a finite set `K` has energy `E(1_K) = ∑ₛ μ(s) |sK \ K|`, the edge boundary of
  `K`, for every `μ`.

Through them the expansion constant `Φ(μ)` is compared with the spectral radius of the walk: for
a probability `μ` they give `edgeBoundary μ K / |K| = 1 - ⟨μ ⋆ᵣ 1_K, 1_K⟩ / |K|`, and for a
general `f` the two quadratic forms `(1/2) ∑ₛ μ(s) ∑ₓ (f(sx) ∓ f(x))²` are the factors of the
Cauchy–Schwarz step that bounds the Rayleigh quotient of `f` through the edge boundaries of the
superlevel sets of `f²`.

None of these identities needs `μ` to be symmetric, nonnegative or of mass one: for each step `s`,
`x ↦ sx` is a bijection of `G`, so `∑ₓ (f(sx) - f(x))² = ∑ₓ (f(s⁻¹x) - f(x))²`, and the latter
sum pairs with the convolution `(μ ⋆ᵣ f)(x) = ∑ₛ μ(s) f(s⁻¹x)`.

## Main definitions

* `TauCeti.dirichletForm μ f`: the Dirichlet form `(1/2) ∑ₛ μ(s) ∑ₓ (f(sx) - f(x))²`.

## Main results

* `TauCeti.dirichletForm_nonneg`: for nonnegative `μ`, `0 ≤ E(f)`.
* `TauCeti.dirichletForm_eq_mul_sq_l2Norm_sub_tsum`: `E(f) = m ‖f‖₂² - ⟨μ ⋆ᵣ f, f⟩`.
* `TauCeti.tsum_mul_tsum_add_sq_div_two_eq_mul_sq_l2Norm_add_tsum`:
  `(1/2) ∑ₛ μ(s) ∑ₓ (f(sx) + f(x))² = m ‖f‖₂² + ⟨μ ⋆ᵣ f, f⟩`.
* `TauCeti.dirichletForm_indicator_one`: `E(1_K) = edgeBoundary μ K`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.1 and §6.2 (the Dirichlet form of a network and the proof of Theorem 6.7).
-/

public section

open Finset DiscreteConvolution
open scoped Pointwise symmDiff

namespace TauCeti

variable {G : Type*} [Group G]

/-- The Dirichlet form `E(f) = (1/2) ∑ₛ μ(s) ∑ₓ (f(sx) - f(x))²` of a real function `f` on a
group, for the network whose edge `{x, sx}` carries the conductance `μ(s)`. Both sums are
`tsum`s, with the junk value `0` for a family that is not summable. -/
noncomputable def dirichletForm (μ f : G → ℝ) : ℝ :=
  (∑' s, μ s * ∑' x, (f (s * x) - f x) ^ 2) / 2

/-- The defining sum of `dirichletForm`. -/
theorem dirichletForm_def (μ f : G → ℝ) :
    dirichletForm μ f = (∑' s, μ s * ∑' x, (f (s * x) - f x) ^ 2) / 2 :=
  (rfl)

/-- The Dirichlet form of a nonnegative `μ` is nonnegative. -/
theorem dirichletForm_nonneg {μ : G → ℝ} (h0 : ∀ g, 0 ≤ μ g) (f : G → ℝ) :
    0 ≤ dirichletForm μ f :=
  div_nonneg (tsum_nonneg fun s ↦ mul_nonneg (h0 s) (tsum_nonneg fun _ ↦ sq_nonneg _))
    zero_le_two

/-- For a step `s`, the sum `∑ₓ F(sx, x)` over the edges `{x, sx}` is also `∑ₓ F(x, s⁻¹x)`, by
the substitution `x ↦ sx`. -/
private theorem tsum_mul_left_eq_tsum_inv_mul (F : G → G → ℝ) (s : G) :
    ∑' x, F (s * x) x = ∑' x, F x (s⁻¹ * x) := by
  have h := (Equiv.mulLeft s).tsum_eq fun x ↦ F x (s⁻¹ * x)
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left] at h
  exact h

/-- For a square-summable `f`, a step `s` and a real `c`,
`∑ₓ (f(s⁻¹x) + c f(x))² = (1 + c²) ‖f‖₂² + 2c ∑ₓ f(s⁻¹x) f(x)`. -/
private theorem tsum_inv_mul_add_mul_sq {f : G → ℝ} (hf : Summable fun x ↦ f x ^ 2) (c : ℝ)
    (s : G) :
    ∑' x, (f (s⁻¹ * x) + c * f x) ^ 2 =
      (1 + c ^ 2) * l2Norm f ^ 2 + 2 * c * ∑' x, f (s⁻¹ * x) * f x := by
  have hs : Summable fun x ↦ f (s⁻¹ * x) ^ 2 := hf.comp_injective (mul_right_injective s⁻¹)
  have hm : Summable fun x ↦ f (s⁻¹ * x) * f x := summable_mul_of_summable_sq hs hf
  have he : ∑' x, f (s⁻¹ * x) ^ 2 = ∑' x, f x ^ 2 :=
    (Equiv.mulLeft s⁻¹).tsum_eq fun x ↦ f x ^ 2
  calc ∑' x, (f (s⁻¹ * x) + c * f x) ^ 2
      = ∑' x, (f (s⁻¹ * x) ^ 2 + (c ^ 2 * f x ^ 2 + 2 * c * (f (s⁻¹ * x) * f x))) :=
        tsum_congr fun x ↦ by ring
    _ = (1 + c ^ 2) * l2Norm f ^ 2 + 2 * c * ∑' x, f (s⁻¹ * x) * f x := by
        rw [hs.tsum_add ((hf.mul_left _).add (hm.mul_left _)),
          (hf.mul_left _).tsum_add (hm.mul_left _), tsum_mul_left, tsum_mul_left, he, sq_l2Norm]
        ring

/-- For summable `μ` with sum `m`, square-summable `f` and a real `c`,
`∑ₛ μ(s) ∑ₓ (f(s⁻¹x) + c f(x))² = (1 + c²) m ‖f‖₂² + 2c ⟨μ ⋆ᵣ f, f⟩`. -/
private theorem tsum_mul_tsum_inv_mul_add_mul_sq {μ f : G → ℝ} {m : ℝ} (hμ : HasSum μ m)
    (hf : Summable fun x ↦ f x ^ 2) (c : ℝ) :
    ∑' s, μ s * ∑' x, (f (s⁻¹ * x) + c * f x) ^ 2 =
      (1 + c ^ 2) * m * l2Norm f ^ 2 + 2 * c * ∑' x, (μ ⋆ᵣ f) x * f x := by
  -- The pairing `s ↦ μ(s) ∑ₓ f(s⁻¹x) f(x)` is summable over the steps.
  have hB : Summable fun s ↦ μ s * ∑' x, f (s⁻¹ * x) * f x :=
    (summable_mul_inv_mul_mul hμ.summable hf hf).prod_symm.prod.congr fun s ↦ by
      rw [← tsum_mul_left]
      exact tsum_congr fun x ↦ mul_assoc _ _ _
  calc ∑' s, μ s * ∑' x, (f (s⁻¹ * x) + c * f x) ^ 2
      = ∑' s, ((1 + c ^ 2) * l2Norm f ^ 2 * μ s +
          2 * c * (μ s * ∑' x, f (s⁻¹ * x) * f x)) :=
        tsum_congr fun s ↦ by rw [tsum_inv_mul_add_mul_sq hf c]; ring
    _ = (1 + c ^ 2) * m * l2Norm f ^ 2 + 2 * c * ∑' x, (μ ⋆ᵣ f) x * f x := by
        rw [(hμ.summable.mul_left _).tsum_add (hB.mul_left _), tsum_mul_left, tsum_mul_left,
          hμ.tsum_eq, tsum_ringConvolution_mul_eq_tsum_mul_tsum hμ.summable hf hf]
        ring

/-- **The Dirichlet form and the walk operator.** For summable `μ` with sum `m` on a group and
square-summable `f`, `E(f) = m ‖f‖₂² - ⟨μ ⋆ᵣ f, f⟩`. For a probability `μ` this is
`E(f) = ‖f‖₂² - ⟨μ ⋆ᵣ f, f⟩`. -/
theorem dirichletForm_eq_mul_sq_l2Norm_sub_tsum {μ f : G → ℝ} {m : ℝ} (hμ : HasSum μ m)
    (hf : Summable fun x ↦ f x ^ 2) :
    dirichletForm μ f = m * l2Norm f ^ 2 - ∑' x, (μ ⋆ᵣ f) x * f x := by
  have h := tsum_mul_tsum_inv_mul_add_mul_sq hμ hf (-1)
  rw [dirichletForm_def]
  simp_rw [tsum_mul_left_eq_tsum_inv_mul (fun a b ↦ (f a - f b) ^ 2)]
  calc (∑' s, μ s * ∑' x, (f x - f (s⁻¹ * x)) ^ 2) / 2
      = (∑' s, μ s * ∑' x, (f (s⁻¹ * x) + -1 * f x) ^ 2) / 2 := by
        congr 1
        exact tsum_congr fun s ↦ congrArg (μ s * ·) (tsum_congr fun x ↦ by ring)
    _ = m * l2Norm f ^ 2 - ∑' x, (μ ⋆ᵣ f) x * f x := by
        rw [h]
        ring

/-- The companion of `TauCeti.dirichletForm_eq_mul_sq_l2Norm_sub_tsum`: for summable `μ` with
sum `m` on a group and square-summable `f`,
`(1/2) ∑ₛ μ(s) ∑ₓ (f(sx) + f(x))² = m ‖f‖₂² + ⟨μ ⋆ᵣ f, f⟩`. -/
theorem tsum_mul_tsum_add_sq_div_two_eq_mul_sq_l2Norm_add_tsum {μ f : G → ℝ} {m : ℝ}
    (hμ : HasSum μ m) (hf : Summable fun x ↦ f x ^ 2) :
    (∑' s, μ s * ∑' x, (f (s * x) + f x) ^ 2) / 2 =
      m * l2Norm f ^ 2 + ∑' x, (μ ⋆ᵣ f) x * f x := by
  have h := tsum_mul_tsum_inv_mul_add_mul_sq hμ hf 1
  simp_rw [tsum_mul_left_eq_tsum_inv_mul (fun a b ↦ (f a + f b) ^ 2)]
  calc (∑' s, μ s * ∑' x, (f x + f (s⁻¹ * x)) ^ 2) / 2
      = (∑' s, μ s * ∑' x, (f (s⁻¹ * x) + 1 * f x) ^ 2) / 2 := by
        congr 1
        exact tsum_congr fun s ↦ congrArg (μ s * ·) (tsum_congr fun x ↦ by ring)
    _ = m * l2Norm f ^ 2 + ∑' x, (μ ⋆ᵣ f) x * f x := by
        rw [h]
        ring

/-- For a step `s` and a finite set `K`, the translate `x ↦ 1_K(sx)` of the indicator of `K`
differs from it on `(s⁻¹K) ∆ K`, a set of `2 |sK \ K|` points:
`∑ₓ (1_K(sx) - 1_K(x))² = 2 |sK \ K|`. -/
private theorem tsum_indicator_mul_left_sub_sq [DecidableEq G] (K : Finset G) (s : G) :
    ∑' x, ((K : Set G).indicator (1 : G → ℝ) (s * x) - (K : Set G).indicator 1 x) ^ 2 =
      2 * (#((s • K) \ K) : ℝ) := by
  have hpt (x : G) :
      ((K : Set G).indicator (1 : G → ℝ) (s * x) - (K : Set G).indicator 1 x) ^ 2 =
        if x ∈ (s⁻¹ • K) ∆ K then 1 else 0 := by
    have hmem : s * x ∈ K ↔ x ∈ s⁻¹ • K := by
      rw [← Finset.inv_smul_mem_iff, inv_inv, smul_eq_mul]
    by_cases h1 : x ∈ s⁻¹ • K <;> by_cases h2 : x ∈ K <;>
      simp [Finset.mem_symmDiff, hmem, h1, h2]
  simp_rw [hpt]
  rw [tsum_eq_sum fun x hx ↦ ite_eq_right hx, Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx,
    Finset.sum_const, nsmul_one, card_inv_smul_finset_symmDiff, card_smul_finset_symmDiff]
  push_cast
  ring

/-- **The energy of an indicator is the edge boundary.** For every real `μ` on a group and every
finite `K`, `E(1_K) = edgeBoundary μ K = ∑ₛ μ(s) |sK \ K|`. -/
theorem dirichletForm_indicator_one (μ : G → ℝ) (K : Finset G) :
    dirichletForm μ ((K : Set G).indicator 1) = edgeBoundary μ K := by
  classical
  rw [dirichletForm_def, edgeBoundary_def]
  simp_rw [tsum_indicator_mul_left_sub_sq K, mul_left_comm _ (2 : ℝ), tsum_mul_left]
  ring

end TauCeti

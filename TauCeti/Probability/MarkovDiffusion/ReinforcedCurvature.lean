/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.CurvatureDimension
import TauCeti.Topology.Algebra.Order.QuadraticDiscriminant

/-!
# The reinforced curvature inequality

On a diffusion triple, the curvature condition `CD(ρ, n)` bounds `Γ₂(f, f) - ρ Γ(f, f)` below by
`0`. Because it holds for every test function, it improves itself: the same quantity controls the
Hessian of `f`,
`H(f)(g, h)² ≤ (Γ₂(f, f) - ρ Γ(f, f)) Γ(g, g) Γ(h, h)`,
and in particular the carré du champ of `Γ(f, f)`,
`Γ(Γ(f, f), Γ(f, f)) ≤ 4 (Γ₂(f, f) - ρ Γ(f, f)) Γ(f, f)`.
The second inequality is what makes `√Γ(f, f)`, and not only `Γ(f, f)`, a subsolution along the
Markov semigroup, up to the rate `ρ`; it feeds the strong gradient bound and the logarithmic
Sobolev inequality under curvature. The first is the estimate by which the Hessian extends from
test functions to the domain of the generator.

The proof applies `CD(ρ, ∞)` to the test functions `a f + g h - s g - r h`, for real numbers `a`,
`r` and `s`. Such a function is `a f + (g - r) (h - s)` without its constant term `r s`, which is
omitted because constants need not belong to `A₀`. Expanding `Γ₂ - ρ Γ` at this function gives a
polynomial in `a`, `r` and `s` whose coefficients are functions on `E`. For each fixed choice of
the parameters it agrees with `Γ₂ - ρ Γ` almost everywhere, hence it is nonnegative there; so
outside one null set it is nonnegative for all rational parameters, and by continuity for all real
`r` and `s`. At a point `x` one may therefore take `r = g(x)` and `s = h(x)`, for which the
first-order part of the function at `x` is that of `a f` and its second-order part contains the
product of the gradients of `g` and `h`. The result is a quadratic polynomial in `a`, whose
discriminant is nonpositive.

## Main statements

* `TauCeti.DiffusionTriple.CD.two_mul_hessian_sq_le`:
  `2 H(f)(g, h)² ≤ (Γ₂(f, f) - ρ Γ(f, f)) (Γ(g, g) Γ(h, h) + Γ(g, h)²)`.
* `TauCeti.DiffusionTriple.CD.hessian_sq_le`:
  `H(f)(g, h)² ≤ (Γ₂(f, f) - ρ Γ(f, f)) Γ(g, g) Γ(h, h)`.
* `TauCeti.DiffusionTriple.CD.Γ_Γ_self_self_le`: the reinforced curvature inequality
  `Γ(Γ(f, f), Γ(f, f)) ≤ 4 (Γ₂(f, f) - ρ Γ(f, f)) Γ(f, f)`.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: §3.3, formulas (3.3.6) and
  (3.3.7).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

namespace DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E} {f g h p : E → ℝ}
  {ρ : ℝ} {n : ℝ≥0∞}

/-- The diagonal values at `p + a f - s g - r h` of an operation `B` on `A₀` which is symmetric and
linear in its first argument almost everywhere. -/
private theorem ae_apply_self_eq {B : (E → ℝ) → (E → ℝ) → E → ℝ}
    (hadd : ∀ u ∈ T.A₀, ∀ v ∈ T.A₀, ∀ k ∈ T.A₀, B (u + v) k =ᵐ[T.μ] B u k + B v k)
    (hsmul : ∀ (c : ℝ), ∀ u ∈ T.A₀, ∀ k ∈ T.A₀, B (c • u) k =ᵐ[T.μ] c • B u k)
    (hcomm : ∀ u ∈ T.A₀, ∀ v ∈ T.A₀, B u v =ᵐ[T.μ] B v u)
    (hp : p ∈ T.A₀) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) (a r s : ℝ) :
    ∀ᵐ x ∂T.μ, B (p + a • f + (-s) • g + (-r) • h) (p + a • f + (-s) • g + (-r) • h) x =
      B p p x + a ^ 2 * B f f x + s ^ 2 * B g g x + r ^ 2 * B h h x +
        2 * (a * B p f x - s * B p g x - r * B p h x - a * s * B f g x - a * r * B f h x +
          r * s * B g h x) := by
  have haf := SMulMemClass.smul_mem a hf
  have hsg := SMulMemClass.smul_mem (-s) hg
  have hrh := SMulMemClass.smul_mem (-r) hh
  have hu := add_mem (add_mem (add_mem hp haf) hsg) hrh
  set u := p + a • f + (-s) • g + (-r) • h with hu_def
  -- linearity in the first argument, against any test function
  have key {k : E → ℝ} (hk : k ∈ T.A₀) : ∀ᵐ x ∂T.μ,
      B u k x = B p k x + a * B f k x - s * B g k x - r * B h k x := by
    filter_upwards [hadd _ (add_mem (add_mem hp haf) hsg) _ hrh k hk,
      hadd _ (add_mem hp haf) _ hsg k hk, hadd _ hp _ haf k hk, hsmul a f hf k hk,
      hsmul (-s) g hg k hk, hsmul (-r) h hh k hk] with x h₁ h₂ h₃ h₄ h₅ h₆
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ h₃ h₄ h₅ h₆
    rw [hu_def, h₁, h₂, h₃, h₄, h₅, h₆]
    ring
  filter_upwards [key hu, key hp, key hf, key hg, key hh, hcomm p hp u hu, hcomm f hf u hu,
    hcomm g hg u hu, hcomm h hh u hu, hcomm f hf p hp, hcomm g hg p hp, hcomm h hh p hp,
    hcomm g hg f hf, hcomm h hh f hf, hcomm h hh g hg]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅
  rw [h₁, h₆, h₇, h₈, h₉, h₂, h₃, h₄, h₅, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅]
  ring

namespace CD

/-- The bilinear expansion at `x` of `Γ₂(u, u) - ρ Γ(u, u)` for `u = a f + g h - s g - r h`, as a
polynomial in the real numbers `a`, `r` and `s`. For each fixed `(a, r, s)` it agrees with
`Γ₂(u, u) - ρ Γ(u, u)` for almost every `x`, with a null set which may depend on `(a, r, s)`. -/
private def quadratic (T : DiffusionTriple E) (ρ : ℝ) (f g h : E → ℝ) (x : E) (a r s : ℝ) : ℝ :=
  let B := fun u v : E → ℝ ↦ T.Γ₂ u v x - ρ * T.Γ u v x
  B (g * h) (g * h) + a ^ 2 * B f f + s ^ 2 * B g g + r ^ 2 * B h h +
    2 * (a * B (g * h) f - s * B (g * h) g - r * B (g * h) h - a * s * B f g - a * r * B f h +
      r * s * B g h)

/-- Under `CD(ρ, n)`, outside one null set, the polynomial `quadratic` is nonnegative for all
rational `a` and all real `r` and `s` at once. This is a statement about the expanded polynomial,
not about the values of `Γ₂ - ρ Γ` at the functions `a f + g h - s g - r h` for all real shifts. -/
private theorem ae_forall_quadratic_nonneg (hT : T.CD ρ n) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀)
    (hh : h ∈ T.A₀) : ∀ᵐ x ∂T.μ, ∀ (a : ℚ) (r s : ℝ), 0 ≤ quadratic T ρ f g h x a r s := by
  have hp := mul_mem hg hh
  have hrat : ∀ᵐ x ∂T.μ, ∀ a r s : ℚ, 0 ≤ quadratic T ρ f g h x a r s := by
    simp only [ae_all_iff]
    intro a r s
    have hu := add_mem (add_mem (add_mem hp (SMulMemClass.smul_mem (a : ℝ) hf))
      (SMulMemClass.smul_mem (-s : ℝ) hg)) (SMulMemClass.smul_mem (-r : ℝ) hh)
    filter_upwards [hT.mul_Γ_self_le_Γ₂ hu,
      ae_apply_self_eq (B := T.Γ₂) (fun u hu v hv k hk ↦ Γ₂_add_left hu hv hk)
        (fun c u hu k hk ↦ Γ₂_smul_left c hu hk) (fun u hu v hv ↦ Γ₂_comm hu hv) hp hf hg hh a r s,
      ae_apply_self_eq (B := T.Γ) (fun u hu v hv k hk ↦ Γ_add_left hu hv hk)
        (fun c u hu k hk ↦ Γ_smul_left c hu hk) T.Γ_comm hp hf hg hh a r s] with x h₁ h₂ h₃
    rw [h₂, h₃] at h₁
    simp only [quadratic]
    linarith
  filter_upwards [hrat] with x hx a
  refine isClosed_property2 (p := fun r s ↦ 0 ≤ quadratic T ρ f g h x a r s) Rat.denseRange_cast
    (isClosed_le continuous_const ?_) (hx a)
  unfold quadratic
  fun_prop

/-- Under `CD(ρ, n)`, the Hessian satisfies
`2 H(f)(g, h)² ≤ (Γ₂(f, f) - ρ Γ(f, f)) (Γ(g, g) Γ(h, h) + Γ(g, h)²)`. -/
theorem two_mul_hessian_sq_le (hT : T.CD ρ n) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    (fun x ↦ 2 * T.hessian f g h x ^ 2) ≤ᵐ[T.μ] fun x ↦
      (T.Γ₂ f f x - ρ * T.Γ f f x) * (T.Γ g g x * T.Γ h h x + T.Γ g h x ^ 2) := by
  have hp := mul_mem hg hh
  filter_upwards [hT.ae_forall_quadratic_nonneg hf hg hh, Γ_mul_left hg hh hf, Γ_mul_left hg hh hg,
    Γ_mul_left hg hh hh, Γ_mul_left hg hh hp, Γ₂_mul_left hg hh hf, Γ₂_mul_left hg hh hg,
    Γ₂_mul_left hg hh hh, Γ₂_mul_left hg hh hp, hessian_mul hg hh hg hh,
    T.Γ_comm h hh g hg, T.Γ_comm h hh f hf, T.Γ_comm g hg f hf, T.Γ_comm g hg _ hp,
    T.Γ_comm h hh _ hp, Γ₂_comm hh hg, Γ₂_comm hh hf, Γ₂_comm hg hf, Γ₂_comm hg hp,
    Γ₂_comm hh hp]
    with x hx h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ d₄ d₅
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have hq : ∀ q : ℚ, 0 ≤ 2 * (T.Γ g g x * T.Γ h h x + T.Γ g h x ^ 2) +
      2 * q * (2 * T.hessian f g h x) + (q : ℝ) ^ 2 * (T.Γ₂ f f x - ρ * T.Γ f f x) := by
    intro q
    have := hx q (g x) (h x)
    simp only [quadratic, h₄, h₈, h₉, c₄, c₅, d₄, d₅, h₁, h₂, h₃, h₅, h₆, h₇, c₁, c₂, c₃,
      d₁, d₂, d₃] at this
    linarith
  have := sq_le_mul_of_forall_rat_nonneg hq
  linarith

/-- The Hessian bound under curvature (Bakry–Gentil–Ledoux, (3.3.7)): `CD(ρ, n)` implies
`H(f)(g, h)² ≤ (Γ₂(f, f) - ρ Γ(f, f)) Γ(g, g) Γ(h, h)`. -/
theorem hessian_sq_le (hT : T.CD ρ n) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    (fun x ↦ T.hessian f g h x ^ 2) ≤ᵐ[T.μ] fun x ↦
      (T.Γ₂ f f x - ρ * T.Γ f f x) * (T.Γ g g x * T.Γ h h x) := by
  filter_upwards [hT.two_mul_hessian_sq_le hf hg hh, hT.mul_Γ_self_le_Γ₂ hf, Γ_sq_le hg hh]
    with x h₁ h₂ h₃
  rw [Pi.pow_apply, Pi.mul_apply] at h₃
  have := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.2 h₂)
  linarith

/-- Under `CD(ρ, n)`, `Γ(g, Γ(f, f))² ≤ 4 (Γ₂(f, f) - ρ Γ(f, f)) Γ(f, f) Γ(g, g)`. -/
theorem Γ_Γ_self_sq_le (hT : T.CD ρ n) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    (fun x ↦ T.Γ g (T.Γ f f) x ^ 2) ≤ᵐ[T.μ] fun x ↦
      4 * (T.Γ₂ f f x - ρ * T.Γ f f x) * T.Γ f f x * T.Γ g g x := by
  filter_upwards [hT.hessian_sq_le hf hg hf, hessian_self_right hf hg] with x h₁ h₂
  rw [h₂] at h₁
  linarith

/-- The reinforced curvature inequality (Bakry–Gentil–Ledoux, (3.3.6)): `CD(ρ, n)` implies
`Γ(Γ(f, f), Γ(f, f)) ≤ 4 (Γ₂(f, f) - ρ Γ(f, f)) Γ(f, f)`. -/
theorem Γ_Γ_self_self_le (hT : T.CD ρ n) (hf : f ∈ T.A₀) :
    T.Γ (T.Γ f f) (T.Γ f f) ≤ᵐ[T.μ] fun x ↦
      4 * (T.Γ₂ f f x - ρ * T.Γ f f x) * T.Γ f f x := by
  have hff := T.Γ_mem f hf f hf
  filter_upwards [hT.Γ_Γ_self_sq_le hf hff, hT.mul_Γ_self_le_Γ₂ hf, T.Γ_self_nonneg f hf,
    T.Γ_self_nonneg _ hff] with x h₁ h₂ h₃ h₄
  rcases h₄.eq_or_lt with h₀ | h₀
  · rw [← h₀]
    exact mul_nonneg (mul_nonneg zero_le_four (sub_nonneg.2 h₂)) h₃
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h₀

end CD

end DiffusionTriple

end TauCeti

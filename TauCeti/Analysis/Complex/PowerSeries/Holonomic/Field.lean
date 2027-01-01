/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
public import TauCeti.Analysis.Complex.PowerSeries.Holonomic.Span
public import TauCeti.FieldTheory.RatFunc.Degree
import TauCeti.Analysis.Complex.PowerSeries.Holonomic.RankBound
import TauCeti.FieldTheory.RatFunc.Laurent.Degree

/-!
# Field structure of the spans `W` and `V` and bounds for the dimension of `V`

Let `U ⊆ ℂ`, let `χ = X + O(X²)` be a power series over `ℚ`, and let `p` be a nonconstant rational
function over `ℚ` without poles on `U` such that `p ∘ χ` has integral coefficients. Let
`W = W(U, χ, p)` and `V = V(U, χ, ℤ)` be the spans over `ℚ(p)` and over `ℚ(X)` of the ring
`H(U, χ, ℤ)` of holonomic power series with integral pullback along `χ`
(`TauCeti.integralHolonomicSpan`). Suppose that a holomorphic map `φ` from the disc of radius `R`
to `U` satisfies `φ 0 = 0` and `1 < R |φ'(0)|`, and write `B = e * J / log (R |φ'(0)|)`, where `J`
is the mean of `log⁺ |p ∘ φ|` over the circle of radius `R`. The holonomic rank bound
(`TauCeti.finrank_integralHolonomicSpan_adjoin_le`) gives `dim_{ℚ(p)} W ≤ B`. This file draws the
consequences for `W` and `V`:

* `W` is a field: being a domain of finite dimension over `ℚ(p)`, it contains the inverse in
  `ℚ⸨X⸩` of each of its elements.
* A basis of `W` over `ℚ(p)` spans `V` over `ℚ(X)`, as `V = ℚ(X) W`. Hence
  `dim_{ℚ(X)} V ≤ dim_{ℚ(p)} W ≤ B`, and `V` is a field as well.
* With `n = max (deg p.num) (deg p.denom) = [ℚ(X) : ℚ(p)]`, at most `n B` elements of `V` are
  linearly independent over `ℚ(p)`. If `χ` has integral coefficients, then `V = W`, and at most `B`
  of them are.

The factor `n` cannot be dropped for general `χ`, although the source states the bound `B` for the
dimension of `V` over `ℚ(p)`: for `p = X + X⁴ / 32`, its compositional inverse `χ` (so that
`p ∘ χ = X` is integral), `U = ℂ` and `φ z = 2 z`, the space `V` contains `ℚ(X)`, which has
dimension `4` over `ℚ(p)`, whereas `B ≤ e * log (5 / 2) / log 2 < 4`.

## Main results

* `TauCeti.span_range_basis_integralHolonomicSpan_adjoin`: a basis of `W` over `ℚ(p)` spans `V`
  over `ℚ(X)`.
* `TauCeti.inv_mem_integralHolonomicSpan_adjoin` and
  `TauCeti.inv_mem_integralHolonomicSpan_ratFunc`: `W` and `V` are closed under inversion in `ℚ⸨X⸩`.
* `TauCeti.finite_integralHolonomicSpan_ratFunc`: `V` is finite-dimensional over `ℚ(X)`.
* `TauCeti.finrank_integralHolonomicSpan_ratFunc_le`: `dim_{ℚ(X)} V ≤ B`.
* `TauCeti.card_le_mapDegree_mul_of_mem_integralHolonomicSpan_ratFunc`: at most `n B` elements of
  `V` are linearly independent over `ℚ(p)`.
* `TauCeti.card_le_of_mem_integralHolonomicSpan_ratFunc`: at most `B` of them are, if `χ` has
  integral coefficients.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Definition 2.0.4 and Corollary 2.0.5, pp. 635–636.
-/

public section

open Metric PowerSeries Set
open scoped IntermediateField LaurentSeries RatFunc

namespace TauCeti

variable {U : Set ℂ} {χ : ℚ⟦X⟧} {hχ : HasSubst χ} {p : RatFunc ℚ} {pSeries : ℚ⟦X⟧} {φ : ℂ → ℂ}
  {R : ℝ}

/-! ### From `W` to `V` -/

/-- **A basis of `W` spans `V`.** For a rational function `p`, a basis over `ℚ(p)` of the
`ℚ(p)`-span `W(U, χ, p)` of `H(U, χ, ℤ)` spans its `ℚ(X)`-span `V(U, χ, ℤ)` over `ℚ(X)`. -/
theorem span_range_basis_integralHolonomicSpan_adjoin (p : RatFunc ℚ) {ι : Type*}
    (b : Module.Basis ι ℚ⟮(p : ℚ⸨X⸩)⟯ (integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχ)) :
    Submodule.span (RatFunc ℚ) (Set.range fun i ↦ (b i : ℚ⸨X⸩)) =
      Subalgebra.toSubmodule (integralHolonomicSpan (RatFunc ℚ) U hχ) := by
  rw [← span_integralHolonomicSpan_adjoin p]
  refine le_antisymm (Submodule.span_mono (Set.range_subset_iff.2 fun i ↦ (b i).property))
    (Submodule.span_le.2 fun x hx ↦ ?_)
  -- `x` is a `ℚ(p)`-linear combination of the `b i`, and `ℚ(p)` acts on `ℚ⸨X⸩` through `ℚ(X)`
  have hx' : x ∈ Submodule.span ℚ⟮(p : ℚ⸨X⸩)⟯ (Set.range fun i ↦ (b i : ℚ⸨X⸩)) := by
    have h := Submodule.mem_map_of_mem
      (f := (integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχ).val.toLinearMap)
      (b.span_eq ▸ Submodule.mem_top (x := (⟨x, hx⟩ : integralHolonomicSpan _ U hχ)))
    rwa [Submodule.map_span, ← Set.range_comp] at h
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul c y _ h =>
    obtain ⟨r, hr⟩ := p.range_algebraMap_adjoin_le ⟨c, rfl⟩
    rw [Algebra.smul_def, ← hr, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r h

/-- If `W(U, χ, p)` is finite-dimensional over `ℚ(p)`, then `V(U, χ, ℤ)` is finite-dimensional over
`ℚ(X)`, of dimension at most that of `W(U, χ, p)`. -/
theorem finite_and_finrank_integralHolonomicSpan_ratFunc_le
    (hW : Module.Finite ℚ⟮(p : ℚ⸨X⸩)⟯ (integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχ)) :
    Module.Finite (RatFunc ℚ) (integralHolonomicSpan (RatFunc ℚ) U hχ) ∧
      Module.finrank (RatFunc ℚ) (integralHolonomicSpan (RatFunc ℚ) U hχ) ≤
        Module.finrank ℚ⟮(p : ℚ⸨X⸩)⟯ (integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχ) := by
  have h := span_range_basis_integralHolonomicSpan_adjoin p
    (Module.finBasis ℚ⟮(p : ℚ⸨X⸩)⟯ (integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχ))
  refine ⟨?_, ?_⟩
  · exact FiniteDimensional.of_subalgebra_toSubmodule (h ▸ .span_of_finite _ (Set.finite_range _))
  · rw [← Subalgebra.finrank_toSubmodule, ← h]
    exact (finrank_range_le_card _).trans_eq (Fintype.card_fin _)

/-! ### Consequences of the holonomic rank bound -/

/-- **`W` is a field.** Let `p` be a nonconstant rational function over `ℚ` without poles on `U`
such that `p ∘ χ` is integral, where `χ = X + O(X²)`. If there is a holomorphic map `φ` from the
open disc of radius `R` to `U` with `φ 0 = 0` and `1 < R |φ'(0)|`, then the span `W(U, χ, p)` of
`H(U, χ, ℤ)` over `ℚ(p)` contains the inverse in `ℚ⸨X⸩` of each of its elements. -/
theorem inv_mem_integralHolonomicSpan_adjoin (hp : ¬∃ c, p = RatFunc.C c)
    (hreg : (pSeries : ℚ⸨X⸩) = p) (hpU : ∀ α ∈ U, Polynomial.aeval α p.denom ≠ 0)
    (hpχ : IntegralSeries ℤ (pSeries.subst χ)) (hχ₁ : coeff 1 χ = 1)
    (hφ : DifferentiableOn ℂ φ (ball 0 R)) (hφU : MapsTo φ (ball 0 R) U) (hφ0 : φ 0 = 0)
    (hRφ : 1 < R * ‖deriv φ 0‖) {x : ℚ⸨X⸩}
    (hx : x ∈ integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχ) :
    x⁻¹ ∈ integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχ :=
  have := finite_integralHolonomicSpan_adjoin hp hreg hpU hpχ hχ₁ hφ hφU hφ0 hRφ
  have : Algebra.IsIntegral ℚ⟮(p : ℚ⸨X⸩)⟯ (integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχ) :=
    .of_finite _ _
  Algebra.IsIntegral.inv_mem hx

/-- **Finiteness of `V(U, χ, ℤ)`.** Let `p` be a nonconstant rational function over `ℚ` without
poles on `U` such that `p ∘ χ` is integral, where `χ = X + O(X²)`. If there is a holomorphic map `φ`
from the open disc of radius `R` to `U` with `φ 0 = 0` and `1 < R |φ'(0)|`, then the span of
`H(U, χ, ℤ)` over `ℚ(X)` is finite-dimensional. -/
theorem finite_integralHolonomicSpan_ratFunc (hp : ¬∃ c, p = RatFunc.C c)
    (hreg : (pSeries : ℚ⸨X⸩) = p) (hpU : ∀ α ∈ U, Polynomial.aeval α p.denom ≠ 0)
    (hpχ : IntegralSeries ℤ (pSeries.subst χ)) (hχ₁ : coeff 1 χ = 1)
    (hφ : DifferentiableOn ℂ φ (ball 0 R)) (hφU : MapsTo φ (ball 0 R) U) (hφ0 : φ 0 = 0)
    (hRφ : 1 < R * ‖deriv φ 0‖) :
    Module.Finite (RatFunc ℚ) (integralHolonomicSpan (RatFunc ℚ) U hχ) :=
  (finite_and_finrank_integralHolonomicSpan_ratFunc_le
    (finite_integralHolonomicSpan_adjoin hp hreg hpU hpχ hχ₁ hφ hφU hφ0 hRφ)).1

/-- **`V` is a field.** Under the hypotheses of `TauCeti.finite_integralHolonomicSpan_ratFunc`, the
span `V(U, χ, ℤ)` of `H(U, χ, ℤ)` over `ℚ(X)` contains the inverse in `ℚ⸨X⸩` of each of its
elements. -/
theorem inv_mem_integralHolonomicSpan_ratFunc (hp : ¬∃ c, p = RatFunc.C c)
    (hreg : (pSeries : ℚ⸨X⸩) = p) (hpU : ∀ α ∈ U, Polynomial.aeval α p.denom ≠ 0)
    (hpχ : IntegralSeries ℤ (pSeries.subst χ)) (hχ₁ : coeff 1 χ = 1)
    (hφ : DifferentiableOn ℂ φ (ball 0 R)) (hφU : MapsTo φ (ball 0 R) U) (hφ0 : φ 0 = 0)
    (hRφ : 1 < R * ‖deriv φ 0‖) {x : ℚ⸨X⸩} (hx : x ∈ integralHolonomicSpan (RatFunc ℚ) U hχ) :
    x⁻¹ ∈ integralHolonomicSpan (RatFunc ℚ) U hχ :=
  have := finite_integralHolonomicSpan_ratFunc hp hreg hpU hpχ hχ₁ hφ hφU hφ0 hRφ
  have : Algebra.IsIntegral (RatFunc ℚ) (integralHolonomicSpan (RatFunc ℚ) U hχ) := .of_finite _ _
  Algebra.IsIntegral.inv_mem hx

/-- **The dimension bound for `V(U, χ, ℤ)` over `ℚ(X)`.** Let `p` be a nonconstant rational function
over `ℚ` without poles on `U` such that `p ∘ χ` is integral, where `χ = X + O(X²)`. Let `φ` be
holomorphic on the open disc of radius `R` and continuous on the closed disc, with values in `U`,
`φ 0 = 0` and `1 < R |φ'(0)|`. Then the span of `H(U, χ, ℤ)` over `ℚ(X)` has dimension at most
`e * J / log (R |φ'(0)|)`, where `J` is the mean of `log⁺ |p ∘ φ|` over the circle of radius `R`.
It is finite-dimensional by `TauCeti.finite_integralHolonomicSpan_ratFunc`. -/
theorem finrank_integralHolonomicSpan_ratFunc_le (hp : ¬∃ c, p = RatFunc.C c)
    (hreg : (pSeries : ℚ⸨X⸩) = p) (hpU : ∀ α ∈ U, Polynomial.aeval α p.denom ≠ 0)
    (hpχ : IntegralSeries ℤ (pSeries.subst χ)) (hχ₁ : coeff 1 χ = 1)
    (hφ : DiffContOnCl ℂ φ (ball 0 R)) (hφU : MapsTo φ (closedBall 0 R) U) (hφ0 : φ 0 = 0)
    (hRφ : 1 < R * ‖deriv φ 0‖) :
    (Module.finrank (RatFunc ℚ) (integralHolonomicSpan (RatFunc ℚ) U hχ) : ℝ) ≤
      Real.exp 1 * ValueDistribution.proximity (fun z ↦ p.eval (algebraMap ℚ ℂ) (φ z)) ⊤ R /
        Real.log (R * ‖deriv φ 0‖) := by
  have hW := finite_integralHolonomicSpan_adjoin (hχ := hχ) hp hreg hpU hpχ hχ₁ hφ.differentiableOn
    (hφU.mono_left ball_subset_closedBall) hφ0 hRφ
  exact (Nat.cast_le.2 (finite_and_finrank_integralHolonomicSpan_ratFunc_le hW).2).trans
    (finrank_integralHolonomicSpan_adjoin_le hp hreg hpU hpχ hχ₁ hφ hφU hφ0 hRφ)

/-- **The dimension bound for `V(U, χ, ℤ)` over `ℚ(p)`.** Under the hypotheses of
`TauCeti.finrank_integralHolonomicSpan_ratFunc_le`, let `n = max (deg p.num) (deg p.denom)`, the
degree of `ℚ(X)` over `ℚ(p)`. Then at most `n * e * J / log (R |φ'(0)|)` elements of the span
of `H(U, χ, ℤ)` over `ℚ(X)` are linearly independent over `ℚ(p)`, where `J` is the mean of
`log⁺ |p ∘ φ|` over the circle of radius `R`. -/
theorem card_le_mapDegree_mul_of_mem_integralHolonomicSpan_ratFunc (hp : ¬∃ c, p = RatFunc.C c)
    (hreg : (pSeries : ℚ⸨X⸩) = p) (hpU : ∀ α ∈ U, Polynomial.aeval α p.denom ≠ 0)
    (hpχ : IntegralSeries ℤ (pSeries.subst χ)) (hχ₁ : coeff 1 χ = 1)
    (hφ : DiffContOnCl ℂ φ (ball 0 R)) (hφU : MapsTo φ (closedBall 0 R) U) (hφ0 : φ 0 = 0)
    (hRφ : 1 < R * ‖deriv φ 0‖) {ι : Type*} [Fintype ι] {v : ι → ℚ⸨X⸩}
    (hv : ∀ i, v i ∈ integralHolonomicSpan (RatFunc ℚ) U hχ)
    (hli : LinearIndependent ℚ⟮(p : ℚ⸨X⸩)⟯ v) :
    (Fintype.card ι : ℝ) ≤ p.mapDegree * (Real.exp 1 *
      ValueDistribution.proximity (fun z ↦ p.eval (algebraMap ℚ ℂ) (φ z)) ⊤ R /
        Real.log (R * ‖deriv φ 0‖)) := by
  have := finite_integralHolonomicSpan_ratFunc (hχ := hχ) hp hreg hpU hpχ hχ₁ hφ.differentiableOn
    (hφU.mono_left ball_subset_closedBall) hφ0 hRφ
  have h := RatFunc.card_le_mapDegree_mul_finrank hp
    (Subalgebra.toSubmodule (integralHolonomicSpan (RatFunc ℚ) U hχ)) hv hli
  rw [Subalgebra.finrank_toSubmodule] at h
  exact (Nat.cast_le.2 h).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left
      (finrank_integralHolonomicSpan_ratFunc_le hp hreg hpU hpχ hχ₁ hφ hφU hφ0 hRφ)
      (Nat.cast_nonneg _))

/-- **The dimension bound for `V(U, χ, ℤ)` over `ℚ(p)` for integral `χ`.** Under the hypotheses of
`TauCeti.finrank_integralHolonomicSpan_ratFunc_le`, suppose moreover that `χ` has integral
coefficients. Then at most `e * J / log (R |φ'(0)|)` elements of the span of `H(U, χ, ℤ)` over
`ℚ(X)` are linearly independent over `ℚ(p)`, where `J` is the mean of `log⁺ |p ∘ φ|` over the
circle of radius `R`. Indeed this span is then the span of `H(U, χ, ℤ)` over `ℚ(p)`. -/
theorem card_le_of_mem_integralHolonomicSpan_ratFunc (hp : ¬∃ c, p = RatFunc.C c)
    (hreg : (pSeries : ℚ⸨X⸩) = p) (hpU : ∀ α ∈ U, Polynomial.aeval α p.denom ≠ 0)
    (hpχ : IntegralSeries ℤ (pSeries.subst χ)) (hχ : IntegralSeries ℤ χ) (hχ₁ : coeff 1 χ = 1)
    (hφ : DiffContOnCl ℂ φ (ball 0 R)) (hφU : MapsTo φ (closedBall 0 R) U) (hφ0 : φ 0 = 0)
    (hRφ : 1 < R * ‖deriv φ 0‖) {hχs : HasSubst χ} {ι : Type*} [Fintype ι] {v : ι → ℚ⸨X⸩}
    (hv : ∀ i, v i ∈ integralHolonomicSpan (RatFunc ℚ) U hχs)
    (hli : LinearIndependent ℚ⟮(p : ℚ⸨X⸩)⟯ v) :
    (Fintype.card ι : ℝ) ≤ Real.exp 1 *
      ValueDistribution.proximity (fun z ↦ p.eval (algebraMap ℚ ℂ) (φ z)) ⊤ R /
        Real.log (R * ‖deriv φ 0‖) := by
  have := finite_integralHolonomicSpan_adjoin (hχ := hχs) hp hreg hpU hpχ hχ₁ hφ.differentiableOn
    (hφU.mono_left ball_subset_closedBall) hφ0 hRφ
  -- the family lies in `W(U, χ, p)`, which equals `V(U, χ, ℤ)`
  have hW (i : ι) : v i ∈ integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχs := by
    rw [← Subalgebra.mem_toSubring, toSubring_integralHolonomicSpan_adjoin_eq hp hχ]
    exact hv i
  have hli' : LinearIndependent ℚ⟮(p : ℚ⸨X⸩)⟯
      fun i ↦ (⟨v i, hW i⟩ : integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχs) :=
    .of_comp (integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχs).val.toLinearMap hli
  exact (Nat.cast_le.2 hli'.fintype_card_le_finrank).trans
    (finrank_integralHolonomicSpan_adjoin_le hp hreg hpU hpχ hχ₁ hφ hφU hφ0 hRφ)

end TauCeti

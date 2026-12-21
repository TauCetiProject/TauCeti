/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Order
import TauCeti.Analysis.Analytic.Order
import TauCeti.Geometry.Manifold.SymmetricPower.ElementarySymmetric

/-!
# The intersection order in the symmetric power of the plane

In the symmetric power `Sym ℂ n` of the plane, the basepoint divisor `V_z` of a point `z` is the
zero set of the function `s ↦ ∏_{a ∈ s} (z - a)`, the monic polynomial of the tuple `s` evaluated
at `z`. This file shows that this function is a valid local equation of `V_z` for computing
intersection orders: the intersection order of a holomorphic curve `f : ℂ → Sym ℂ n` with `V_z` at
a parameter `w` (`TauCeti.basepointIntersectionOrder`) is the order of vanishing at `w` of
`t ↦ ∏_{a ∈ f t} (z - a)`
(`TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic`).

In the global coefficient chart `Sym.coeffEquiv`, which belongs to the analytic atlas of
`Sym ℂ n` (`Sym.coeffHomeomorph_mem_maximalAtlas`), the function is affine, with coefficient `1`
on the constant coefficient, hence a local equation with nonzero differential; the general
comparison of local equations `TauCeti.basepointIntersectionOrder_eq_analyticOrderAt` then applies.
So the multiplicity `n_z` of a holomorphic disc in `Sym^n ℂ` may be computed from the zeros of a
single holomorphic function of the parameter, counted with their orders.

## Main results

* `TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic`: the intersection order of
  a curve in `Sym ℂ n` with `V_z` is the order of vanishing of `t ↦ ∏_{a ∈ f t} (z - a)`.
* `TauCeti.deriv_eval_toMonic_ne_zero_of_basepointIntersectionOrder_eq_one`: so an intersection
  of order one is a simple zero of `t ↦ ∏_{a ∈ f t} (z - a)`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, §2.
-/

public section

open Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {n : ℕ}

/-- **`s ↦ ∏_{a ∈ s} (z - a)` is a local equation with nonzero differential in every chart.** In the
chosen elementary-symmetric chart `C` at `s₀`, the function `c ↦ ∏_{a ∈ C⁻¹ c} (z - a)` is analytic
with nonzero differential at the image of every tuple `s` of the chart. In the coefficient chart it
is the affine function `c ↦ z ^ (m + 1) + ∑ i, c i z ^ i`, whose coefficient on the constant
coefficient is `1`, and the changes of coordinates are analytic. -/
private theorem analyticAt_and_fderiv_ne_zero_eval_toMonic_symChartAt_symm {m : ℕ}
    {s₀ s : Sym ℂ (m + 1)} (hs : s ∈ (symChartAt (K := ℂ) s₀).source) (z : ℂ) :
    AnalyticAt ℂ (fun c => (Sym.toMonic ((symChartAt (K := ℂ) s₀).symm c) : Polynomial ℂ).eval z)
        (symChartAt (K := ℂ) s₀ s) ∧
      fderiv ℂ (fun c => (Sym.toMonic ((symChartAt (K := ℂ) s₀).symm c) : Polynomial ℂ).eval z)
        (symChartAt (K := ℂ) s₀ s) ≠ 0 := by
  set C := symChartAt (K := ℂ) s₀
  set H := fun c => (Sym.toMonic (C.symm c) : Polynomial ℂ).eval z
  -- In the coefficient chart, `s ↦ ∏_{a ∈ s} (z - a)` is `c ↦ z ^ (m + 1) + ℓ c`.
  set ℓ : (Fin (m + 1) → ℂ) →L[ℂ] ℂ :=
    ∑ i : Fin (m + 1), z ^ (i : ℕ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i
  have hℓ (s : Sym ℂ (m + 1)) :
      (Sym.toMonic s : Polynomial ℂ).eval z = z ^ (m + 1) + ℓ (Sym.coeffEquiv ℂ (m + 1) s) := by
    rw [Sym.toMonic_eq_monicOfCoeff_coeffEquiv, TauCeti.Polynomial.eval_monicOfCoeff]
    generalize Sym.coeffEquiv ℂ (m + 1) s = c
    simp [ℓ, mul_comm]
  have hH : AnalyticAt ℂ H (C s) := by
    simp only [H, hℓ]
    exact analyticAt_const.add
      ((ℓ.analyticAt _).comp (Sym.analyticAt_coeffEquiv_symChartAt_symm hs))
  refine ⟨hH, fun h0 => ?_⟩
  -- `H (Ψ c) = z ^ (m + 1) + ℓ c` near the coefficients `c₀` of `s`, for `Ψ = C ∘ coeffEquiv⁻¹`,
  -- so `ℓ` would be the zero differential.
  set c₀ := Sym.coeffEquiv ℂ (m + 1) s
  set Ψ : (Fin (m + 1) → ℂ) → Fin (m + 1) → ℂ := fun c => C ((Sym.coeffEquiv ℂ (m + 1)).symm c)
  have hΨ : DifferentiableAt ℂ Ψ c₀ :=
    (Sym.analyticAt_symChartAt_coeffEquiv_symm hs).differentiableAt
  have hΨc₀ : Ψ c₀ = C s := by simp only [Ψ, c₀, Equiv.symm_apply_apply]
  have hsrc : (Sym.coeffEquiv ℂ (m + 1)).symm c₀ ∈ C.source := by
    rwa [Equiv.symm_apply_apply]
  have heq : (fun c => z ^ (m + 1) + ℓ c) =ᶠ[𝓝 c₀] fun c => H (Ψ c) := by
    filter_upwards [(C.open_source.preimage Sym.continuous_coeffEquiv_symm).mem_nhds hsrc] with c hc
    simp only [H, Ψ, C.left_inv hc, hℓ, Equiv.apply_symm_apply]
  have hHΨ : DifferentiableAt ℂ H (Ψ c₀) := by rw [hΨc₀]; exact hH.differentiableAt
  have hcomp : fderiv ℂ (fun c => H (Ψ c)) c₀ = 0 := by
    rw [fderiv_fun_comp c₀ hHΨ hΨ, hΨc₀, h0, ContinuousLinearMap.zero_comp]
  have hd := heq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_const_add, ContinuousLinearMap.fderiv, hcomp] at hd
  have h1 := congrArg (fun L : (Fin (m + 1) → ℂ) →L[ℂ] ℂ => L (Pi.single 0 1)) hd
  simp [ℓ, Pi.single_apply] at h1

/-- **In the plane, the intersection order is the order of vanishing of the monic polynomial.**
Let `f : ℂ → Sym ℂ n` be continuous at `w`, with analytic coordinates at `w` in the chosen
elementary-symmetric chart at `f w`. Then for every point `z`, the intersection order of `f` with
the basepoint divisor `V_z` at `w` is the order of vanishing at `w` of `t ↦ ∏_{a ∈ f t} (z - a)`. -/
theorem basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic {f : ℂ → Sym ℂ n} {w : ℂ}
    (hf : ContinuousAt f w) (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    (z : ℂ) :
    basepointIntersectionOrder z f w =
      analyticOrderAt (fun t => (Sym.toMonic (f t) : Polynomial ℂ).eval z) w := by
  by_cases hz : f w ∈ Sym.basepointDivisor z
  swap
  · rw [basepointIntersectionOrder_eq_zero_of_notMem hz, eq_comm, analyticOrderAt_eq_zero]
    exact Or.inr fun h =>
      hz (Sym.mem_basepointDivisor.2 (Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 h)))
  -- The tuple `f w` contains `z`, so it is not empty.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    have h := Multiset.card_pos_iff_exists_mem.2
      ⟨z, Sym.mem_coe.2 (Sym.mem_basepointDivisor.1 hz)⟩
    rw [Sym.card_coe] at h
    exact ⟨n - 1, by omega⟩
  set C := symChartAt (K := ℂ) (f w)
  have hs : f w ∈ C.source := mem_symChartAt_source _
  have hHC (x : Sym ℂ (m + 1)) (hx : x ∈ C.source) :
      (Sym.toMonic (C.symm (C x)) : Polynomial ℂ).eval z =
        (Sym.toMonic x : Polynomial ℂ).eval z := by
    rw [C.left_inv hx]
  obtain ⟨hH, hH'⟩ := analyticAt_and_fderiv_ne_zero_eval_toMonic_symChartAt_symm hs z
  have hHz : ∀ᶠ x in 𝓝 (f w), x ∈ Sym.basepointDivisor z →
      (Sym.toMonic (C.symm (C x)) : Polynomial ℂ).eval z = 0 := by
    filter_upwards [C.open_source.mem_nhds hs] with x hx hxz
    rw [hHC x hx]
    exact Sym.mem_iff_isRoot.1 (Sym.mem_coe.2 (Sym.mem_basepointDivisor.1 hxz))
  rw [basepointIntersectionOrder_eq_analyticOrderAt hf hs ha hz hH hH' hHz]
  refine analyticOrderAt_congr ?_
  filter_upwards [hf.preimage_mem_nhds (C.open_source.mem_nhds hs)] with t ht
  exact hHC _ ht

/-- **A transverse intersection is a simple zero of `∏ (z - a)`.** Let `f : ℂ → Sym ℂ n` be
continuous at `w`, with analytic coordinates at `w` in the chosen elementary-symmetric chart at
`f w`. Where `f` meets the basepoint divisor `V_z` at `w` with intersection order one, the function
`t ↦ ∏_{a ∈ f t} (z - a)` has nonzero derivative at `w`. -/
theorem deriv_eval_toMonic_ne_zero_of_basepointIntersectionOrder_eq_one {f : ℂ → Sym ℂ n}
    {w z : ℂ} (hf : ContinuousAt f w)
    (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    (hord : basepointIntersectionOrder z f w = 1) :
    deriv (fun t => (Sym.toMonic (f t) : Polynomial ℂ).eval z) w ≠ 0 := by
  have hz : z ∈ f w := by_contra fun h => by
    simp [basepointIntersectionOrder_eq_zero_of_notMem (mt Sym.mem_basepointDivisor.1 h)] at hord
  rw [basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic hf ha z] at hord
  have hfa : AnalyticAt ℂ (fun t => (Sym.toMonic (f t) : Polynomial ℂ).eval z) w :=
    by_contra fun h => by rw [analyticOrderAt_of_not_analyticAt h] at hord; exact zero_ne_one hord
  have hf0 : (Sym.toMonic (f w) : Polynomial ℂ).eval z = 0 := Sym.eval_toMonic_eq_zero_iff.2 hz
  exact hfa.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.1 (by simpa [hf0] using hord)

end TauCeti

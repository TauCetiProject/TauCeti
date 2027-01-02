/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Number
public import TauCeti.Geometry.Manifold.SymmetricPower.ElementarySymmetric
import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Plane
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence

/-!
# Basepoint multiplicities of curves in the symmetric powers of the plane

For a curve `f : ℂ → Sym ℂ n` holomorphic near `w` and a point `z ∈ ℂ`, the intersection order of
`f` with the basepoint divisor `V_z` at `w` is the order of vanishing at `w` of `t ↦ P_t(z)`, where
`P_t = ∏_{a ∈ f t} (X - a)` (`TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic`).

Adjoining a fixed tuple `s` multiplies `P_t` by the constant `∏_{a ∈ s} (z - a)`, which is not zero
when `z ∉ s`. So the curve `t ↦ s.append (f t)` meets `V_z` exactly as `f` does
(`TauCeti.basepointIntersectionOrder_append_right`,
`TauCeti.basepointIntersectionNumber_append_right`). A holomorphic disc in `Sym^(n + k)(Σ)` which
keeps `n` of its points at fixed intersection points `s` of the attaching curves therefore has the
same basepoint multiplicities `n_z`, at points `z ∉ s`, as its moving part in `Sym^k(Σ)`; this is
how the local models of empty bigons and rectangles with constant coordinates are compared with
the models without them.

A curve with basepoint intersection number `1` with `V_z` meets it at a single parameter, to order
one, so `t ↦ P_t(z)` has nonzero derivative there
(`TauCeti.deriv_eval_toMonic_ne_zero_of_basepointIntersectionNumber_eq_one`).

## Main results

* `TauCeti.basepointIntersectionOrder_append_right` and
  `TauCeti.basepointIntersectionNumber_append_right`: adjoining a fixed tuple not containing `z`
  changes neither the intersection orders nor the intersection numbers with `V_z`.
* `TauCeti.deriv_eval_toMonic_ne_zero_of_basepointIntersectionNumber_eq_one`: a holomorphic curve
  with basepoint intersection number `1` with `V_z` is transverse to `V_z`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2 (the multiplicity `n_z`).
-/

public section

open Filter Set
open scoped Manifold Topology ContDiff Polynomial

namespace TauCeti

variable {n : ℕ}

/-- The intersection order of a curve `f : ℂ → Sym ℂ n`, holomorphic near `w`, with `V_z` at `w`
is the order of vanishing of `t ↦ P_t(z)`: this is
`TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic`, whose hypotheses hold as `f`
is continuous at `w` and analytic in the chosen chart at `f w`. -/
private theorem basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic_of_eventually
    {f : ℂ → Sym ℂ n} {w : ℂ}
    (hf : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
      ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f t) (z : ℂ) :
    basepointIntersectionOrder z f w =
      analyticOrderAt (fun t => (Sym.toMonic (f t) : ℂ[X]).eval z) w := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
  obtain ⟨U, hUf, hUo, hwU⟩ := eventually_nhds_iff.1 hf
  have hfU : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U :=
    fun t ht => (hUf t ht).mdifferentiableWithinAt
  exact basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic (hUf w hwU).continuousAt
    (analyticAt_symChartAt_of_mdifferentiableOn hUo hfU hwU) z

variable {k : ℕ} {s : Sym ℂ n} {z : ℂ}

/-- **Adjoining a fixed tuple does not change the intersection orders.** Let `f : ℂ → Sym ℂ k` be
holomorphic near `w`, and let `s` be an unordered `n`-tuple not containing `z`. Then the curve
`t ↦ s.append (f t)` meets the basepoint divisor `V_z` at `w` to the same order as `f`. -/
theorem basepointIntersectionOrder_append_right {f : ℂ → Sym ℂ k} {w : ℂ}
    (hf : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := k)
      ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin k → ℂ) f t) (hzs : z ∉ s) :
    basepointIntersectionOrder z (fun t => s.append (f t)) w =
      basepointIntersectionOrder z f w := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := k)
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n + k)
  have hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin (n + k) → ℂ)
      (fun t => s.append (f t)) t := hf.mono fun t ht =>
    ((Sym.contMDiff_append_right s).mdifferentiable (by simp) (f t)).comp t ht
  have hs : (Sym.toMonic s : ℂ[X]).eval z ≠ 0 := fun h =>
    hzs (Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 h))
  have ha : AnalyticAt ℂ (fun t => (Sym.toMonic (f t) : ℂ[X]).eval z) w := by
    obtain ⟨U, hUf, hUo, hwU⟩ := eventually_nhds_iff.1 hf
    exact DifferentiableOn.analyticAt (Sym.differentiableOn_eval_toMonic
      (fun t ht => (hUf t ht).mdifferentiableWithinAt) z) (hUo.mem_nhds hwU)
  rw [basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic_of_eventually hg,
    basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic_of_eventually hf]
  simp only [Sym.toMonic_append, Polynomial.eval_mul]
  rw [show (fun t => (Sym.toMonic s : ℂ[X]).eval z * (Sym.toMonic (f t) : ℂ[X]).eval z) =
      (fun t => (Sym.toMonic (f t) : ℂ[X]).eval z) * fun _ => (Sym.toMonic s : ℂ[X]).eval z from
    funext fun t => mul_comm _ _, analyticOrderAt_mul_const ha]
  exact ite_eq_right_iff.2 fun h => absurd h hs

/-- **Adjoining a fixed tuple does not change the basepoint multiplicities.** Let
`f : ℂ → Sym ℂ k` be holomorphic on an open set `U`, and let `s` be an unordered `n`-tuple not
containing `z`. Then the basepoint intersection number of `t ↦ s.append (f t)` with `V_z` on `U` is
that of `f`. -/
theorem basepointIntersectionNumber_append_right {f : ℂ → Sym ℂ k} {U : Set ℂ} (hU : IsOpen U)
    (hf : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := k)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin k → ℂ) f U) (hzs : z ∉ s) :
    basepointIntersectionNumber z (fun t => s.append (f t)) U =
      basepointIntersectionNumber z f U := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := k)
  have hf' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin k → ℂ) f U := hf
  rw [basepointIntersectionNumber_def, basepointIntersectionNumber_def]
  exact finsum_mem_congr rfl fun t ht =>
    basepointIntersectionOrder_append_right
      (eventually_of_mem (hU.mem_nhds ht) fun t' ht' => (hf' t' ht').mdifferentiableAt
        (hU.mem_nhds ht')) hzs


/-- **Multiplicity one gives transversality.** Let `f : ℂ → Sym ℂ n` be holomorphic on an open set
`U`, with basepoint intersection number `1` with `V_z` on `U`. At a parameter `w ∈ U` with
`z ∈ f w`, the function `t ↦ ∏_{a ∈ f t} (z - a)` has nonzero derivative: `f` is transverse to
`V_z` there. -/
theorem deriv_eval_toMonic_ne_zero_of_basepointIntersectionNumber_eq_one {f : ℂ → Sym ℂ n}
    {U : Set ℂ} (hU : IsOpen U)
    (hf : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U)
    (h : basepointIntersectionNumber z f U = 1) {w : ℂ} (hw : w ∈ U) (hzw : z ∈ f w) :
    deriv (fun t => (Sym.toMonic (f t) : ℂ[X]).eval z) w ≠ 0 := by
  have ha (t : ℂ) (ht : t ∈ U) := analyticAt_symChartAt_of_mdifferentiableOn hU hf ht
  -- the only parameter at which `f` meets `V_z` is `w`, with intersection order one
  obtain ⟨t, ht, hord⟩ :=
    exists_inter_preimage_eq_singleton_of_basepointIntersectionNumber_eq_one
      (fun t ht _ => ha t ht) h
  obtain rfl := mem_singleton_iff.1 (ht ▸ ⟨hw, Sym.mem_basepointDivisor.2 hzw⟩ :
    w ∈ ({t} : Set ℂ))
  have hcont : ContinuousAt f w := by
    let := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
    exact (hf w hw).continuousWithinAt.continuousAt (hU.mem_nhds hw)
  rw [basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic hcont (ha w hw)] at hord
  have hg : AnalyticAt ℂ (fun t => (Sym.toMonic (f t) : ℂ[X]).eval z) w :=
    (Sym.differentiableOn_eval_toMonic hf z).analyticAt (hU.mem_nhds hw)
  exact hg.deriv.analyticOrderAt_eq_zero.1
    (analyticOrderAt_deriv_of_pos (n := 0) hg (by simpa using hord))

end TauCeti

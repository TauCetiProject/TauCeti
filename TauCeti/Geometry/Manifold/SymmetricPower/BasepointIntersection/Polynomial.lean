/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Number
public import TauCeti.Geometry.Manifold.SymmetricPower.ElementarySymmetric
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence

/-!
# Basepoint multiplicities of curves in the symmetric powers of the plane

For a curve `f : ℂ → Sym ℂ n` and a point `z ∈ ℂ`, the tuple `f t` contains `z` exactly when the
monic polynomial `P_t = ∏_{a ∈ f t} (X - a)` vanishes at `z`. When `f` is holomorphic near `w`,
the intersection order of `f` with the basepoint divisor `V_z` at `w` is the order of vanishing
of `t ↦ P_t(z)` at `w`
(`TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic`). This is the order of an
equation of `V_z` in the global coefficient chart of `Sym ℂ n` (`Sym.coeffDiffeomorph`), so it
agrees with the intrinsic order of `TauCeti.basepointIntersectionOrder`, which may be computed in
any chart (`TauCeti.basepointIntersectionOrder_eq_analyticOrderAt`).

Adjoining a fixed tuple `s` multiplies `P_t` by the constant `∏_{a ∈ s} (z - a)`, which is not zero
when `z ∉ s`. So the curve `t ↦ s.append (f t)` meets `V_z` exactly as `f` does
(`TauCeti.basepointIntersectionOrder_append_right`,
`TauCeti.basepointIntersectionNumber_append_right`). A holomorphic disc in `Sym^(n + k)(Σ)` which
keeps `n` of its points at fixed intersection points `s` of the attaching curves therefore has the
same basepoint multiplicities `n_z`, at points `z ∉ s`, as its moving part in `Sym^k(Σ)`; this is
how the local models of empty bigons and rectangles with constant coordinates are compared with
the models without them.

## Main results

* `TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic`: the intersection order of
  a holomorphic curve in `Sym ℂ n` with `V_z` is the order of vanishing of its monic polynomial
  evaluated at `z`.
* `TauCeti.basepointIntersectionOrder_append_right` and
  `TauCeti.basepointIntersectionNumber_append_right`: adjoining a fixed tuple not containing `z`
  changes neither the intersection orders nor the intersection numbers with `V_z`.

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

/-- In the chosen elementary-symmetric chart `C` at a tuple `x` of `Sym ℂ (n + 1)`, the equation
`c ↦ P(z)` of the basepoint divisor `V_z`, with `P` the monic polynomial of the tuple `C.symm c`,
is analytic at `C x` with nonzero differential. It is the evaluation at `z` of the monic polynomial
with given lower coefficients, an affine function with nonzero differential, composed with the
analytic change of coordinates from `C` to the global coefficient chart, whose differential is
invertible. -/
private theorem analyticAt_and_fderiv_ne_zero_eval_toMonic_symChartAt_symm (x : Sym ℂ (n + 1))
    (z : ℂ) :
    AnalyticAt ℂ (fun c => (Sym.toMonic ((symChartAt (K := ℂ) x).symm c) : ℂ[X]).eval z)
        (symChartAt (K := ℂ) x x) ∧
      fderiv ℂ (fun c => (Sym.toMonic ((symChartAt (K := ℂ) x).symm c) : ℂ[X]).eval z)
        (symChartAt (K := ℂ) x x) ≠ 0 := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
  have := isManifold_symChartedSpace (α := ℂ) (n := n + 1)
  have hCa := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin (n + 1) → ℂ)) (n := ω) x
  rw [symChartedSpace_chartAt] at hCa
  set C := symChartAt (K := ℂ) x
  have hs : x ∈ C.source := mem_symChartAt_source _
  -- `T` passes from the chart `C` to the global coefficient chart, `S` back again
  set E := Sym.coeffDiffeomorph (n + 1)
  set T : (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ := fun c => E (C.symm c)
  set S : (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ := fun d => C (E.symm d)
  have hCx : C x ∈ C.target := C.map_source hs
  have hTx : T (C x) ∈ E.symm ⁻¹' C.source := by simpa [T, C.left_inv hs] using hs
  have hSo : IsOpen (E.symm ⁻¹' C.source) := C.open_source.preimage E.symm.continuous
  have hT : ContDiffAt ℂ ω T (C x) :=
    (contMDiffOn_iff_contDiffOn.1 (E.contMDiff.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hCa))).contDiffAt (C.open_target.mem_nhds hCx)
  have hS : ContDiffAt ℂ ω S (T (C x)) :=
    (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hCa).comp
      E.symm.contMDiff.contMDiffOn fun d hd => hd)).contDiffAt (hSo.mem_nhds hTx)
  -- `S` is a right inverse of `T` near `T (C x)`, so the differential of `T` is surjective
  have hid : (fderiv ℂ T (C x)).comp (fderiv ℂ S (T (C x))) = ContinuousLinearMap.id ℂ _ := by
    have hST : S (T (C x)) = C x := by simp [S, T, C.left_inv hs]
    have hTS : (fun d => T (S d)) =ᶠ[𝓝 (T (C x))] id := by
      filter_upwards [hSo.mem_nhds hTx] with d hd
      simp only [T, S, id, C.left_inv hd, Diffeomorph.apply_symm_apply]
    have hcomp := fderiv_fun_comp (T (C x)) (by rw [hST]; exact hT.differentiableAt (by simp))
      (hS.differentiableAt (by simp))
    rw [hST] at hcomp
    rw [← hcomp, hTS.fderiv_eq, fderiv_id]
  set L : (Fin (n + 1) → ℂ) → ℂ := fun d => (Polynomial.monicOfCoeff d).eval z
  have hLa : AnalyticAt ℂ L (T (C x)) :=
    Polynomial.analyticAt_linearMap_monicOfCoeff (Polynomial.leval z) _
  have hH : (fun c => (Sym.toMonic (C.symm c) : ℂ[X]).eval z) = fun c => L (T c) := by
    funext c
    simp only [L, T, E, Sym.coeffDiffeomorph_apply, Sym.toMonic_eq_monicOfCoeff_coeffEquiv]
  -- `L` is affine with nonzero linear part: the constant coefficient enters with weight `1`
  have hL' : fderiv ℂ L (T (C x)) ≠ 0 := by
    set ℓ : (Fin (n + 1) → ℂ) →L[ℂ] ℂ :=
      ∑ i : Fin (n + 1), z ^ (i : ℕ) • ContinuousLinearMap.proj i
    have hL : L = fun d => z ^ (n + 1) + ℓ d := by
      funext d
      simp [L, ℓ, Polynomial.eval_monicOfCoeff, mul_comm]
    rw [hL, fderiv_const_add, ContinuousLinearMap.fderiv]
    intro h0
    have h := congrArg (fun φ : (Fin (n + 1) → ℂ) →L[ℂ] ℂ => φ (Pi.single 0 1)) h0
    simp [ℓ, Pi.single_apply] at h
  rw [hH]
  refine ⟨hLa.comp hT.analyticAt, fun h0 => hL' ?_⟩
  rw [fderiv_fun_comp _ hLa.differentiableAt (hT.differentiableAt (by simp))] at h0
  rw [← ContinuousLinearMap.comp_id (fderiv ℂ L (T (C x))), ← hid,
    ← ContinuousLinearMap.comp_assoc, h0, ContinuousLinearMap.zero_comp]

/-- **The intersection order of a curve in `Sym ℂ n` is the order of vanishing of its monic
polynomial.** Let `f : ℂ → Sym ℂ n` be holomorphic near `w` for the elementary-symmetric complex
structure. Then for every `z ∈ ℂ`, the intersection order of `f` with the basepoint divisor `V_z`
at `w` is the order of vanishing at `w` of `t ↦ P_t(z)`, where `P_t = ∏_{a ∈ f t} (X - a)`. -/
theorem basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic {f : ℂ → Sym ℂ n} {w : ℂ}
    (hf : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
      ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f t) (z : ℂ) :
    basepointIntersectionOrder z f w =
      analyticOrderAt (fun t => (Sym.toMonic (f t) : ℂ[X]).eval z) w := by
  by_cases hz : f w ∈ Sym.basepointDivisor z
  swap
  · rw [basepointIntersectionOrder_eq_zero_of_notMem hz, eq_comm, analyticOrderAt_eq_zero]
    exact .inr fun h => hz (Sym.mem_basepointDivisor.2 (Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 h)))
  -- a tuple containing `z` has at least one point
  cases n with
  | zero => simp [Sym.basepointDivisor_zero] at hz
  | succ n =>
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
  obtain ⟨U, hUf, hUo, hwU⟩ := eventually_nhds_iff.1 hf
  have hfU : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) f U :=
    fun t ht => (hUf t ht).mdifferentiableWithinAt
  have hfc : ContinuousAt f w := (hUf w hwU).continuousAt
  set C := symChartAt (K := ℂ) (f w)
  have hs : f w ∈ C.source := mem_symChartAt_source _
  obtain ⟨hH, hH'⟩ := analyticAt_and_fderiv_ne_zero_eval_toMonic_symChartAt_symm (f w) z
  have hHz : ∀ᶠ x in 𝓝 (f w), x ∈ Sym.basepointDivisor z →
      (Sym.toMonic (C.symm (C x)) : ℂ[X]).eval z = 0 := by
    filter_upwards [C.open_source.mem_nhds hs] with x hx hxz
    rw [C.left_inv hx]
    exact Sym.mem_iff_isRoot.1 (Sym.mem_coe.2 (Sym.mem_basepointDivisor.1 hxz))
  rw [basepointIntersectionOrder_eq_analyticOrderAt hfc hs
    (analyticAt_symChartAt_of_mdifferentiableOn hUo hfU hwU) hz hH hH' hHz]
  refine analyticOrderAt_congr ?_
  filter_upwards [hfc.preimage_mem_nhds (C.open_source.mem_nhds hs)] with t ht
  rw [C.left_inv ht]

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
  rw [basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic hg,
    basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic hf]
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

end TauCeti

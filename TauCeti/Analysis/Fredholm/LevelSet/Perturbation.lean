/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Topology.GDelta.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.LevelSet.Parametric.Basic
import TauCeti.Analysis.Fredholm.Stabilization.Compact

/-!
# Generic perturbations of a Fredholm equation on a compact set

Let `S : E → F` be a `Cⁿ` map between Banach spaces, `K ⊆ E` a compact set, and suppose that the
derivative of `S` is Fredholm at every solution `x ∈ K` of `S x = y`, of index `i` with
`n > max (i, 0)`. The solutions in `K` need not be nondegenerate. This file makes them nondegenerate
by a small perturbation of the equation by constants from a given subspace `P` of `F`, under the
transversality hypothesis that `P` and the range of the derivative span `F` at every solution in
`K`.

Finitely many elements `v i` of `P` are enough: each cokernel is finite-dimensional, surjectivity is
an open condition, and the solutions in `K` form a compact set
(`ContinuousLinearMap.exists_finset_eventually_nhdsSet_range_sup_span_eq_top`). For the family of
equations `S x + ∑ i, c i • v i = y` with parameters `c ∈ ℝᵏ`, local parametric transversality
(`TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_add_sum_smul`) gives a nowhere
dense set of exceptional parameters near each solution, and by compactness finitely many of them
suffice. By compactness again, for small `c` every solution in `K` is near a solution for `c = 0`.

So for all small `c` outside a nowhere dense set the derivative of `S` is onto at every solution in
`K`. In applications `P` is the space of the smooth perturbations inside a Sobolev space, which is
not closed, and `K` contains all solutions of the perturbed equations by an a priori estimate.

## Main results

* `IsCompact.exists_isNowhereDense_forall_surjective_fderiv_add_sum_smul`: generic small
  perturbations from `P` make all solutions in `K` nondegenerate.

## References

* S. Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965), 861–866.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix A.5 (the Sard–Smale theorem).
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- If the vectors `v i` eliminate the cokernel of the derivative of `S` at every point of a compact
set `K` of solutions of `S x = y`, then near `K × {0}` all solutions of `S x + ∑ i, c i • v i = y`
are nondegenerate, for `c` outside a nowhere dense set. -/
private theorem exists_mem_nhdsSet_isNowhereDense {n : ℕ∞ω} {S : E → F} (hS : ContDiff ℝ n S)
    {K : Set E} (hK : IsCompact K) {y : F} {ι : Type*} [Fintype ι] {v : ι → F}
    (h : ∀ x ∈ K, S x = y ∧ (fderiv ℝ S x).IsFredholm ∧
      (fderiv ℝ S x).range ⊔ Submodule.span ℝ (range v) = ⊤)
    (hn : ∀ x ∈ K, (((fderiv ℝ S x).index.toNat + 1 : ℕ) : ℕ∞ω) ≤ n) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ∃ Z : Set (ι → ℝ), IsNowhereDense Z ∧
      ∀ᶠ c in 𝓝 0, c ∉ Z → ∀ x ∈ U, S x + ∑ i, c i • v i = y → Surjective (fderiv ℝ S x) := by
  refine hK.induction_on (p := fun K ↦ ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ∃ Z : Set (ι → ℝ),
    IsNowhereDense Z ∧ ∀ᶠ c in 𝓝 0, c ∉ Z → ∀ x ∈ U, S x + ∑ i, c i • v i = y →
      Surjective (fderiv ℝ S x)) ⟨∅, isOpen_empty, subset_rfl, ∅, by simp, by simp⟩ ?_ ?_
      fun x hx ↦ ?_
  · rintro s t hst ⟨U, hU, ht, h⟩
    exact ⟨U, hU, hst.trans ht, h⟩
  · rintro s t ⟨U, hU, hs, Z, hZ, h⟩ ⟨U', hU', ht, Z', hZ', h'⟩
    refine ⟨U ∪ U', hU.union hU', union_subset_union hs ht, Z ∪ Z', hZ.union hZ', ?_⟩
    filter_upwards [h, h'] with c hc hc' hcZ x hx
    rw [mem_union, not_or] at hcZ
    exact hx.elim (hc hcZ.1 x) (hc' hcZ.2 x)
  · obtain ⟨hxy, hF, htop⟩ := h x hx
    obtain ⟨V, hV, Z, hZ, hreg⟩ :=
      exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_add_sum_smul (N := fun i _ ↦ v i)
        (c₀ := 0) (y := y) (n := (fderiv ℝ S x).index.toNat + 1)
        (hS.of_le (hn x hx)).contDiffAt (fun _ ↦ contDiffAt_const)
        (by simpa using hxy) (by simpa using hF) (by simpa using htop) (by simp)
    rw [nhds_prod_eq, mem_prod_iff] at hV
    obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := hV
    refine ⟨interior V₁, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hV₁), interior V₁,
      isOpen_interior, subset_rfl, Z, hZ, ?_⟩
    filter_upwards [hV₂] with c hc hcZ x' hx' hsol
    simpa using hreg x' c (hV ⟨interior_subset hx', hc⟩) hsol hcZ

/-- **Generic perturbations of a Fredholm equation on a compact set.** Let `S : E → F` be a `Cⁿ`
map between Banach spaces, `K ⊆ E` compact and `P` a subspace of `F`, not assumed closed. Suppose
that at every solution `x ∈ K` of `S x = y` the derivative of `S` is Fredholm and its range spans
`F` together with `P`. Then there are finitely many `v i ∈ P` such that for all small `c` outside a
nowhere dense set the derivative of `S` is onto at every solution `x ∈ K` of
`S x + ∑ i, c i • v i = y`. As in the Sard–Smale theorem, `n` must exceed
`max (i, 0)`, where `i` is the Fredholm index of the derivative, at every solution in `K`. -/
theorem _root_.IsCompact.exists_isNowhereDense_forall_surjective_fderiv_add_sum_smul {K : Set E}
    (hK : IsCompact K) {n : ℕ∞ω} {S : E → F} (hS : ContDiff ℝ n S) {y : F} {P : Submodule ℝ F}
    (h : ∀ x ∈ K, S x = y → (fderiv ℝ S x).IsFredholm ∧ (fderiv ℝ S x).range ⊔ P = ⊤)
    (hn : ∀ x ∈ K, S x = y → (((fderiv ℝ S x).index.toNat + 1 : ℕ) : ℕ∞ω) ≤ n) :
    ∃ (k : ℕ) (v : Fin k → F), (∀ i, v i ∈ P) ∧ ∃ Z : Set (Fin k → ℝ), IsNowhereDense Z ∧
      ∀ᶠ c in 𝓝 0, c ∉ Z → ∀ x ∈ K, S x + ∑ i, c i • v i = y → Surjective (fderiv ℝ S x) := by
  have hK₀ : IsCompact (K ∩ S ⁻¹' {y}) := hK.inter_right (isClosed_singleton.preimage hS.continuous)
  -- One finite subset of `P` eliminates the cokernels at all solutions in `K`.
  obtain ⟨t, htP, ht⟩ := ContinuousLinearMap.exists_finset_eventually_nhdsSet_range_sup_span_eq_top
    (v := fun f (_ : E) ↦ f) (s := (P : Set F)) hK₀
    (fun x hx ↦ hS.contDiffAt.continuousAt_fderiv
      (ne_bot_of_le_ne_bot (by simp) (hn x hx.1 hx.2)))
    (fun _ _ _ _ ↦ continuousAt_const)
    fun x hx ↦ by
      obtain ⟨hF, hP⟩ := h x hx.1 hx.2
      have := hF.finite_coker
      -- A complement of the range inside `P` is finite-dimensional.
      obtain ⟨N, hNP, hN⟩ := (codisjoint_iff.2 hP).symm.exists_isCompl
      have : FiniteDimensional ℝ N :=
        (Submodule.quotientEquivOfIsCompl _ N hN.symm).finiteDimensional
      obtain ⟨t, rfl⟩ := Module.Finite.iff_fg.1 this
      exact ⟨t, Submodule.span_le.1 hNP, by simpa using hN.symm.sup_eq_top⟩
  let v (i : Fin t.card) : F := t.equivFin.symm i
  have hv : range v = t :=
    (t.equivFin.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  obtain ⟨U, hU, hKU, Z, hZ, hreg⟩ := exists_mem_nhdsSet_isNowhereDense hS hK₀ (v := v)
    (fun x hx ↦ ⟨hx.2, (h x hx.1 hx.2).1, by simpa [hv] using ht.self_of_nhdsSet x hx⟩)
    fun x hx ↦ hn x hx.1 hx.2
  refine ⟨t.card, v, fun i ↦ htP (t.equivFin.symm i).property, Z, hZ, ?_⟩
  -- For small `c` there are no solutions in the compact set `K \ U`.
  have hfar : ∀ᶠ c : Fin t.card → ℝ in 𝓝 0, ∀ x ∈ K \ U, S x + ∑ i, c i • v i ≠ y := by
    refine (hK.diff hU).eventually_forall_of_forall_eventually fun x hx ↦ ?_
    have hcont : Continuous fun z : (Fin t.card → ℝ) × E ↦ S z.2 + ∑ i, z.1 i • v i := by
      have := hS.continuous
      fun_prop
    exact hcont.continuousAt.eventually_ne (by simpa using fun hy ↦ hx.2 (hKU ⟨hx.1, hy⟩))
  filter_upwards [hreg, hfar] with c hc hc' hcZ x hxK hsol
  exact hc hcZ x (by_contra fun hxU ↦ hc' x ⟨hxK, hxU⟩ hsol) hsol

end TauCeti

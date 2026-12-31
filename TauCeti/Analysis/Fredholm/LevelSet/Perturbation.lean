/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Topology.GDelta.Basic
import TauCeti.Analysis.Fredholm.LevelSet.Parametric
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Generic perturbations of a Fredholm equation on a compact set

Let `S : E → F` be a smooth map between Banach spaces, `K ⊆ E` a compact set, and suppose that the
derivative of `S` is Fredholm at every solution `x ∈ K` of `S x = y`. The solutions in `K` need not
be nondegenerate. This file makes them nondegenerate by a small perturbation of the equation by
constants from a given subspace `P` of `F`, under the transversality hypothesis that `P` and the
range of the derivative span `F` at every solution in `K`.

Finitely many elements `v i` of `P` are enough: each cokernel is finite-dimensional, surjectivity is
an open condition, and the solutions in `K` form a compact set. For the family of equations
`S x + ∑ i, c i • v i = y` with parameters `c ∈ ℝᵏ`, local parametric transversality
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
  Colloquium Publications 52, 2012, Appendix A.3.
-/

public section

open Filter Function Module Set
open scoped ContDiff Topology

namespace TauCeti

/-- A subspace `P` that spans together with a subspace `R` of finite codimension contains a
finitely generated subspace that does. -/
private theorem exists_fg_le_sup_eq_top {F : Type*} [AddCommGroup F] [Module ℝ F]
    {R P : Submodule ℝ F} [FiniteDimensional ℝ (F ⧸ R)] (h : R ⊔ P = ⊤) :
    ∃ N ≤ P, N.FG ∧ R ⊔ N = ⊤ := by
  let g := Module.finBasis ℝ (F ⧸ R)
  have hlift (i) : ∃ p ∈ P, R.mkQ p = g i := by
    obtain ⟨z, hz⟩ := R.mkQ_surjective (g i)
    obtain ⟨r, hr, p, hp, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top (x := z))
    refine ⟨p, hp, hz ▸ (Submodule.Quotient.eq R).2 ?_⟩
    simpa using hr
  choose p hp hpg using hlift
  refine ⟨Submodule.span ℝ (range p), Submodule.span_le.2 (range_subset_iff.2 hp),
    Submodule.fg_span (finite_range p), ?_⟩
  rw [← Submodule.map_mkQ_eq_top, Submodule.map_span, ← range_comp,
    show R.mkQ ∘ p = g from funext hpg, g.span_eq]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Along a continuous family of operators `A x`, Fredholm on a compact set `K`, one finitely
generated subspace of `P` eliminates all cokernels on `K`. -/
private theorem exists_fg_le_forall_range_sup_eq_top {A : E → E →L[ℝ] F} (hA : Continuous A)
    {K : Set E} (hK : IsCompact K) {P : Submodule ℝ F}
    (h : ∀ x ∈ K, (A x).IsFredholm ∧ (A x).range ⊔ P = ⊤) :
    ∃ N ≤ P, N.FG ∧ ∀ x ∈ K, (A x).range ⊔ N = ⊤ := by
  refine hK.induction_on (p := fun K ↦ ∃ N ≤ P, N.FG ∧ ∀ x ∈ K, (A x).range ⊔ N = ⊤)
    ⟨⊥, bot_le, Submodule.fg_bot, by simp⟩ ?_ ?_ fun x hx ↦ ?_
  · rintro s t hst ⟨N, hNP, hN, h⟩
    exact ⟨N, hNP, hN, fun x hx ↦ h x (hst hx)⟩
  · rintro s t ⟨N, hNP, hN, h⟩ ⟨N', hNP', hN', h'⟩
    refine ⟨N ⊔ N', sup_le hNP hNP', hN.sup hN', ?_⟩
    rintro x (hx | hx)
    · exact top_le_iff.1 ((h x hx).ge.trans (sup_le_sup_left le_sup_left _))
    · exact top_le_iff.1 ((h' x hx).ge.trans (sup_le_sup_left le_sup_right _))
  · obtain ⟨hF, hP⟩ := h x hx
    have := hF.finite_coker
    obtain ⟨N, hNP, hN, hxN⟩ := exists_fg_le_sup_eq_top hP
    have : FiniteDimensional ℝ N := Module.Finite.iff_fg.2 hN
    have : CompleteSpace N := FiniteDimensional.completeSpace ℝ N
    -- The operators `(e, n) ↦ A x e + n` are onto on an open set of `x`.
    have hiff (x) : Surjective ((A x).coprod N.subtypeL) ↔ (A x).range ⊔ N = ⊤ := by
      rw [ContinuousLinearMap.surjective_coprod_iff]
      simp
    have hcont : Continuous fun x ↦ (A x).coprod N.subtypeL := by
      have : Continuous fun x ↦ A x ∘L .fst ℝ E N + N.subtypeL ∘L .snd ℝ E N := by fun_prop
      exact this.congr fun x ↦ by ext <;> simp
    refine ⟨{x | (A x).range ⊔ N = ⊤}, mem_nhdsWithin_of_mem_nhds ?_, N, hNP, hN, fun _ ↦ id⟩
    simp only [← hiff]
    exact (isOpen_setOf_surjective_of_completeSpace.preimage hcont).mem_nhds ((hiff x).2 hxN)

/-- If the vectors `v i` eliminate the cokernel of the derivative of `S` at every point of a compact
set `K` of solutions of `S x = y`, then near `K × {0}` all solutions of `S x + ∑ i, c i • v i = y`
are nondegenerate, for `c` outside a nowhere dense set. -/
private theorem exists_mem_nhdsSet_isNowhereDense {S : E → F} (hS : ContDiff ℝ ∞ S) {K : Set E}
    (hK : IsCompact K) {y : F} {ι : Type*} [Fintype ι] {v : ι → F}
    (h : ∀ x ∈ K, S x = y ∧ (fderiv ℝ S x).IsFredholm ∧
      (fderiv ℝ S x).range ⊔ Submodule.span ℝ (range v) = ⊤) :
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
        (hS.of_le (by exact_mod_cast le_top)).contDiffAt (fun _ ↦ contDiffAt_const)
        (by simpa using hxy) (by simpa using hF) (by simpa using htop) (by simp)
    rw [nhds_prod_eq, mem_prod_iff] at hV
    obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := hV
    refine ⟨interior V₁, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hV₁), interior V₁,
      isOpen_interior, subset_rfl, Z, hZ, ?_⟩
    filter_upwards [hV₂] with c hc hcZ x' hx' hsol
    simpa using hreg x' c (hV ⟨interior_subset hx', hc⟩) hsol hcZ

/-- **Generic perturbations of a Fredholm equation on a compact set.** Let `S : E → F` be a smooth
map between Banach spaces, `K ⊆ E` compact and `P` a subspace of `F`, not assumed closed. Suppose
that at every solution `x ∈ K` of `S x = y` the derivative of `S` is Fredholm and its range spans
`F` together with `P`. Then there are finitely many `v i ∈ P` such that for all small `c` outside a
nowhere dense set the derivative of `S` is onto at every solution `x ∈ K` of
`S x + ∑ i, c i • v i = y`. -/
theorem _root_.IsCompact.exists_isNowhereDense_forall_surjective_fderiv_add_sum_smul {K : Set E}
    (hK : IsCompact K) {S : E → F} (hS : ContDiff ℝ ∞ S) {y : F} {P : Submodule ℝ F}
    (h : ∀ x ∈ K, S x = y → (fderiv ℝ S x).IsFredholm ∧ (fderiv ℝ S x).range ⊔ P = ⊤) :
    ∃ (k : ℕ) (v : Fin k → F), (∀ i, v i ∈ P) ∧ ∃ Z : Set (Fin k → ℝ), IsNowhereDense Z ∧
      ∀ᶠ c in 𝓝 0, c ∉ Z → ∀ x ∈ K, S x + ∑ i, c i • v i = y → Surjective (fderiv ℝ S x) := by
  have hK₀ : IsCompact (K ∩ S ⁻¹' {y}) := hK.inter_right (isClosed_singleton.preimage hS.continuous)
  obtain ⟨N, hNP, hN, hspan⟩ := exists_fg_le_forall_range_sup_eq_top
    (hS.continuous_fderiv (by simp)) hK₀ fun x hx ↦ h x hx.1 hx.2
  obtain ⟨k, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hN
  obtain ⟨U, hU, hKU, Z, hZ, hreg⟩ := exists_mem_nhdsSet_isNowhereDense hS hK₀ (v := v)
    fun x hx ↦ ⟨hx.2, (h x hx.1 hx.2).1, hspan x hx⟩
  refine ⟨k, v, fun i ↦ hNP (Submodule.subset_span ⟨i, rfl⟩), Z, hZ, ?_⟩
  -- For small `c` there are no solutions in the compact set `K \ U`.
  have hfar : ∀ᶠ c : Fin k → ℝ in 𝓝 0, ∀ x ∈ K \ U, S x + ∑ i, c i • v i ≠ y := by
    refine (hK.diff hU).eventually_forall_of_forall_eventually fun x hx ↦ ?_
    have hcont : Continuous fun z : (Fin k → ℝ) × E ↦ S z.2 + ∑ i, z.1 i • v i := by
      have := hS.continuous
      fun_prop
    exact hcont.continuousAt.eventually_ne (by simpa using fun hy ↦ hx.2 (hKU ⟨hx.1, hy⟩))
  filter_upwards [hreg, hfar] with c hc hc' hcZ x hxK hsol
  exact hc hcZ x (by_contra fun hxU ↦ hc' x ⟨hxK, hxU⟩ hsol) hsol

end TauCeti

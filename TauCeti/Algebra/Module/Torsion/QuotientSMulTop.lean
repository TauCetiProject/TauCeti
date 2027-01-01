/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

/-!
# Short exact sequences modulo a two-sided ideal

Let `J` be a two-sided ideal of a ring `R` and let `0 → K → M → N → 0` be a short exact sequence of
`R`-modules. The sequence `K / J K → M / J M → N / J N → 0` of `R / J`-modules is always exact. Its
first map is injective as soon as `K ∩ J M ≤ J K` inside `M`.

## Main results

* `LinearMap.exists_exact_quotient_smul_top`: the resulting short exact sequence of
  `R / J`-modules.
* `Submodule.smul_top_eq_top_iff_le_smul`: a submodule `K` satisfies `J K = K` as a module if and
  only if `K ≤ J K` inside the ambient module.
-/

public section

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A submodule `K` is its own multiple by `J` if and only if it is contained in `J • K`. -/
theorem Submodule.smul_top_eq_top_iff_le_smul (J : Ideal R) (K : Submodule R M) :
    J • (⊤ : Submodule R K) = ⊤ ↔ K ≤ J • K := by
  rw [eq_top_iff]
  exact ⟨fun h x hx ↦ (mem_smul_top_iff J K ⟨x, hx⟩).mp (h mem_top),
    fun h x _ ↦ (mem_smul_top_iff J K x).mpr (h x.property)⟩

/-- Let `J` be a two-sided ideal of `R`, and let `0 → L → M → N → 0` be a short exact sequence of
`R`-modules, given by `j` and `f`, such that `ker f ∩ J M ≤ J ker f`. Then the sequence
`0 → L / J L → M / J M → N / J N → 0` of `R / J`-modules is exact. -/
theorem LinearMap.exists_exact_quotient_smul_top (J : Ideal R) [J.IsTwoSided] {L : Type*}
    [AddCommGroup L] [Module R L] {j : L →ₗ[R] M} {f : M →ₗ[R] N} (hj : Function.Injective j)
    (hjf : Function.Exact j f) (hf : Function.Surjective f)
    (hK : ker f ⊓ J • (⊤ : Submodule R M) ≤ J • ker f) :
    ∃ (i : (L ⧸ J • (⊤ : Submodule R L)) →ₗ[R ⧸ J] (M ⧸ J • (⊤ : Submodule R M)))
      (p : (M ⧸ J • (⊤ : Submodule R M)) →ₗ[R ⧸ J] (N ⧸ J • (⊤ : Submodule R N))),
      Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p := by
  have hi := Submodule.smul_top_le_comap_smul_top J j
  have hp := Submodule.smul_top_le_comap_smul_top J f
  refine ⟨J.linearMapEquivLinearMapQuotient _ _ (Submodule.mapQ _ _ _ hi),
    J.linearMapEquivLinearMapQuotient _ _ (Submodule.mapQ _ _ _ hp), ?_, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    induction x using Submodule.Quotient.induction_on with | _ x
    rw [Ideal.linearMapEquivLinearMapQuotient_apply, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    have h := hK ⟨hjf.apply_apply_eq_zero x, hx⟩
    rw [hjf.linearMap_ker_eq, ← Submodule.map_top, ← Submodule.map_smul''] at h
    obtain ⟨y, hy, hyx⟩ := h
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hj hyx ▸ hy)
  · have h := (Function.Exact.exact_mapQ_iff hjf hi hp).mpr (by
      rw [Submodule.map_smul'', Submodule.map_top, range_eq_top.mpr hf]
      exact inf_le_right)
    intro x
    simpa only [Set.mem_range, Ideal.linearMapEquivLinearMapQuotient_apply] using h x
  · rintro ⟨y⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨Submodule.Quotient.mk x, Ideal.linearMapEquivLinearMapQuotient_apply _ _ _⟩

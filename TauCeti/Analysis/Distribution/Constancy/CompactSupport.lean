/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Constancy.Current
public import TauCeti.Analysis.Distribution.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Compactly supported top-degree cycles

The constancy theorem identifies a top-degree cycle on the whole model space with a scalar
multiple of integration. In positive dimension a nonzero such current cannot have compact
support, so a compactly supported top-degree cycle vanishes.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7, for the constancy theorem.
-/

public section

open Distribution Filter MeasureTheory Set TestFunction TopologicalSpace
open scoped Distributions Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {T : 𝓓((⊤ : Opens E), E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}

/-- A compactly supported positive-dimensional top-degree cycle on the whole vector space is
zero. -/
theorem eq_zero_of_isCompact_dsupport_comp_extDerivCLM_eq_zero
    (hE : Module.finrank ℝ E = k + 1) (hT : IsCompact (dsupport T))
    (hd : T ∘L extDerivCLM = 0) : T = 0 := by
  borelize E
  let b := Module.finBasisOfFinrankEq ℝ E hE
  have hconn : IsConnected (↑(⊤ : Opens E) : Set E) := by simpa using isConnected_univ
  have hconst :=
    Orientation.existsUnique_eq_smul_integrationCurrent_of_comp_extDerivCLM_eq_zero
      b.orientation hE hconn hd
  obtain ⟨c, hc, -⟩ := hconst
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  have hproper : dsupport T ≠ univ := by
    intro h
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace E))
      (isCompact_univ_iff.mp (h ▸ hT))
  obtain ⟨x, hx⟩ := nonempty_compl.mpr hproper
  let U : Opens E := ⟨(dsupport T)ᶜ, isClosed_dsupport.isOpen_compl⟩
  obtain ⟨χ, hχ, hχ01⟩ := TestFunction.exists_eventually_eq_one
    (Ω := U) (n := ⊤) (isCompact_singleton (x := x)) (singleton_subset_iff.2 hx)
  let a : 𝓓((⊤ : Opens E), ℝ) := monoCLM ℝ χ
  have ha : (a : E → ℝ) = χ := by
    funext y
    simp [a, monoCLM_apply]
  let ω := b.testTopFormEquiv.symm a
  have hzero : T ω = 0 := by
    apply map_eq_zero_of_disjoint_dsupport T
    rw [b.tsupport_testTopFormEquiv_symm, ha]
    exact disjoint_left.2 fun y hy hyT ↦ (χ.tsupport_subset hy) hyT
  have hpos : 0 < ∫ y, χ y ∂b.addHaar :=
    χ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero χ.hasCompactSupport
      (fun y ↦ (hχ01 y).1) (x := x) (by
        rw [hχ.self_of_nhdsSet x (mem_singleton x)]
        exact one_ne_zero)
  rw [hc, FunLike.coe_smul, Pi.smul_apply,
    Orientation.integrationCurrent_apply _ _ b rfl] at hzero
  simp_rw [ω, b.testTopFormEquiv_symm_apply_self, ha] at hzero
  have hc0 : c = 0 := (mul_eq_zero.mp hzero).resolve_right hpos.ne'
  simp [hc, hc0]

end Distribution

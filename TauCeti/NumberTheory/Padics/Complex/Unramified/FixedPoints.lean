/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Unramified
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal

/-!
# The completed maximal unramified extension of `ℚ_p` as a field of invariants

Let `ℚ_p^{ur}` be the maximal unramified extension of `ℚ_p` inside `PadicAlgCl p`. By the
Ax–Sen–Tate theorem the elements of `ℂ_p` fixed by `Gal(PadicAlgCl p / ℚ_p^{ur})` are the completion
of `ℚ_p^{ur}`, its closure in `ℂ_p`. This file shows that the Frobenius is surjective modulo `p` on
the integral invariants.

## Main results

* `TauCeti.PadicComplexInt.exists_smul_eq_and_natCast_dvd_sub_pow`: the Frobenius is surjective
  modulo `p` on the elements of `𝓞_ℂ_[p]` fixed by `Gal(PadicAlgCl p / ℚ_p^{ur})`.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, §4.1.2.
-/

public section

open IntermediateField _root_.PadicComplex TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

local notation "U" => maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)
local notation "O" => 𝓞_ℂ_[p]

namespace TauCeti.PadicComplexInt

/-- **The Frobenius modulo `p` on invariants.** Every element of `𝓞_ℂ_[p]` fixed by
`Gal(PadicAlgCl p / ℚ_p^{ur})` is congruent modulo `p` to the `p`-th power of such an element. -/
theorem exists_smul_eq_and_natCast_dvd_sub_pow {x : O}
    (hx : ∀ σ : PadicAlgCl p ≃ₐ[U] PadicAlgCl p, σ • x = x) :
    ∃ y : O, (∀ σ : PadicAlgCl p ≃ₐ[U] PadicAlgCl p, σ • y = y) ∧ (p : O) ∣ x - y ^ p := by
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  have hxc : (x : ℂ_[p]) ∈ MulAction.fixedPoints (PadicAlgCl p ≃ₐ[U] PadicAlgCl p) ℂ_[p] :=
    fun σ ↦ by rw [← galoisEquiv_apply_coe, ← smul_eq_galoisEquiv, hx]
  rw [fixedPoints_algEquiv_eq_closure, Metric.mem_closure_iff] at hxc
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hxc _ hp0
  rw [dist_eq_norm] at hu
  have hu1 : ‖(u : PadicAlgCl p)‖ ≤ 1 := by
    rw [← UniformSpace.Completion.norm_coe,
      ← sub_sub_cancel (x : ℂ_[p]) ((u : PadicAlgCl p) : ℂ_[p])]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans
      (max_le (PadicComplexInt.mem_iff_norm_le_one.mp x.property)
        (hu.le.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_le))))
  obtain ⟨y, hyU, hy1, hy⟩ :=
    PadicAlgCl.exists_mem_maximalUnramifiedExtension_norm_sub_pow_le u.property hu1
  refine ⟨⟨(y : ℂ_[p]), PadicComplexInt.mem_iff_norm_le_one.mpr
    (by rwa [UniformSpace.Completion.norm_coe])⟩, fun σ ↦ Subtype.ext ?_, ?_⟩
  · rw [smul_eq_galoisEquiv, galoisEquiv_apply_coe]
    exact algEquiv_smul_coe_intermediateField σ ⟨y, hyU⟩
  · rw [PadicComplexInt.dvd_iff_norm_coe_le]
    have h := IsUltrametricDist.norm_add_le_max ((x : ℂ_[p]) - (u : PadicAlgCl p))
      (((u : PadicAlgCl p) : ℂ_[p]) - (y : ℂ_[p]) ^ p)
    have hcoe : ((u : PadicAlgCl p) : ℂ_[p]) - (y : ℂ_[p]) ^ p =
        (((u : PadicAlgCl p) - y ^ p : PadicAlgCl p) : ℂ_[p]) := by
      simp only [PadicComplex.coe_eq, map_sub, map_pow]
    rw [sub_add_sub_cancel, hcoe, UniformSpace.Completion.norm_coe] at h
    simpa using h.trans (max_le hu.le hy)

end TauCeti.PadicComplexInt

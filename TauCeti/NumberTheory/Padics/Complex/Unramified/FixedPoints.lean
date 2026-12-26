/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.FieldTheory.Galois.AxSen
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Unramified
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal

/-!
# The completed maximal unramified extension of `ℚ_p` as a field of invariants

Let `ℚ_p^{ur}` be the maximal unramified extension of `ℚ_p` inside `PadicAlgCl p`, `M` a finite
extension of `ℚ_p^{ur}`, and `G_M = Gal(PadicAlgCl p / M)`. By the Ax–Sen–Tate theorem the
`G_M`-invariants of `ℂ_p` are the completion of `M`, the closure of `M` in `ℂ_p`. This file shows
that for `M = ℚ_p^{ur}` the Frobenius is surjective modulo `p` on the integral invariants, and that
in general the invariants are spanned by `M` over the completion of `ℚ_p^{ur}`.

## Main results

* `TauCeti.PadicComplexInt.exists_dvd_sub_pow`: the Frobenius is surjective modulo `p` on the
  elements of `𝓞_ℂ_[p]` fixed by `Gal(PadicAlgCl p / ℚ_p^{ur})`.
* `PadicComplex.mem_span_range_coe_of_forall_smul_eq`: the `G_M`-invariants of `ℂ_p` lie in the span
  of `M` over the completion of `ℚ_p^{ur}`.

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
theorem exists_dvd_sub_pow {x : O} (hx : ∀ σ : PadicAlgCl p ≃ₐ[U] PadicAlgCl p, σ • x = x) :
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
  obtain ⟨y, hyU, hy1, hy⟩ := PadicAlgCl.exists_norm_sub_pow_le u.property hu1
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

namespace PadicComplex

variable {M : IntermediateField (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) (PadicAlgCl p)}
  [FiniteDimensional (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) M]

/-- **The completion of `M`.** For `M` finite over `ℚ_p^{ur}`, every element of `ℂ_p` fixed by `G_M`
lies in the span of `M` over the field of `Gal(PadicAlgCl p / ℚ_p^{ur})`-invariants of `ℂ_p`, the
completion of `ℚ_p^{ur}`: this span is finite-dimensional over a complete field, hence closed. -/
theorem mem_span_range_coe_of_forall_smul_eq {y : ℂ_[p]}
    (hy : ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • y = y) :
    y ∈ Submodule.span (FixedPoints.subfield (PadicAlgCl p ≃ₐ[U] PadicAlgCl p) ℂ_[p])
      (Set.range fun m : M ↦ ((m : PadicAlgCl p) : ℂ_[p])) := by
  set F : Subfield ℂ_[p] := FixedPoints.subfield (PadicAlgCl p ≃ₐ[U] PadicAlgCl p) ℂ_[p]
  have hF : IsClosed (F : Set ℂ_[p]) := by
    -- By definition, `F` has the carrier `MulAction.fixedPoints _ _`.
    have h : (F : Set ℂ_[p]) = MulAction.fixedPoints (PadicAlgCl p ≃ₐ[U] PadicAlgCl p) ℂ_[p] :=
      rfl
    rw [h, fixedPoints_algEquiv_eq_closure]
    exact isClosed_closure
  have : CompleteSpace F := hF.completeSpace_coe
  have hnorm : ∃ c : F, 1 < ‖c‖ := by
    refine ⟨(p : F)⁻¹, ?_⟩
    rw [norm_inv, AddSubgroupClass.coe_norm, SubringClass.coe_natCast, PadicComplex.norm_p, inv_inv]
    exact_mod_cast hp.out.one_lt
  let : NontriviallyNormedField F := { (inferInstance : NormedField F) with non_trivial := hnorm }
  let b := Module.finBasis U M
  let V : Submodule F ℂ_[p] :=
    Submodule.span F (Set.range fun i ↦ ((b i : PadicAlgCl p) : ℂ_[p]))
  have hMV : (Set.range fun m : M ↦ ((m : PadicAlgCl p) : ℂ_[p])) ⊆ V := by
    refine Set.range_subset_iff.mpr fun m ↦ ?_
    have h : ((m : PadicAlgCl p) : ℂ_[p]) =
        ∑ i, ((b.repr m i : PadicAlgCl p) : ℂ_[p]) * ((b i : PadicAlgCl p) : ℂ_[p]) := by
      have h := congrArg (fun m : M ↦ algebraMap (PadicAlgCl p) ℂ_[p] m) (b.sum_repr m)
      simpa [PadicComplex.coe_eq, Algebra.smul_def] using h.symm
    rw [h]
    exact Submodule.sum_mem _ fun i _ ↦ V.smul_mem
      (⟨_, fun σ ↦ algEquiv_smul_coe_intermediateField σ (b.repr m i)⟩ : F)
      (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional F V := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have hyc := (fixedPoints_algEquiv_completion_eq_closure (F := M) hp.out
    (PadicAlgCl.norm_p_lt_one p)).subset hy
  simp only [IntermediateField.algebraMap_apply] at hyc
  have hyV : y ∈ V := closure_minimal hMV V.isClosed_of_finiteDimensional hyc
  refine Submodule.span_mono ?_ hyV
  rintro _ ⟨i, rfl⟩
  exact ⟨b i, rfl⟩

end PadicComplex

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Invariants of a representation of the Deligne torus

The real points `S(ℝ) = ℂˣ` of the Deligne torus act on a real representation `V` of `S`. A real
point `z` acts on the Hodge component `V^{p,q}` of `ℂ ⊗[ℝ] V` by `z ^ (-p) * conj z ^ (-q)`, and
these characters of `ℂˣ` are distinct for distinct `(p, q)`. So the vectors of `V` fixed by `S(ℝ)`
are the real vectors of type `(0,0)`, and they span `V^{0,0}` over `ℂ`.

## Main results

* `TauCeti.DeligneTorus.baseChange_basePointsRepresentation_of_mem_hodgeComponent`: the action of a
  real point on a Hodge component.
* `TauCeti.DeligneTorus.mem_invariants_basePointsRepresentation_iff`: a vector of `V` is fixed by
  `S(ℝ)` exactly when it has type `(0,0)`.
* `TauCeti.DeligneTorus.baseChange_invariants_basePointsRepresentation`: the complexification of
  the invariants is `V^{0,0}`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.DeligneTorus

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Comodule ℝ S V]

/-- The complexified action of a real point `z ∈ S(ℝ) = ℂˣ` is multiplication by
`z ^ (-p) * conj z ^ (-q)` on `V^{p,q}`. -/
theorem baseChange_basePointsRepresentation_of_mem_hodgeComponent
    (z : WithConv (S →ₐ[ℝ] ℝ)) {p q : ℤ} {v : ℂ ⊗[ℝ] V} (hv : v ∈ hodgeComponent V p q) :
    (Comodule.basePointsRepresentation V z).baseChange ℂ v =
      ((realPointsMulEquiv z ^ (-p) * star (realPointsMulEquiv z) ^ (-q) : ℂˣ) : ℂ) • v := by
  rw [← endOfPoint_real_of_mem_hodgeComponent z hv]
  clear hv
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul]
    rw [← Comodule.endOfPoint_mapValue_algebraOfId_tmul, AlgHom.mapValue_apply, ofConv_toConv]

/-- The characters `z ↦ z ^ (-p) * conj z ^ (-q)` of `S(ℝ) = ℂˣ` are pairwise distinct. -/
private theorem realCharacter_injective :
    Function.Injective fun (pq : ℤ × ℤ) (z : WithConv (S →ₐ[ℝ] ℝ)) ↦
      ((realPointsMulEquiv z ^ (-pq.1) * star (realPointsMulEquiv z) ^ (-pq.2) : ℂˣ) : ℂ) := by
  rintro ⟨p, q⟩ ⟨p', q'⟩ h
  have key (u : ℂˣ) : (u : ℂ) ^ (-p) * star (u : ℂ) ^ (-q) =
      (u : ℂ) ^ (-p') * star (u : ℂ) ^ (-q') := by
    simpa using congrFun h (realPointsMulEquiv.symm u)
  -- The point `2` determines `p + q`.
  have hsum : p + q = p' + q' := by
    have h2 := congrArg (‖·‖) (key (Units.mk0 2 two_ne_zero))
    simp only [Units.val_mk0, star_ofNat, ← zpow_add₀ (two_ne_zero' ℂ), norm_zpow,
      Complex.norm_ofNat] at h2
    have := zpow_right_injective₀ two_pos (by norm_num) h2
    omega
  by_contra hne
  have hd : p - p' ≠ 0 := fun hd ↦ hne (Prod.ext (by simp; omega) (by simp; omega))
  -- Otherwise the point `exp (πi / (2 (p - p')))` of the unit circle separates the characters.
  let u : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * (p - p' : ℤ))))
    (Complex.exp_ne_zero _)
  have hstar : star (u : ℂ) = (u : ℂ)⁻¹ := by
    simp [u, ← Complex.exp_conj, ← Complex.exp_neg, neg_div, Complex.conj_ofNat]
  have hu : (u : ℂ) ^ (2 * (p - p')) = -1 := by
    rw [Units.val_mk0, ← Complex.exp_intCast_mul, ← Complex.exp_pi_mul_I]
    congr 1
    have : ((p - p' : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hd
    push_cast at this ⊢
    field_simp
  have hu' : (u : ℂ) ^ (2 * (p - p')) = 1 := by
    have h := key u
    rw [hstar, inv_zpow', inv_zpow', ← zpow_add₀ u.ne_zero, ← zpow_add₀ u.ne_zero] at h
    rw [show 2 * (p - p') = (-p' + - -q') - (-p + - -q) by omega, zpow_sub₀ u.ne_zero, h,
      div_self (zpow_ne_zero _ u.ne_zero)]
  norm_num [hu] at hu'

/-- **A real vector is fixed by `S(ℝ)` exactly when it has Hodge type `(0,0)`.** -/
theorem mem_invariants_basePointsRepresentation_iff {v : V} :
    v ∈ Representation.invariants (Comodule.basePointsRepresentation (R := ℝ) (H := S) V) ↔
      (1 : ℂ) ⊗ₜ[ℝ] v ∈ hodgeComponent V 0 0 := by
  have h := iInf_eigenspace_eq_of_iSup_eq_top
    (fun z : WithConv (S →ₐ[ℝ] ℝ) ↦ (Comodule.basePointsRepresentation V z).baseChange ℂ)
    (W := fun pq : ℤ × ℤ ↦ hodgeComponent V pq.1 pq.2)
    (fun pq v hv ↦ (Submodule.mem_iInf _).2 fun z ↦ Module.End.mem_eigenspace_iff.2
      (baseChange_basePointsRepresentation_of_mem_hodgeComponent z hv))
    (isInternal_hodgeComponent V).submodule_iSup_eq_top realCharacter_injective (0, 0)
  rw [← h, Representation.mem_invariants, Submodule.mem_iInf]
  refine forall_congr' fun z ↦ ?_
  rw [Module.End.mem_eigenspace_iff, LinearMap.baseChange_tmul]
  simpa using (Module.Flat.tensorProduct_mk_injective (R := ℝ) (S := ℂ) V).eq_iff.symm

variable (V) in
/-- **The invariants of `S(ℝ)` in `V` are a real form of `V^{0,0}`.** -/
theorem baseChange_invariants_basePointsRepresentation :
    (Representation.invariants (Comodule.basePointsRepresentation (R := ℝ) (H := S) V)).baseChange
      ℂ = hodgeComponent V 0 0 := by
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact mem_invariants_basePointsRepresentation_iff.mp hv
  · obtain ⟨a, b, rfl⟩ := exists_one_tmul_add_I_tmul u
    have hc := conj_mem_hodgeComponent hu
    rw [Hodge.complexificationConjugation_toEquiv_apply, map_add, tmulConj_tmul, tmulConj_tmul,
      map_one, Complex.conj_I] at hc
    have ha : (1 : ℂ) ⊗ₜ[ℝ] a ∈ hodgeComponent V 0 0 := by
      convert Submodule.smul_mem _ (2⁻¹ : ℂ) (add_mem hu hc) using 1
      rw [TensorProduct.neg_tmul]
      module
    have hb : (1 : ℂ) ⊗ₜ[ℝ] b ∈ hodgeComponent V 0 0 := by
      convert Submodule.smul_mem _ (-Complex.I) (sub_mem hu ha) using 1
      simp [TensorProduct.smul_tmul', TensorProduct.neg_tmul]
    have hI := Submodule.smul_mem _ Complex.I (Submodule.tmul_mem_baseChange_of_mem (A := ℂ) 1
      (mem_invariants_basePointsRepresentation_iff.mpr hb))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hI
    exact add_mem (Submodule.tmul_mem_baseChange_of_mem 1
      (mem_invariants_basePointsRepresentation_iff.mpr ha)) hI

end TauCeti.DeligneTorus

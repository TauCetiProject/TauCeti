/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.FieldTheory.Galois.Complex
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
  -- The unit circle determines `q - p`.
  have hdiff : q - p = q' - p' := injective_exp_intCast_mul_mul_I <| funext fun θ ↦ by
    have hz : Complex.exp (θ * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I θ)
    have hθ := key (Units.mk0 (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _))
    rw [Units.val_mk0, ← starRingEnd_apply, ← map_zpow₀, ← map_zpow₀,
      Complex.zpow_mul_conj_zpow_of_mem_sphere hz, Complex.zpow_mul_conj_zpow_of_mem_sphere hz,
      neg_sub_neg, neg_sub_neg] at hθ
    simpa only [mul_assoc, Complex.exp_intCast_mul] using hθ
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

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
  have hinv : Algebra.IsInvariant ℝ ℂ (ℂ ≃ₐ[ℝ] ℂ) := (IsGaloisGroup.of_isGalois ℝ ℂ).isInvariant
  have hcomap : Representation.invariants (Comodule.basePointsRepresentation (R := ℝ) (H := S) V) =
      ((hodgeComponent V 0 0).restrictScalars ℝ).comap (TensorProduct.mk ℝ ℂ V 1) :=
    Submodule.ext fun _ ↦ mem_invariants_basePointsRepresentation_iff
  rw [hcomap]
  refine Submodule.baseChange_comap_eq_of_forall_map_mem _ fun σ u hu ↦ ?_
  rcases Complex.real_algHom_eq_id_or_conj σ with hσ | hσ
  · obtain rfl : σ = 1 := AlgEquiv.coe_toAlgHom_injective hσ
    rwa [AlgEquiv.one_toLinearMap, Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_apply]
  · obtain rfl : σ = Complex.conjAe := AlgEquiv.coe_toAlgHom_injective hσ
    simpa only [Hodge.complexificationConjugation_toEquiv_apply, coe_tmulConj,
      LinearMap.rTensor_def] using conj_mem_hodgeComponent hu

end TauCeti.DeligneTorus

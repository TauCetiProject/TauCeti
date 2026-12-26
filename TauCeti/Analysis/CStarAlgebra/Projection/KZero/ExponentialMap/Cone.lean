/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Bott.Map
public import TauCeti.Analysis.CStarAlgebra.Cone.MappingCylinder.Basic
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.ExponentialMap.Basic
import TauCeti.Analysis.CStarAlgebra.Cone.KTheory
import TauCeti.Analysis.CStarAlgebra.Cone.Orientation
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The exponential map of the cone extension is the Bott map

For a C⋆-algebra `A`, possibly without unit, the cone extension `0 → SA → CA → A → 0` has an
exponential map `δ₀ : K₀(A) → K₁(SA)` (`TauCeti.UnitizationKZero.exponentialMap`), and there is the
positive Bott map `b_A : K₀(A) → K₁(SA)` (`TauCeti.UnitizationKZero.bott`), given by the loops
`f_e(t) = exp(2πit) e + (1 - e)`. This file proves that they are equal
(`TauCeti.UnitizationKZero.exponentialMap_toCone_evalOne`).

If `e` is a matrix projection over `A⁺` with scalar part `p`, then `s ↦ p + s (e - p)` is a matrix
over `(CA)⁺` lifting `e`, so the exponential map sends the class of `e` to the class of the loop
`s ↦ exp(2πi (p + s (e - p)))`. The homotopy `TauCeti.bottHomotopy` joins this loop to
`f_e f_p⁻¹`, the loop which defines the Bott map, through loops of invertible matrices based at `1`;
`e` and `p` need not commute.

By naturality, the Bott map also computes the exponential map of every extension followed by the map
on `K₁` induced by the inclusion of the ideal in a mapping cone. This determines the exponential map
itself only when that induced map is injective, which is not proved here. For a star homomorphism
`φ : A → B` with mapping cone `C_φ = {(a, f) ∈ A × CB | φ a = f 1}`, the exponential map of the
mapping cylinder extension `0 → C_φ → Z_φ → B → 0` is the negative of
`K₀(B) → K₁(SB) → K₁(C_φ)`, the Bott map followed by the map induced by the inclusion of the
suspension
(`TauCeti.UnitizationKZero.exponentialMap_ofCone_evalZero`). For an extension `0 → J → A → B → 0`
with quotient map `π`, the exponential map followed by the map induced by the inclusion `J → C_π`,
`a ↦ (a, 0)`, is therefore the same homomorphism
(`TauCeti.UnitizationKZero.map_inl_comp_exponentialMap`).

## Main results

* `TauCeti.ProjectionKZero.exponentialMap_toCone_evalOne`,
  `TauCeti.UnitizationKZero.exponentialMap_toCone_evalOne`: the exponential map of the cone
  extension is the Bott map, on `K₀(A⁺)` and on `K₀(A)`.
* `TauCeti.UnitizationKZero.exponentialMap_ofCone_evalZero`: the exponential map of the mapping
  cylinder extension.
* `TauCeti.UnitizationKZero.map_inl_comp_exponentialMap`: the exponential map of an extension,
  seen in the mapping cone of its quotient map.

## Implementation notes

The sign in the last two results comes from the orientation. Paths in the cone `CB` vanish at `0`
and are evaluated at `1`, while the mapping cylinder is evaluated at `0`, so the map `CB → Z_φ`
which is the identity on the quotient `B` reverses the interval, and the reversal acts by inversion
on `K₁(SB)` (`TauCeti.CStarSuspension.unitizationKOne_map_symmEquiv`).

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), 9.3.2.
-/

public section

open Matrix Algebra NormedSpace Set unitInterval

namespace TauCeti

section Lift

variable {A : Type*} [NonUnitalCStarAlgebra A] {n : Type*}

/-- The lift `s ↦ p + s (e - p)` over `(CA)⁺` of a matrix `e` over `A⁺` with scalar part `p`. -/
private noncomputable def coneLift (e : Matrix n n (Unitization ℂ A)) :
    Matrix n n (Unitization ℂ (CStarCone A)) :=
  e.map fun a ↦ Unitization.inl a.fst + (CStarCone.linear a.snd : Unitization ℂ (CStarCone A))

/-- The value of `coneLift e` at `t ∈ (0, 1]` is `t e + (1 - t) p`, where `p` is the scalar part of
`e`. -/
private theorem coneLift_map_eval (e : Matrix n n (Unitization ℂ A)) (t : Ioc (0 : ℝ) 1) :
    (coneLift e).map
        (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
      ((t : ℝ) : ℂ) • e +
        (1 - ((t : ℝ) : ℂ)) • e.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)) := by
  ext i j
  · simp [coneLift]
    ring
  · simp [coneLift]

/-- `coneLift e` lifts `e`. -/
private theorem coneLift_map_evalOne (e : Matrix n n (Unitization ℂ A)) :
    (coneLift e).map (Unitization.starMap CStarCone.evalOne) = e := by
  simpa using coneLift_map_eval e 1

variable [Fintype n] [DecidableEq n]

/-- The homotopy `TauCeti.bottHomotopy e p`, for a projection `e` over `A⁺` with scalar part `p`,
as a homotopy of loops of invertible matrices based at `1`. -/
private theorem exists_homotopy {e : Matrix n n (Unitization ℂ A)} (he : IsStarProjection e) :
    ∃ H : I × I → GL n (Unitization ℂ A), Continuous H ∧ (∀ r, H (r, 0) = 1) ∧
      (∀ r, H (r, 1) = 1) ∧
      (∀ s : I, (H (0, s)).val = exp ((2 * Real.pi * Complex.I) • (((s : ℝ) : ℂ) • e +
        (1 - ((s : ℝ) : ℂ)) • e.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A))))) ∧
      ∀ s : I, (H (1, s)).val =
        bottLoop e s * bottLoop (e.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A))) (-s) := by
  open scoped Matrix.Norms.Operator in
  set p := e.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A))
  have hpp : IsStarProjection p := he.matrix_map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A))
  let U (x : I × I) : GL n (Unitization ℂ A) := (isUnit_bottHomotopy e p x.1 x.2).unit
  have hU (x : I × I) : (U x).val = bottHomotopy e p x.1 x.2 := IsUnit.unit_spec _
  have hUc : Continuous U := ContinuousMap.continuous_isUnit_unit
    (f := ⟨fun x : I × I ↦ bottHomotopy e p x.1 x.2, (continuous_bottHomotopy e p).comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))⟩) fun x ↦ isUnit_bottHomotopy e p x.1 x.2
  refine ⟨U, hUc, fun r ↦ Units.ext ?_, fun r ↦ Units.ext ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [hU, Icc.coe_zero, bottHomotopy_zero_right hpp.isIdempotentElem, Units.val_one]
  · rw [hU, Icc.coe_one, bottHomotopy_one_right he.isIdempotentElem, Units.val_one]
  · rw [hU, Icc.coe_zero]
    exact bottHomotopy_zero_left e p s
  · rw [hU, Icc.coe_one, bottHomotopy_one_left he.isIdempotentElem hpp.isIdempotentElem]

end Lift

namespace ProjectionKZero

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- **The exponential map of the cone extension is the Bott map**, on `K₀(A⁺)`. -/
@[simp]
theorem exponentialMap_toCone_evalOne :
    exponentialMap (CStarSuspension.toCone (A := A)) CStarCone.evalOne
      CStarSuspension.toCone_injective CStarCone.evalOne_surjective
      CStarSuspension.exact_toCone_evalOne = bott A :=
  GrothendieckAddGroup.addHom_ext fun x ↦ by
    induction x using ProjectionMonoid.ind with | mk k e he => ?_
    obtain ⟨u, hu⟩ := UnitizationKZero.exists_units_map_starMap_eq_exp
      (π := CStarCone.evalOne (A := A)) CStarSuspension.toCone_injective
      (fun a ↦ (CStarSuspension.exact_toCone_evalOne a).1) (x := coneLift e)
      (by rw [coneLift_map_evalOne]; exact he.isIdempotentElem)
    rw [exponentialMap_of_mk _ _ _ he (coneLift_map_evalOne e) hu, bott_of_mk]
    obtain ⟨H, hH, h0, h1, hH0, hH1⟩ := exists_homotopy he
    refine congrArg _ (CStarSuspension.stableComponentGroup_mk_eq_mk_of_homotopy hH h0 h1
      (fun t ↦ ?_) fun t ↦ ?_)
    · -- evaluation at `t` on the suspension is evaluation on the cone after the inclusion
      let ev := ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A
        (Set.inclusion Ioo_subset_Ioc_self t)
      have hev : ev.comp CStarSuspension.toCone = (NonUnitalStarAlgHom.id ℂ A).comp
          (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t) :=
        NonUnitalStarAlgHom.ext fun f ↦ by simp [ev]
      have h := congrArg (fun M ↦ M.map (Unitization.starMap ev)) hu
      beta_reduce at h
      rw [← exp_smul_map (Unitization.starMap ev) (Unitization.continuous_starMap ev),
        coneLift_map_eval, Matrix.map_map, Unitization.starMap_comp_starMap_of_comp_eq hev] at h
      simpa [hH0, Unitization.starMap_id] using h
    · simpa [hH1] using he.suspensionBottLoop_map_eval t

end ProjectionKZero

namespace UnitizationKZero

/-- **The exponential map of the cone extension is the Bott map.** For a C⋆-algebra `A`, possibly
without unit, the exponential map `δ₀ : K₀(A) → K₁(SA)` of the extension `0 → SA → CA → A → 0` is
the positive Bott map `b_A`. -/
@[simp]
theorem exponentialMap_toCone_evalOne (A : Type*) [NonUnitalCStarAlgebra A] :
    exponentialMap (CStarSuspension.toCone (A := A)) CStarCone.evalOne
      CStarSuspension.toCone_injective CStarCone.evalOne_surjective
      CStarSuspension.exact_toCone_evalOne = bott := by
  ext x
  rw [coe_toMul_exponentialMap, ProjectionKZero.exponentialMap_toCone_evalOne, coe_toMul_bott]

section MappingCone

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- **The exponential map of the mapping cylinder extension** `0 → C_φ → Z_φ → B → 0` of a star
homomorphism `φ : A → B` is the negative of the Bott map `b_B : K₀(B) → K₁(SB)` followed by the map
`K₁(SB) → K₁(C_φ)` induced by the inclusion of the suspension. -/
theorem exponentialMap_ofCone_evalZero (φ : A →⋆ₙₐ[ℂ] B) :
    exponentialMap (CStarMappingCylinder.ofCone φ) (CStarMappingCylinder.evalZero φ)
        (CStarMappingCylinder.ofCone_injective φ) (CStarMappingCylinder.evalZero_surjective φ)
        (CStarMappingCylinder.exact_ofCone_evalZero φ) =
      -(MonoidHom.toAdditive (UnitizationKOne.map (CStarMappingCone.inr φ))).comp bott := by
  have h := exponentialMap_comp_map CStarSuspension.toCone_injective CStarCone.evalOne_surjective
    CStarSuspension.exact_toCone_evalOne (CStarMappingCylinder.ofCone_injective φ)
    (CStarMappingCylinder.evalZero_surjective φ) (CStarMappingCylinder.exact_ofCone_evalZero φ)
    (CStarMappingCylinder.inr_comp_toCone φ) (γ := .id ℂ B)
    (by rw [CStarMappingCylinder.evalZero_comp_inr]; ext; simp)
  rw [map_id, AddMonoidHom.comp_id, exponentialMap_toCone_evalOne] at h
  rw [h]
  ext x
  simp [UnitizationKOne.map_comp, CStarSuspension.unitizationKOne_map_symmEquiv]

/-- **The exponential map in the mapping cone.** Let `0 → J → A → B → 0` be an extension with
exponential map `δ₀ : K₀(B) → K₁(J)` and quotient map `π`. Then `δ₀` followed by the map
`K₁(J) → K₁(C_π)` induced by `a ↦ (ι a, 0)` is the negative of the Bott map `b_B : K₀(B) → K₁(SB)`
followed by the map `K₁(SB) → K₁(C_π)` induced by the inclusion of the suspension. -/
theorem map_inl_comp_exponentialMap {J : Type*} [NonUnitalCStarAlgebra J] {ι : J →⋆ₙₐ[ℂ] A}
    {π : A →⋆ₙₐ[ℂ] B} (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    (MonoidHom.toAdditive (UnitizationKOne.map
        (CStarPullback.inl CStarCone.evalOne ι
          (NonUnitalStarAlgHom.ext h.apply_apply_eq_zero)))).comp
          (exponentialMap ι π hι hπ h) =
      -(MonoidHom.toAdditive (UnitizationKOne.map (CStarMappingCone.inr π))).comp bott := by
  rw [← exponentialMap_ofCone_evalZero, ← exponentialMap_comp_map hι hπ h
    (CStarMappingCylinder.ofCone_injective π) (CStarMappingCylinder.evalZero_surjective π)
    (CStarMappingCylinder.exact_ofCone_evalZero π) (γ := .id ℂ B)
    (CStarMappingCylinder.const_comp_eq_ofCone_comp_inl π ι _)
    (by rw [CStarMappingCylinder.evalZero_comp_const]; ext; simp), map_id, AddMonoidHom.comp_id]

end MappingCone

end UnitizationKZero

end TauCeti

/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.DetKernel.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Reductive
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.DetKernel.Reductive
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Analysis.Matrix.Hermitian.Congruence
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup

/-!
# Example: the class number of the special orthogonal group of a rational quadratic form

Let `C` be an invertible symmetric matrix over `ℚ`, and let `SO(C)` be the special orthogonal group
over `ℚ` which consists of the matrices `g` of determinant `1` with `g C gᵀ = C`. This group is
reductive. Over `ℝ` there is an invertible matrix `b` such that `s = bᵀ C⁻¹ b` is orthogonal. As `s`
is also symmetric, `s² = 1`. So the special orthogonal group `b⁻¹ SO(C)(ℝ) b` of `s` is stable under
transposition. Therefore reduction theory applies, and `SO(C)(ℚ)\SO(C)(𝔸_f)/U` is finite for every
open subgroup `U`. If `U` is the stabilizer of a lattice, this is the theorem that a proper genus
contains finitely many proper classes of lattices.
-/

public section

open Matrix NumberField
open TauCeti TauCeti.AdelicPoints TauCeti.PointTopology
open TauCeti.ConstantForm

namespace TauCeti.SpecialOrthogonalExample

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℚ}

/-- **Self-adjointness of the real points.** For an invertible symmetric matrix `C` over `ℚ`, the
group `a SO(C)(ℝ) a⁻¹` is stable under transposition for some `a` in `GLₙ(ℝ)`. -/
private theorem exists_forall_star_mem_map_conj (hC : C.IsSymm) (hdet : C.det ≠ 0) :
    ∃ a : GL (Fin n) ℝ,
      ∀ x ∈ (GeneralLinear.hopfIdealPointsSubgroup n (detKernelHopfIdeal ℚ n C) ℝ).map
          (MulAut.conj a).toMonoidHom,
        star x ∈ (GeneralLinear.hopfIdealPointsSubgroup n (detKernelHopfIdeal ℚ n C) ℝ).map
          (MulAut.conj a).toMonoidHom := by
  let c : GL (Fin n) ℝ := GeneralLinearGroup.map (algebraMap ℚ ℝ) (.mkOfDetNeZero C hdet)
  have hc : (c : Matrix (Fin n) (Fin n) ℝ) = C.map (algebraMap ℚ ℝ) := by
    ext; simp [c]
  let D : Matrix (Fin n) (Fin n) ℝ := ((c⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  have hD : D.IsHermitian := by
    have hcs : (c : Matrix (Fin n) (Fin n) ℝ).IsHermitian := by
      rw [hc, IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact hC.map _
    simpa only [D, coe_units_inv] using hcs.inv
  obtain ⟨b, hb⟩ := hD.exists_star_mul_mul_mem_unitaryGroup
  -- In the coordinates given by `b` the form `D` becomes the symmetric orthogonal matrix `s`.
  let s : Matrix (Fin n) (Fin n) ℝ := star (b : Matrix (Fin n) (Fin n) ℝ) * D * b
  have hs : s * s = 1 := by
    have hstar : star s = s := isHermitian_conjTranspose_mul_mul _ hD
    have h : star s * s = 1 := mem_unitaryGroup_iff'.1 hb
    rwa [hstar] at h
  have hmem (g : GL (Fin n) ℝ) :
      g ∈ GeneralLinear.hopfIdealPointsSubgroup n (detKernelHopfIdeal ℚ n C) ℝ ↔
        g ∈ unitaryGroupOf D ∧ (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    rw [mem_hopfIdealPointsSubgroup_detKernelHopfIdeal_iff,
      mem_unitaryGroupOf_iff' (c⁻¹).isUnit, ← coe_units_inv, inv_inv, hc,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hconj (g : GL (Fin n) ℝ) : b * g * b⁻¹ ∈ unitaryGroupOf D ↔ g ∈ unitaryGroupOf s := by
    have h := mem_unitaryGroupOf_star_inv_mul_mul_inv_iff_of_mul_eq_mul (A := D) (P := b⁻¹)
      (g := b * g * b⁻¹) (g' := g) (by simp [mul_assoc])
    rw [inv_inv] at h
    exact h.symm
  have hdet' (g : GL (Fin n) ℝ) : ((b * g * b⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det =
      (g : Matrix (Fin n) (Fin n) ℝ).det :=
    det_units_conj _ _
  refine ⟨b⁻¹, fun x hx ↦ ?_⟩
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv, hmem, hconj, hdet'] at hx ⊢
  refine ⟨(star_mem_unitaryGroupOf_iff_of_mul_self_eq_one hs).2 hx.1, ?_⟩
  rw [Units.coe_star, star_eq_conjTranspose, det_conjTranspose, hx.2, star_one]

/-- **Finiteness of the class number of a special orthogonal group.** Let `C` be an invertible
symmetric matrix over `ℚ`, and let `SO(C)` be its special orthogonal group. Then
`SO(C)(ℚ)\SO(C)(𝔸_f)/U` is finite for every open subgroup `U`. -/
theorem finite_classSet (hC : C.IsSymm) (hdet : C.det ≠ 0)
    {U : Subgroup (FiniteAdelicPoints ℤ ℚ (detKernelCoordinateHopfAlgebra ℚ n C))}
    (hU : IsOpen (U : Set (FiniteAdelicPoints ℤ ℚ (detKernelCoordinateHopfAlgebra ℚ n C)))) :
    Finite (ClassSet U) := by
  have hred := reductiveCommHopfAlgProperty_finiteTypeDetKernelCoordinateHopfAlgebra hC hdet
  have hlin := (linearlyReductiveCommHopfAlgProperty_iff ℚ _).1 hred.linearlyReductive
  rw [finiteTypeDetKernelCoordinateHopfAlgebra_obj] at hlin
  obtain ⟨a, ha⟩ := exists_forall_star_mem_map_conj hC hdet
  refine finite_classSet_of_isLinearlyReductive (a := a)
    (e := GeneralLinear.ClosedImmersion.ofHopfIdeal (detKernelHopfIdeal ℚ n C)) hlin ?_ hU
  rwa [GeneralLinear.ClosedImmersion.range_onPoints_ofHopfIdeal]

end TauCeti.SpecialOrthogonalExample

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

/-!
# Example: the class number of the special orthogonal group of a rational quadratic form

Let `d₁, …, dₙ` be nonzero rational numbers, and let `SO(d)` be the special orthogonal group over
`ℚ` of the symmetric matrix `C = diag(d₁, …, dₙ)`, which consists of the matrices `g` of determinant
`1` with `g C gᵀ = C`. Every nondegenerate quadratic form over `ℚ` has such a matrix in a suitable
basis. The group `SO(d)` is reductive. Let `a = diag(|d₁|^(-1/2), …, |dₙ|^(-1/2))`. Then
`a C aᵀ` is the diagonal matrix `s` of the signs of the `dᵢ`, so `a SO(d)(ℝ) a⁻¹` is the special
orthogonal group of `s`. This group is stable under transposition, because `s² = 1`. So reduction
theory applies, and `SO(d)(ℚ)\SO(d)(𝔸_f)/U` is finite for every open subgroup `U`. If `U` is the
stabilizer of a lattice, this is the theorem that a proper genus contains finitely many proper
classes of lattices.
-/

public section

open Matrix NumberField
open TauCeti TauCeti.AdelicPoints TauCeti.PointTopology
open TauCeti.ConstantForm

namespace TauCeti.SpecialOrthogonalExample

variable {n : ℕ} (d : Fin n → ℚ)

/-- The matrix `diag(|d₁|^(-1/2), …, |dₙ|^(-1/2))`, for nonzero `dᵢ`. -/
noncomputable def scaling {d : Fin n → ℚ} (hd : ∀ i, d i ≠ 0) : GL (Fin n) ℝ :=
  GeneralLinearGroup.diagonal fun i ↦
    Units.mk0 (√|(d i : ℝ)|)⁻¹ (inv_ne_zero (Real.sqrt_ne_zero'.2 (by simpa using hd i)))

/-- **Self-adjointness of the real points.** Let `a = diag(|d₁|^(-1/2), …, |dₙ|^(-1/2))`. Then
`a SO(d)(ℝ) a⁻¹` is stable under transposition. -/
theorem star_mem_map_conj_scaling {d : Fin n → ℚ} (hd : ∀ i, d i ≠ 0) {x : GL (Fin n) ℝ}
    (hx : x ∈ (GeneralLinear.hopfIdealPointsSubgroup n (detKernelHopfIdeal ℚ n (diagonal d)) ℝ).map
      (MulAut.conj (scaling hd)).toMonoidHom) :
    star x ∈ (GeneralLinear.hopfIdealPointsSubgroup n (detKernelHopfIdeal ℚ n (diagonal d)) ℝ).map
      (MulAut.conj (scaling hd)).toMonoidHom := by
  set a := scaling hd
  let c : GL (Fin n) ℝ := GeneralLinearGroup.diagonal fun i ↦
    Units.mk0 (d i : ℝ) (Rat.cast_ne_zero.2 (hd i))
  -- In `GLₙ(ℝ)` the group consists of the `g` with `g c g* = c` and determinant `1`.
  have hmem (g : GL (Fin n) ℝ) :
      g ∈ GeneralLinear.hopfIdealPointsSubgroup n (detKernelHopfIdeal ℚ n (diagonal d)) ℝ ↔
        g * c * star g = c ∧ GeneralLinearGroup.det g = 1 := by
    rw [mem_hopfIdealPointsSubgroup_detKernelHopfIdeal_iff, diagonal_map (map_zero _),
      Units.ext_iff, Units.ext_iff]
    simp [c, star_eq_conjTranspose]
  have ha : star a = a := Units.ext (by simp [a, scaling, star_eq_conjTranspose])
  -- The matrices `a² c a²` and `c⁻¹` are equal, because `|dᵢ|⁻¹ dᵢ |dᵢ|⁻¹ = dᵢ⁻¹`.
  have hac : a * a * c * (a * a) = c⁻¹ := by
    simp only [a, c, scaling, ← map_mul, ← map_inv]
    refine congrArg _ (funext fun i ↦ Units.ext ?_)
    have hi : (d i : ℝ) ≠ 0 := Rat.cast_ne_zero.2 (hd i)
    simp [← mul_inv]
    field_simp
    simp
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, hmem] at hx ⊢
  obtain ⟨hxc, hdet⟩ := hx
  simp only [star_mul, star_inv, star_star, ha] at hxc ⊢
  constructor
  · -- Invert `g c g* = c` for `g = a⁻¹ x a`.
    have hinv : a * star x * a⁻¹ * c⁻¹ * (a⁻¹ * x * a) = c⁻¹ := by
      nth_rw 1 [← hxc]
      group
    have hc : (a * a)⁻¹ * c⁻¹ * (a * a)⁻¹ = c := by
      rw [← hac]
      group
    calc a⁻¹ * star x * a * c * (a * (x * a⁻¹))
        = (a * a)⁻¹ * (a * star x * a⁻¹ * (a * a * c * (a * a)) * (a⁻¹ * x * a)) *
            (a * a)⁻¹ := by group
      _ = c := by rw [hac, hinv, hc]
  · have hstar : GeneralLinearGroup.det (star x) = GeneralLinearGroup.det x :=
      Units.ext (by simp [star_eq_conjTranspose])
    simpa [hstar] using hdet

/-- **Finiteness of the class number of a special orthogonal group.** Let `d₁, …, dₙ` be nonzero
rational numbers, and let `SO(d)` be the special orthogonal group of `diag(d₁, …, dₙ)`. Then
`SO(d)(ℚ)\SO(d)(𝔸_f)/U` is finite for every open subgroup `U`. -/
theorem finite_classSet {d : Fin n → ℚ} (hd : ∀ i, d i ≠ 0)
    {U : Subgroup (FiniteAdelicPoints ℤ ℚ (detKernelCoordinateHopfAlgebra ℚ n (diagonal d)))}
    (hU : IsOpen (U : Set (FiniteAdelicPoints ℤ ℚ
      (detKernelCoordinateHopfAlgebra ℚ n (diagonal d))))) : Finite (ClassSet U) := by
  have hred := reductiveCommHopfAlgProperty_finiteTypeDetKernelCoordinateHopfAlgebra (k := ℚ)
    (isSymm_diagonal d) (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hd i)
  have hlin := (linearlyReductiveCommHopfAlgProperty_iff ℚ _).1 hred.linearlyReductive
  rw [finiteTypeDetKernelCoordinateHopfAlgebra_obj] at hlin
  refine finite_classSet_of_isLinearlyReductive (a := scaling hd)
    (e := GeneralLinear.ClosedImmersion.ofHopfIdeal (detKernelHopfIdeal ℚ n (diagonal d))) hlin
    ?_ hU
  rw [GeneralLinear.ClosedImmersion.range_onPoints_ofHopfIdeal]
  exact fun _ ↦ star_mem_map_conj_scaling hd

end TauCeti.SpecialOrthogonalExample

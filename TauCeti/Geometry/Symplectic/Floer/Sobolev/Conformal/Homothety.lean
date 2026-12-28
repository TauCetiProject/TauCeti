/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Homothety
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal

/-!
# The linearized Floer operator read through a homothety

The Floer equation is conformally invariant: if a map `u'` is pulled back along a homothety
`z ↦ b z + d` of the plane and the Hamiltonian perturbation is multiplied by `b`, the zeroth-order
part of the linearized operator is multiplied by `b`. On conformal jets, whose value component
carries the weight, the coefficient field of the pull-back is therefore the original coefficient
field at `b z + d`, precomposed with the rescaling of the value by
`TauCeti.ConformalSobolev.homothetyScale`. This is the comparison of coefficient fields used by the
linear gluing theorem `TauCeti.ConformalSobolev.exists_rightInverse_of_isCutHomothety`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `floerLinearizationCoeff_comp_smul_add`: the zeroth-order part of the linearized operator of data
  pulled back along a homothety.
* `floerConformalJetCoeff_eq_comp_of_homothety`: the coefficient field on conformal jets at a point,
  for data and a map which are the pull-backs of others at and near the point.
-/

public section

open Filter Topology TauCeti.ConformalSobolev

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The zeroth-order part of the linearized operator scales under homotheties.** For the
structures and the map pulled back along `z ↦ b z + d`, and the perturbation pulled back and
multiplied by `b`, the zeroth-order part at `z` is `b` times that of the original data at `b z + d`.
-/
theorem floerLinearizationCoeff_comp_smul_add (ω : SymplecticForm V) (b : ℝ) (d : ℝ × ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerLinearizationCoeff (fun w ↦ J (b • w + d)) (fun w ↦ b • Ks (b • w + d))
        (fun w ↦ b • Kt (b • w + d)) (fun w ↦ u (b • w + d)) z =
      b • ω.floerLinearizationCoeff J Ks Kt u (b • z + d) := by
  have hX (K : V → ℝ) : ω.hamiltonianVectorField (b • K) = b • ω.hamiltonianVectorField K :=
    ω.hamiltonianVectorField_const_mul' b K
  have hu : fderiv ℝ (fun w ↦ u (b • w + d)) z = b • fderiv ℝ u (b • z + d) := by
    rw [fderiv_comp_smul (f := fun w ↦ u (w + d)), fderiv_comp_add_right]
  ext v
  simp only [floerLinearizationCoeff_apply, hX, hu, fderiv_const_smul_field, Pi.smul_apply,
    FunLike.coe_smul, map_smul, ← smul_sub]

/-- **The coefficient field on conformal jets, read through a homothety.** Suppose that at `z` the
structures are `J'` at `b z + d` and the perturbation is `b` times `K'` there, and that the map is
`u' (b w + d)` near `z`. Then the coefficient field for the weight `ρ` along `u` at `z` is that for
the weight `ρ'` along `u'` at `b z + d`, after multiplying the value of the jet by the scale
`b √(ρ'(b z + d) / ρ(z))`. -/
theorem floerConformalJetCoeff_eq_comp_of_homothety (ω : SymplecticForm V) {ρ ρ' : ℝ × ℝ → ℝ}
    {b : ℝ} {d z : ℝ × ℝ} {J J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u u' : ℝ × ℝ → V} (hρ' : 0 < ρ' (b • z + d)) (hJ : J z = J' (b • z + d))
    (hKs : Ks z = b • Ks' (b • z + d)) (hKt : Kt z = b • Kt' (b • z + d))
    (hu : u =ᶠ[𝓝 z] fun w ↦ u' (b • w + d)) :
    ω.floerConformalJetCoeff ρ J Ks Kt u z =
      (ω.floerConformalJetCoeff ρ' J' Ks' Kt' u' (b • z + d)).comp
        ((homothetyScale ρ ρ' b d z • ContinuousLinearMap.fst ℝ V (V × V)).prod
          (ContinuousLinearMap.snd ℝ V (V × V))) := by
  have hs : √(ρ' (b • z + d)) ≠ 0 := (Real.sqrt_pos.2 hρ').ne'
  rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq ρ J Ks Kt hu,
    ω.floerConformalJetCoeff_congr_data ρ (J' := fun w ↦ J' (b • w + d))
      (Ks' := fun w ↦ b • Ks' (b • w + d)) (Kt' := fun w ↦ b • Kt' (b • w + d)) _ hJ hKs hKt]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, floerConformalJetCoeff_apply, floerConformalJetCoeff_apply,
    floerLinearizationCoeff_comp_smul_add, homothetyScale_def]
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_smul, smul_smul]
  congr 2
  field_simp

end TauCeti.SymplecticForm
